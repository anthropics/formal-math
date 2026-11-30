/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Stmt
public import Crypto.Lang.Compile.Decl
meta import Crypto.Lang.Tactic
import Crypto.Util.ByRecursor

/-! # The compiler and the static bounds

The code depends on the environment only; the steps also on the address bounds and the oracle prices. -/

namespace Crypto.Lang

open Asm

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} (E : Env) (A : Bounds)

namespace Stmt

by_recursor
/-- The statement is `skip`. -/
@[expose] public def isSkip : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Bool
  | _, _, _, skip => true
  | _, _, _, _ => false

by_recursor
/-- The code. -/
@[expose] public def code : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Env → Code Ω Ξ
  | _, _, _, skip, _ => .skip
  | _, _, _, seq s t, E => .seq (s.code E) (t.code E)
  | _, _, _, set p e, E => e.store E E false (p.erase E E.W)
  | _, _, _, ite c s t, E => (c.guard E).ite (s.code E) (t.code E)
  | _, _, _, narrow z s t, E => ((belowCond z).guard E).ite (s.code E) (t.code E)
  | _, _, _, letR e s, E => .seq (e.declare E false) (s.code (e.envR E))
  | _, _, _, letW e s, E => .seq (e.declare E true) (s.code (e.envW E))
  | _, _, _, invoke σ _ s, E => ((σ.slots E).block E Slot.setup).andThen (s.code ((σ.slots E).env E))
  | _, _, _, each c σ _ s stop, E => (σ.slots E (c.e.erase E)).rounds E (stop.map fun t => (t.guard ·)) s.code
  | _, _, _, call o p .., E =>
    let b := (p.erase E E.W).addr.addr E.nd E.na
    b.1.andThen (.call o b.2)
  | _, _, _, gate g q _, E => ((gateSlots E q).block E Slot.setup).andThen
      (.gate g fun j => (((gateSlots E q).env E).Q.getD j (.lit 0)).base)
  | _, _, _, qcall o q _ _, E =>
    let b := (q.erase E).addr.addr E.nd E.na
    b.1.andThen (.qcall o b.2)
  | _, _, _, measure p q, E =>
    let b := (q.erase E).addr.addr E.nd E.na
    let d := (p.erase E E.W).measureInto E
    b.1.andThen (.seq (.measure d.1 b.2) d.2.code)
  | _, _, _, fresh _ z _ _ t, E => freshCode E (z.e.erase E) (t.code (E.fresh (z.e.erase E)))
  | _, _, _, prim P, E => P.code E
termination_by structural _ _ _ s => s

section
variable {R W : Ctx} {Q : List Shape} (S : Stmt Θ R W Q)

/-- A statement hands no name on, and without wires it has no quantum instruction. -/
public theorem avoids_code (E : Env) : (S.code E).Avoids (Q = []) ⊤ := by
  induction S generalizing E
  case ite ih ih' | narrow ih ih' => exact Guard.avoids_ite _ (ih E) (ih' E)
  case invoke σ _ _ ih => simpa [code] using (ih _).mono σ.eq_nil le_rfl
  case each σ a _ stop ih =>
    have body E := (ih E).mono σ.eq_nil le_rfl
    cases stop; exacts [(Slots.avoids_loop ..).2 (body _), Slots.avoids_loopUntil _ _ _ (body _)]
  case gate g q _ => simpa [code] using (q ⟨0, by cases g <;> decide⟩).v.ne_nil
  case qcall q _ _ | measure q => simpa [code] using q.v.ne_nil
  case fresh ne _ ih => simpa [code, freshCode, Code.alloc, ne] using ih _
  case prim P => exact P.avoids E
  all_goals simp [code, *]

public theorem classical_code (h : Q = []) (E : Env) : (S.code E).Classical :=
  (S.avoids_code E).mono (fun _ => h) bot_le

public theorem handsNone_code (E : Env) : (S.code E).HandsNone := (S.avoids_code E).mono nofun le_rfl

end

by_recursor
/-- A bound on the steps, oracle calls at the prices `p` included. -/
@[expose] public def cost (p : Prices Ω Ξ) : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Env → Bounds → ℕ
  | _, _, _, skip, _, _ => 0
  | _, _, _, seq s t, E, A => s.cost p E A + t.cost p E A
  | _, _, _, set q e, E, A =>
    e.storeCost E E false (q.erase E E.W) (A.upTo (max q.path.demand.peak e.demand.peak))
      (q.path.demand.addend + e.demand.addend)
  | _, _, _, ite c s t, E, A =>
    (c.guard E).choose (A.upTo c.demand.peak) c.demand.addend s.isSkip t.isSkip (s.cost p E A) (t.cost p E A)
  | _, _, _, narrow z s t, E, A =>
    ((belowCond z).guard E).choose (A.upTo (belowCond z).demand.peak) (belowCond z).demand.addend
      s.isSkip t.isSkip (s.cost p E A) (t.cost p E A)
  | _, _, _, letR e s, E, A => e.declareCost E A false + s.cost p (e.envR E) (A.push e.stack)
  | _, _, _, letW e s, E, A => e.declareCost E A true + s.cost p (e.envW E) (A.push e.stack)
  | _, _, _, invoke σ _ s, E, A =>
    ((σ.slots E).block E Slot.setup).cost (A.upTo σ.setup.peak) σ.setup.addend + s.cost p ((σ.slots E).env E) A
  | _, _, _, each (n := n) c σ _ s stop, E, A =>
    let τ := σ.slots E (c.e.erase E)
    τ.loopCost E (A.upTo (σ.setup c).peak) ((σ.setup c).addend, (σ.round c).addend) n (s.cost p (τ.env E) A) +
      stop.elim 0 fun t => n * (t.guard (τ.env E)).around (A.upTo t.demand.peak) t.demand.addend false false +
        (2 + Prog.awt (A.upTo (σ.setup c).peak))
  | _, _, _, call o q .., E, A =>
    ((q.erase E E.W).addr.addr E.nd E.na).1.cost (A.upTo q.path.demand.peak) q.path.demand.addend +
      (Θ.callSteps (.inl o) + p (.inl o))
  | _, _, _, gate _ q _, E, A =>
    ((gateSlots E q).block E Slot.setup).cost (A.upTo (gateDemand q).peak) (gateDemand q).addend + 1
  | _, _, _, qcall o q _ _, E, A =>
    ((q.erase E).addr.addr E.nd E.na).1.cost (A.upTo q.path.demand.peak) q.path.demand.addend +
      (Θ.callSteps (.inr o) + p (.inr o))
  | _, _, _, measure q x, E, A =>
    ((x.erase E).addr.addr E.nd E.na).1.cost (A.upTo x.path.demand.peak) x.path.demand.addend + 1 +
      ((q.erase E E.W).measureInto E).2.cost (A.upTo q.path.demand.peak) q.path.demand.addend
  | _, _, _, fresh s z _ _ t, E, A => freshCost E A z + t.cost p (E.fresh (z.e.erase E)) (A.fresh s.size)
  | _, _, _, prim P, E, A => P.cost E A p
termination_by structural _ _ _ s => s

by_recursor
/-- The cells of stack it needs. -/
@[expose] public def stack : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → ℕ
  | _, _, _, seq s t | _, _, _, ite _ s t | _, _, _, narrow _ s t => max s.stack t.stack
  | _, _, _, letR e s | _, _, _, letW e s => e.stack + s.stack
  | _, _, _, invoke _ _ s | _, _, _, each _ _ _ s _ | _, _, _, fresh _ _ _ _ s => s.stack
  | _, _, _, prim P => P.stack
  | _, _, _, skip | _, _, _, set .. | _, _, _, call .. | _, _, _, gate .. | _, _, _, qcall .. | _, _, _, measure .. => 0
termination_by structural _ _ _ s => s

by_recursor
/-- The space held by the programs it hosts, new qubits included. -/
@[expose] public def hosted : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → ℕ∞
  | _, _, _, seq s t | _, _, _, ite _ s t | _, _, _, narrow _ s t => max s.hosted t.hosted
  | _, _, _, letR _ s | _, _, _, letW _ s | _, _, _, invoke _ _ s | _, _, _, each _ _ _ s _ => s.hosted
  | _, _, _, fresh s _ _ _ t => Code.allocSpace s.size + t.hosted
  | _, _, _, prim P => P.hosted
  | _, _, _, skip | _, _, _, set .. | _, _, _, call .. | _, _, _, gate .. | _, _, _, qcall .. | _, _, _, measure .. => 0
termination_by structural _ _ _ s => s

end Stmt

end Crypto.Lang
