/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Cut
public import Crypto.Machine.Tree
import Crypto.Machine.Moves
import Crypto.Machine.Runs

/-! # A classical text runs as a classical computation -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω₀ Ξ₀ : Type} {Θ : QSig Ω₀ Ξ₀} {c : Control Ω₀ Ξ₀ Unit} {base : ℕ}

mutual
/-- The text is classical, and so is the code that its classical names import. -/
public inductive Act.Classical : Act Ω₀ Ξ₀ → Prop where
  | mk {a : Act Ω₀ Ξ₀} (prog : a.prog.Classical) (names : ∀ o, Import.Classical (a.names o)) : Act.Classical a
/-- The imported code, if any, is classical. -/
public inductive Import.Classical : Import Ω₀ Ξ₀ Ω₀ → Prop where
  | oracle {o : Ω₀} : Import.Classical (.oracle o)
  | code {h : Act Ω₀ Ξ₀} {buf m n : ℕ} : Act.Classical h → Import.Classical (.code h buf m n)
end

public theorem Act.Classical.prog {a : Act Ω₀ Ξ₀} (h : a.Classical) : a.prog.Classical := by cases h; assumption

public theorem Act.Classical.names {a : Act Ω₀ Ξ₀} (h : a.Classical) (o : a.Ω) : (a.names o).Classical := by
  cases h with | mk _ names => exact names o

public theorem Act.Classical.goto {a : Act Ω₀ Ξ₀} (h : a.Classical) (t : ℕ) : (a.goto t).Classical :=
  .mk h.prog h.names

public theorem Act.Classical.link {a : Act Ω₀ Ξ₀} (h : a.Classical) (buf m n : ℕ) :
    (b : Binding a.Ω a.Ξ a.Ω) → b.Classical → (a.link a.names buf m n b).Classical
  | .code _, hb => .code (.mk (classical_code.1 hb) h.names)
  | .same o, _ => h.names o

/-- Every text that can still run is classical, and no guest has qubits. -/
@[expose] public def Control.Classical {χ : Type} (c : Control Ω₀ Ξ₀ χ) : Prop :=
  c.a.Classical ∧ ∀ f ∈ c.stack, f.caller.Classical ∧ f.qubits = 0

/-- A transition of a classical state is silent or a classical call. -/
public theorem Control.Classical.next (h : c.Classical) : (∃ r, c.next Θ base = .done r ∧ r.1.Classical) ∨
    ∃ (o : Ω₀) (q : _) (k : _ → _), c.next Θ base = .ask (.call o) q (fun x => .done (k x)) ∧
      ∀ x, (k x).1.Classical := by
  obtain ⟨ha, hs⟩ := h
  have stay (C t) : (c.advance C t).Classical := ⟨ha.goto t, hs⟩
  refine next_cases fun t move => ?_
  cases move
  case rest => exact .inl ⟨_, rfl, ha, hs⟩
  case back f _ _ e =>
    have hf := hs f (e ▸ List.mem_cons_self)
    rw [hf.2]
    exact .inl ⟨_, rfl, hf.1.goto _, fun f hf => hs f (List.mem_of_mem_tail hf)⟩
  case ask => exact .inr ⟨_, _, _, rfl, fun _ => stay _ _⟩
  case serve o _ _ _ _ _ _ e =>
    cases e ▸ ha.names o with | code ho => exact .inl ⟨_, rfl, ho, List.forall_mem_cons.2 ⟨⟨ha, rfl⟩, hs⟩⟩
  case enter hi _ _ _ hk _ _ =>
    obtain ⟨none, guest, bound, -⟩ := classical_text.1 (ha.prog.at? hi)
    rw [hk, none]
    exact .inl ⟨_, rfl, .mk guest fun o => ha.link _ _ _ _ (bound o), List.forall_mem_cons.2 ⟨⟨ha, rfl⟩, hs⟩⟩
  case gate hi _ _ | measure hi _ | qask hi _ _ _ | idle hi _ _ | qserve hi _ _ => cases ha.prog.at? hi
  all_goals exact .inl ⟨_, rfl, stay _ _⟩

public theorem Control.Classical.cut (h : c.Classical) (n : ℕ) : Comp.Classical (c.cut Θ base n) := by
  induction n generalizing c with
  | zero => trivial
  | succ n ih =>
    obtain ⟨r, e, h⟩ | ⟨o, q, k, e, h⟩ := h.next (Θ := Θ) (base := base) <;> rw [Control.cut, e]
    exacts [classical_map.2 (ih h), fun x => classical_map.2 (ih (h x))]

public theorem Control.Classical.tree (h : c.Classical) (fuel : ℕ) : Comp.Classical (c.tree Θ base fuel) :=
  Control.tree_eq_cut fuel ▸ (h.cut fuel).bind fun _ => by split <;> trivial

variable {P : Prog Ω₀ Ξ₀} {w pc : ℕ} {C : Store}

public theorem Classical.root (h : P.Classical) {win : ℕ → ℕ} : (Control.root P pc win w C).Classical :=
  ⟨.mk h fun _ => .oracle, nofun⟩

public theorem Classical.tree (h : P.Classical) (fuel : ℕ) : Comp.Classical (P.tree Θ w pc C fuel) :=
  h.root.tree fuel

variable {α : Type} {t : Comp Θ α} {R : α → Store → Cost → Prop}

public theorem Runs.classical (h : P.Runs Θ w pc C t R) (hP : P.Classical) : Comp.Classical t :=
  (runs_iff.1 h).2.elim fun fuel h => h.classical_iff.1 (hP.tree fuel)

end Crypto.Prog
