/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Ops
public import Crypto.Words.PolyBd
import Crypto.Util.ByRecursor
public import Crypto.Util.NatPoly

/-! # Closed-form bounds

`Stmt.growth` computes polynomials that bound the static measures of a statement in terms of a bound `x` on its sizes.
For a family with one text they do not depend on the level, and the kernel evaluates them. -/

namespace Crypto

open NatPoly Asm

variable {x a : ℕ} {p : NatPoly}

by_recursor
/-- A bound on the value, the level being at most `p`. -/
@[expose] public def LenExpr.valPoly (p : NatPoly) : LenExpr → NatPoly
  | .const k => C k
  | .var => p
  | .add a b => a.valPoly p + b.valPoly p
  | .mul a b => a.valPoly p * b.valPoly p
  | .sub a _ | .log2 a => a.valPoly p
  | .div a k => (a.valPoly p).div k
  | .pow a k => (a.valPoly p).pow k
  | .nextPow2 a => C 2 * a.valPoly p + C 2

namespace Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W Γ R' W' : Ctx} {Q Q' : List Shape} {k : Kind} {s t : Shape} {n : ℕ}

/-- The polynomials `L` bound the numbers in the kinds of `Γ`. -/
@[expose] public def Ctx.Below (Γ : Ctx) (L : List NatPoly) (x : ℕ) : Prop :=
  ∀ k (v : Var Γ k), k.num ≤ (L.getD v.ix 0).eval x

@[simp] public theorem Ctx.below_nil {L} : Below [] L x := nofun

@[simp] public theorem Ctx.below_cons {L} : Below (k :: Γ) (p :: L) x ↔ k.num ≤ p.eval x ∧ Γ.Below L x :=
  ⟨fun h => ⟨h _ .z, fun _ v => h _ v.s⟩, fun h => fun | _, .z => h.1 | _, .s v => h.2 _ v⟩

/-- A polynomial for each variable. -/
public structure Majorants : Type where
  (R W : List NatPoly)

variable (L : Majorants)

/-! ## Expressions -/

by_recursor
/-- The polynomial of the variable. -/
@[expose] public def Ref.major : Ref R W k → NatPoly
  | .r v => L.R.getD v.ix 0
  | .w v => L.W.getD v.ix 0

by_recursor
/-- A bound on the value of a size. -/
@[expose] public def Ix.val : Ix R W → NatPoly
  | lit n => C n
  | nat x => x.major L
  | idx _ | word _ => 0
  | add x y => x.val + y.val
  | mul x y => x.val * y.val
  | sub x _ | div x _ | mod x _ | diff x _ | small x => x.val
  | len e x => e.valPoly x.val

/-- Bounds on the numbers in the types. -/
public abbrev Majorants.numbers : Numbers NatPoly R W := ⟨(·.major L), (·.e.val L)⟩

/-! ## New variables

The bound of an index is not computed by the program; it is listed as `given` and has to be at most `x`. -/

by_recursor
/-- The polynomial of a variable with this value. -/
@[expose] public def Exp.major : {k : Kind} → Exp R W k → NatPoly
  | _, idx .. => X
  | _, nat z => z.e.val L
  | _, word _ | _, zero .. => 0

by_recursor
/-- The bound of a new index. -/
@[expose] public def Exp.given : {k : Kind} → Exp R W k → List ℕ∞
  | _, idx (m := m) .. => [m]
  | _, nat _ | _, word _ | _, zero .. => []

by_recursor
/-- The cells of stack. -/
@[expose] public def Exp.room : {k : Kind} → Exp R W k → NatPoly
  | _, zero _ z => z.e.val L
  | _, idx .. | _, nat _ | _, word _ => 0

by_recursor
/-- The polynomial of a parameter with this argument. -/
@[expose] public def Src.major : {k : Kind} → Src R W k → NatPoly
  | _, r p => L.R.getD p.v.ix 0
  | _, w p => L.W.getD p.v.ix 0
  | _, idx _ => X
  | _, nat k => C k
  | _, word _ => 0

by_recursor
/-- The bound of a literal index. -/
@[expose] public def Src.given : {k : Kind} → Src R W k → List ℕ∞
  | _, idx (m := m) _ => [m]
  | _, r _ | _, w _ | _, nat _ | _, word _ => []

by_recursor
@[expose, inherit_doc Src.major] public def ReadArg.major (c : NatPoly) : {k : Kind} → ReadArg R W n k → NatPoly
  | _, fix p => p.major L
  | _, inR a => L.R.getD a.v.ix 0
  | _, inW a => L.W.getD a.v.ix 0
  | _, index .. => c

by_recursor
@[expose, inherit_doc Src.given] public def ReadArg.given : {k : Kind} → ReadArg R W n k → List ℕ∞
  | _, fix p => p.given
  | _, inR _ | _, inW _ | _, index .. => []

/-- A bound on the size of the part, which is given unless the path computes it. -/
@[expose] public def Path.count {k₀ : Kind} : {k : Kind} → Path R W k₀ k → NatPoly × List ℕ∞
  | _, snoc _ (.sized z) => (z.e.val L, [])
  | k, _ => (X, [k.size])

/-! ## Statements -/

/-- Polynomial bounds, valid at `x` if `given` are at most `x`. -/
public structure Growth : Type where
  /-- operations, arithmetic on addresses counting one -/
  work : NatPoly
  /-- the numbers handled -/
  peak : NatPoly := 0
  /-- the operands of arithmetic on addresses -/
  addend : NatPoly := 0
  /-- the stack, and the qubits added -/
  space : NatPoly := 0
  given : List ℕ∞ := []

/-- A bound on all numbers. -/
public abbrev Growth.extent (g : Growth) : NatPoly := max g.peak g.addend

/-- Both parts, their work being combined by `f`. -/
@[expose] public def Growth.join (f : NatPoly → NatPoly → NatPoly) (g h : Growth) : Growth :=
  ⟨f g.work h.work, max g.peak h.peak, max g.addend h.addend, max g.space h.space, g.given ++ h.given⟩

/-- `g`, then `h` in the scope of what `g` declares. -/
@[expose] public def Growth.scope (g h : Growth) : Growth :=
  { g.join (· + ·) h with space := g.space + h.space }

/-- Code that asks for `d`, and `extra` operations. -/
public abbrev Demand.growth (d : Demand NatPoly) (extra space : NatPoly := 0) (given : List ℕ∞ := []) : Growth :=
  ⟨C d.size + extra, d.peak, d.addend, space, given⟩

/-- The declaration of a variable. -/
public abbrev Exp.growth (e : Exp R W k) : Growth :=
  (e.declaring L.numbers).growth (e.fill 3 L.numbers) (e.room L) e.given

/-- `k L`; the kernel evaluates the lists first, so that equal calls meet equal terms. -/
@[expose] public def Majorants.force {β : Type} (L : Majorants) (k : Majorants → β) : β :=
  forceAll L.R fun R => forceAll L.W fun W => k ⟨R, W⟩

public theorem Majorants.force_eq {β : Type} (k : Majorants → β) : L.force k = k L := by
  simp only [force, forceAll_eq]

by_recursor
/-- The bounds of a statement whose variables are bounded by `L`. -/
@[expose] public def Stmt.growth : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Majorants → Growth
  | _, _, _, skip, _ => { work := 0 }
  | _, _, _, seq s t, L => (s.growth L).join (· + ·) (t.growth L)
  | _, _, _, set p e, L =>
    (e.storing (p.path.demand L.numbers) L.numbers).growth (e.fill p.path.demand.size L.numbers)
  | _, _, _, ite c s t, L => (c.demand L.numbers).growth.scope ((s.growth L).join max (t.growth L))
  | _, _, _, narrow z s t, L => ((belowCond z).demand L.numbers).growth.scope
      ((s.growth { L with R := z.e.val L :: L.R.tail }).join max (t.growth L))
  | _, _, _, letR e s, L => (e.growth L).scope (s.growth { L with R := e.major L :: L.R })
  | _, _, _, letW e s, L => (e.growth L).scope (s.growth { L with W := e.major L :: L.W })
  | _, _, _, invoke σ _ s, L =>
    .scope ((σ.setup L.numbers).growth 0 0 (σ.r.toList Src.given).flatten)
      (Majorants.force ⟨σ.r.toList (Src.major L), σ.w.toList fun p => L.W.getD p.v.ix 0⟩ s.growth)
  | _, _, _, each c σ _ s stop, L =>
    Majorants.force ⟨σ.r.toList (ReadArg.major L (c.e.val L)), σ.w.toList fun a => L.W.getD a.v.ix 0⟩ fun L' =>
    let g := (σ.round c L.numbers).growth.scope (s.growth L')
    stop.elim id (fun t => .scope { (t.demand L'.numbers).growth with work := c.e.val L * C t.demand.size + C 1 }) <|
      .scope ((σ.setup c L.numbers).growth 0 0 (σ.r.toList ReadArg.given).flatten) { g with work := c.e.val L * g.work }
  | _, _, _, call _ p _ _ za zb, L =>
    (p.path.address L.numbers).growth ((za.e.val L).div 64 + (zb.e.val L).div 64 + C 1)
  | _, _, _, gate _ q _, L => (gateDemand q L.numbers).growth (C 1)
  | _, _, _, qcall _ q _ _, L =>
    (q.path.address L.numbers).growth ((q.path.count L).1.div 64 + C 2) 0 (q.path.count L).2
  | _, _, _, measure p q, L => .scope (p.path.outcome L.numbers).growth ((q.path.address L.numbers).growth (C 1))
  | _, _, Q, fresh _ z _ _ t, L =>
    .scope ((freshDemand Q z L.numbers).growth (allocOps (z.e.val L)) (z.e.val L)) (t.growth L)
  | _, _, _, prim P, _ => ⟨X, X, 0, X, [P.work.ops, P.peak, P.stack, P.ancillas, P.calls 1]⟩
termination_by structural _ _ _ s => s

end Lang

end Crypto
