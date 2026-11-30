/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Measured
public import Crypto.Lang.Program.Reduction

/-! # The steps of a host, from the measures of its parts

Addresses are at most `T₀`, and `T` leaves room above them for the numbers handled, the stack and the new qubits. -/

namespace Crypto.Lang

open Asm

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {ar : Arity Ω' Ξ'} {R W : Ctx} {Q : List Shape}
  {n ℓ m m' t v c T₀ T : ℕ} {E : Env} {A : Bounds} {p : Prices Ω Ξ}

/-- The place of a result is found by `v` operations on numbers up to `t`. -/
@[expose] public def Src.Points (x : Src R W (.vec m)) (t v : ℕ) : Prop :=
  (2 * x.demand.size + 1) * addendOps x.demand.addend + 1 ≤ v ∧ x.demand.peak ≤ t

/-- The steps for pointing at the result and for returning. -/
public theorem Src.Points.cost_le {x : Src R W (.vec m)} (h : x.Points t v) (hA : A.Within T₀ 0 0) (hT : T₀ + t ≤ T) :
    x.returnSteps E A ≤ v * opCost T := by
  have peak := (hA.raise (le_of_add_le_left hT)).upTo_le (h.2.trans (le_of_add_le_right hT))
  have length : (x.ret E).length ≤ 2 * x.demand.size + 1 := Arith.small_assignA.length.trans
    (Nat.succ_le_succ (Nat.mul_le_mul_left _ ((Access.size_addr _).trans x.size_erase)))
  have block := (x.ret E).cost_le peak length x.demand.addend
  have total := Nat.mul_le_mul_right (opCost T) h.1
  have := opCost_pos T
  rw [Nat.add_mul] at total
  rw [Src.returnSteps]; omega

namespace Host

variable (H : Host ar Θ R W ℓ m Q)

section
variable {x : Ω'} {S : Stmt Θ R W Q} {k : ℕ} {z : Src R W (.vec k)} {fits} (served : H.call x = .code S z fits)
include served

/-- A call that is answered by an action of `c` steps besides its calls. -/
public theorem price_call_le (action : S.cost p E A ≤ c + S.calls p) (answer : z.Points t v) (hA : A.Within T₀ 0 0)
    (hT : T₀ + t ≤ T) : H.price E A p (.inl x) ≤ c + v * opCost T + S.calls p := by
  have := answer.cost_le (E := E) hA hT
  simp only [price, Sum.elim_inl, served, Clause.price]
  omega

variable (h : S.Fits t v) (answer : z.Points t v) (hE : E.Q.length = Q.length) (hA : A.Within T₀ 0 0)
  (hT : T₀ + t + v ≤ T)
include h answer hE hA hT

/-- The same from the measures of the action. -/
public theorem price_call_le_of_fits : H.price E A p (.inl x) ≤ 2 * (v * opCost T) + S.calls p :=
  two_mul (v * opCost T) ▸ H.price_call_le served (h.cost_le_add p hE hA hT) answer hA (le_of_add_le_left hT)

/-- At unit prices the measures bound the calls too. -/
public theorem price_call_one_le : H.price E A 1 (.inl x) ≤ 2 * (v * opCost T) + v :=
  (H.price_call_le_of_fits served h answer hE hA hT).trans (Nat.add_le_add_left h.calls _)

end

end Host

/-- The steps for entering and leaving a guest. -/
public theorem frameSteps_le [Fintype Ω] (frame : 3 + ℓ + m + 2 * Fintype.card Ω ≤ v) (hA : A.Within T₀ 0 0)
    (widths : ∀ x, Θ.inW x ≤ T₀ ∧ Θ.outW x ≤ T₀) (hT : T₀ + v ≤ T) : frameSteps Θ ℓ m A ≤ v * opCost T := by
  have below {y} (hy : y ≤ T₀) : Prog.wt y ≤ Prog.wt T := Prog.wt_mono (hy.trans (le_of_add_le_left hT))
  have record := Prog.frameWords_le (ℓ := ℓ) (n := m) (below hA.mem) (Prog.wt_mono (by omega)) (Prog.wt_mono (by omega))
    fun x => (widths x).imp below below
  have word : Prog.wt T + 1 ≤ opCost T := by have := awt_le_opCost (le_refl T); rw [Prog.wt_eq]; omega
  have := Nat.mul_le_mul frame word
  simp only [frameSteps, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.add_zero] at *
  omega

/-- `v` pays for each step of the layout at the largest number that it handles. -/
public theorem Layout.cost_le {room : ℕ∞} (L : Layout n R W room) {o : ℕ}
    (block : (L.block o).length * addendOps (L.reach o) ≤ v) (reach : L.reach o ≤ T) : L.cost o ≤ v * opCost T :=
  ((L.block o).cost_le reach le_rfl _).trans (Nat.mul_le_mul_right _ block)

namespace Reduction

variable {s : List ℕ} (X : Reduction ar Θ n ℓ m m' s Q)

public theorem within_bounds (h : X.layout.reach 0 ≤ T₀) (wires : numQubits Q ≤ T₀ := by simp)
    (near : X.layout.w.beyond = 0 := by rfl) : X.bounds.Within T₀ 0 0 :=
  ⟨(congrArg (_ + ·) near).trans_le (le_of_max_le_left h), wires⟩

/-- The steps outside the guest and the answers: the layout, `v` operations for each of the two parts, the result and
the frame, and the calls. -/
public theorem fixed_le [Fintype Ω'] (pre : X.pre.Fits t v) (post : X.post.Fits t v)
    (result : X.result.Points t v) (frame : 3 + ℓ + m + 2 * Fintype.card Ω' ≤ v) (hA : X.bounds.Within T₀ 0 0)
    (widths : ∀ x, ar.inLen x ≤ T₀ ∧ ar.outLen x ≤ T₀) (hT : T₀ + t + v ≤ T) (p : Prices Ω Ξ) :
    X.fixed p ≤ X.layout.cost 0 + 4 * (v * opCost T) + (X.pre.calls p + X.post.calls p) := by
  have pre := pre.cost_le_add (E := X.env) p (List.length_map _) hA hT
  have post := post.cost_le_add (E := X.env) p (List.length_map _) hA hT
  have result := result.cost_le (E := X.layout.env 0 Q) (A := X.layout.bounds 0 Q) hA (le_of_add_le_left hT)
  have entry := frameSteps_le (Θ := ar.qsig) frame hA widths (show T₀ + v ≤ T by omega)
  simp only [fixed, Layout.wrapCost, Src.returnSteps] at *
  omega

/-- At unit prices the measures bound the calls too. -/
public theorem fixed_one_le [Fintype Ω'] (pre : X.pre.Fits t v) (post : X.post.Fits t v)
    (result : X.result.Points t v) (frame : 3 + ℓ + m + 2 * Fintype.card Ω' ≤ v) (hA : X.bounds.Within T₀ 0 0)
    (widths : ∀ x, ar.inLen x ≤ T₀ ∧ ar.outLen x ≤ T₀) (hT : T₀ + t + v ≤ T) :
    X.fixed 1 ≤ X.layout.cost 0 + 4 * (v * opCost T) + 2 * v :=
  (X.fixed_le pre post result frame hA widths hT 1).trans
    (Nat.add_le_add_left (two_mul v ▸ Nat.add_le_add pre.calls post.calls) _)

end Reduction

end Crypto.Lang
