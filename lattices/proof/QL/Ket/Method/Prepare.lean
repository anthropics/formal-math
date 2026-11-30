/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Control

/-! # Preparation of a state, one coordinate after the other -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix

variable {A S ι : Type} [DecidableEq ι] [Zero A]

/-- The coordinate `i` is split off. -/
@[expose] def split (i : ι) : (ι → A) ≃ {x : ι → A // x i = 0} × A where
  toFun y := (⟨Function.update y i 0, Function.update_self ..⟩, y i)
  invFun p := Function.update p.1.1 i p.2
  left_inv y := by simp
  right_inv p := by simp [← p.1.2]

variable [Fintype A] [DecidableEq A]

/-- A coordinate in the state `|0⟩` is prepared by an operator that depends on the other coordinates. -/
theorem ctl_split_mulVec [Fintype ι] {i : ι} (U : {x : ι → A // x i = 0} → Matrix A A ℂ) {φ : (ι → A) → ℂ}
    (h : ∀ x, φ x ≠ 0 → x i = 0) : (ctl U).submatrix (split i) (split i) *ᵥ φ =
      fun x => φ (Function.update x i 0) * U (split i x).1 (x i) 0 := by
  funext x
  rw [submatrix_mulVec_equiv, ctl_mulVec, Function.comp_apply, mulVec, dotProduct, Finset.sum_eq_single 0
    (fun a _ ha => mul_eq_zero_of_right _ (by_contra fun e => ha (by simpa [split] using h _ e))) (by simp), mul_comm]
  simp [split]

/-- The coordinates are prepared in the order `σ 0, σ 1, …`; `e x` is the basis state in which they hold `x`. -/
theorem prodRev_mulVec_ket [Fintype S] [DecidableEq S] {m : ℕ} (σ : Equiv.Perm (Fin m)) (e : (Fin m → A) → S)
    {V : Fin m → Matrix S S ℂ} {a : (Fin m → A) → Fin m → ℂ}
    (dep : ∀ x i j, σ.symm j < σ.symm i → a (Function.update x i 0) j = a x j)
    (step : ∀ i φ, (∀ x, φ x ≠ 0 → x i = 0 ∧ ∀ j, σ.symm j < σ.symm i → a x j ≠ 0) →
      V i *ᵥ funMatrix e *ᵥ φ = funMatrix e *ᵥ fun x => φ (Function.update x i 0) * a x i) :
    prodRev (fun l => V (σ l)) *ᵥ ket (e 0) = funMatrix e *ᵥ fun x => ∏ i, a x i := by
  have key (n) (h : n ≤ m) : prodRev (fun l : Fin n => V (σ (l.castLE h))) *ᵥ ket (e 0) = funMatrix e *ᵥ fun x =>
      if ∀ j, n ≤ σ.symm j → x j = 0 then ∏ j with σ.symm j < n, a x j else 0 := by
    induction n with
    | zero =>
      rw [prodRev_zero, one_mulVec, ket, ← funMatrix_mulVec_single]
      exact congrArg _ (funext fun x => by simp [Pi.single_apply, funext_iff])
    | succ n ih =>
      obtain ⟨i, hi⟩ : ∃ i, i = σ ⟨n, h⟩ := ⟨_, rfl⟩
      have lt (j) : σ.symm j < σ.symm i ↔ σ.symm j < n := by simp [hi, Fin.lt_def]
      have eq (j) : j = i ↔ σ.symm j = n := by rw [hi, ← σ.symm_apply_eq, Fin.ext_iff]
      rw [prodRev_succ_last, ← mulVec_mulVec]
      refine (congrArg₂ _ (congrArg V hi.symm) (ih (by omega))).trans ((step i _ fun x hx => ?_).trans ?_)
      · obtain ⟨h₁, h₂⟩ := ite_ne_right_iff.1 hx
        exact ⟨h₁ i ((eq i).1 rfl).ge, fun j hj => Finset.prod_ne_zero_iff.1 h₂ j (by simpa [lt] using hj)⟩
      · refine congrArg _ (funext fun x => ?_)
        rw [ite_mul, zero_mul, show (Finset.univ.filter fun j => σ.symm j < n + 1) =
          insert i (Finset.univ.filter fun j => σ.symm j < n) by ext; simp [eq]; omega,
          Finset.prod_insert (by simp [(eq i).1 rfl]), mul_comm]
        refine ite_congr (propext (forall_congr' fun j => ?_)) (fun _ => ?_) fun _ => rfl
        · simp only [Function.update_apply, eq]; grind
        · exact congrArg _ (Finset.prod_congr rfl fun j hj => dep _ _ _ (by simpa [lt] using hj))
  simpa using key m le_rfl

end QL.Ket
