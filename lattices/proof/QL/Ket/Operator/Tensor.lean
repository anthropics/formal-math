/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Unitary
public import QL.LinAlg.Tensor.Two
public import QL.LinAlg.Tensor.Family
import QL.Comb.Sums

/-! # Product states and Kronecker products -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped Kronecker

variable {A B J : Type}

/-! ## Two registers -/

theorem funMatrix_kronecker_one {R S W : Type} [DecidableEq S] [DecidableEq W] (f : R → S) :
    funMatrix f ⊗ₖ (1 : Matrix W W ℂ) = funMatrix fun p => (f p.1, p.2) := by
  ext ⟨s, w⟩ ⟨r, w'⟩
  by_cases e : w = w' <;> simp [funMatrix_apply, e]

theorem ket_tensorOfTwo [Fintype B] [DecidableEq A] [DecidableEq B] (a : A) (ψ : B → ℂ) :
    tensorOfTwo (ket a) ψ = funMatrix (a, ·) *ᵥ ψ := by
  funext ⟨a', b⟩
  by_cases h : a' = a <;> simp [tensorOfTwo_apply, mulVec, dotProduct, funMatrix_apply, h]

theorem isometry_kronecker_one [Fintype B] [DecidableEq A] [DecidableEq B] {C : Type} [Fintype C] {U : Matrix C A ℂ}
    (hU : Uᴴ * U = 1) : (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ * U ⊗ₖ (1 : Matrix B B ℂ) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU]; simp

variable [Fintype A]

theorem tensorOfTwo_ket [DecidableEq A] [DecidableEq B] (φ : A → ℂ) (b : B) :
    tensorOfTwo φ (ket b) = funMatrix (·, b) *ᵥ φ := by
  funext ⟨a, b'⟩
  by_cases h : b' = b <;> simp [tensorOfTwo_apply, mulVec, dotProduct, funMatrix_apply, h]

variable [Fintype B]

theorem braket_tensorOfTwo (φ φ' : A → ℂ) (ψ ψ' : B → ℂ) :
    braket (tensorOfTwo φ ψ) (tensorOfTwo φ' ψ') = braket φ φ' * braket ψ ψ' := by
  rw [braket, braket, braket, ← tensorOfTwo_dotProduct]
  exact congrArg (· ⬝ᵥ _) (funext fun _ => star_mul' ..)

@[simp] theorem nsq_tensorOfTwo (φ : A → ℂ) (ψ : B → ℂ) : nsq (tensorOfTwo φ ψ) = nsq φ * nsq ψ := by
  simp only [nsq, tensorOfTwo_apply, Fintype.sum_prod_type, Finset.sum_mul_sum, norm_mul, mul_pow]

theorem nsq_dep {ψ : A → ℂ} {φ : A → B → ℂ} (h : nsq ψ = 1) (h' : ∀ s, nsq (φ s) = 1) :
    nsq (fun p : A × B => ψ p.1 * φ p.1 p.2) = 1 := by
  simp only [nsq, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum] at *
  simp only [h', mul_one, h]

theorem kronecker_one_mulVec_apply {C : Type} [DecidableEq B] (U : Matrix C A ℂ) (ψ : A × B → ℂ) (x : C × B) :
    ((U ⊗ₖ (1 : Matrix B B ℂ)) *ᵥ ψ) x = (U *ᵥ fun a => ψ (a, x.2)) x.1 := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

theorem knorm_tensorOfTwo_sub (φ φ' : A → ℂ) (ω : B → ℂ) :
    knorm (tensorOfTwo φ ω - tensorOfTwo φ' ω) = knorm (φ - φ') * knorm ω := by
  rw [← LinearMap.map_sub₂, knorm, nsq_tensorOfTwo, Real.sqrt_mul (nsq_nonneg _), knorm, knorm]

theorem knorm_tensorOfTwo_sub_right (φ : A → ℂ) (ψ ψ' : B → ℂ) :
    knorm (tensorOfTwo φ ψ - tensorOfTwo φ ψ') = knorm φ * knorm (ψ - ψ') := by
  rw [← map_sub, knorm, nsq_tensorOfTwo, Real.sqrt_mul (nsq_nonneg _), knorm, knorm]

theorem knorm_tensorOfTwo_sub_le {φ φ' : A → ℂ} {ψ ψ' : B → ℂ} (hφ : nsq φ ≤ 1) (hψ : nsq ψ' ≤ 1) :
    knorm (tensorOfTwo φ ψ - tensorOfTwo φ' ψ') ≤ knorm (φ - φ') + knorm (ψ - ψ') := by
  refine (knorm_sub_le _ (tensorOfTwo φ ψ') _).trans ?_
  rw [knorm_tensorOfTwo_sub_right, knorm_tensorOfTwo_sub, add_comm]
  exact add_le_add (mul_le_of_le_one_right (knorm_nonneg _) (Real.sqrt_le_one.2 hψ))
    (mul_le_of_le_one_left (knorm_nonneg _) (Real.sqrt_le_one.2 hφ))

section
variable [DecidableEq A]

theorem knorm_tensorOfTwo_ket_sub (a : A) (ψ ψ' : B → ℂ) :
    knorm (tensorOfTwo (ket a) ψ - tensorOfTwo (ket a) ψ') = knorm (ψ - ψ') := by
  simp [knorm_tensorOfTwo_sub_right, knorm_eq_sqrt (ket a)]

theorem IsUnitary.kronecker [DecidableEq B] {U : Matrix A A ℂ} {V : Matrix B B ℂ} (hU : IsUnitary U)
    (hV : IsUnitary V) : IsUnitary (U ⊗ₖ V) := by
  rw [IsUnitary, conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

end

/-! ## A family of registers -/

omit [Fintype A] [Fintype B]

variable [Fintype J]

/-- The Kronecker product of `Crypto` is the tensor product of matrices. -/
theorem piKron_eq {A B : J → Type} (U : ∀ j, Matrix (B j) (A j) ℂ) : piKron U = tensorMatrixOfFamily U := rfl

variable [DecidableEq J]

theorem braket_tensorOfFamily {B : J → Type} [∀ j, Fintype (B j)] (φ ψ : ∀ j, B j → ℂ) :
    braket (tensorOfFamily φ) (tensorOfFamily ψ) = ∏ j, braket (φ j) (ψ j) :=
  (congrArg (· ⬝ᵥ _) (funext fun _ => star_prod ..)).trans (tensorOfFamily_dotProduct (fun j => star (φ j)) ψ)

theorem piKron_mulVec_tensorOfFamily {A B : J → Type} [∀ j, Fintype (A j)] (U : ∀ j, Matrix (B j) (A j) ℂ)
    (φ : ∀ j, A j → ℂ) : piKron U *ᵥ tensorOfFamily φ = tensorOfFamily fun j => U j *ᵥ φ j :=
  tensorMatrixOfFamily_mulVec_tensorOfFamily U φ

theorem piKron_isometry {A B : J → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (A j)] {U : ∀ j, Matrix (B j) (A j) ℂ}
    (h : ∀ j, (U j)ᴴ * U j = 1) : (piKron U)ᴴ * piKron U = 1 := by
  simp only [piKron_eq, tensorMatrixOfFamily_conjTranspose, tensorMatrixOfFamily_mul, h, tensorMatrixOfFamily_one]

variable [Fintype B]

@[simp] theorem nsq_tensorOfFamily (φ : J → B → ℂ) : nsq (tensorOfFamily φ) = ∏ j, nsq (φ j) := by
  simp [nsq, tensorOfFamily_apply, Finset.prod_univ_sum, Finset.prod_pow]

theorem isUnitary_piKron [DecidableEq B] {U : J → Matrix B B ℂ} (hU : ∀ j, IsUnitary (U j)) : IsUnitary (piKron U) :=
  piKron_isometry hU

/-- The factors are replaced one at a time. -/
theorem knorm_tensorOfFamily_sub_le {φ ψ : J → B → ℂ} (hφ : ∀ j, nsq (φ j) ≤ 1) (hψ : ∀ j, nsq (ψ j) ≤ 1) :
    knorm (tensorOfFamily φ - tensorOfFamily ψ) ≤ ∑ j, knorm (φ j - ψ j) := by
  have one {χ : J → B → ℂ} (hχ : ∀ j, nsq (χ j) ≤ 1) (a u) :
      knorm (tensorOfFamily (Function.update χ a u) - tensorOfFamily χ) ≤ knorm (u - χ a) := by
    nth_rw 2 [← Function.update_eq_self a χ]
    rw [← MultilinearMap.map_update_sub, knorm_eq_sqrt, knorm_eq_sqrt, nsq_tensorOfFamily,
      Finset.prod_apply_update fun _ => nsq]
    gcongr
    exact mul_le_of_le_one_right (nsq_nonneg _) (Finset.prod_le_one₀ (fun _ _ => nsq_nonneg _) fun j _ => hχ j)
  have some (s : Finset J) :
      knorm (tensorOfFamily (s.piecewise φ ψ) - tensorOfFamily ψ) ≤ ∑ j ∈ s, knorm (φ j - ψ j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.piecewise_insert, ← s.piecewise_eq_of_notMem φ ψ ha]
      refine (knorm_sub_le _ (tensorOfFamily (s.piecewise φ ψ)) _).trans (add_le_add (one (fun j => ?_) ..) ih)
      rw [Finset.piecewise]
      split
      exacts [hφ j, hψ j]
  simpa using some Finset.univ

end QL.Ket
