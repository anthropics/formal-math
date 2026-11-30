/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Measure.Born

/-! # Measurements on registers with finitely many basis states (P01 Fact A.10(c))

Positive semidefinite matrices, Kraus operators and the computational basis are cases of `Measurement`. -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped InnerProductSpace ComplexOrder

variable {A B : Type} {I : Type*} [Fintype A] [DecidableEq A] [Fintype B] {φ ψ : A → ℂ}

/-- Positive semidefinite matrices with the sum `1`. -/
@[expose]
noncomputable def Measurement.ofMatrix (E : I → Matrix A A ℂ) (pos : ∀ i, (E i).PosSemidef) (sum : HasSum E 1) :
    Measurement (EuclideanSpace ℂ A) I :=
  .ofStrong (fun i => (E i).toEuclideanLin) (fun i => Matrix.isPositive_toEuclideanLin_iff.2 (pos i)) fun x => by
    have : Continuous fun X : Matrix A A ℂ => X.toEuclideanLin x := by
      simp only [toLpLin_apply]; fun_prop
    simpa [Function.comp_def] using sum.map ((LinearMap.applyₗ x).comp Matrix.toEuclideanLin.toLinearMap) this

/-- The distribution of the outcome: `i` has the probability `⟨ψ, E i ψ⟩`. -/
@[expose] noncomputable def povm (E : I → Matrix A A ℂ) (pos : ∀ i, (E i).PosSemidef) (sum : HasSum E 1) (ψ : A → ℂ)
    (h : nsq ψ = 1) : PMF I := (Measurement.ofMatrix E pos sum).law _ (norm_toLp_eq_one h)

theorem povm_real {E : I → Matrix A A ℂ} (pos sum) (h : nsq ψ = 1) (i : I) :
    (povm E pos sum ψ h).real i = (braket ψ (E i *ᵥ ψ)).re :=
  (Measurement.law_real ..).trans ((inner_re_symm (𝕜 := ℂ) ..).trans (congrArg _ (inner_toLp ψ (E i *ᵥ ψ))))

/-- Fact A.10(c) with the chain of inequalities of its proof, for positive semidefinite matrices with the sum `1`. -/
theorem tv_povm_le {E : I → Matrix A A ℂ} (pos sum) (hφ : nsq φ = 1) (hψ : nsq ψ = 1) :
    (povm E pos sum φ hφ).totalVariation (povm E pos sum ψ hψ) ≤ √(1 - ‖braket φ ψ‖ ^ 2) ∧
      √(1 - ‖braket φ ψ‖ ^ 2) ≤ √(2 - 2 * (braket φ ψ).re) ∧ √(2 - 2 * (braket φ ψ).re) = knorm (φ - ψ) := by
  simp only [← inner_toLp, ← norm_toLp]
  exact ⟨Measurement.tv_le_sqrt .., sqrt_one_sub_le .., sqrt_two_sub_eq (norm_toLp_eq_one hφ) (norm_toLp_eq_one hψ)⟩

/-- The distribution of the outcome for measurement operators `K i` with `∑ (K i)ᴴ (K i) = 1`. -/
@[expose]
noncomputable def kraus (K : I → Matrix B A ℂ) (sum : HasSum (fun i => (K i)ᴴ * K i) 1) (ψ : A → ℂ) (h : nsq ψ = 1) :
    PMF I := povm _ (fun i => posSemidef_conjTranspose_mul_self (K i)) sum ψ h

theorem kraus_real {K : I → Matrix B A ℂ} (sum) (h : nsq ψ = 1) (i : I) :
    (kraus K sum ψ h).real i = nsq (K i *ᵥ ψ) := by
  rw [kraus, povm_real, ← mulVec_mulVec, braket_mulVec, conjTranspose_conjTranspose, braket_self, Complex.ofReal_re]

/-- The measurement in the computational basis is the one with the projectors `|a⟩⟨a|`. -/
theorem born_eq_kraus [Nonempty A] (h : nsq ψ = 1) :
    ∃ sum, born ψ = kraus (fun a => diagonal (ket a)) sum ψ h := by
  refine ⟨?_, PMF.ext_real fun a => ?_⟩
  · convert hasSum_fintype fun a : A => (diagonal (ket a))ᴴ * diagonal (ket a)
    ext a b
    simp [Matrix.sum_apply, diagonal_apply, one_apply, Pi.single_apply]
  · simp [born_real h, kraus_real, nsq, mulVec_diagonal, Pi.single_apply, apply_ite]

end QL.Ket
