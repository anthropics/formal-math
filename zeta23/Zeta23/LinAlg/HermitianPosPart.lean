/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The linear algebra of §3 of the paper (Hermitian positive/negative parts, inertia, the positive index,
von Neumann's trace inequality, the rank–trace inequality, Weyl's perturbation bound). These seven files
were produced first, as a self-contained development (namespace `RHLinalg`) accompanying §3 of the paper —
like all Lean code in this repository, written by Claude, under the direction of the paper's authors — and are
incorporated here unchanged; they have no upstream outside this project (see README § Provenance and attribution).
-/
import Zeta23.LinAlg.PosIndex
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Basic

/-!
# Positive and negative parts of a Hermitian matrix

Thin eigenvalue-bookkeeping layer over Mathlib's `Matrix.IsHermitian.cfc`
(`specMap hA f := hA.cfc f`, `hermPosPart hA := specMap hA (·⁺)`, `hermNegPart hA := specMap hA (·⁻)`).
-/

noncomputable section

open Matrix Finset Unitary
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral functional calculus `U diag(f ∘ λ) Uᴴ`, backed by `Matrix.IsHermitian.cfc`. -/
abbrev specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n 𝕜 :=
  hA.cfc f

lemma specMap_isHermitian {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).IsHermitian := by
  rw [specMap, ← hA.cfc_eq]; exact cfc_predicate f A

lemma specMap_id {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    specMap hA id = A := by
  rw [specMap, ← hA.cfc_eq, cfc_id ℝ A]

private lemma continuousOn_spectrum {A : Matrix n n 𝕜} (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) :=
  continuousOn_iff_continuous_domRestrict.mpr (by fun_prop)

lemma specMap_sub {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    specMap hA (f - g) = specMap hA f - specMap hA g := by
  simp only [specMap, ← hA.cfc_eq]
  exact cfc_sub (f := f) (g := g) A (continuousOn_spectrum f) (continuousOn_spectrum g)

lemma specMap_mul {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f g : ℝ → ℝ) :
    specMap hA (f * g) = specMap hA f * specMap hA g := by
  simp only [specMap, ← hA.cfc_eq]
  exact cfc_mul (f := f) (g := g) A (continuousOn_spectrum f) (continuousOn_spectrum g)

/-- The Hermitian form `xᴴ(specMap hA f)x` in eigenbasis coordinates:
setting `c := Uᴴx`, we have `Re(xᴴ(specMap hA f)x) = ∑ᵢ f(λᵢ)·‖cᵢ‖²`. -/
lemma hermForm_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ)
    (x : n → 𝕜) :
    RCLike.re (star x ⬝ᵥ (specMap hA f *ᵥ x))
      = ∑ i, f (hA.eigenvalues i) *
          ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2 := by
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set c := star U *ᵥ x with hc_def
  have hsc : star x ᵥ* U = star c := by
    rw [hc_def, star_mulVec, show (star U)ᴴ = U from conjTranspose_conjTranspose U]
  unfold specMap Matrix.IsHermitian.cfc
  rw [conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dotProduct_mulVec (star x) U, hsc, ← hc_def,
    show star c ⬝ᵥ (diagonal (RCLike.ofReal ∘ f ∘ hA.eigenvalues) *ᵥ c)
      = ∑ i, (f (hA.eigenvalues i) : 𝕜) * (starRingEnd 𝕜 (c i) * c i) by
      simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply, RCLike.star_def]
      exact sum_congr rfl fun i _ => by ring]
  simp only [RCLike.conj_mul, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((f (hA.eigenvalues i) : 𝕜) * (‖c i‖ : 𝕜) ^ 2 : 𝕜)
      = ((f (hA.eigenvalues i) * ‖c i‖ ^ 2 : ℝ) : 𝕜) by push_cast; ring,
    RCLike.ofReal_re]

/-- The real-valued trace of `specMap hA f` is `∑ᵢ f(λᵢ)`. -/
lemma rtrace_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    rtrace (specMap hA f) = ∑ i, f (hA.eigenvalues i) := by
  unfold specMap Matrix.IsHermitian.cfc rtrace
  rw [conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self, one_mul, trace_diagonal]
  simp

/-- The squared Frobenius norm of `specMap hA f` is `∑ᵢ f(λᵢ)²`. -/
lemma frobSq_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    frobSq (specMap hA f) = ∑ i, (f (hA.eigenvalues i)) ^ 2 := by
  unfold frobSq
  rw [(specMap_isHermitian hA f).eq, ← specMap_mul,
    show (f * f : ℝ → ℝ) = fun x => (f x) ^ 2 from funext fun x => by simp [sq]]
  exact rtrace_specMap hA _

/-- The rank of `specMap hA f` is the number of `i` with `f(λᵢ) ≠ 0`. -/
lemma rank_specMap {A : Matrix n n 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (specMap hA f).rank = #{i | f (hA.eigenvalues i) ≠ 0} := by
  have hdet : IsUnit (hA.eigenvectorUnitary : Matrix n n 𝕜).det :=
    Matrix.UnitaryGroup.det_isUnit hA.eigenvectorUnitary
  have hdet' : IsUnit (star (hA.eigenvectorUnitary : Matrix n n 𝕜)).det := by
    rw [show star (hA.eigenvectorUnitary : Matrix n n 𝕜)
        = (hA.eigenvectorUnitary : Matrix n n 𝕜)ᴴ from rfl, det_conjTranspose]
    exact hdet.star
  unfold specMap Matrix.IsHermitian.cfc
  rw [conjStarAlgAut_apply, rank_mul_eq_left_of_isUnit_det _ _ hdet',
    rank_mul_eq_right_of_isUnit_det _ _ hdet, rank_diagonal]
  simp only [Function.comp_apply, ne_eq, RCLike.ofReal_eq_zero, Fintype.card_subtype]

/-- `specMap hA f` is PSD whenever `f(λᵢ) ≥ 0` for all `i`. -/
lemma specMap_posSemidef {A : Matrix n n 𝕜} (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    (specMap hA f).PosSemidef := by
  unfold specMap Matrix.IsHermitian.cfc
  rw [conjStarAlgAut_apply]
  exact (PosSemidef.diagonal fun i => RCLike.ofReal_nonneg.mpr (hf i)).mul_mul_conjTranspose_same _

section PosNegPart

variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

/-- Positive part `A₊ := U diag(λ⁺) Uᴴ`. -/
abbrev hermPosPart : Matrix n n 𝕜 := specMap hA (·⁺)

/-- Negative part `A₋ := U diag(λ⁻) Uᴴ`. -/
abbrev hermNegPart : Matrix n n 𝕜 := specMap hA (·⁻)

lemma hermPosPart_sub_hermNegPart : hermPosPart hA - hermNegPart hA = A := by
  rw [← specMap_sub, show ((·⁺) - (·⁻) : ℝ → ℝ) = id from funext posPart_sub_negPart, specMap_id]

lemma hermPosPart_posSemidef : (hermPosPart hA).PosSemidef :=
  specMap_posSemidef hA fun _ => posPart_nonneg _

lemma hermNegPart_posSemidef : (hermNegPart hA).PosSemidef :=
  specMap_posSemidef hA fun _ => negPart_nonneg _

lemma hermPosPart_mul_hermNegPart : hermPosPart hA * hermNegPart hA = 0 := by
  rw [← specMap_mul, specMap, ← hA.cfc_eq,
    cfc_congr (g := 0) fun x _ => by rcases le_total 0 x with h | h <;> simp [h], cfc_zero]

lemma hermNegPart_mul_hermPosPart : hermNegPart hA * hermPosPart hA = 0 := by
  rw [← specMap_mul, specMap, ← hA.cfc_eq,
    cfc_congr (g := 0) fun x _ => by rcases le_total 0 x with h | h <;> simp [h], cfc_zero]

lemma rank_hermPosPart : (hermPosPart hA).rank = posIndex hA := by
  rw [rank_specMap]; unfold posIndex; congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, ne_eq, posPart_eq_zero, not_le]

lemma rtrace_hermPosPart : rtrace (hermPosPart hA) = ∑ i, (hA.eigenvalues i)⁺ :=
  rtrace_specMap hA _

lemma frobSq_hermPosPart : frobSq (hermPosPart hA) = ∑ i, ((hA.eigenvalues i)⁺) ^ 2 :=
  frobSq_specMap hA _

end PosNegPart

end RHLinalg
