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
import Zeta23.LinAlg.HermitianPosPart
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Sylvester's law of inertia for Hermitian matrices (subspace bound)

We prove the key inequality: any subspace `W ⊆ 𝕜ⁿ` on which the Hermitian
form `x ↦ Re(xᴴAx)` is positive definite has dimension at most
`posIndex hA`.

The proof is short: `A = A₊ − A₋` with both parts PSD (`HermitianPosPart`).
If `A₊ · x = 0` for `x ∈ W ∖ {0}`, then `xᴴAx = −xᴴA₋x ≤ 0`, contradicting
positive-definiteness on `W`. So `(A₊ *ᵥ ·)|_W` is injective, hence
`dim W ≤ rank A₊ = posIndex hA`.

This is the engine behind `lem:inertia`: pulling back a Hermitian form
cannot increase its positive index.
-/

noncomputable section

open Matrix Finset Submodule
open scoped ComplexOrder

namespace RHLinalg

variable {𝕜 : Type*} [RCLike 𝕜]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The Hermitian form `x ↦ Re(star x ⬝ (A *ᵥ x))` associated to a matrix. -/
def hermForm (A : Matrix n n 𝕜) (x : n → 𝕜) : ℝ :=
  RCLike.re (star x ⬝ᵥ (A *ᵥ x))

/-- `W` is a subspace on which `hermForm A` is positive definite. -/
def PosDefOn (A : Matrix n n 𝕜) (W : Submodule 𝕜 (n → 𝕜)) : Prop :=
  ∀ x ∈ W, x ≠ 0 → 0 < hermForm A x

omit [DecidableEq n] in
lemma hermForm_sub (A B : Matrix n n 𝕜) (x : n → 𝕜) :
    hermForm (A - B) x = hermForm A x - hermForm B x := by
  unfold hermForm
  simp [sub_mulVec, dotProduct_sub, map_sub]

omit [DecidableEq n] in
/-- `hermForm A x ≥ 0` when `A` is PSD. -/
lemma hermForm_nonneg_of_posSemidef {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    (x : n → 𝕜) : 0 ≤ hermForm A x :=
  hA.re_dotProduct_nonneg x

omit [DecidableEq n] in
/-- If `P − A ⪰ 0` and `hermForm A` is positive definite on `W`, then `dim W ≤ rank P`. -/
lemma finrank_le_rank_of_posDefOn {A P : Matrix n n 𝕜} {W : Submodule 𝕜 (n → 𝕜)}
    (hW : PosDefOn A W) (hPA : (P - A).PosSemidef) :
    Module.finrank 𝕜 W ≤ P.rank := by
  have hinj : Function.Injective (P.mulVecLin.domRestrict W) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨x, hxW⟩ hxL
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hxL
    simp only [mem_bot]; by_contra hne
    have hAx : hermForm A x ≤ 0 := by
      have hsub : hermForm (P - A) x = hermForm P x - hermForm A x := hermForm_sub P A x
      have hP0 : hermForm P x = 0 := by unfold hermForm; rw [show P *ᵥ x = 0 from hxL]; simp
      linarith [hermForm_nonneg_of_posSemidef hPA x]
    exact absurd (hW x hxW fun h => hne (Subtype.ext h)) (not_lt.mpr hAx)
  calc Module.finrank 𝕜 W = Module.finrank 𝕜 (LinearMap.range (P.mulVecLin.domRestrict W)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ Module.finrank 𝕜 (LinearMap.range P.mulVecLin) :=
        Submodule.finrank_mono fun _ ⟨⟨x, _⟩, hy⟩ => ⟨x, hy⟩

/-- **Sylvester's inequality (hard direction)**: any subspace on which the
Hermitian form is positive definite has dimension at most `posIndex hA`. -/
theorem finrank_le_posIndex_of_posDefOn {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {W : Submodule 𝕜 (n → 𝕜)} (hW : PosDefOn A W) :
    Module.finrank 𝕜 W ≤ posIndex hA := by
  rw [← rank_hermPosPart hA]
  refine finrank_le_rank_of_posDefOn hW ?_
  rw [(congrArg (hermPosPart hA - ·) (hermPosPart_sub_hermNegPart hA).symm).trans (sub_sub_cancel _ _)]
  exact hermNegPart_posSemidef hA

open Unitary in
/-- **Sylvester's inequality (easy direction)**: the Hermitian form is
positive definite on `range A₊`, which has dimension `posIndex hA`. -/
theorem posDefOn_range_hermPosPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    PosDefOn A (LinearMap.range (hermPosPart hA).mulVecLin) := by
  rintro _ ⟨y, rfl⟩ hne
  set U : Matrix n n 𝕜 := ↑hA.eigenvectorUnitary
  set z := (hermPosPart hA).mulVecLin y
  set d := star U *ᵥ y with hd_def
  have hc_eq : star U *ᵥ z = fun i => (((hA.eigenvalues i)⁺ : ℝ) : 𝕜) * d i := by
    change star U *ᵥ (hermPosPart hA *ᵥ y) = _
    unfold hermPosPart specMap Matrix.IsHermitian.cfc
    rw [conjStarAlgAut_apply, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,
      Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, one_mul, ← Matrix.mulVec_mulVec,
      ← hd_def]
    funext i; simp only [mulVec, diagonal_dotProduct, Function.comp_apply]
  have hformA : hermForm A z = ∑ i, hA.eigenvalues i * ((hA.eigenvalues i)⁺) ^ 2 * ‖d i‖ ^ 2 := by
    unfold hermForm
    rw [show A *ᵥ z = specMap hA id *ᵥ z by rw [specMap_id], hermForm_specMap hA id z, hc_eq]
    exact sum_congr rfl fun i _ => by simp only [id_eq, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]; ring
  rw [show hermForm A ((hermPosPart hA).mulVecLin y) = hermForm A z from rfl, hformA]
  refine sum_pos' (fun i _ => ?_) ?_
  · rcases le_or_gt (hA.eigenvalues i) 0 with h | h
    · simp [posPart_eq_zero.mpr h]
    · exact mul_nonneg (mul_nonneg h.le (sq_nonneg _)) (sq_nonneg _)
  · have hc_ne : (fun i => (((hA.eigenvalues i)⁺ : ℝ) : 𝕜) * d i) ≠ 0 := fun h => hne <| by
      have h0 : (U * star U) *ᵥ z = 0 := by rw [← Matrix.mulVec_mulVec, hc_eq, h, mulVec_zero]
      rwa [Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2, one_mulVec] at h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hc_ne
    simp only [Pi.zero_apply, mul_ne_zero_iff, RCLike.ofReal_ne_zero] at hi
    have hevi : 0 < hA.eigenvalues i := by by_contra h; exact hi.1 (posPart_eq_zero.mpr (not_lt.mp h))
    refine ⟨i, mem_univ i, mul_pos (mul_pos hevi ?_) (pow_pos (norm_pos_iff.mpr hi.2) 2)⟩
    rw [posPart_eq_self.mpr hevi.le]; exact pow_pos hevi 2

/-- `hermForm I x = ∑ᵢ ‖xᵢ‖²` (the squared `ℓ²` norm). -/
lemma hermForm_one (x : n → 𝕜) :
    hermForm (1 : Matrix n n 𝕜) x = ∑ i, ‖x i‖ ^ 2 := by
  unfold hermForm
  simp only [one_mulVec, dotProduct, Pi.star_apply, RCLike.star_def, map_sum,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- `∑ᵢ ‖cᵢ‖²` is preserved by the unitary change of variables `c = Uᴴx`. -/
lemma sum_normSq_unitary_mulVec {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (x : n → 𝕜) :
    ∑ i, ‖(star (hA.eigenvectorUnitary : Matrix n n 𝕜) *ᵥ x) i‖ ^ 2
      = ∑ i, ‖x i‖ ^ 2 := by
  have h := hermForm_specMap hA 1 x
  simp only [Pi.one_apply, one_mul, specMap, ← hA.cfc_eq, cfc_one ℝ A] at h
  rw [← h, ← hermForm_one x]; rfl

/-- The dimension of `range A₊` is `posIndex hA`. -/
lemma finrank_range_hermPosPart {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Module.finrank 𝕜 (LinearMap.range (hermPosPart hA).mulVecLin) = posIndex hA := by
  rw [← rank_hermPosPart hA]; rfl

/-- **Sylvester's law of inertia (subspace characterization)**. -/
theorem posIndex_eq_max_finrank_posDefOn {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ∃ W : Submodule 𝕜 (n → 𝕜), PosDefOn A W ∧
      Module.finrank 𝕜 W = posIndex hA :=
  ⟨_, posDefOn_range_hermPosPart hA, finrank_range_hermPosPart hA⟩

end RHLinalg
