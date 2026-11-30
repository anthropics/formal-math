/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Spectral
import QL.LinAlg.Matrix.Inverse

/-! # Numbers of eigenvalues, the Courant-Fischer theorem, interlacing -/

public section

namespace QL

open Matrix Module.End
open scoped MatrixOrder

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {A B : Matrix ι ι ℝ}
  {O : Matrix ι κ ℝ} {d : κ → ℝ} {c : ℝ}

/-- The span of the eigenvectors with eigenvalues in `s`. -/
@[expose] noncomputable def eigenSpan (A : Matrix ι ι ℝ) (s : Set ℝ) : Submodule ℝ (ι → ℝ) :=
  ⨆ μ ∈ s, eigenspace A.mulVecLin μ

omit [DecidableEq ι] in
theorem eigenSpan_eq_span (A : Matrix ι ι ℝ) (s : Set ℝ) : eigenSpan A s = .span ℝ {v | ∃ μ ∈ s, A *ᵥ v = μ • v} :=
  le_antisymm (iSup₂_le fun μ hμ _ hv => Submodule.subset_span ⟨μ, hμ, mem_eigenspace_iff.1 hv⟩)
    (Submodule.span_le.2 fun _ ⟨μ, hμ, hv⟩ =>
      le_iSup₂ (f := fun μ _ => eigenspace A.mulVecLin μ) μ hμ (mem_eigenspace_iff.2 hv))

/-- The number of eigenvalues of a symmetric matrix, with multiplicities, in a set. -/
@[expose] noncomputable def eigCount (A : Matrix ι ι ℝ) (s : Set ℝ) : ℕ := Module.finrank ℝ (eigenSpan A s)

namespace Spectral

variable (h : Spectral A O d)
include h

/-- The eigenvectors with eigenvalues in `s` span the same space as the columns of `O` among them. -/
theorem eigenSpan_eq (s : Set ℝ) : eigenSpan A s = Submodule.span ℝ (O.col '' {i | d i ∈ s}) := by
  refine le_antisymm (iSup₂_le fun μ hμ v hv => ?_) (Submodule.span_le.2 ?_)
  · replace hv : A *ᵥ v = μ • v := mem_eigenspace_iff.1 hv
    rw [h.eq_sum_col v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have a := h.coord_mulVec v i
    rw [hv, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_eq_mul_right_iff] at a
    exact a.elim (fun a => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, show d i ∈ s from a ▸ hμ, rfl⟩))
      fun a => by simp [a]
  · rintro _ ⟨i, hi, rfl⟩
    exact le_iSup₂ (f := fun μ _ => eigenspace A.mulVecLin μ) _ hi (mem_eigenspace_iff.2 (h.mulVec_col i))

theorem eigCount_eq (s : Set ℝ) [DecidablePred (· ∈ s)] :
    eigCount A s = (Finset.univ.filter fun i => d i ∈ s).card := by
  have indep := linearIndependent_col_of_mul_eq_one h.left
  rw [eigCount, h.eigenSpan_eq, Set.image_eq_range]
  exact (finrank_span_eq_card (indep.comp _ Subtype.val_injective)).trans (Fintype.card_subtype _)

theorem coord_eq_zero {s : Set ℝ} {w : ι → ℝ} (hw : w ∈ eigenSpan A s) {i : κ} (hi : d i ∉ s) : (Oᵀ *ᵥ w) i = 0 := by
  rw [h.eigenSpan_eq] at hw
  refine (Submodule.span_le (p := LinearMap.ker (LinearMap.proj i ∘ₗ Oᵀ.mulVecLin))).2 ?_ hw
  rintro _ ⟨j, hj, rfl⟩
  exact (congrFun₂ h.left i j).trans (one_apply_ne fun e => hi (e ▸ hj))

end Spectral

/-! ## The Courant-Fischer theorem, in the form of bounds for dimensions -/

private theorem quad_lt (hA : A.IsSymm) {w : ι → ℝ} (hw : w ∈ eigenSpan A (Set.Iio c)) (h0 : w ≠ 0) :
    quad A w < c * (w ⬝ᵥ w) := by
  obtain ⟨O, d, s⟩ := hA.exists_spectral
  obtain ⟨i, hi⟩ : ∃ i, (Oᵀ *ᵥ w) i ≠ 0 := not_forall.1 fun z => h0 (by rw [s.eq_sum_col w]; simp [z])
  rw [s.quad_eq, s.dot, Finset.mul_sum]
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · by_cases h : d j < c
    · gcongr
    · simp [s.coord_eq_zero hw h]
  · exact mul_lt_mul_of_pos_right (not_not.1 fun h => hi (s.coord_eq_zero hw h)) (sq_pos_of_ne_zero hi)

private theorem le_quad (hA : A.IsSymm) {w : ι → ℝ} (hw : w ∈ eigenSpan A (Set.Ici c)) : c * (w ⬝ᵥ w) ≤ quad A w := by
  obtain ⟨O, d, s⟩ := hA.exists_spectral
  rw [s.quad_eq, s.dot, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : c ≤ d j
  · gcongr
  · simp [s.coord_eq_zero hw h]

theorem eigCount_add_le (hA : A.IsSymm) {E : Submodule ℝ (ι → ℝ)} (hE : ∀ w ∈ E, c * (w ⬝ᵥ w) ≤ quad A w) :
    eigCount A (Set.Iio c) + Module.finrank ℝ E ≤ Fintype.card ι :=
  (Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 fun w hw hw' =>
    not_not.1 fun h => (hE w hw').not_gt (quad_lt hA hw h))).trans_eq (Module.finrank_fintype_fun_eq_card ℝ)

theorem eigCount_add (hA : A.IsSymm) (c : ℝ) : eigCount A (Set.Iio c) + eigCount A (Set.Ici c) = Fintype.card ι := by
  obtain ⟨O, d, s⟩ := hA.exists_spectral
  simpa [s.eigCount_eq] using Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => d i < c

theorem le_eigCount (hA : A.IsSymm) {U : Submodule ℝ (ι → ℝ)} (hU : ∀ w ∈ U, w ≠ 0 → quad A w < c * (w ⬝ᵥ w)) :
    Module.finrank ℝ U ≤ eigCount A (Set.Iio c) := by
  have : Module.finrank ℝ U + eigCount A (Set.Ici c) ≤ Module.finrank ℝ (ι → ℝ) :=
    Submodule.finrank_add_finrank_le_of_disjoint (Submodule.disjoint_def.2 fun w hw hw' =>
      not_not.1 fun h0 => (hU w hw h0).not_ge (le_quad hA hw'))
  rwa [Module.finrank_fintype_fun_eq_card, ← eigCount_add hA c, add_le_add_iff_right] at this

theorem eigCount_anti (hA : A.IsSymm) (hB : B.IsSymm) (h : A ≤ B) (c : ℝ) :
    eigCount B (Set.Iio c) ≤ eigCount A (Set.Iio c) :=
  le_eigCount hA fun w hw h0 => (quad_mono h w).trans_lt (quad_lt hB hw h0)

/-- Cauchy's interlacing theorem, for the numbers of small eigenvalues. -/
theorem eigCount_compress (hA : A.IsSymm) (hO : Oᵀ * O = 1) (c : ℝ) :
    eigCount (Oᵀ * A * O) (Set.Iio c) ≤ eigCount A (Set.Iio c) := by
  rw [eigCount, (Submodule.equivMapOfInjective O.mulVecLin (mulVec_injective_of_mul_eq_one hO) _).finrank_eq]
  refine le_eigCount hA ?_
  rintro _ ⟨v, hv, rfl⟩ h0
  have := quad_lt (hA.conj Oᵀ) hv fun e => h0 (e ▸ map_zero _)
  rwa [transpose_transpose, quad_conj, ← mulVec_dotProduct_mulVec hO] at this

theorem pow_eigCount_le_det (hA : 1 ≤ A) (hc : 1 ≤ c) : c ^ eigCount A (Set.Ici c) ≤ A.det := by
  obtain ⟨O, d, s⟩ := (PosDef.one.of_le hA).isSymm.exists_spectral
  rw [s.eigCount_eq, s.det_eq, ← Finset.prod_const, Finset.prod_filter]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
  split_ifs with h
  exacts [h, (s.spectral_one.le_iff s).1 hA i]

section Interlacing

variable {N k : ℕ} {B : Matrix κ κ ℝ} {Q : Matrix ι (Fin N) ℝ} {R : Matrix κ (Fin k) ℝ} {l : Fin N → ℝ} {m : Fin k → ℝ}
  (hO : Oᵀ * O = 1) (h : Spectral A Q l) (h' : Spectral B R m)
include hO h h'

/-- Cauchy's interlacing theorem (`B = Oᵀ A O`) and Weyl's monotonicity theorem (`O = 1`), for decreasing
eigenvalues: the lower bound. -/
theorem Spectral.le_interlace (le : Oᵀ * A * O ≤ B) (hl : Antitone l) (hm : Antitone m) (i : Fin k) (j : Fin N)
    (hij : i.1 + N ≤ j.1 + k) : l j ≤ m i := by
  by_contra! lt
  have count := (eigCount_anti (h.isSymm.conj Oᵀ) h'.isSymm le (l j)).trans (eigCount_compress h.isSymm hO _)
  rw [h.eigCount_eq, h'.eigCount_eq] at count
  have many : (Finset.Ici i).card ≤ _ := Finset.card_le_card fun a ha =>
    Finset.mem_filter.2 ⟨Finset.mem_univ a, show m a ∈ Set.Iio (l j) from (hm (Finset.mem_Ici.1 ha)).trans_lt lt⟩
  have few : _ ≤ (Finset.Ioi j).card := Finset.card_le_card fun a (ha : a ∈ Finset.univ.filter (l · ∈ Set.Iio (l j))) =>
    Finset.mem_Ioi.2 (hl.reflect_lt (Finset.mem_filter.1 ha).2)
  rw [Fin.card_Ici] at many
  rw [Fin.card_Ioi] at few
  omega

/-- Cauchy's interlacing theorem and Weyl's monotonicity theorem: the upper bound. -/
theorem Spectral.interlace (le : B ≤ Oᵀ * A * O) (hl : Antitone l) (hm : Antitone m) (i : Fin k) (j : Fin N)
    (hij : j.1 ≤ i.1) : m i ≤ l j := by
  have reversed {n} {m : Fin n → ℝ} (hm : Antitone m) : Antitone ((fun i => -m i) ∘ Fin.revPerm) :=
    hm.neg.comp_antitone Fin.rev_anti
  simpa using le_interlace hO (h.neg.comp Fin.revPerm) (h'.neg.comp Fin.revPerm) (by simpa) (reversed hl) (reversed hm)
    i.rev j.rev (by simp; omega)

end Interlacing

end QL
