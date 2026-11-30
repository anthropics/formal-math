/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.MaxSlope.Main
public import QLStatement.P01.Side.Slopes
import QL.Lattice.Hermitian.Isometry
import QL.P01.MaxSlope.Lines
import QL.P01.MaxSlope.Stronger
import QL.Num.Nat.Pow
import QL.Comb.Sequence
import QL.LinAlg.Tensor.Exterior
import QL.P01.Weyl.Word
public import QL.P01.MaxSlope.Weight
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.Shape.Dominance
public import QL.NumberField.Place.Above
import QL.NumberField.Place.Span
import QL.Lattice.Hermitian.Filtration.Canonical
import QL.Lattice.Hermitian.Metric.Quotient
import QL.LinAlg.Tensor.Family
import QL.LinAlg.Field.Rank

/-! # The first bound of (25.1) without the error term (Remark 25.19) -/

public section

namespace QL.HermitianLattice

open NumberField Matrix Finset Module Filter

variable {E : Type} [Field E] [NumberField E] {δ : ℕ} (U : HermitianLattice E (Fin δ) ℂ) (φ : E →+* ℂ)

/-! ## The filtration that a weighted flag induces on `∧^c U` -/

section Filtration

variable [U.Full] {φ} {ρ : WFlag δ}

theorem rk_flagQuot (hρ : ∀ k, DefinedOver φ (ρ.X k)) (k : ℕ) : (U.flagQuot φ ρ k).rank + ρ.dim k = ρ.dim (k + 1) := by
  rw [← U.rk_flagTerm hρ, ← U.rk_flagTerm hρ]
  exact (U.deg_imageUnder_pushForward _ (quotientMatrix_surjective _) (ker_quotientMatrix _)
    (U.monotone_flagTerm k.le_succ)
    (U.flagTerm φ ρ _).2.le).1

/-- The basis `γ e_S` of `∧^c E^δ`. -/
noncomputable abbrev wedgeBasis (γ : GL (Fin δ) E) (c : ℕ) : GL (IndexSubset δ c) E := (colRep δ c).basis γ

theorem basisVec_wedgeBasis {E : Type} [Field E] (γ : GL (Fin δ) E) {c : ℕ} (S : IndexSubset δ c) :
    basisVec (wedgeBasis γ c) S = QL.wedge fun r => basisVec γ (S.increasingList r) :=
  (congrArg (·.col S) (mat_colRep γ.1)).trans (funext (wedge_col γ.1 S)).symm

theorem wedge_mem_wedgeTerm {γ : GL (Fin δ) E} (hγ : ρ.Sorted (γ.map φ)) {c : ℕ} {T : Set ℝ} {g : Fin c → Fin δ}
    (hg : ∑ r, ρ.plus (g r) ∈ T) : (QL.wedge fun r => basisVec γ (g r)) ∈ ((U.wedge c).wedgeTerm φ ρ T).span := by
  refine (span_saturatedCut (U := U.wedge c) _).ge
    (Submodule.subset_span ⟨fun r => ρ.block (g r), _, fun r => ⟨?_, ?_⟩, hg, rfl⟩)
  · exact WFlag.block_mem (g r).2
  · exact (hγ.ratPart_eq _).ge (Submodule.subset_span ⟨_, WFlag.lt_dim_block (g r).2, rfl⟩)

/-- The terms of the filtration of `∧^c U` in a basis adapted to `ρ`. -/
theorem span_wedgeTerm {γ : GL (Fin δ) E} (hγ : ρ.Sorted (γ.map φ)) {c : ℕ} {T : Set ℝ} (hT : IsUpperSet T) :
    ((U.wedge c).wedgeTerm φ ρ T).span =
      .span E (basisVec (wedgeBasis γ c) '' {S | ∑ r, ρ.plus (S.increasingList r) ∈ T}) := by
  refine le_antisymm ((span_saturatedCut ..).trans_le (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
  · rintro _ ⟨k, u, hu, ht, rfl⟩
    refine mem_span_basisVec_iff.2 fun S hS => by_contra fun ne => hS (hT ?_ ht)
    replace ne : QL.wedge (fun r => (γ⁻¹).1 *ᵥ u r) S ≠ 0 := by rwa [← compound_mulVec_wedge, ← mat_colRep]
    refine sum_le_of_wedge_ne_zero ne fun r a ha => (WFlag.lt_dim_iff (hu r).1).1 (by_contra fun h => ha ?_)
    exact mem_span_basisVec_iff.1 ((hγ.ratPart_eq _).le (hu r).2) a h
  · rintro _ ⟨S, hS, rfl⟩
    exact basisVec_wedgeBasis γ S ▸ U.wedge_mem_wedgeTerm hγ hS

section Bases

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {X : Submodule (𝓞 E) (ι → E)} {𝔞 : τ → FractionalIdealOf E}
  {e : τ → ι → E}

omit [NumberField E] in
/-- Pseudo-bases with the same ideals and the same Gram matrices give an isometry. -/
private theorem isometric_of_bil_eq {M : HermitianLattice E ι ℂ} {M' : HermitianLattice E κ ℂ} {f : τ → κ → E}
    (b : IsPseudoBasis M.carrierModule 𝔞 e) (b' : IsPseudoBasis M'.carrierModule 𝔞 f)
    (hg : ∀ v i l, M'.metric.bilinearAt v (f i) (f l) = M.metric.bilinearAt v (e i) (e l)) :
    M.Isometric M' := by
  classical
  have hP := mulVec_injective_iff.2 (show LinearIndependent E (of e)ᵀ.col from b.indep)
  have hQ := mulVec_injective_iff.2 (show LinearIndependent E (of f)ᵀ.col from b'.indep)
  obtain ⟨L, hL⟩ := exists_mul_eq_one_of_col (A := (of e)ᵀ) b.indep
  have cancel : (of f)ᵀ * L * (of e)ᵀ = (of f)ᵀ := by rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  have pull_eq : M'.metric.pullBack _ hQ = M.metric.pullBack _ hP := Metric.ext (funext fun v => transpose_injective
    ((M'.metric.gramOf_eq v f).symm.trans (.trans (Matrix.ext (hg v)) (M.metric.gramOf_eq v e))))
  refine ⟨(of f)ᵀ * L, by rw [b.eq_imageUnder, imageUnder_imageUnder, cancel, ← b'.eq_imageUnder], fun v x hx => ?_⟩
  obtain ⟨y, -, rfl⟩ := mem_imageUnder.1 (b.eq_imageUnder.le hx)
  rw [mulVec_mulVec, cancel, ← M'.metric.squaredNormAt_pullBack _ hQ, ← M.metric.squaredNormAt_pullBack _ hP, pull_eq]

omit [NumberField E] [Fintype ι] [Fintype τ] in
private theorem isPseudoBasis_sign (b : IsPseudoBasis X 𝔞 e) (w : τ → ℤˣ) : IsPseudoBasis X 𝔞 fun i => w i • e i := by
  refine ⟨b.ne, b.indep.group_smul w, b.eq.trans (iSup_congr fun i => ?_)⟩
  rcases Int.units_eq_one_or (w i) with h | h
  · rw [h, one_smul]
  · ext x
    simp only [h, mem_idealLine]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨-a, Submodule.neg_mem (𝔞 i : Submodule (𝓞 E) E) ha, by simp⟩

omit [Fintype τ] in
private theorem exists_isPseudoBasis_coords {M : HermitianLattice E ι ℂ} (b : IsPseudoBasis M.carrierModule 𝔞 e) :
    ∃ f, IsPseudoBasis M.coords.carrierModule 𝔞 f ∧ ∀ i, subMat M.span *ᵥ f i = e i := by
  choose f hf using fun i => (range_subMat M.span).ge (b.span_eq.ge (Submodule.subset_span ⟨i, rfl⟩))
  replace hf : (fun i => subMat M.span *ᵥ f i) = e := funext hf
  have b' : IsPseudoBasis _ 𝔞 f := ⟨b.ne, .of_comp (subMat M.span).mulVecLin (hf ▸ b.indep :), rfl⟩
  refine ⟨f, ⟨b.ne, b'.indep, Submodule.map_injective_of_injective
    (f := (subMat M.span).mulVecLin.restrictScalars (𝓞 E)) (subMat_injective _) ?_⟩, congrFun hf⟩
  have h := (b'.imageUnder (hf ▸ b.indep :)).eq
  simp only [congrFun hf, ← b.eq] at h
  refine (Submodule.map_comap_eq_self (q := M.carrierModule) fun x hx => ?_).trans h.symm
  exact ((range_subMat M.span).ge (Submodule.subset_span hx) :)

omit [Fintype κ] in
/-- A pseudo-basis of a quotient of two saturated submodules that are spanned by parts of a pseudo-basis. -/
private theorem isPseudoBasis_subquot [DecidableEq ι] {M : HermitianLattice E ι ℂ}
    (b : IsPseudoBasis M.carrierModule 𝔞 e) {W W' : M.Saturated} {s t : Set τ} (hs : W.span = Submodule.span E (e '' s))
    (ht : W'.span = Submodule.span E (e '' t)) (hst : s ⊆ t) {g : κ → τ} (hg : g.Injective) (hr : Set.range g = t \ s) :
    IsPseudoBasis (M.subquotient W W').carrierModule (fun i => 𝔞 (g i)) fun i => quotientMatrix W.span *ᵥ e (g i) := by
  have upper_eq : W' = ⟨_, b.isSat_iSup (M := M) t⟩ := by
    have := ht.trans ((congrArg _ (Set.image_eq_range ..)).trans (b.restrict t).span_eq.symm)
    exact Sat.eq_of_span_eq this
  have range_eq : Set.range (Sum.elim (Subtype.val : s → τ) g) = t := by
    rw [Set.Sum.elim_range, hr, Subtype.range_coe, Set.union_sdiff_cancel hst]
  have h3 : IsPseudoBasis W'.1 (𝔞 ∘ Sum.elim (Subtype.val : s → τ) g) (e ∘ Sum.elim (Subtype.val : s → τ) g) :=
    ⟨fun _ => b.ne _, b.indep.comp _ (Subtype.val_injective.sumElim hg fun x y h => (hr.le ⟨y, rfl⟩).2 (h ▸ x.2)),
      by rw [upper_eq, ← range_eq]; exact iSup_range⟩
  rw [Sum.comp_elim, Sum.comp_elim] at h3
  exact h3.imageUnder_inr ((ker_quotientMatrix _).trans (hs.trans (congrArg _ (Set.image_eq_range ..))))

omit [NumberField E] [Fintype τ] in
private theorem map_mulVec_eq_zero_iff {B : Matrix κ ι E} {s : Set (ι → E)}
    (hk : LinearMap.ker B.mulVecLin = Submodule.span E s) {v : Place E ℂ} {z : ι → ℂ} :
    B.map v *ᵥ z = 0 ↔ z ∈ Submodule.span ℂ (atPlace v '' s) := by
  rw [← spanAt_span, mem_spanAt_iff (hk.trans (Submodule.span_span_of_tower ..).symm)]

private theorem form_eq_zero {E : Type} [Field E] {h : Metric E ι ℂ} {v : Place E ℂ} {s : Set (ι → ℂ)} {x z : ι → ℂ}
    (hs : ∀ y ∈ s, h.form v y x = 0) (hz : z ∈ Submodule.span ℂ s) : h.form v z x = 0 :=
  (Submodule.span_le.2 hs : _ ≤ LinearMap.ker (dotProductBilin ℂ ℂ (star x) ∘ₗ (h.gram v).mulVecLin)) hz

end Bases

section Wedge

variable {R : Type} [CommRing R] {c n : ℕ}

private theorem wedge_perm (x : Fin c → Fin n → R) (π : Equiv.Perm (Fin c)) :
    QL.wedge (fun r => x (π r)) = π.sign • QL.wedge x := QL.wedge.map_perm x π

private theorem exists_perm {f : Fin c → Fin δ} (hf : f.Injective) {S : IndexSubset δ c} (h : ∀ r, f r ∈ S.1) :
    ∃ π : Equiv.Perm (Fin c), ∀ r, S.increasingList (π r) = f r := by
  choose g hg using fun r => S.exists_increasingList_eq (h r)
  exact ⟨.ofBijective g (Finite.injective_iff_bijective.1 fun r s e => hf (by rw [← hg, e, hg])), hg⟩

private theorem det_sigma {J : Type} [Fintype J] [LinearOrder J] {e : J → ℕ}
    (M : Matrix (Σ j, Fin (e j)) (Σ j, Fin (e j)) R) (h : ∀ p q, p.1 < q.1 → M p q = 0) :
    M.det = ∏ j, (of fun i l => M ⟨j, i⟩ ⟨j, l⟩).det := by
  rw [← det_transpose, BlockTriangular.det_fintype (M := Mᵀ) (b := Sigma.fst) fun p q e => h q p e]
  refine prod_congr rfl fun j _ => ?_
  rw [← det_submatrix_equiv_self (Equiv.sigmaSubtype j).symm, ← det_transpose]
  rfl

/-- Two vectors of natural numbers with the same sum, at most one, and the same weight are equal. -/
private theorem eq_of_sum_le_one {J : Type} [Fintype J] {y : J → ℝ} (hy : y.Injective) {d d' : J → ℕ}
    (h : ∑ j, d j ≤ 1) (h' : ∑ j, d' j = ∑ j, d j) (e : ∑ j, d' j * y j = ∑ j, d j * y j) : d' = d := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h
  · rw [h] at h'
    exact funext fun j => (sum_eq_zero_iff.1 h' j (mem_univ j)).trans (sum_eq_zero_iff.1 h j (mem_univ j)).symm
  · have single {d : J → ℕ} (h : ∑ j, d j = 1) : ∃ i, d = Pi.single i 1 := by
      obtain ⟨i, -, h1⟩ := exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
      rw [← add_sum_erase _ _ (mem_univ i)] at h
      have others := sum_eq_zero_iff.1 (show ∑ j ∈ univ.erase i, d j = 0 by omega)
      exact ⟨i, funext fun j => by by_cases e : j = i <;> simp [e, others j]; omega⟩
    obtain ⟨i, rfl⟩ := single h
    obtain ⟨j, rfl⟩ := single (h'.trans h)
    simp only [Pi.single_apply, Nat.cast_ite, ite_mul, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, sum_ite_eq',
      mem_univ, ite_true] at e
    rw [hy e]

end Wedge

section Blocks

variable {J : Type} [Fintype J] {n : J → ℕ} (ε : (Σ j, Fin (n j)) ≃ Fin δ) {c : ℕ}

@[to_additive]
private theorem prod_blocks {M : Type} [CommMonoid M] (S : Finset (Fin δ)) (F : Fin δ → M) :
    ∏ a ∈ S, F a = ∏ j, ∏ i with ε ⟨j, i⟩ ∈ S, F (ε ⟨j, i⟩) := by
  rw [prod_sigma']
  exact (prod_equiv ε (by simp) fun _ _ => rfl).symm

/-- For `c ∈ {1, δ - 1, δ}` the sets of `c` indices of a given weight meet the blocks in the same numbers of indices. -/
private theorem exists_type {lvl : Fin δ → J} (hε : ∀ p, lvl (ε p) = p.1) {y : J → ℝ} (hy : y.Injective)
    (hc : c = 1 ∨ c = δ - 1 ∨ c = δ) {t : ℝ} {S₀ : IndexSubset δ c} (h₀ : ∑ a ∈ S₀.1, y (lvl a) = t) : ∃ e : J → ℕ,
      (∀ j, e j = 0 ∨ e j = 1 ∨ e j = n j - 1 ∨ e j = n j) ∧ ∑ j, e j = c ∧
      (∀ z : J → ℝ, ∑ j, e j * z j = ∑ a ∈ S₀.1, z (lvl a)) ∧
      ∃ g : (∀ j, IndexSubset (n j) (e j)) → IndexSubset δ c,
        g.Injective ∧ Set.range g = {S | ∑ a ∈ S.1, y (lvl a) = t} ∧ ∀ T j i, ε ⟨j, i⟩ ∈ (g T).1 ↔ i ∈ (T j).1 := by
  let d (S : IndexSubset δ c) (j) := #{i | ε ⟨j, i⟩ ∈ S.1}
  have d_le (S j) : d S j ≤ n j := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have sum_d (S) : ∑ j, d S j = c := by
    simpa only [← card_eq_sum_ones, S.card] using (sum_blocks ε S.1 fun _ => (1 : ℕ)).symm
  have weight (S) (z : J → ℝ) : ∑ j, d S j * z j = ∑ a ∈ S.1, z (lvl a) := by simp [sum_blocks ε S.1, hε, d]
  have sum_n : ∑ j, n j = δ := by simpa using Fintype.card_congr ε
  have sum_rest (S) : ∑ j, (n j - d S j) = δ - c := by rw [sum_tsub_distrib _ fun j _ => d_le S j, sum_n, sum_d]
  have unique (S) (h : ∑ a ∈ S.1, y (lvl a) = t) : d S = d S₀ := by
    rw [← h₀, ← weight, ← weight] at h
    rcases hc with hc | hc
    · exact eq_of_sum_le_one hy ((sum_d S₀).trans hc).le ((sum_d S).trans (sum_d S₀).symm) h
    · have := eq_of_sum_le_one hy (d := fun j => n j - d S₀ j) (d' := fun j => n j - d S j) (by rw [sum_rest]; omega)
        (by rw [sum_rest, sum_rest]) (by simp only [Nat.cast_sub (d_le _ _), sub_mul, sum_sub_distrib, h])
      exact funext fun j => (tsub_right_inj (d_le S j) (d_le S₀ j)).1 (congrFun this j)
  let g (T : ∀ j, IndexSubset (n j) (d S₀ j)) : IndexSubset δ c := ⟨(univ.sigma fun j => (T j).1).map ε.toEmbedding, by
    simp [Set.powersetCard.mem_iff, sum_d]⟩
  have mem_g (T j i) : ε ⟨j, i⟩ ∈ (g T).1 ↔ i ∈ (T j).1 := by simp [g]
  refine ⟨d S₀, fun j => ?_, sum_d S₀, weight S₀, g, fun T T' e => funext fun j => Subtype.ext
    (Finset.ext fun i => by rw [← mem_g, e, mem_g]), Set.ext fun S => ⟨?_, fun h => ?_⟩, mem_g⟩
  · have d_le_sum := single_le_sum (f := d S₀) (fun _ _ => Nat.zero_le _) (mem_univ j)
    have rest_le_sum := single_le_sum (f := fun j => n j - d S₀ j) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [sum_rest] at rest_le_sum
    rw [sum_d] at d_le_sum
    have := d_le S₀ j
    omega
  · rintro ⟨T, rfl⟩
    rw [Set.mem_ofPred_eq, ← weight, ← h₀, ← weight]
    simp [d, mem_g]
  · refine ⟨fun j => ⟨univ.filter (ε ⟨j, ·⟩ ∈ S.1), congrFun (unique S h) j⟩, Subtype.ext (Finset.ext fun a => ?_)⟩
    obtain ⟨⟨j, i⟩, rfl⟩ := ε.surjective a
    simp [mem_g]

end Blocks

section Adapted

variable {U} {𝔞 : Fin δ → FractionalIdealOf E} {γ : GL (Fin δ) E} (hγ : ρ.Sorted (γ.map φ)) {c : ℕ} {κ : Type}
include hγ

private theorem span_flagTerm_level (k : ℕ) :
    (U.flagTerm φ ρ k).span = .span E (basisVec γ '' {a | ρ.level a < k}) := by
  simp only [span_flagTerm, hγ.ratPart_eq, WFlag.level_lt_iff]

/-- The basis vectors of level `j` give a pseudo-basis of `Γ_(j+1)`. -/
private theorem isPseudoBasis_flagQuot (b : IsPseudoBasis U.carrierModule 𝔞 (basisVec γ)) (j : Fin ρ.len)
    {g : κ → Fin δ} (hg : g.Injective) (hr : ∀ a, a ∈ Set.range g ↔ ρ.level a = j) :
    IsPseudoBasis (U.flagQuot φ ρ j).carrierModule
      (fun i => 𝔞 (g i)) fun i => quotientMatrix (U.flagTerm φ ρ j).span *ᵥ basisVec γ (g i) :=
  isPseudoBasis_subquot b (span_flagTerm_level hγ j) (span_flagTerm_level hγ (j + 1)) (fun _ => Nat.lt_succ_of_lt) hg
    (Set.ext fun a => (hr a).trans (by simp [Fin.ext_iff]; omega))

/-- The products of basis vectors of weight `t` give a pseudo-basis of the quotient of weight `t`. -/
private theorem isPseudoBasis_wedgeQuot (b : IsPseudoBasis U.carrierModule 𝔞 (basisVec γ)) {t : ℝ}
    {g : κ → IndexSubset δ c} (hg : g.Injective) (hr : Set.range g = {S | ∑ a ∈ S.1, ρ.plus a = t}) :
    IsPseudoBasis (U.wedgeQuot φ ρ c t).carrierModule (fun i => ∏ a ∈ (g i).1, 𝔞 a) fun i =>
      quotientMatrix ((U.wedge c).wedgeTerm φ ρ (Set.Ioi t)).span *ᵥ QL.wedge fun r =>
        basisVec γ ((g i).increasingList r) := by
  have span_eq {T} (hT : IsUpperSet T) := (U.span_wedgeTerm hγ (c := c) hT).trans
    (congrArg (fun e => Submodule.span E (e '' _)) (funext (basisVec_wedgeBasis γ)))
  refine isPseudoBasis_subquot (M := U.wedge c) (b.wedge c) (span_eq (isUpperSet_Ioi t)) (span_eq (isUpperSet_Ici t))
    (fun _ => le_of_lt) hg (hr.trans (Set.ext fun S => ?_))
  rw [Set.mem_ofPred_eq, sum_col]
  exact le_antisymm_iff.trans (and_comm.trans (and_congr_right' not_lt.symm))

variable {v : Place E ℂ} {γ' : Fin δ → Fin δ → ℂ}

variable (U φ ρ γ v γ') in
/-- `γ'_a` is the projection of `γ_a` orthogonally to the basis vectors of lower level. -/
private structure IsProj : Prop where
  /-- Outside the lower levels `γ'_a` has the coordinates of `γ_a`. -/
  coord (a b) : ¬ρ.level b < ρ.level a → (((γ.map v)⁻¹).1 *ᵥ γ' a) b = (Pi.single a 1 : Fin δ → ℂ) b
  orthogonal (a b) : ρ.level b < ρ.level a → U.metric.form v (atPlace v (basisVec γ b)) (γ' a) = 0
  bil_flagQuot (j : Fin ρ.len) (a) (u) : ρ.level a = j → (U.flagQuot φ ρ j).metric.bilinearAt v (quotientMatrix _ *ᵥ u)
    (quotientMatrix _ *ᵥ basisVec γ a) = U.metric.form v (atPlace v u) (γ' a)

private theorem exists_isProj (v : Place E ℂ) : ∃ γ', IsProj U φ ρ γ v γ' := by
  choose γ' same_image orthogonal _ using fun a =>
    U.metric.exists_proj_pushForward (quotientMatrix_surjective (U.flagTerm φ ρ (ρ.level a)).span) v
      (atPlace v (basisVec γ a))
  have ker_iff (a) {z} := map_mulVec_eq_zero_iff
    ((ker_quotientMatrix _).trans (span_flagTerm_level (U := U) hγ (ρ.level a)))
    (v := v) (z := z)
  refine ⟨γ', fun a b h => ?_, fun a b h => ?_, ?_⟩
  · have lower : γ' a - basisVec (γ.map v) a ∈ Submodule.span ℂ (basisVec (γ.map v) '' {b | ρ.level b < ρ.level a}) :=
      (congrArg (Submodule.span ℂ) (Set.image_image (atPlace v) ..)).le
        ((ker_iff a).1 ((mulVec_sub ..).trans (sub_eq_zero.2 (same_image a))))
    simpa only [mulVec_sub, inv_mulVec_basisVec, Pi.sub_apply, sub_eq_zero] using mem_span_basisVec_iff.1 lower b h
  · exact orthogonal a _ ((ker_iff a).2 (Submodule.subset_span ⟨_, ⟨b, h, rfl⟩, rfl⟩))
  · rintro _ a u rfl
    rw [Metric.bilinearAt, atPlace_mulVec, atPlace_mulVec, ← same_image]
    exact U.metric.form_pushForward (quotientMatrix_surjective _) (orthogonal a) _

/-- An exterior product of vectors `γ'_a` and the product of the `γ_a` differ by products of higher weight: in the
coordinates of `γ` the terms of the Leibniz expansions agree at the columns `S` whose weight is not higher. -/
private theorem IsProj.mulVec_wedge (h : IsProj U φ ρ γ v γ') (f : Fin c → Fin δ) :
    (quotientMatrix ((U.wedge c).wedgeTerm φ ρ (Set.Ioi (∑ r, ρ.plus (f r)))).span).map v
      *ᵥ QL.wedge (fun r => γ' (f r)) =
      (quotientMatrix ((U.wedge c).wedgeTerm φ ρ (Set.Ioi (∑ r, ρ.plus (f r)))).span).map v *ᵥ
        QL.wedge fun r => atPlace v (basisVec γ (f r)) := by
  have lt {a b} (h : ρ.level b < ρ.level a) : ρ.plus a < ρ.plus b := by
    simpa only [WFlag.plus_eq_level] using ρ.strictAnti_x_succ h
  rw [← sub_eq_zero, ← mulVec_sub,
    map_mulVec_eq_zero_iff ((ker_quotientMatrix _).trans (U.span_wedgeTerm hγ (isUpperSet_Ioi _))), Set.image_image]
  simp only [basisVec_wedgeBasis, atPlace_wedge]
  refine (congrArg (fun e => Submodule.span ℂ (e '' _)) (funext (basisVec_wedgeBasis (γ.map v)))).le
    (mem_span_basisVec_iff.2 fun S hS => ?_)
  change ((colRep δ c).mat ((γ.map v)⁻¹).1 *ᵥ (_ - QL.wedge fun r => basisVec (γ.map v) (f r))) S = 0
  simp only [mat_colRep, mulVec_sub, compound_mulVec_wedge, inv_mulVec_basisVec, Pi.sub_apply, sub_eq_zero]
  rw [wedge_apply, wedge_apply, ← det_transpose, ← det_transpose (submatrix _ _ _), det_apply, det_apply]
  refine sum_congr rfl fun π _ => congrArg _ ?_
  by_cases lower : ∃ r, ρ.level (S.increasingList (π r)) < ρ.level (f r)
  · obtain ⟨r₀, hr₀⟩ := lower
    have old_term : ∏ r, (Pi.single (f r) 1 : Fin δ → ℂ) (S.increasingList (π r)) = 0 :=
      prod_eq_zero (mem_univ r₀) (Pi.single_eq_of_ne (ne_of_apply_ne _ hr₀.ne) _)
    refine .trans (by_contra fun ne => hS ?_) old_term.symm
    have entry_le (r) : ρ.plus (f r) ≤ ρ.plus (S.increasingList (π r)) := by
      by_cases low : ρ.level (S.increasingList (π r)) < ρ.level (f r)
      · exact (lt low).le
      · have same : S.increasingList (π r) = f r := by_contra fun e =>
          prod_ne_zero_iff.1 ne r (mem_univ r) ((h.coord _ _ low).trans (Pi.single_eq_of_ne e _))
        rw [same]
    have higher : ∑ r, ρ.plus (f r) < ∑ r, ρ.plus (S.increasingList (π r)) :=
      sum_lt_sum (fun r _ => entry_le r) ⟨r₀, mem_univ _, lt hr₀⟩
    exact higher.trans_eq (Equiv.sum_comp π fun r => ρ.plus (S.increasingList r))
  · exact prod_congr rfl fun r _ => h.coord _ _ fun low => lower ⟨r, low⟩

omit [U.Full] hγ in
/-- An exterior product of vectors `γ'_a` is orthogonal to the products of higher weight. -/
private theorem IsProj.form_wedge_eq_zero (h : IsProj U φ ρ γ v γ') {f g : Fin c → Fin δ}
    (hg : ∑ r, ρ.plus (f r) < ∑ r, ρ.plus (g r)) :
    (U.wedge c).metric.form v (QL.wedge fun r => atPlace v (basisVec γ (g r))) (QL.wedge fun r => γ' (f r)) = 0 := by
  refine (U.metric.form_wedge v _ _).trans ((det_apply _).trans (sum_eq_zero fun π _ => smul_eq_zero_of_right _ ?_))
  by_contra ne
  refine (sum_le_sum fun r _ => ?_).not_gt (hg.trans_eq (Equiv.sum_comp π fun r => ρ.plus (g r)).symm)
  simp only [WFlag.plus_eq_level]
  exact ρ.strictAnti_x_succ.antitone (not_lt.1 fun lt => prod_ne_zero_iff.1 ne r (mem_univ r) (h.orthogonal _ _ lt))

/-- The metric of the quotient of `∧^c U`, through the projections of the basis vectors. -/
private theorem IsProj.bil_wedgeQuot (h : IsProj U φ ρ γ v γ') {t : ℝ} {f : Fin c → Fin δ} (hf : ∑ r, ρ.plus (f r) = t)
    (x : IndexSubset δ c → E) :
    (U.wedgeQuot φ ρ c t).metric.bilinearAt v (quotientMatrix _ *ᵥ x)
    (quotientMatrix _ *ᵥ QL.wedge fun r => basisVec γ (f r)) =
      (U.wedge c).metric.form v (atPlace v x) (QL.wedge fun r => γ' (f r)) := by
  subst hf
  rw [Metric.bilinearAt, atPlace_mulVec, atPlace_mulVec, atPlace_wedge, ← h.mulVec_wedge hγ]
  refine (U.wedge c).metric.form_pushForward (quotientMatrix_surjective _) (fun z hz => form_eq_zero ?_
    ((map_mulVec_eq_zero_iff ((ker_quotientMatrix _).trans (U.span_wedgeTerm hγ (isUpperSet_Ioi _)))).1 hz)) _
  rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
  rw [basisVec_wedgeBasis, atPlace_wedge]
  exact h.form_wedge_eq_zero hS

end Adapted

/-- Remark 25.19, second paragraph, with the exponents: the quotient of `∧^c U` that has the weight of the column `S₀`
is `⨂_j ∧^(e_j) G_j`, where `e_j` is the number of elements of `S₀` of level `j`. -/
theorem exists_exponents_wedgeQuot (hρ : ∀ k, DefinedOver φ (ρ.X k)) {c : ℕ} (hc : c = 1 ∨ c = δ - 1 ∨ c = δ)
    {t : ℝ} {S₀ : IndexSubset δ c} (hS₀ : ∑ a ∈ S₀.1, ρ.plus a = t) : ∃ e : Fin ρ.len → ℕ,
      (∀ j, e j = 0 ∨ e j = 1 ∨ e j = (U.flagQuot φ ρ j).rank - 1 ∨ e j = (U.flagQuot φ ρ j).rank) ∧
      (∀ z : Fin ρ.len → ℝ, ∑ j, e j * z j = ∑ a ∈ S₀.1, z (ρ.level a)) ∧
      (U.wedgeQuot φ ρ c t).Isometric (.pi fun j : Fin ρ.len => (U.flagQuot φ ρ j).coords.wedge (e j)) := by
  obtain ⟨𝔞, γ, b, hγ⟩ := U.exists_flagBasis hρ
  obtain ⟨ε, level_ε⟩ : ∃ ε : (Σ j : Fin ρ.len, Fin (U.flagQuot φ ρ j).rank) ≃ Fin δ, ∀ p, ρ.level (ε p) = p.1 := by
    have card (j) : Fintype.card {a // ρ.level a = j} = (U.flagQuot φ ρ j).rank :=
      (isPseudoBasis_flagQuot hγ b j Subtype.val_injective (by simp)).rk_eq.symm
    exact ⟨(Equiv.sigmaCongrRight fun j => (Fintype.equivFinOfCardEq (card j)).symm).trans (.sigmaFiberEquiv _),
      fun p => ((Fintype.equivFinOfCardEq (card p.1)).symm p.2).2⟩
  simp only [WFlag.plus_eq_level] at hS₀
  obtain ⟨e, type, sum_e, weight, g, hg, range_g, mem_g⟩ := exists_type ε level_ε ρ.strictAnti_x_succ.injective hc hS₀
  simp only [← WFlag.plus_eq_level] at range_g
  refine ⟨e, type, weight, ?_⟩
  choose f bf hf using fun j => exists_isPseudoBasis_coords (isPseudoBasis_flagQuot hγ b j (g := fun i => ε ⟨j, i⟩)
    (ε.injective.comp sigma_mk_injective) fun a => by
      obtain ⟨⟨k, i⟩, rfl⟩ := ε.surjective a
      exact ⟨fun ⟨i', h⟩ => h ▸ level_ε _, fun h => by obtain rfl : k = j := (level_ε _).symm.trans h; exact ⟨i, rfl⟩⟩)
  let η : (Σ j, Fin (e j)) ≃ Fin c := Fintype.equivFinOfCardEq (by simp [sum_e])
  let blockwise (T : ∀ j : Fin ρ.len, IndexSubset (U.flagQuot φ ρ j).rank (e j)) (r : Fin c) :=
    ε ⟨(η.symm r).1, (T _).increasingList (η.symm r).2⟩
  choose π hπ using fun T => exists_perm (f := blockwise T) (S := g T) (ε.injective.comp (Function.Injective.comp
    (Function.injective_id.sigma_map (β₂ := fun j : Fin ρ.len => Fin (U.flagQuot φ ρ j).rank)
      fun j => (T j).increasingList.injective) η.symm.injective))
    fun r => (mem_g ..).2 (IndexSubset.increasingList_mem ..)
  have wedge_blockwise (T) : QL.wedge (fun r => basisVec γ (blockwise T r)) =
      (π T).sign • QL.wedge fun r => basisVec γ ((g T).increasingList r) := by
    simp only [← wedge_perm, hπ]
  have weight_blockwise (T) : ∑ r, ρ.plus (blockwise T r) = t := by
    simp only [← hπ]
    exact (Equiv.sum_comp (π T) fun r => ρ.plus ((g T).increasingList r)).trans
      ((sum_col ..).symm.trans (range_g.le ⟨T, rfl⟩))
  have bW := isPseudoBasis_sign (isPseudoBasis_wedgeQuot hγ b hg range_g) fun T => (π T).sign
  simp only [← mulVec_smul, ← wedge_blockwise, prod_blocks ε, mem_g, filter_univ_mem] at bW
  refine isometric_of_bil_eq bW (IsPseudoBasis.pi fun j => (bf j).wedge (e j)) fun v T T' => ?_
  obtain ⟨γ', proj⟩ := exists_isProj (U := U) hγ v
  have bil_coords (j : Fin ρ.len) (i i') : (U.flagQuot φ ρ j).coords.metric.bilinearAt v (f j i) (f j i') =
      U.metric.form v (atPlace v (basisVec γ (ε ⟨j, i⟩))) (γ' (ε ⟨j, i'⟩)) := by
    rw [← proj.bil_flagQuot j _ _ (level_ε _), ← hf, ← hf]
    exact Metric.bilinearAt_pullBack _ _ (subMat_injective _) ..
  rw [proj.bil_wedgeQuot hγ (weight_blockwise T'), atPlace_wedge]
  refine .trans ?_ ((det_submatrix_equiv_self η _).trans (U.metric.form_wedge v _ _).symm)
  refine .trans ?_ (det_sigma _ fun p q h => proj.orthogonal (blockwise T' (η q)) (blockwise T (η p))
    (by simpa [blockwise, level_ε] using h)).symm
  refine (congrArg₂ _ (atPlace_tensorOfFamily ..) (atPlace_tensorOfFamily ..)).trans
    ((Metric.form_pi ..).trans (prod_congr rfl fun j _ => ?_))
  refine (Metric.bilinearAt_wedge ..).trans (congrArg det (Matrix.ext fun i i' => (bil_coords ..).trans ?_))
  simp only [blockwise, of_apply]
  rw [η.symm_apply_apply, η.symm_apply_apply]

/-- PAPER. Remark 25.19, second paragraph: for `c ∈ {1, δ - 1, δ}` the successive quotients of the filtration that `ρ`
induces on `∧^c U` are tensor products of lattices `∧^e G` with `e ∈ {0, 1, rk G - 1, rk G}`, for the successive
quotients `G` of `ρ`, written in coordinates. -/
theorem exists_isometric_wedgeQuot (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (hρ : ∀ k, DefinedOver φ (ρ.X k)) {c : ℕ}
    (hc : c = 1 ∨ c = δ - 1 ∨ c = δ) {t : ℝ} (ht : (U.wedgeQuot φ ρ c t).carrierModule ≠ ⊥) :
    let r (j : Fin ρ.len) := (U.flagQuot φ ρ j).rank
    ∃ (e : Fin ρ.len → ℕ) (G : ∀ j, HermitianLattice E (Fin (r j)) ℂ), (∀ j, (G j).Isometric (U.flagQuot φ ρ j) ∧
      (e j = 0 ∨ e j = 1 ∨ e j = r j - 1 ∨ e j = r j)) ∧
        (U.wedgeQuot φ ρ c t).Isometric (.pi fun j => (G j).wedge (e j)) := by
  obtain ⟨𝔞, γ, b, hγ⟩ := U.exists_flagBasis hρ
  obtain ⟨S, hS⟩ : ∃ S : IndexSubset δ c, ∑ a ∈ S.1, ρ.plus a = t := by
    by_contra! h
    exact ht ((isPseudoBasis_wedgeQuot hγ b Subtype.val_injective Subtype.range_coe).eq.trans
      (iSup_eq_bot.2 fun S => (h S S.2).elim))
  obtain ⟨e, types, -, isometric⟩ := U.exists_exponents_wedgeQuot hρ hc hS
  exact ⟨e, _, fun j => ⟨isometric_coords _, types j⟩, isometric⟩

end Filtration

/-! ## The refined flag -/

variable {U φ} [U.Full] {ξ ρ : WFlag δ} {s : ℝ} {ν : Shape δ}

private theorem deg_flagQuot {U : HermitianLattice E (Fin δ) ℂ} (k : ℕ) :
    (U.flagQuot φ ξ k).deg = U.metric.degree (U.flagTerm φ ξ (k + 1)).1 - U.metric.degree (U.flagTerm φ ξ k).1 :=
  eq_sub_of_add_eq (U.deg_imageUnder_pushForward _ (quotientMatrix_surjective _) (ker_quotientMatrix _)
    (U.monotone_flagTerm k.le_succ)
    (U.flagTerm φ ξ _).2.le).2

private theorem le_of_flagTerm_le {k j : ℕ} (hξ : DefinedOver φ (ξ.X k))
    (h : U.flagTerm φ ξ k ≤ U.flagTerm φ ρ j) : ξ.X k ≤ ρ.X j := by
  rw [← Sat.span_le_span, span_flagTerm, span_flagTerm] at h
  exact hξ.le.trans (Submodule.span_le.2 fun _ ⟨_, hu, e⟩ => e ▸ h hu)

private theorem psum_block {R : Type} [AddCommMonoid R] (f : Fin δ → R) {g g' : ℕ} (h : g ≤ g') :
    psum f g' = psum f g + ∑ a : Fin δ with g ≤ a.1 ∧ a.1 < g', f a := by
  rw [psum, psum, ← sum_union (disjoint_filter.2 fun a _ h h' => h.not_ge h'.1), ← filter_or]
  exact sum_congr (filter_congr fun a _ => by omega) fun _ _ => rfl

private theorem card_block (hρ : ∀ k, DefinedOver φ (ρ.X k)) (j : ℕ) :
    #{a : Fin δ | ρ.dim j ≤ a.1 ∧ a.1 < ρ.dim (j + 1)} = (U.flagQuot φ ρ j).rank := by
  have h := psum_block (fun _ : Fin δ => 1) (ρ.monotone_dim (j.le_add_right 1))
  simp only [psum, ← card_eq_sum_ones, Fin.card_filter_val_lt, min_eq_right (ρ.dim_le _)] at h
  have := U.rk_flagQuot hρ j
  omega

/-- A step of `ρ` is the preimage of a step of the canonical filtration of some `Γ_(k+1)`. -/
private theorem Refines.step_term {U : HermitianLattice E (Fin δ) ℂ} (h : U.Refines φ ξ s ρ) {j : ℕ} (hj : j < ρ.len) :
    ∃ k < ξ.len, ∃ i < (U.flagQuot φ ξ k).degree.len,
      U.flagTerm φ ξ k ≤ U.flagTerm φ ρ j ∧ U.flagTerm φ ρ (j + 1) ≤ U.flagTerm φ ξ (k + 1) ∧
      imageUnder (quotientMatrix (U.flagTerm φ ξ k).span) (U.flagTerm φ ρ j).1 = ((U.flagQuot φ ξ k).degree.term i).1 ∧
      imageUnder (quotientMatrix (U.flagTerm φ ξ k).span) (U.flagTerm φ ρ (j + 1)).1 =
        ((U.flagQuot φ ξ k).degree.term (i + 1)).1 ∧
      ρ.x (j + 1) = s * ξ.x (k + 1) + (U.flagQuot φ ξ k).degree.muTerm (i + 1) := by
  obtain ⟨k, hk, Y, p, chain, i, hi, above, below, image, image_succ, weight⟩ := h.step j hj
  obtain ⟨rfl, term_eq⟩ := (eq_term_iff _).2 ⟨chain.toIsFlag, chain.semistable, chain.falls⟩
  rw [term_eq i hi.le] at image weight
  rw [term_eq (i + 1) hi] at image_succ weight
  rw [mu_subquotient _ (Degree.term_mono _ i.le_succ)] at weight
  exact ⟨k, hk, i, hi, above, below, image, image_succ, weight⟩

/-- The saturated submodules between `U ∩ X_k` and `U ∩ X_(k+1)` are the preimages of those of `Γ_(k+1)`. -/
private theorem exists_emb_flagQuot (U : HermitianLattice E (Fin δ) ℂ) (k : ℕ) :
    ∃ e : Degree.Emb (U.flagQuot φ ξ k).degree U.degree (U.flagTerm φ ξ k) (U.flagTerm φ ξ (k + 1)),
      ∀ {W y}, U.flagTerm φ ξ k ≤ W → W ≤ U.flagTerm φ ξ (k + 1) →
        imageUnder (quotientMatrix (U.flagTerm φ ξ k).span) W.1 = y.1 → e y = W := by
  obtain ⟨e, he⟩ := U.exists_emb_subquotient _ _ (U.monotone_flagTerm (φ := φ) (ξ := ξ) k.le_succ)
  refine ⟨e, fun above below image => ?_⟩
  obtain ⟨z, rfl⟩ := e.exists_eq above below
  exact congrArg e (Sat.ext (image.symm.trans (he z)))

/-- PAPER. Remark 25.19, second paragraph: the successive quotients `G` of `ρ` are semistable, with the numbers
`s x_k + μ(G)`. -/
theorem Refines.semistable {U : HermitianLattice E (Fin δ) ℂ} (h : U.Refines φ ξ s ρ) {j : ℕ} (hj : j < ρ.len) :
    ∃ k < ξ.len,
    U.flagTerm φ ξ k ≤ U.flagTerm φ ρ j ∧ U.flagTerm φ ρ (j + 1) ≤ U.flagTerm φ ξ (k + 1) ∧
    (U.flagQuot φ ρ j).Semistable ∧ ρ.x (j + 1) = s * ξ.x (k + 1) + (U.flagQuot φ ρ j).slopeOfLattice := by
  obtain ⟨k, hk, i, hi, above, below, image, image_succ, weight⟩ := h.step_term hj
  obtain ⟨e, preimage⟩ := U.exists_emb_flagQuot (φ := φ) (ξ := ξ) k
  have step : U.flagTerm φ ρ j ≤ U.flagTerm φ ρ (j + 1) := U.monotone_flagTerm j.le_succ
  have lower := preimage above (step.trans below) image
  have upper := preimage (above.trans step) below image_succ
  refine ⟨k, hk, above, below, (U.semistable_subquotient step).2 ?_, weight.trans (congrArg _ ?_)⟩
  · rw [← lower, ← upper]
    exact (e.semistableOn_iff ..).1 ((U.flagQuot φ ξ k).degree.isCanonical_term.semistable i hi)
  · refine .trans ?_ (U.mu_subquotient step).symm
    rw [← lower, ← upper]
    exact e.slope_eq ..

/-- Two refinements that agree at `j` make the same step. -/
private theorem Refines.step_eq {ρ' : WFlag δ} (h : U.Refines φ ξ s ρ) (h' : U.Refines φ ξ s ρ') {j : ℕ}
    (hj : j < ρ.len) (hj' : j < ρ'.len) (same : ρ.X j = ρ'.X j) :
    ρ.X (j + 1) = ρ'.X (j + 1) ∧ ρ.x (j + 1) = ρ'.x (j + 1) := by
  obtain ⟨k, -, i, hi, above, below, image, image_succ, weight⟩ := h.step_term hj
  obtain ⟨k', -, i', hi', above', below', image', image_succ', weight'⟩ := h'.step_term hj'
  have term_eq : U.flagTerm φ ρ j = U.flagTerm φ ρ' j := by rw [flagTerm, same, flagTerm]
  have level_le {ρ : WFlag δ} (h : U.Refines φ ξ s ρ) (hj : j < ρ.len) {k k'}
      (below : U.flagTerm φ ρ (j + 1) ≤ U.flagTerm φ ξ (k + 1)) (above : U.flagTerm φ ξ k' ≤ U.flagTerm φ ρ j) :
      k' ≤ k := not_lt.1 fun lt => (ρ.X_lt j hj).not_ge
    (le_of_flagTerm_le (h.defined _) (below.trans ((U.monotone_flagTerm lt).trans above)))
  obtain rfl : k = k' := (level_le h' hj' below' (term_eq ▸ above)).antisymm (level_le h hj below (term_eq ▸ above'))
  have same_term := Sat.ext (image.symm.trans (term_eq ▸ image'))
  obtain rfl : i = i' :=
    (Degree.le_of_term_le _ hi.le same_term.le).antisymm (Degree.le_of_term_le _ hi'.le same_term.ge)
  obtain ⟨e, preimage⟩ := U.exists_emb_flagQuot (φ := φ) (ξ := ξ) k
  have next_eq : U.flagTerm φ ρ (j + 1) = U.flagTerm φ ρ' (j + 1) :=
    (preimage (above.trans (U.monotone_flagTerm j.le_succ)) below image_succ).symm.trans
      (preimage (above'.trans (U.monotone_flagTerm j.le_succ)) below' image_succ')
  exact ⟨(le_of_flagTerm_le (h.defined _) next_eq.le).antisymm (le_of_flagTerm_le (h'.defined _) next_eq.ge),
    weight.trans weight'.symm⟩

/-- The weighted flag `ρ` is unique. -/
private theorem Refines.unique {ρ' : WFlag δ} (h : U.Refines φ ξ s ρ) (h' : U.Refines φ ξ s ρ') : ρ = ρ' := by
  have lt_len (ρ : WFlag δ) (j) : j < ρ.len ↔ ρ.X j ≠ ⊤ :=
    ⟨fun hj => (ρ.X_lt j hj).ne_top, fun ne => not_le.1 fun le => ne (ρ.X_top j le)⟩
  have X_eq (j) : ρ.X j = ρ'.X j := by
    induction j with
    | zero => rw [ρ.X_zero, ρ'.X_zero]
    | succ j ih =>
      by_cases top : ρ.X j = ⊤
      · exact (eq_top_mono (ρ.monotone_X j.le_succ) top).trans
          (eq_top_mono (ρ'.monotone_X j.le_succ) (ih ▸ top)).symm
      · exact (h.step_eq h' ((lt_len ρ j).2 top) ((lt_len ρ' j).2 (ih ▸ top)) ih).1
  have len_eq : ρ.len = ρ'.len := eq_of_forall_lt_iff fun j => by rw [lt_len, lt_len, X_eq]
  refine WFlag.ext len_eq (funext X_eq) (funext fun j => ?_)
  by_cases inside : 1 ≤ j ∧ j ≤ ρ.len
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' inside.1
    exact (h.step_eq h' inside.2 (len_eq ▸ inside.2) (X_eq j)).2
  · rw [ρ.x_out j (by omega), ρ'.x_out j (by omega)]

/-- At an index of level `j` the coordinate of `ρ⁺ - s ξ⁺` is the slope of the `j`-th quotient of `ρ`. -/
private theorem Refines.plus_sub (hξ : ∀ k, DefinedOver φ (ξ.X k)) (h : U.Refines φ ξ s ρ) {j : Fin ρ.len}
    {a : Fin δ} (ha : ρ.level a = j) : ρ.plus a - s * ξ.plus a = (U.flagQuot φ ρ j).slopeOfLattice := by
  obtain ⟨le, lt⟩ := WFlag.level_eq_iff.1 ha
  obtain ⟨k, -, above, below, -, weight⟩ := h.semistable j.2
  have le' : ξ.dim k ≤ a := (Submodule.finrank_mono (le_of_flagTerm_le (hξ _) above)).trans le
  have lt' : a < ξ.dim (k + 1) := lt.trans_le (Submodule.finrank_mono (le_of_flagTerm_le (h.defined _) below))
  rw [ρ.plus_eq (k := j + 1) le lt, ξ.plus_eq (k := k + 1) le' lt', weight, add_sub_cancel_left]

/-- Every term of `ξ` is a term of `ρ`. -/
private theorem Refines.exists_eq (hξ : ∀ k, DefinedOver φ (ξ.X k)) (h : U.Refines φ ξ s ρ) (k : ℕ) :
    ∃ j ≤ ρ.len, ξ.X k = ρ.X j := by
  simp only [le_antisymm_iff (a := ξ.X k)]
  refine Nat.exists_le_and_of_step (le_top.trans (ρ.X_top _ le_rfl).ge) (ρ.X_zero.trans_le bot_le)
    fun j hj minimal => ?_
  obtain ⟨k', -, above, below, -⟩ := h.semistable hj
  refine (le_of_flagTerm_le (h.defined _) below).trans (ξ.monotone_X (Nat.succ_le_of_lt (not_le.1 fun hk => ?_)))
  exact minimal ((ξ.monotone_X hk).trans (le_of_flagTerm_le (hξ _) above))

/-- A basis that is ordered along `ρ` is ordered along `ξ`. -/
private theorem Refines.sorted (hξ : ∀ k, DefinedOver φ (ξ.X k)) (h : U.Refines φ ξ s ρ) {B : GL (Fin δ) ℂ}
    (hB : ρ.Sorted B) : ξ.Sorted B := fun k => by
  obtain ⟨j, -, hj⟩ := h.exists_eq hξ k
  rw [WFlag.dim, hj]
  exact hB j

/-- The pairs `(k, i)` with `k < n` and `i < L k`, in the lexicographic order. -/
private theorem exists_path {n : ℕ} {L : ℕ → ℕ} (hL : ∀ k < n, 0 < L k) : ∃ (N : ℕ) (κ ι : ℕ → ℕ),
    (κ 0 = 0 ∧ ι 0 = 0) ∧ (κ N = n ∧ ι N = 0) ∧ ∀ j < N, κ j < n ∧ ι j < L (κ j) ∧
      (κ (j + 1) = κ j ∧ ι (j + 1) = ι j + 1 ∨ κ (j + 1) = κ j + 1 ∧ ι (j + 1) = 0 ∧ ι j + 1 = L (κ j)) := by
  induction n with
  | zero => exact ⟨0, 0, 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, nofun⟩
  | succ n ih =>
    obtain ⟨N, κ, ι, h0, hN, h⟩ := ih fun k hk => hL k (by omega)
    have := hL n n.lt_succ_self
    refine ⟨N + L n, fun j => if j ≤ N then κ j else if j < N + L n then n else n + 1,
      fun j => if j ≤ N then ι j else if j < N + L n then j - N else 0, by simpa using h0, by grind, fun j hj => ?_⟩
    rcases lt_trichotomy j N with h' | rfl | h'
    · have := h j h'
      grind
    · grind
    · grind

private theorem eventually_mul_add_lt {a b : ℝ} (h : a < b) (c d : ℝ) : ∀ᶠ s in atTop, s * a + c < s * b + d := by
  filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 h)).eventually_gt_atTop (c - d)] with s hs
  simp only [id] at hs
  linarith

/-- PAPER. Remark 25.19, second paragraph: for all sufficiently large `s` there is exactly one such weighted flag
`ρ`. -/
theorem eventually_existsUnique_refines {U : HermitianLattice E (Fin δ) ℂ} [U.Full] (hξ : ∀ k, DefinedOver φ (ξ.X k)) :
    ∀ᶠ s in atTop, ∃! ρ, U.Refines φ ξ s ρ := by
  choose e he using fun k => U.exists_emb_subquotient _ _ (U.monotone_flagTerm (φ := φ) (ξ := ξ) (Nat.le_succ k))
  let D (k) := (U.flagQuot φ ξ k).degree
  let preimage (k i) : U.Saturated := e k ((D k).term i)
  have first (k) : preimage k 0 = U.flagTerm φ ξ k := (e k).map_bot
  have last (k) : preimage k (D k).len = U.flagTerm φ ξ (k + 1) := (congrArg (e k) (D k).term_len).trans (e k).map_top
  have len_pos (k) (hk : k < ξ.len) : 0 < (D k).len := Nat.pos_of_ne_zero fun zero =>
    (ξ.X_lt k hk).not_ge (le_of_flagTerm_le (U := U) (hξ _) (by rw [← last, zero, first]))
  obtain ⟨N, κ, ι, start, stop, path⟩ := exists_path len_pos
  let W (j) := preimage (κ j) (ι j)
  have W_succ (j) (hj : j < N) : W (j + 1) = preimage (κ j) (ι j + 1) := by
    obtain ⟨same, next⟩ | ⟨next, zero, full⟩ := (path j hj).2.2
    · simp only [W, same, next]
    · simp only [W, next, zero, full, first, last]
  let X (j) := Submodule.span ℂ ((φ ∘ ·) '' ((W (min j N)).span : Set (Fin δ → E)))
  have cut_X (j) : U.saturatedCut (ratPart φ (X j)) = W (min j N) := by
    rw [ratPart_span]
    exact HermitianLattice.Saturated.saturatedCut_span _
  let x (s : ℝ) (j) := s * ξ.x (κ j + 1) + (D (κ j)).muTerm (ι j + 1)
  have large : ∀ᶠ s in atTop, ∀ k ∈ range ξ.len, ∀ i ∈ range (D k).len, k + 1 < ξ.len →
      s * ξ.x (k + 2) + (D (k + 1)).muTerm 1 < s * ξ.x (k + 1) + (D k).muTerm (i + 1) := by
    simp only [eventually_all_finset, eventually_imp_distrib_left]
    exact fun k _ i _ hk => eventually_mul_add_lt (ξ.x_lt (k + 1) (by omega) hk) _ _
  filter_upwards [large] with s large
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => Refines.unique
  have X_zero : X 0 = ⊥ := by simp [X, W, start, first, flagTerm_zero, Sat.span, linearSpan]
  have X_top (j) (hj : N ≤ j) : X j = ⊤ := by
    simp only [X, W, min_eq_right hj, stop, first, U.flagTerm_top le_rfl]
    exact top_unique (definedOver_top.le.trans (Submodule.span_mono (Set.image_mono fun x _ => U.mem_span x)))
  have X_lt (j) (hj : j < N) : X j < X (j + 1) := by
    have W_lt : W (min j N) < W (min (j + 1) N) := by
      rw [min_eq_left hj.le, min_eq_left hj, W_succ j hj]
      exact (e _).lt_iff_lt.2 ((D _).term_lt_term (ι j).lt_succ_self (path j hj).2.1)
    exact lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Sat.span_le_span.2 W_lt.le)))
      fun eq =>
      W_lt.ne (by rw [← cut_X, ← cut_X, eq])
  have x_lt (j) (hj : j + 1 < N) : x s (j + 1) < x s j := by
    obtain ⟨κ_lt, ι_lt, -⟩ := path (j + 1) hj
    obtain ⟨κ_lt', ι_lt', ⟨κ_eq, ι_eq⟩ | ⟨κ_eq, ι_eq, -⟩⟩ := path j (by omega) <;> simp only [x] <;>
      rw [κ_eq, ι_eq] at ι_lt ⊢
    · exact add_lt_add_right ((D _).muTerm_lt (by omega) (by omega) ι_lt) _
    · exact large _ (mem_range.2 κ_lt') _ (mem_range.2 ι_lt') (κ_eq ▸ κ_lt)
  refine ⟨⟨N, X, fun j => if 1 ≤ j ∧ j ≤ N then x s (j - 1) else 0, X_zero, X_top, X_lt, fun j one_le hj => ?_,
    fun j hj => ite_eq_right (by omega)⟩,
    fun j => congrArg (Submodule.span ℂ <| _ '' ·) (congrArg _ (ratPart_span _).symm), fun j (hj : j < N) => ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' one_le
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    exact x_lt j hj
  · have lower : U.saturatedCut (ratPart φ (X j)) = preimage (κ j) (ι j) := (cut_X j).trans (by rw [min_eq_left hj.le])
    have upper : U.saturatedCut (ratPart φ (X (j + 1))) = preimage (κ j) (ι j + 1) :=
      (cut_X _).trans (by rw [min_eq_left hj, W_succ j hj])
    obtain ⟨flag, semistable, falls⟩ := (U.flagQuot φ ξ (κ j)).eq_term_iff.1 ⟨rfl, fun _ _ => rfl⟩
    refine ⟨κ j, (path j hj).1, _, _, ⟨flag, semistable, falls⟩, ι j, (path j hj).2.1, ?_⟩
    rw [mu_subquotient _ (Degree.term_mono _ (ι j).le_succ)]
    simp only [flagTerm, lower, upper]
    exact ⟨(e _).left_le _, (e _).le_right _, he _ _, he _ _, ite_eq_left ⟨by omega, hj⟩⟩

/-- Remark 25.19: the equality in the display. -/
theorem Refines.inner_sub (hξ : ∀ k, DefinedOver φ (ξ.X k)) (h : U.Refines φ ξ s ρ) :
    ξ.inner ρ - s * ξ.norm ^ 2 = ∑ k ∈ range ξ.len, ξ.x (k + 1) * (U.flagQuot φ ξ k).deg := by
  obtain ⟨B, hρB⟩ := ρ.exists_sorted
  have hξB := h.sorted hξ hρB
  let m (a : Fin δ) := ρ.plus a - s * ξ.plus a
  have psum_ρ (j) (hj : j ≤ ρ.len) : psum m (ρ.dim j) = U.metric.degree (U.flagTerm φ ρ j).1 := by
    induction j with
    | zero => rw [WFlag.dim_zero, psum_at_zero, flagTerm_zero]; exact U.metric.deg_bot.symm
    | succ j ih =>
      obtain ⟨-, -, -, -, semistable, -⟩ := h.semistable hj
      have block : ∑ a : Fin δ with ρ.dim j ≤ a.1 ∧ a.1 < ρ.dim (j + 1), m a = (U.flagQuot φ ρ j).deg := by
        rw [sum_congr rfl fun a ha => h.plus_sub hξ (j := ⟨j, hj⟩) (WFlag.level_eq_iff.2 (mem_filter.1 ha).2),
          sum_const, card_block (U := U) h.defined, nsmul_eq_mul]
        exact mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (moduleRank_eq_zero_iff.not.2 ((semistable_iff _).1 semistable).1))
      rw [psum_block m (ρ.monotone_dim j.le_succ), ih (by omega), block, deg_flagQuot, add_sub_cancel]
  have psum_ξ (k) : psum m (ξ.dim k) = U.metric.degree (U.flagTerm φ ξ k).1 := by
    obtain ⟨j, hj, e⟩ := h.exists_eq hξ k
    rw [WFlag.dim, flagTerm, e]
    exact psum_ρ j hj
  have psum_mul (n) : psum (fun a => ξ.plus a * m a) (ξ.dim n) = ∑ k ∈ range n,
      ξ.x (k + 1) * (U.flagQuot φ ξ k).deg := by
    induction n with
    | zero => rw [WFlag.dim_zero, psum_at_zero, sum_range_zero]
    | succ n ih =>
      rw [psum_block _ (ξ.monotone_dim n.le_succ), ih, sum_range_succ, deg_flagQuot, ← psum_ξ, ← psum_ξ,
        psum_block m (ξ.monotone_dim n.le_succ), add_sub_cancel_left, mul_sum]
      exact congrArg _ (sum_congr rfl fun a ha => by
        rw [ξ.plus_eq (k := n + 1) (mem_filter.1 ha).2.1 (mem_filter.1 ha).2.2])
  rw [← psum_mul, psum_of_le _ ξ.dim_len.ge, hξB.compatible.inner_eq hρB.compatible,
    ξ.norm_sq, hρB.coord_eq, hξB.coord_eq, dotProduct, dotProduct, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- Remark 25.19: `∑ x_k deg Γ_k` is the sum in the first bound of (25.1). -/
theorem sum_deg_flagQuot {U : HermitianLattice E (Fin δ) ℂ} (ξ : WFlag δ) :
    ∑ k ∈ range ξ.len, ξ.x (k + 1) * (U.flagQuot φ ξ k).deg = U.flagSum φ ξ := by
  have by_parts := sum_Icc_by_parts (fun k => ξ.x (k + 1)) (fun k => U.metric.degree (U.flagTerm φ ξ k).1) ξ.len
  simp only [ξ.x_out (_ + 1) (.inr (lt_add_one _)), flagTerm_zero, Sat.coe_bot, U.metric.deg_bot,
    zero_mul, mul_zero, add_zero, sub_zero] at by_parts
  simp only [deg_flagQuot, ← by_parts, flagSum]
  exact sum_congr rfl fun k hk => by rw [Nat.sub_add_cancel (mem_Icc.1 hk).1]

/-- The quotient of `∧^c U` that has the weight of the column `S` is a tensor product of lattices `∧^e G`, and the sum
of their maximal slopes `e μ(G)` is `⟨S, ρ⁺⟩ - s ⟨S, ξ⁺⟩`. -/
private theorem Refines.exists_factors (hξ : ∀ k, DefinedOver φ (ξ.X k)) (h : U.Refines φ ξ s ρ) {c : ℕ}
    (hc : c = 1 ∨ c = δ - 1 ∨ c = δ) (S : IndexSubset δ c) : ∃ (e : Fin ρ.len → ℕ) (A : _),
      (U.wedgeQuot φ ρ c (∑ r, ρ.plus (S.increasingList r))).IsIsometryOnto A
        (.pi fun j : Fin ρ.len => (U.flagQuot φ ρ j).coords.wedge (e j)) ∧
      ∑ j : Fin ρ.len, ((U.flagQuot φ ρ j).coords.wedge (e j)).muMax =
        (∑ r, ρ.plus (S.increasingList r) - s * ∑ r, ξ.plus (S.increasingList r) : ℝ) := by
  obtain ⟨e, types, weight, A, isometry⟩ := U.exists_exponents_wedgeQuot h.defined hc (sum_col S _)
  have semistable (j : Fin ρ.len) : (U.flagQuot φ ρ j).coords.Semistable := by
    obtain ⟨-, -, -, -, semistable, -⟩ := h.semistable j.2
    exact (semistable_coords _).2 semistable
  refine ⟨e, A, isometry, ?_⟩
  simp only [fun j => muMax_wedge_of_semistable _ (semistable j) (types j), mu_coords, ← coe_sum_ereal]
  rw [weight fun j => (U.flagQuot φ ρ j).slopeOfLattice, ← sum_congr rfl fun a _ => h.plus_sub hξ (a := a) rfl,
    sum_sub_distrib, ← mul_sum, sum_col, sum_col]

section
variable {γ : GL (Fin δ) E} (hγ : ρ.Sorted (γ.map φ))
include hγ

private theorem basisVec_mem {c : ℕ} {T : Set ℝ} (hT : IsUpperSet T) (S : IndexSubset δ c) :
    basisVec (wedgeBasis γ c) S ∈ ((U.wedge c).wedgeTerm φ ρ T).span ↔ ∑ r, ρ.plus (S.increasingList r) ∈ T := by
  rw [U.span_wedgeTerm hγ hT, basisVec_mem_span_iff, Set.mem_ofPred_eq]

private theorem mulVec_basisVec_mem {c : ℕ} {t : ℝ} {S : IndexSubset δ c} (h : t ≤ ∑ r, ρ.plus (S.increasingList r)) :
    quotientMatrix ((U.wedge c).wedgeTerm φ ρ (Set.Ioi t)).span *ᵥ basisVec (wedgeBasis γ c) S ∈
      Submodule.span E (U.wedgeQuot φ ρ c t).carrierModule :=
  (span_imageUnder ..).ge ⟨_, (basisVec_mem hγ (isUpperSet_Ici _) S).2 h, rfl⟩

/-- The quotient of weight `t` is saturated in `∧^c U / (∧^c U)^(> t)`. -/
private theorem exists_sat_wedgeQuot (c : ℕ) (t : ℝ) :
    ∃ W : ((U.wedge c).quotient ((U.wedge c).wedgeTerm φ ρ (Set.Ioi t))).Saturated,
      W.1 = (U.wedgeQuot φ ρ c t).carrierModule := by
  obtain ⟨e, he⟩ := (U.wedge c).exists_emb_quotient ((U.wedge c).wedgeTerm φ ρ (Set.Ioi t))
  have le : (U.wedge c).wedgeTerm φ ρ (Set.Ioi t) ≤ (U.wedge c).wedgeTerm φ ρ (Set.Ici t) := by
    rw [← Sat.span_le_span, U.span_wedgeTerm hγ (isUpperSet_Ici _),
      U.span_wedgeTerm hγ (isUpperSet_Ioi _)]
    exact Submodule.span_mono (Set.image_mono fun _ => le_of_lt)
  obtain ⟨W, hW⟩ := e.exists_eq le le_top
  exact ⟨W, (he W).symm.trans (congrArg (imageUnder _ ·.1) hW)⟩

variable {J : Type} [Fintype J] [DecidableEq J] {d : J → ℕ} {y : Word δ d → E} {A : Word δ d}

/-- The image of `y` in `⨂_i ∧^(c_i) U / (∧^(c_i) U)^(> t_i)` is not zero if `y` has a component at the word `A` with
the weights `t_i` … -/
private theorem tensorMatrixOfFamily_mulVec_ne_zero (hA : (wordRep δ d).coords γ y A ≠ 0) :
    tensorMatrixOfFamily
      (fun i => quotientMatrix ((U.wedge (d i)).wedgeTerm φ ρ (Set.Ioi (∑ r, ρ.plus ((A i).increasingList r)))).span)
      *ᵥ y ≠ 0 := by
  have factors (i) :
      ∃ C : Matrix Unit _ E,
        C * quotientMatrix ((U.wedge (d i)).wedgeTerm φ ρ (Set.Ioi (∑ r, ρ.plus ((A i).increasingList r)))).span =
      of fun _ => compound (d i) (γ⁻¹).1 (A i) :=
    Matrix.exists_mul_eq_of_ker_le fun x hx => funext fun _ =>
      Eq.trans (by rw [← mat_colRep]; rfl) (mem_span_basisVec_iff.1
      ((U.span_wedgeTerm hγ (isUpperSet_Ioi _)).le ((ker_quotientMatrix _).le hx)) (A i) (lt_irrefl _))
  choose C hC using factors
  intro h0
  have := congrArg (fun z => (tensorMatrixOfFamily C *ᵥ z) fun _ => ()) h0
  simp only [mulVec_mulVec, tensorMatrixOfFamily_mul, hC, mulVec_zero] at this
  exact hA (by rwa [Rep.coords, mat_wordRep])

/-- … and it lies in the tensor product of the quotients of the weights `t_i` if the weight of `A` is least. -/
private theorem tensorMatrixOfFamily_quot_mulVec_mem
    (hA : ∀ B, (wordRep δ d).coords γ y B ≠ 0 → wtDot A.wt ρ.plus ≤ wtDot B.wt ρ.plus) :
    tensorMatrixOfFamily
      (fun i => quotientMatrix ((U.wedge (d i)).wedgeTerm φ ρ (Set.Ioi (∑ r, ρ.plus ((A i).increasingList r)))).span)
      *ᵥ y ∈
      Submodule.span E
        (tensorSpanOfFamily fun i => (U.wedgeQuot φ ρ (d i) (∑ r, ρ.plus ((A i).increasingList r))).carrierModule) := by
  rw [← mulVecLin_apply, ← Submodule.mem_comap]
  refine mem_of_basisVec_mem (B := (wordRep δ d).basis γ) fun B hB => ?_
  have split : basisVec ((wordRep δ d).basis γ) B = tensorOfFamily fun i => basisVec (wedgeBasis γ (d i)) (B i) := by
    simp only [basisVec_wedgeBasis]
    exact (congrArg (·.col B) (mat_wordRep γ.1)).trans
      (funext fun _ => Finset.prod_congr rfl fun i _ => (wedge_col γ.1 (B i) _).symm)
  rw [Submodule.mem_comap, mulVecLin_apply, split, tensorMatrixOfFamily_mulVec_tensorOfFamily]
  by_cases hlt : ∃ i, ∑ r, ρ.plus ((A i).increasingList r) < ∑ r, ρ.plus ((B i).increasingList r)
  · obtain ⟨i, hi⟩ := hlt
    exact Set.mem_of_eq_of_mem (funext fun a => prod_eq_zero (mem_univ i)
      (congrFun ((ker_quotientMatrix _).ge ((basisVec_mem (U := U) hγ (isUpperSet_Ioi _) _).2 hi) :) _)) (zero_mem _)
  · push Not at hlt
    have least := hA B hB
    rw [wtDot_wordWt, wtDot_wordWt] at least
    exact (span_tensorSpanOfFamily E _).ge
      (mem_multiSpan fun i => mulVec_basisVec_mem hγ ((sum_eq_sum_iff_of_le fun i _ => hlt i).1
      ((sum_le_sum fun i _ => hlt i).antisymm least) i (mem_univ i)).ge)

end

/-- Remark 25.19: the first inequality in the display. -/
theorem Refines.deg_le (hξ : ∀ k, DefinedOver φ (ξ.X k)) (h : U.Refines φ ξ s ρ) (hs : 0 ≤ s)
    (hν : ∀ i, ν.len i = 1 ∨ ν.len i = δ - 1 ∨ ν.len i = δ) {Y : (weylLattice ν U).Saturated}
    (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E} (hy : y ∈ Y.1) (h0 : y ≠ 0) :
    (weylLattice ν U).metric.degree Y.1 ≤ (tabRep ν).hmWeight (φ ∘ y) ρ - s * (tabRep ν).hmWeight (φ ∘ y) ξ := by
  obtain ⟨-, γ, -, hγ⟩ := U.exists_flagBasis h.defined
  have coords_ne (B) : (tabRep ν).coords (γ.map φ) (φ ∘ y) B ≠ 0 ↔ (tabRep ν).coords γ y B ≠ 0 := by
    rw [Rep.coords_map, Function.comp_apply, map_ne_zero]
  obtain ⟨A, hA, least⟩ := (tabRep ν).exists_minWt_eq (γ.map φ) ρ.plus ((atPlace_eq_zero φ).not.2 h0)
  let t (i) := ∑ r, ρ.plus ((A i).increasingList r)
  let Q (i) := quotientMatrix ((U.wedge (ν.len i)).wedgeTerm φ ρ (Set.Ioi (t i))).span
  let quotients := HermitianLattice.pi fun i => U.wedgeQuot φ ρ (ν.len i) (t i)
  have image_ne : tensorMatrixOfFamily Q *ᵥ y ≠ 0 := tensorMatrixOfFamily_mulVec_ne_zero hγ ((coords_ne A).1 hA)
  have image_mem : tensorMatrixOfFamily Q *ᵥ y ∈ quotients.span :=
    tensorMatrixOfFamily_quot_mulVec_mem hγ fun B hB => least.trans_le (Rep.minWt_le ((coords_ne B).2 hB))
  obtain ⟨𝔞, -, line_eq⟩ := exists_eq_idealLine ((weylLattice ν U).fg_of_le Y.2.le) hY (Submodule.subset_span hy) h0
  have le_word : Y.1 ≤ (U.word ν.len).carrierModule := Y.2.le.trans isSat_weylLattice.le
  choose W hW using fun i => exists_sat_wedgeQuot (U := U) hγ (ν.len i) (t i)
  have maps : Y.asLattice.MapsTo (tensorMatrixOfFamily Q) quotients := fun x hx => by
    have saturated := (isSat_pi W).mem _ (MapsTo.pi (M := fun i => U.wedge (ν.len i)) (A := Q)
      (fun i x hx => mem_imageUnder.2 ⟨x, hx, rfl⟩) x (le_word hx))
    simp only [hW] at saturated
    obtain ⟨a, -, rfl⟩ := mem_idealLine.1 (line_eq.le hx)
    exact saturated (mulVec_smul (tensorMatrixOfFamily Q) a y ▸ Submodule.smul_mem _ a image_mem)
  have inj (x) (hx : x ∈ Y.asLattice.carrierModule) (zero : tensorMatrixOfFamily Q *ᵥ x = 0) : x = 0 := by
    obtain ⟨a, -, rfl⟩ := mem_idealLine.1 (line_eq.le hx)
    rw [mulVec_smul] at zero
    rw [(smul_eq_zero.1 zero).resolve_right image_ne, zero_smul]
  have contracts : Y.asLattice.OpLe (tensorMatrixOfFamily Q) quotients.metric fun _ => ∏ _ : Fin ν.cols, 1 :=
    fun v x hx =>
    OpLe.pi (M := fun i => U.wedge (ν.len i)) (c := fun _ _ => 1) (fun _ _ => zero_le_one)
      (fun i v x _ => (Metric.normOver_pushForward_le _ (quotientMatrix_surjective _) v x).trans_eq (one_mul _).symm)
      v x (spanAt_mono le_word v hx)
  have project : Y.asLattice.absDeg 1 ≤ quotients.absDeg 1 := by
    simpa using absDeg_le_of_mapsTo (g := 1) maps inj (by simp) contracts
  have gaudron_remond : quotients.absDeg 1 ≤ (∑ i, (t i - s * ∑ r, ξ.plus ((A i).increasingList r)) : ℝ) := by
    choose e B isometry slopes using fun i => h.exists_factors hξ (hν i) (A i)
    refine (absDeg_pi_le_of_sqAt_eq (fun _ => one_pos) (fun i x hx => (isometry i).imageUnder_eq.le ⟨x, hx, rfl⟩)
      fun i v x hx => ((isometry i).squaredNormAt_eq v x hx).trans (one_mul _).symm).trans_eq ?_
    simp only [slopes, coe_sum_ereal, Real.log_one, zero_div, EReal.coe_zero, sum_const_zero, add_zero, t]
  calc (weylLattice ν U).metric.degree Y.1 ≤ ∑ i, (t i - s * ∑ r, ξ.plus ((A i).increasingList r)) :=
        EReal.coe_le_coe_iff.1 ((deg_le_absDeg_self (M := Y.asLattice) le_rfl hY).trans (project.trans gaudron_remond))
    _ = wtDot A.wt ρ.plus - s * wtDot A.wt ξ.plus := by rw [sum_sub_distrib, ← mul_sum, wtDot_wordWt, wtDot_wordWt]
    _ ≤ _ := by
      rw [hγ.compatible.hmWeight_wordRep, (h.sorted hξ hγ).compatible.hmWeight_wordRep, hγ.coord_eq,
        (h.sorted hξ hγ).coord_eq]
      exact sub_le_sub least.le (mul_le_mul_of_nonneg_left (Rep.minWt_le hA) hs)

/-- PAPER. Remark 25.19: the display, for column lengths in `{1, δ - 1, δ}`. -/
theorem Refines.display {U : HermitianLattice E (Fin δ) ℂ} [U.Full] (hν : ν ≠ 0)
    (hc : ∀ i, ν.len i = 1 ∨ ν.len i = δ - 1 ∨ ν.len i = δ) {Y : (weylLattice ν U).Saturated}
    (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E} (hy : y ∈ Y.1) (h0 : y ≠ 0) (hξ : ξ.Optimal (φ ∘ y))
    (h : U.Refines φ ξ s ρ) (hs : 0 ≤ s) :
    (weylLattice ν U).metric.degree Y.1 ≤ (tabRep ν).hmWeight (φ ∘ y) ρ - s * (tabRep ν).hmWeight (φ ∘ y) ξ ∧
      (tabRep ν).hmWeight (φ ∘ y) ρ - s * (tabRep ν).hmWeight (φ ∘ y) ξ ≤ ξ.inner ρ - s * ξ.norm ^ 2 ∧
      ξ.inner ρ - s * ξ.norm ^ 2 = ∑ k ∈ range ξ.len, ξ.x (k + 1) * (U.flagQuot φ ξ k).deg :=
  have defined := (lines hν φ hY hy h0 hξ).1
  ⟨h.deg_le defined hs hc hY hy h0, hξ.self ▸ sub_le_sub_right (hξ.le ρ) _, h.inner_sub defined⟩

/-- PAPER. Remark 25.19, second paragraph: for the shapes whose column lengths lie in `{1, δ - 1, δ}` the first bound of
(25.1) holds without the term `(log 𝖽(ν)) / 2`. -/
theorem lines_of_len {U : HermitianLattice E (Fin δ) ℂ} [U.Full] (hν : ν ≠ 0)
    (hc : ∀ i, ν.len i = 1 ∨ ν.len i = δ - 1 ∨ ν.len i = δ) (φ : E →+* ℂ) {Y : (weylLattice ν U).Saturated}
    (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E} (hy : y ∈ Y.1) (h0 : y ≠ 0)
    (hξ : ξ.Optimal (φ ∘ y)) : (weylLattice ν U).metric.degree Y.1 ≤ U.flagSum φ ξ := by
  obtain ⟨s, ⟨ρ, h, -⟩, hs⟩ := ((eventually_existsUnique_refines (U := U) (lines hν φ hY hy h0 hξ).1).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨deg_le, weight_le, inner_eq⟩ := h.display hν hc hY hy h0 hξ hs
  exact deg_le.trans (weight_le.trans_eq (inner_eq.trans (sum_deg_flagQuot ξ)))

/-- PAPER. Remark 25.19, second paragraph: all shapes if `δ ≤ 3`. -/
theorem lines_of_le_three {U : HermitianLattice E (Fin δ) ℂ} [U.Full] (hδ : δ ≤ 3) (hν : ν ≠ 0) (φ : E →+* ℂ)
    {Y : (weylLattice ν U).Saturated} (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E} (hy : y ∈ Y.1) (h0 : y ≠ 0)
    (hξ : ξ.Optimal (φ ∘ y)) :
    (weylLattice ν U).metric.degree Y.1 ≤ U.flagSum φ ξ :=
  lines_of_len hν (fun i => by have := ν.len_pos i; have := ν.len_le i; omega) φ hY hy h0 hξ

/-- PAPER. Remark 25.19, second paragraph, for lattices with real metrics over a totally real field. -/
theorem lines_of_len_real [IsTotallyReal E] {U : HermitianLattice E (Fin δ)} [U.Full] (hν : ν ≠ 0)
    (hc : ∀ i, ν.len i = 1 ∨ ν.len i = δ - 1 ∨ ν.len i = δ) (φ : E →+* ℂ) {Y : (weylLattice ν U).Saturated}
    (hY : QL.moduleRank Y.1 = 1) {y : Tab ν → E} (hy : y ∈ Y.1) (h0 : y ≠ 0) (hξ : ξ.Optimal (φ ∘ y)) :
    (weylLattice ν U).metric.degree Y.1 ≤ U.flagSum φ ξ := by
  have complex : (weylLattice ν U.complexify).metric.degree Y.1 ≤ U.complexify.flagSum φ ξ := lines_of_len
    (U := U.complexify) hν hc φ
    (Y := ⟨Y.1, U.herm_weylLattice ν ▸ (weylLattice ν U).isSat_complexify.2 Y.2⟩) hY hy h0 hξ
  rw [← U.herm_weylLattice] at complex
  refine ((weylLattice ν U).metric.deg_complexify (fg_of_le _ Y.2.le)).ge.trans (complex.trans_eq ?_)
  exact sum_congr rfl fun k _ => congrArg _ (U.metric.deg_complexify (U.fg_of_le (U.flagTerm φ ξ k).2.le))

end QL.HermitianLattice
