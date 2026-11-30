/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Slopes
public import QL.Lattice.Hermitian.Degree.Laws
import QL.P01.MaxSlope.Main
import QL.P01.MaxSlope.Exist
import QL.P01.Lemmas.Rational
import QL.Lattice.Hermitian.Filtration.Dual

/-! # The trusted statements on slopes of Hermitian lattices, as instances of the labeled theorems -/

public section

namespace QL.HermitianLattice

open Matrix Shape

section
variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] [Fintype ι] [DecidableEq ι]
  (M : HermitianLattice E ι 𝕜) {t : ℝ}

private theorem isGe_iff {W : M.Saturated} : M.IsGe t W ↔ W = M.ge t := (M.eq_ge_iff W).symm

private theorem exists_isGe_iff {W : M.Saturated} : (∃ t, M.IsGe t W) ↔ M.IsTerm W := exists_congr fun _ => M.isGe_iff

/-- Proof of 10.7 (c): the identity, with `c = t - t'`. -/
private theorem ge_le_ge {t' : ℝ} (le : t' ≤ t) : M.ge t ≤ M.ge t' := fun x hx => by
  have image := M.imageUnder_ge_le (A := 1) (u := fun _ => 1) (c := t - t') (fun x hx => (one_mulVec x).symm ▸ hx)
    (fun _ => one_pos) ((M.opLe_iff fun _ => zero_le_one).2 fun v x _ => by rw [one_mulVec, one_pow, one_mul])
    (by simpa) t ⟨x, hx, one_mulVec x⟩
  rwa [sub_sub_cancel] at image

private theorem isSlopeStep (t : ℝ) : M.IsSlopeStep t (M.ge t) where
  unique _ := M.isGe_iff
  contains _ := M.le_ge
  contained _ := M.ge_le
  largest := ⟨⟨(M.ge t).2.le, fun _ le => M.deg_sub_le_ge le t⟩,
    fun _ h => M.le_ge_of_deg_sub_eq h.1 (h.2 _ (M.ge t).2.le)⟩
  maps _ _ _ M' _ _ _ maps norm_le h := M'.isGe_iff.1 h ▸ M.imageUnder_ge_le_operatorNorm maps norm_le t
  antitone _ le _ h := M.isGe_iff.1 h ▸ M.ge_le_ge le
  isometry _ h := M.imageUnder_ge_eq h.imageUnder_eq h.squaredNormAt_eq t

omit [DecidableEq ι] [AllPlaces E 𝕜] in
private theorem isDualInCoords : M.IsDualInCoords M.coords.dual :=
  ⟨M.coords, M.isometric_coords, inferInstance, rfl, rfl⟩

private theorem isSlopeChain_iff {Y : ℕ → M.Saturated} {p : ℕ} :
    M.IsSlopeChain Y p ↔ p = M.degree.len ∧ ∀ i ≤ p, Y i = M.degree.term i :=
  ⟨fun h => M.eq_term_iff.2 ⟨h.toIsFlag, h.semistable, h.falls⟩,
    fun h => let ⟨flag, semistable, falls⟩ := M.eq_term_iff.1 h; ⟨flag, semistable, falls⟩⟩

private theorem isTheChain : M.IsTheChain M.degree.term M.degree.len fun i => M.degree.muTerm (i + 1) where
  toIsSlopeChain := M.isSlopeChain_iff.2 ⟨rfl, fun _ _ => rfl⟩
  members W := M.exists_isGe_iff.trans (M.isFlag_term.2 W)
  slopes i := (M.mu_subquotient (M.degree.term_mono i.le_succ)).symm
  roles _ hi := let ⟨_, _, quot, sub, dual⟩ := M.roles hi; ⟨quot, sub, _, _, isDualInCoords _, dual⟩
  steps t i hi := by
    rw [isGe_iff, eq_comm, M.degree.ge_eq_term_iff hi]
    cases i <;> simp
  dual := by
    obtain ⟨len_eq, term_eq⟩ := M.term_dual_coords
    refine ⟨_, M.coords, M.coords.dual, _, M.coords.dual.degree.term, M.isIsometryOnto_coords,
      ⟨inferInstance, rfl, rfl⟩, fun i hi u hu => (term_eq i hi u).trans (and_iff_right hu), fun W => ?_,
      fun i hi => ⟨_, _, isDualInCoords _, M.isometric_subquotient_term_dual_coords hi⟩⟩
    rw [exists_isGe_iff, ← len_eq]
    exact M.coords.dual.isFlag_term.2 W
  quotients a b hab hb V := by
    obtain ⟨len_eq, term_eq⟩ := M.term_subquotient hab hb
    rw [exists_isGe_iff, (isFlag_term _).2, len_eq]
    refine ⟨fun ⟨l, hl, e⟩ => ⟨a + l, Finset.mem_Icc.2 (by omega), e ▸ term_eq l (by omega)⟩, fun ⟨i, hi, e⟩ => ?_⟩
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.1 hi).1
    have le := (Finset.mem_Icc.1 hi).2
    exact ⟨l, by omega, Sat.ext (e.trans (term_eq l le).symm)⟩
  unique _ _ h := let ⟨len_eq, term_eq⟩ := M.isSlopeChain_iff.1 h; ⟨len_eq, fun i hi => term_eq i (len_eq ▸ hi)⟩
  vertices := by
    rw [M.upperVertices_plot, M.degree.upperVertices_range]
    refine Set.ext fun p => ⟨fun ⟨W, term, e⟩ => ?_, fun ⟨i, _, e⟩ => ⟨_, M.degree.isTerm_term i, e⟩⟩
    obtain ⟨i, hi, rfl⟩ := (M.isFlag_term.2 W).1 term
    exact ⟨i, hi, e⟩
  of_vertex W i _ same := by
    have term := M.degree.isTerm_term i
    have vertex : M.plotPoint W ∈ upperVertices (Set.range M.degree.pointR) :=
      Set.mem_of_eq_of_mem same (M.degree.isTerm_iff_mem_upperVertices.1 term)
    exact (M.degree.isTerm_iff_mem_upperVertices.2 vertex).eq_of_rk_eq term
      (Nat.cast_injective (R := ℝ) (Prod.mk.inj same).1)

end

/-- PAPER. Lemma 10.5 (Additivity). -/
theorem additivity (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] : Additivity E 𝕜 :=
  fun _ M W => ⟨M.rk_eq_add_quotient W, M.deg_eq_add_quotient W⟩

/-- PAPER. Theorem 10.7. -/
theorem slopeFiltration (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] : SlopeFiltration E 𝕜 :=
  fun _ M => ⟨fun t => ⟨_, M.isSlopeStep t⟩, fun _ _ => M.muMax_le_of_isFlag⟩

/-- PAPER. Corollary 10.8. -/
theorem canonicalFiltration (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] :
    CanonicalFiltration E 𝕜 := fun _ M => ⟨_, _, _, M.isTheChain⟩

/-- PAPER. Theorem 25.1 (a). -/
theorem maximalSlopes (E 𝕜 : Type) [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] : MaximalSlopes E 𝕜 :=
  fun _ U ν _ _ hν hW => ⟨_, isWeyl ν U, by simpa only [eval_eq] using! duality_slopes hν hW⟩

/-- Corollary 15.14, Theorem 25.1 (b) and Corollary 25.17. -/
theorem integralForms : IntegralForms where
  sound _ _ _ _ _ _ φ _ h _ hg := (Certificate.of_isCertificate h).sound hg
  duality _ _ U ν _ _ hν hW :=
    have ⟨t, bounds⟩ := duality_forms hν hW
    ⟨_, t, isWeyl ν U, by simpa only [eval_eq] using! bounds⟩
  certificates _ _ _ _ _ _ _ hδ := exists_isCertificate hδ

end QL.HermitianLattice
