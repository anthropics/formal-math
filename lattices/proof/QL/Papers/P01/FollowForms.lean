/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Follow
public import QL.Papers.P01.Majorized
public import QL.P01.Descent.Rule

/-! # Forms, tests and normalizations of the constructions in the words of the library -/

public section

namespace QL.P01

open NumberField Module Matrix Real Shape

variable {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {x : WrittenLattice (2 ^ k) δ} {ν : Shape δ}

variable (U x) in
/-- The data `U` of the library belong to the encoding `x`. -/
structure Codes : Prop where
  given : IsEncodingOf (thetaBasis k) x U.lat
  string : enc U = enc x
  rows : ∀ H, U.rows H = H.map (rowVector (thetaBasis k) x)

theorem IsEncodingOf.exists_codes {M : HermitianLattice (EN k) (Fin δ)} (h : IsEncodingOf (thetaBasis k) x M) :
    ∃ U : LatData (EN k) (Fin δ), U.lat = M ∧ Codes U x :=
  have ⟨U, same, string, rows⟩ := h.exists_data
  ⟨U, same, same ▸ h, string, rows⟩

private theorem eq_of_over {ι : Type} {h : Metric (EN k) ι} {T T'} (first : h.Over T) (second : h.Over T') : T = T' :=
  have ⟨v⟩ : Nonempty (Place (EN k)) := inferInstance
  Matrix.map_injective v.injective ((first v).symm.trans (second v))

theorem exists_codes (U : LatData (EN k) (Fin δ)) : ∃ x, Codes U x := by
  obtain ⟨x, given⟩ := exists_isEncodingOf U
  obtain ⟨U', same, codes⟩ := given.exists_codes
  have points (𝔞 : Fin δ → FractionalIdealOf (EN k)) (i y) : Pi.single i y ∈ directSumOfIdeals 𝔞 ↔ y ∈ 𝔞 i :=
    mem_directSumOfIdeals.trans ⟨fun all => by simpa using all i, fun hy j => by
      obtain rfl | ne := eq_or_ne j i
      exacts [by simpa using hy, by simpa [ne] using (𝔞 j).zero_mem]⟩
  have ideals : U'.ideal = U.ideal := funext fun i => FractionalIdeal.ext fun y => (points ..).symm.trans
    ((SetLike.ext_iff.1 (congrArg HermitianLattice.carrierModule same) _).trans (points ..))
  have metric : U'.T = U.T := eq_of_over (same ▸ U'.over) U.over
  obtain ⟨_, _, _, _⟩ := U'
  cases ideals
  cases metric
  exact ⟨x, codes⟩

theorem Codes.gram (h : Codes U x) : x.2.map (thetaBasis k).equivFun.symm = U.T := eq_of_over h.given.2.2 U.over

/-- The HNF basis of a saturated submodule is the one that the library writes. -/
theorem Codes.written_iff (h : Codes U x) {S : Submodule (EN k) (Fin δ → EN k)} {H} :
    IsHNFBasis (thetaBasis k) x U.lat H ∧ submoduleOfRows (thetaBasis k) x U.lat H = U.lat.saturatedCut S ↔
      H = U.written S := by
  refine ⟨?_, fun e => e ▸ ⟨isHNFBasis_written h.rows S, spelled_written h.rows S⟩⟩
  rintro ⟨⟨⟨r, A, hermite, listed⟩, basis⟩, same⟩
  have card : δ * 2 ^ k = Enumeration.card U.ZIdx := by
    rw [← Fintype.card_fin (Enumeration.card _), Fintype.card_congr (Enumeration.equiv _), Fintype.card_sigma]
    exact ((Finset.sum_congr rfl fun i _ => (Fintype.card_fin _).trans (zrk_ideal_eq (U.ne i))).trans (by simp)).symm
  rw [Generate] at basis
  rw [submoduleOfRows, ← h.rows] at basis same
  have read : U.read H = S := by
    rw [← HermitianLattice.span_saturatedCut (U := U.lat) S, ← same, HermitianLattice.span_saturatedCut, LatData.read]
  exact read ▸ (written_read card hermite listed basis).symm

theorem near_iff {a : ℚ} {B : ℝ} : IsPowerOfTwoNear a B ↔ Near a B :=
  ⟨fun ⟨⟨i, e⟩, le, le_four⟩ => ⟨⟨i, by simp [e]⟩, le, le_four⟩, fun ⟨⟨i, e⟩, le, le_four⟩ =>
    ⟨⟨i, Rat.cast_injective (α := ℝ) (by simpa using e)⟩, le, le_four⟩⟩

theorem isPow2_iff {a : ℚ} : (∃ i : ℤ, a = 2 ^ i) ↔ IsPow2 a :=
  exists_congr fun _ => ⟨fun e => by simp [e], fun e => Rat.cast_injective (α := ℝ) (by simpa using e)⟩

theorem majorized_iff {c : MForm (EN k) (SST ν)} :
    IsMajorized (thetaBasis k) U.lat (writeForm (ν := ν) (thetaBasis k) c) ↔ (U.weylN ν).IsMajorized c :=
  (isMajorized_iff U (writeTriple c)).trans (by rw [read_writeTriple])

/-- The instances on the two sides may differ. -/
private theorem form_congr {ι F : Type} [Field F] (a b : Fintype ι) (y : ι → F) (T : Matrix ι ι F) (z : ι → F) :
    (letI := a; y ⬝ᵥ T *ᵥ z) = (letI := b; y ⬝ᵥ T *ᵥ z) := by
  cases Subsingleton.elim a b
  rfl

theorem isRestriction_iff {H : Matrix (Fin δ) (Fin δ) (EN k)} {T : Matrix (SST ν) (SST ν) (EN k)} :
    IsRestriction ν H T ↔ T = ssForm ν H := by
  have values (y z : SST ν → EN k) : y ⬝ᵥ ssForm ν H *ᵥ z = (yM ν _ *ᵥ y) ⬝ᵥ wordMat ν.len H *ᵥ yM ν _ *ᵥ z :=
    form_pull ..
  refine ⟨fun h => Matrix.ext fun Q Q' => ?_, ?_⟩
  · have same (y z : SST ν → EN k) : y ⬝ᵥ T *ᵥ z = y ⬝ᵥ ssForm ν H *ᵥ z := by
      refine .trans ?_ ((h _ (yMat_mulVec_mem y) _ (yMat_mulVec_mem z)).trans (values ..).symm)
      exact (congrArg₂ (· ⬝ᵥ T *ᵥ ·) (funext (yMat_mulVec_apply y)) (funext (yMat_mulVec_apply z))).symm.trans
        (form_congr ..)
    have entry := same (Pi.single Q 1) (Pi.single Q' 1)
    rwa [mulVec_single_one, mulVec_single_one, single_one_dotProduct, single_one_dotProduct] at entry
  · rintro rfl y hy z hz
    refine (form_congr ..).trans ((values ..).trans ?_)
    exact congrArg₂ (· ⬝ᵥ wordMat ν.len H *ᵥ ·) (yMat_mulVec_coord hy) (yMat_mulVec_coord hz)

theorem Codes.isWeylEncoding_iff (h : Codes U x) {S : HermitianLattice (EN k) (SST ν)} {T} :
    IsWeylEncoding (ν := ν) (thetaBasis k) x U.lat S T ↔ S = (U.weylN ν).toHermitianLattice ∧ T = ssForm ν U.T := by
  have points z : z ∈ (U.weylN ν).carrierModule ↔
      ∃ y ∈ (weylLattice ν U.lat).carrierModule, semistandard (ν := ν) y = z := by
    refine (SetLike.ext_iff.1 (congrArg HermitianLattice.carrierModule (U.lat_weyl ν)) z).trans
      ⟨fun mem => ⟨_, mem, funext (yMat_mulVec_apply _)⟩, ?_⟩
    rintro ⟨y, mem, rfl⟩
    exact (yMat_mulVec_coord ((isWeyl ν U.lat).mod ▸ mem).2).symm.subst (motive := (· ∈ _)) mem
  unfold IsWeylEncoding
  rw [h.gram]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨L, weyl, members⟩, restricted, over⟩
    obtain rfl := isRestriction_iff.1 restricted
    obtain rfl := isWeyl_iff.1 ((isWeylModule_iff (L := L)).1 weyl)
    exact ⟨HermitianLattice.ext (Submodule.ext fun z => (members z).trans (points z).symm)
      (Metric.ext (funext fun v => (over v).trans ((U.weylN ν).over v).symm)), rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨_, isWeylModule_iff.2 (isWeyl ν _), points⟩, isRestriction_iff.2 rfl, (U.weylN ν).over⟩

/-- The instances on the two sides may differ. -/
theorem normalize_eq {ι : Type} {a' : Fintype ι} {b' : DecidableEq ι} {a : Fintype ι} {b : DecidableEq ι} (T c s) :
    @normalize _ _ _ _ (thetaBasis k) ι a' b' T c s = @MForm.normalize k ι a b c T s := by
  cases Subsingleton.elim a' a
  cases Subsingleton.elim b' b
  simp only [normalize, funext (thetaBasis_apply k), Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem normalization_eq {ι : Type} {a' : Fintype ι} {b' : DecidableEq ι} {a : Fintype ι} {b : DecidableEq ι} (T c) :
    @normalization _ _ _ _ (thetaBasis k) ι a' b' T c = @MForm.normalization k ι a b c T := normalize_eq ..

theorem Codes.isNormalized_iff (h : Codes U x) {c : MForm (EN k) (SST ν)} :
    IsNormalized (ν := ν) (thetaBasis k) x U.lat c ↔ Normalized (U.weylN ν) c := by
  unfold IsNormalized
  rw [normalized_iff, h.gram]
  refine ⟨?_, fun ⟨c₀, majorized, pow, le, e⟩ => ⟨_, c₀, isRestriction_iff.2 rfl, majorized_iff.2 majorized,
    isPow2_iff.2 pow, le, e.trans (normalize_eq ..).symm⟩⟩
  rintro ⟨T, c₀, restricted, majorized, pow, le, e⟩
  obtain rfl := isRestriction_iff.1 restricted
  exact ⟨c₀, majorized_iff.1 majorized, isPow2_iff.1 pow, le, e.trans (normalize_eq ..)⟩

theorem isProduct_iff {l : List (Σ μ : Shape δ, MForm (EN k) (SST μ))} {c : MForm (EN k) (SST ν)} :
    IsProduct (ν := ν) (l.map fun f => ⟨f.1, f.2⟩) c ↔ Weyl.IsProduct l c := by
  have both : IsProduct (ν := ν) (l.map fun f => ⟨f.1, f.2⟩) c ↔ (∀ γ γ',
      ssVal ν γ ⬝ᵥ c.φ *ᵥ ssVal ν γ' = (l.map fun y => ssVal y.1 γ ⬝ᵥ y.2.φ *ᵥ ssVal y.1 γ').prod ∧
      ssVal ν γ ⬝ᵥ c.G *ᵥ ssVal ν γ' = (l.map fun y => ssVal y.1 γ ⬝ᵥ y.2.G *ᵥ ssVal y.1 γ').prod) ∧
        c.s = (l.map (·.2.s)).prod := by
    simp only [IsProduct, List.map_map]
    refine and_congr_left' (forall₂_congr fun γ γ' => and_congr ?_ ?_)
    all_goals exact Eq.congr (form_congr ..) (congrArg _ (List.map_congr_left fun _ _ => form_congr ..))
  exact both.trans ⟨fun h => ⟨fun _ _ => (h.1 ..).1, fun _ _ => (h.1 ..).2, h.2⟩,
    fun h => ⟨fun _ _ => ⟨h.φ .., h.G ..⟩, h.s⟩⟩

end QL.P01
