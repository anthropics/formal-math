/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Product.Wedge
public import QL.Lattice.Hermitian.Constructions
import QL.Lattice.Hermitian.Module.Adapted
import QL.LinAlg.Tensor.Exterior
import QL.NumberField.Ideal.Basic
import QL.NumberField.Place.Above
import QL.LinAlg.Matrix.Select

/-! # The degree through the top exterior power (P01 Definition 10.4, (10.2)) -/

public section

namespace QL

open NumberField Module Matrix FractionalIdeal
open scoped ComplexOrder nonZeroDivisors

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  {g r : ℕ}

/-- The number `-(1/N) log Nm(𝔞) - mean_v log |e|_v` of P01 Definition 10.4. -/
@[expose] noncomputable def Metric.pairDeg (h : Metric E ι 𝕜) (𝔞 : FractionalIdealOf E) (e : ι → E) : ℝ :=
  -Real.log (absNorm 𝔞) / finrank ℚ E - mean fun v => Real.log (h.normAt v e)

/-- After P01 Definition 10.4: by the product formula the number does not depend on the choice of `(𝔞, e)`. -/
theorem Metric.pairDeg_congr (h : Metric E ι 𝕜) {𝔞 𝔞' : FractionalIdealOf E} {e e' : ι → E} (h' : 𝔞' ≠ 0) (he : e ≠ 0)
    (he' : e' ≠ 0) (H : idealLine 𝔞 e = idealLine 𝔞' e') : h.pairDeg 𝔞 e = h.pairDeg 𝔞' e' := by
  obtain ⟨c, rfl, rfl⟩ := exists_smul_eq_of_idealLine_eq h' he H
  have hc : c ≠ 0 := left_ne_zero_of_smul he'
  have log_smul v : Real.log (h.normAt v (c • e)) = Real.log ‖v c‖ + Real.log (h.normAt v e) := by
    rw [h.normAt_smul, Real.log_mul (by simpa) (h.normAt_pos v he).ne']
  simp only [pairDeg, log_smul, mean_add, mean_log_abs hc]
  rw [map_mul, Rat.cast_mul, Real.log_mul (absNorm_pos (spanSingleton_ne_zero_iff.2 hc)).ne' (absNorm_pos h').ne',
    absNorm_span_singleton, Rat.cast_abs]
  ring

namespace HermitianLattice

variable (M : HermitianLattice E ι 𝕜)

/-- `M = 𝔞 e` with a nonzero vector `e` and a nonzero fractional ideal `𝔞`. -/
structure IsPair (𝔞 : FractionalIdealOf E) (e : ι → E) : Prop where
  ne : 𝔞 ≠ 0
  ne' : e ≠ 0
  eq : M.carrierModule = idealLine 𝔞 e

omit [Fintype ι] [AllPlaces E 𝕜] in
/-- P01 Definition 10.4: a lattice of rank one is of the form `𝔞 e`. -/
theorem exists_isPair (h1 : M.rank = 1) : ∃ 𝔞 e, M.IsPair 𝔞 e := by
  obtain ⟨x, hx, h0⟩ :=
    (Submodule.ne_bot_iff _).1 fun h : M.carrierModule = ⊥ => by simp [HermitianLattice.rank, h] at h1
  obtain ⟨𝔞, h, e⟩ := exists_eq_idealLine M.finitelyGenerated h1 (Submodule.subset_span hx) h0
  exact ⟨𝔞, x, h, h0, e⟩

open Classical in
/-- P01 Definition 10.4: the degree of a lattice `𝔞 e` of rank one. -/
@[expose] noncomputable def degOne : ℝ :=
  if H : ∃ p : FractionalIdealOf E × (ι → E), M.IsPair p.1 p.2 then M.metric.pairDeg H.choose.1 H.choose.2 else 0

variable {M} in
theorem IsPair.degOne_eq {𝔞 : FractionalIdealOf E} {e : ι → E} (p : M.IsPair 𝔞 e) :
    M.degOne = M.metric.pairDeg 𝔞 e := by
  have H : ∃ p : FractionalIdealOf E × (ι → E), M.IsPair p.1 p.2 := ⟨(𝔞, e), p⟩
  rw [degOne, dite_eq_left H]
  exact M.metric.pairDeg_congr p.ne H.choose_spec.ne' p.ne' (H.choose_spec.eq.symm.trans p.eq)

/-- `∧^g M` for any finite set of coordinates, which are numbered once and for all. -/
@[expose] noncomputable def power (g : ℕ) : HermitianLattice E (IndexSubset (Fintype.card ι) g) 𝕜 :=
  (M.reindex (Fintype.equivFin ι)).wedge g

/-- P01 Definition 10.4: `deg M = deg ∧^r M` for `r = rk M ≥ 1`, and `deg 0 = 0`. It is the number `M.deg`
(`degTop_eq_deg`). -/
@[expose] noncomputable def degTop : ℝ := if M.rank = 0 then 0 else (M.power M.rank).degOne

end HermitianLattice

section
omit [NumberField E] [AllPlaces E 𝕜]

/-- `x_1 ∧ … ∧ x_g` in the coordinates of `HermitianLattice.power`. -/
@[expose] noncomputable def powerVec (x : Fin g → ι → E) : IndexSubset (Fintype.card ι) g → E :=
  wedge fun s => x s ∘ (Fintype.equivFin ι).symm

/-- `∧^g A` in the coordinates of `HermitianLattice.power`. -/
@[expose] noncomputable def powerMat (g : ℕ) (A : Matrix κ ι E) :
    Matrix (IndexSubset (Fintype.card κ) g) (IndexSubset (Fintype.card ι) g) E :=
  compound g (A.reindex (Fintype.equivFin κ) (Fintype.equivFin ι))

theorem powerMat_mulVec (A : Matrix κ ι E) (x : Fin g → ι → E) :
    powerMat g A *ᵥ powerVec x = powerVec fun s => A *ᵥ x s := by
  rw [powerMat, powerVec, compound_mulVec_wedge, powerVec]
  congr 1
  ext s i
  simp [submatrix_mulVec_equiv, Function.comp_assoc]

/-- `|x_1 ∧ … ∧ x_g|_v² = det (h_v(x_i, x_l))`. -/
theorem squaredNormAt_powerVec (M : HermitianLattice E ι 𝕜) (v : Place E 𝕜) (x : Fin g → ι → E) :
    (M.power g).metric.squaredNormAt v (powerVec x) = M.metric.gramDeterminant v x := by
  rw [Metric.gramDeterminant_eq]
  refine (congrArg RCLike.re ((M.metric.reindex (Fintype.equivFin ι)).bilinearAt_wedge v _ _)).trans ?_
  refine congrArg (fun A : Matrix _ _ 𝕜 => RCLike.re A.det) (Matrix.ext fun i l => ?_)
  simp only [Metric.gramOf, of_apply, Metric.bilinearAt, Metric.form_eq, Metric.reindex, reindex_apply,
    submatrix_mulVec_equiv]
  rw [← comp_equiv_dotProduct_comp_equiv (e := (Fintype.equivFin ι).symm) (star (atPlace v (x l)))]
  congr 3
  ext
  simp

/-- `∧^g f(M) = (∧^g f)(∧^g M)`. -/
theorem carrierModule_power_imageUnder {M : HermitianLattice E ι 𝕜} {M' : HermitianLattice E κ 𝕜} {A : Matrix κ ι E}
    (hm : M'.carrierModule = imageUnder A M.carrierModule) (g : ℕ) :
    (M'.power g).carrierModule = imageUnder (powerMat g A) (M.power g).carrierModule := by
  classical
  change exteriorPowerModule g (M'.reindex _).carrierModule =
    imageUnder _ (exteriorPowerModule g (M.reindex _).carrierModule)
  rw [powerMat, ← exteriorPowerModule_imageUnder, ← M.imageUnder_reindex, ← M'.imageUnder_reindex, hm,
    imageUnder_imageUnder, imageUnder_imageUnder]
  congr 2
  refine Matrix.ext_iff_mulVec.2 fun x => ?_
  simp only [← mulVec_mulVec, submatrix_one_mulVec, reindex_apply, submatrix_mulVec_equiv]
  simp [Function.comp_assoc]

theorem carrierModule_power_mono {M M' : HermitianLattice E ι 𝕜} (h : M.carrierModule ≤ M'.carrierModule) (g : ℕ) :
    (M.power g).carrierModule ≤ (M'.power g).carrierModule :=
  exteriorPowerModule_mono (Submodule.map_mono h)

theorem powerVec_vecMul (T : Matrix (Fin r) (Fin r) E) (e : Fin r → ι → E) :
    powerVec (fun s => T s ᵥ* of e) = T.det • powerVec e :=
  wedge_mul T (of fun s => e s ∘ (Fintype.equivFin ι).symm)

end

namespace HermitianLattice

variable {M : HermitianLattice E ι 𝕜}

omit [AllPlaces E 𝕜] in
/-- Before P01 (10.2): `∧^r M = (∏ 𝔞_i) e_1 ∧ … ∧ e_r` for a pseudo-basis `(𝔞_i, e_i)`. -/
theorem isPair_power {𝔞 : Fin r → FractionalIdealOf E} {e : Fin r → ι → E} (b : IsPseudoBasis M.carrierModule 𝔞 e) :
    (M.power r).IsPair (∏ i, 𝔞 i) (powerVec e) := by
  classical
  have b' := (b.imageUnder (A := (1 : Matrix ι ι E).submatrix (Fintype.equivFin ι).symm id) (by
    simp only [submatrix_one_mulVec]
    exact b.indep.map' (LinearEquiv.funCongrLeft E E (Fintype.equivFin ι).symm).toLinearMap
      (LinearEquiv.ker _))).wedge r
  have unique (S : IndexSubset r r) : S = head le_rfl := Subtype.ext ((Finset.eq_univ_of_card _ (by simp)).trans
    (Finset.eq_univ_of_card _ (by simp)).symm)
  have head_eq : (head (le_refl r)).1 = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  have wedge_eq : (QL.wedge fun s => e ((head (le_refl r)).increasingList s) ∘ (Fintype.equivFin ι).symm) =
      powerVec e := by
    rw [increasingList_head]; rfl
  let : Unique (IndexSubset r r) := ⟨⟨head le_rfl⟩, unique⟩
  simp only [imageUnder_reindex, submatrix_one_mulVec] at b'
  exact ⟨Finset.prod_ne_zero_iff.2 fun i _ => b.ne i, wedge_eq ▸ b'.indep.ne_zero (head le_rfl),
    b'.eq.trans ((iSup_unique ..).trans (by rw [← wedge_eq, ← head_eq]; rfl))⟩

omit [AllPlaces E 𝕜] in
/-- `∧^r M` has rank one for `r = rk M`. -/
theorem exists_isPair_power (hr : M.rank = r) : ∃ 𝔞 w, (M.power r).IsPair 𝔞 w :=
  have ⟨_, _, b⟩ : ∃ (𝔞 : Fin r → FractionalIdealOf E) (e : Fin r → ι → E), IsPseudoBasis M.carrierModule 𝔞 e :=
    hr ▸ exists_isPseudoBasis M.finitelyGenerated
  ⟨_, _, isPair_power b⟩

omit [AllPlaces E 𝕜] [Fintype ι] in
/-- Proof of P01 Lemma 10.10 (b): `ℓ = 𝔞 x` with a fractional ideal `𝔞 ⊇ 𝓞`. -/
theorem exists_isPair_line (M : HermitianLattice E ι 𝕜) {x : ι → E} (hx : x ∈ M.carrierModule) (h0 : x ≠ 0) :
    ∃ 𝔞, ((M.line x).asLattice).IsPair 𝔞 x ∧ 1 ≤ 𝔞 := by
  have hx' : x ∈ (M.line x).1 := ⟨hx, Submodule.mem_span_singleton_self x⟩
  obtain ⟨𝔞, h, e⟩ := exists_eq_idealLine (M.fg_of_le (M.line x).2.le)
    (M.rk_line (Submodule.subset_span hx) h0) (Submodule.subset_span hx') h0
  refine ⟨𝔞, ⟨h, h0, e⟩, le_of_idealLine_le h0 (le_trans ?_ e.le)⟩
  rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩
  exact Submodule.smul_mem _ a hx'

private theorem degOne_power {𝔞 : Fin r → FractionalIdealOf E} {e : Fin r → ι → E}
    (b : IsPseudoBasis M.carrierModule 𝔞 e) :
    (M.power r).degOne =
      -(∑ i, Real.log (absNorm (𝔞 i))) / finrank ℚ E - (mean fun v => Real.log (M.metric.gramDeterminant v e)) / 2 := by
  have log_det v :
      Real.log (M.metric.gramDeterminant v e) = 2 * Real.log ((M.power r).metric.normAt v (powerVec e)) := by
    rw [← squaredNormAt_powerVec, ← Metric.normAt_sq, Real.log_pow, Nat.cast_ofNat]
  rw [(isPair_power b).degOne_eq, Metric.pairDeg, map_prod, Rat.cast_prod,
    Real.log_prod fun i _ => (absNorm_pos (b.ne i)).ne']
  simp only [log_det, mean_mul_left]
  ring

/-- The case `M = 0` of P01 Definition 10.4 agrees with `∧^0 M = 𝓞`. -/
theorem degTop_eq_degOne (hr : M.rank = r) : M.degTop = (M.power r).degOne := by
  subst hr
  rw [degTop]
  split_ifs with h0
  · obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis M.finitelyGenerated
    have : IsEmpty (Fin M.rank) := h0 ▸ inferInstance
    simp [degOne_power b, Metric.gramDeterminant_eq]
  · rfl

/-- P01 (10.2). -/
theorem degTop_eq [DecidableEq κ] {𝔞 : κ → FractionalIdealOf E} {e : κ → ι → E}
    (b : IsPseudoBasis M.carrierModule 𝔞 e) :
    M.degTop =
    -(∑ i, Real.log (absNorm (𝔞 i))) / finrank ℚ E - (mean fun v => Real.log (M.metric.gramDeterminant v e)) / 2 := by
  have det_eq v : M.metric.gramDeterminant v (e ∘ (Fintype.equivFin κ).symm) = M.metric.gramDeterminant v e :=
    congrArg RCLike.re (det_submatrix_equiv_self (Fintype.equivFin κ).symm (M.metric.gramOf v e))
  rw [degTop_eq_degOne b.rk_eq, degOne_power (b.comp_equiv (Fintype.equivFin κ).symm)]
  simp only [det_eq, Function.comp_apply, (Fintype.equivFin κ).symm.sum_comp fun i => Real.log (absNorm (𝔞 i))]

/-- The degree of P01 Definition 10.4 is the number `deg`, which is defined by the right side of (10.2). -/
theorem degTop_eq_deg (M : HermitianLattice E ι 𝕜) : M.degTop = M.deg := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis M.finitelyGenerated
  refine .symm ((congrArg sInf (Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩)).trans (csInf_singleton _))
  · exact ⟨_, 𝔞, e, b, degTop_eq b⟩
  · rintro _ ⟨r, 𝔞', e', b', rfl⟩
    exact (degTop_eq b').symm

/-- For a lattice of rank one the two clauses of P01 Definition 10.4 agree. -/
theorem IsPair.degTop_eq {𝔞 : FractionalIdealOf E} {e : ι → E} (p : M.IsPair 𝔞 e) : M.degTop = M.degOne := by
  have det_eq v : M.metric.gramDeterminant v (fun _ : Unit => e) = M.metric.normAt v e ^ 2 := by
    rw [M.metric.normAt_sq, Metric.gramDeterminant_eq, det_unique]; rfl
  rw [HermitianLattice.degTop_eq (p.eq ▸ isPseudoBasis_idealLine p.ne p.ne'), p.degOne_eq]
  simp [det_eq, mean_mul_left, Metric.pairDeg]

end HermitianLattice

/-! ## The formula for the number `deg` -/

variable [DecidableEq κ] {X : Submodule (𝓞 E) (ι → E)} {𝔞 : κ → FractionalIdealOf E} {e : κ → ι → E}
  (h : Metric E ι 𝕜)

/-- PAPER. The formula (10.2) for the number `deg`, which is the degree of P01 Definition 10.4. -/
theorem IsPseudoBasis.deg_eq {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (h : Metric E ι 𝕜) (b : IsPseudoBasis X 𝔞 e) :
    h.degree X =
    -(∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i))) / finrank ℚ E -
      (mean fun v => Real.log (h.gramDeterminant v e)) / 2 :=
  (HermitianLattice.degTop_eq_deg ⟨X, b.fg, h⟩).symm.trans (HermitianLattice.degTop_eq (M := ⟨X, b.fg, h⟩) b)

@[simp] theorem Metric.deg_bot : h.degree ⊥ = 0 :=
  have b : IsPseudoBasis (⊥ : Submodule (𝓞 E) (ι → E)) (κ := Fin 0) nofun nofun :=
    ⟨nofun, linearIndependent_empty_type, by simp⟩
  (b.deg_eq h).trans (by simp [Metric.gramDeterminant_eq, mean])

/-- The number `deg` in rank one; the printed definition is `HermitianLattice.degOne`. -/
theorem Metric.deg_idealLine {𝔞 : FractionalIdealOf E} (h𝔞 : 𝔞 ≠ 0) {x : ι → E} (hx : x ≠ 0) :
    h.degree (idealLine 𝔞 x) =
    -Real.log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E - mean fun v => Real.log (h.normAt v x) := by
  have p : HermitianLattice.IsPair ⟨_, fg_idealLine 𝔞 x, h⟩ 𝔞 x := ⟨h𝔞, hx, rfl⟩
  exact (HermitianLattice.degTop_eq_deg _).symm.trans (p.degTop_eq.trans p.degOne_eq)

theorem HermitianLattice.deg_ofIdeals [DecidableEq ι] {𝔞 : ι → FractionalIdealOf E} (h𝔞 : ∀ i, 𝔞 i ≠ 0) :
    (HermitianLattice.ofIdeals 𝔞 h).deg =
    -(∑ i, Real.log (FractionalIdeal.absNorm (𝔞 i))) / finrank ℚ E -
      (mean fun v => Real.log (RCLike.re (h.gram v).det)) / 2 := by
  have det_eq v : h.gramDeterminant v (fun i => Pi.single i 1) = RCLike.re (h.gram v).det := by
    rw [Metric.gramDeterminant_eq, ← det_transpose (h.gram v)]
    congr 2
    ext; simp [Metric.gramOf, Metric.bilinearAt, Metric.form_eq, atPlace_single]
  exact ((isPseudoBasis_directSumOfIdeals h𝔞).deg_eq h).trans (by simp only [det_eq])

theorem HermitianLattice.deg_free [DecidableEq ι] :
    (HermitianLattice.free h).deg = -(mean fun v => Real.log (RCLike.re (h.gram v).det)) / 2 := by
  simp [HermitianLattice.free, HermitianLattice.deg_ofIdeals h fun _ => one_ne_zero, neg_div]

/-- PAPER. After P01 Definition 10.4: `deg 𝓞^r = 0` for the metric `∑ x_i ȳ_i`. -/
theorem HermitianLattice.deg_free_std {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] [DecidableEq ι] :
    (HermitianLattice.free (.std : Metric E ι 𝕜)).deg = 0 := by
  simp [HermitianLattice.deg_free, Metric.std]

end QL
