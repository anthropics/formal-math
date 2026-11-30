/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Lattices
public import QLStatement.P01.Lemmas.Degrees
public import QL.Lattice.Hermitian.Degree.Laws
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
import QL.Lattice.Hermitian.Rational
import QL.P01.Lemmas.Rational
import QL.LinAlg.Tensor.Exterior
public import QL.NumberField.Place.Above
import QL.Lattice.Filtration.Profile
import QL.Lattice.Hermitian.Filtration.Dual
import QL.Lattice.Hermitian.Orthogonal
import QL.Lattice.Hermitian.Product.Two
import QL.Lattice.Slope.PolygonOf

/-! # Section 10 in its printed words, as instances of the labeled theorems -/

public section

namespace QL

open NumberField Module Matrix Real Set
open scoped InnerProductSpace

variable {E 𝕜 ι κ : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] [Fintype κ]

namespace HermitianLattice

/-! ## Definitions 10.3 and 10.4 -/

omit [NumberField E] [Fintype ι] in
/-- PAPER. Definition 10.3 (b): the saturated submodules are the `M ∩ S` for subspaces `S`. -/
theorem isSat_iff_exists (M : HermitianLattice E ι 𝕜) (W : Submodule (𝓞 E) (ι → E)) :
    M.IsSaturated W ↔ ∃ S, W = M.intersection S :=
  M.isSat_iff

/-- PAPER. Definition 10.3 (b): `M / W` has the metric of the orthogonal complements of the `W_v`. -/
theorem quot_metric [AllPlaces E 𝕜] [DecidableEq ι] (M : HermitianLattice E ι 𝕜) (W : M.Saturated)
    (v : Place E 𝕜) :
    let complement := {x | x ∈ realSpan M.carrierModule v ∧ ∀ w ∈ realSpan W.1 v, M.metric.form v w x = 0}
    let p := ((quotientMatrix W.span).map v).mulVec
    BijOn p complement (realSpan (M.quotient W).carrierModule v) ∧
      ∀ x ∈ complement, ∀ y ∈ complement, (M.quotient W).metric.form v (p x) (p y) = M.metric.form v x y :=
  ⟨M.bijOn_orth W v, fun _ _ _ hy => M.form_quotient W hy⟩

omit [NumberField E] in
/-- PAPER. Definition 10.3 (c): in `M^∨` the norm of a functional is its operator norm. -/
theorem _root_.QL.Metric.isLeast_normR_inv [DecidableEq ι] (h : Metric E ι 𝕜) (v : Place E 𝕜) (u : ι → 𝕜) :
    IsLeast {c | 0 ≤ c ∧ ∀ x, ‖u ⬝ᵥ x‖ ≤ c * h.normOver v x} (h.dualMetric.normOver v u) := by
  refine ⟨⟨sqrt_nonneg _, h.norm_dotProduct_le v u⟩, fun c ⟨nonneg, bound⟩ => ?_⟩
  obtain ⟨x, norm_eq, attained, -⟩ := h.exists_norm_dotProduct_eq v u
  have square := bound x
  rw [norm_eq, attained, RCLike.norm_ofReal] at square
  refine (sqrt_nonneg _).eq_or_lt.elim (fun zero => zero.ge.trans nonneg) fun pos => le_of_mul_le_mul_right ?_ pos
  exact (mul_self_sqrt (sqrt_pos.1 pos).le).trans_le ((le_abs_self _).trans square)

omit [NumberField E] in
/-- PAPER. Definition 10.3 (c): the metric of `M ⊗ M'`. -/
theorem bil_tensor [DecidableEq ι] [DecidableEq κ] (M : HermitianLattice E ι 𝕜) (M' : HermitianLattice E κ 𝕜)
    (v : Place E 𝕜) (x x' : ι → E) (y y' : κ → E) :
    (M.tensor M').metric.bilinearAt v (tensorOfTwo x y) (tensorOfTwo x' y') =
      M.metric.bilinearAt v x x' * M'.metric.bilinearAt v y y' :=
  M.metric.bilinearAt_kron M'.metric v x x' y y'

omit [NumberField E] in
/-- PAPER. Definition 10.3 (c): `|x_1 ∧ … ∧ x_g|_v² = det (h_v(x_i, x_l))`. -/
theorem sqAt_wedge {δ g : ℕ} (M : HermitianLattice E (Fin δ) 𝕜) (v : Place E 𝕜) (x : Fin g → Fin δ → E) :
    (M.wedge g).metric.squaredNormAt v (QL.wedge x) = M.metric.gramDeterminant v x :=
  congrArg RCLike.re (M.metric.bilinearAt_wedge v x x)

omit [Fintype ι] in
/-- PAPER. Definition 10.4: a lattice of rank one is of the form `𝔞 e`. -/
theorem exists_eq_idealLine [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (rank : M.rank = 1) :
    ∃ (𝔞 : FractionalIdealOf E) (e : ι → E), 𝔞 ≠ 0 ∧ e ≠ 0 ∧ M.carrierModule = idealLine 𝔞 e :=
  have ⟨𝔞, e, pair⟩ := M.exists_isPair rank
  ⟨𝔞, e, pair.ne, pair.ne', pair.eq⟩

/-- PAPER. Definition 10.4: `deg M = -(1/N) log Nm(𝔞) - mean_v log |e|_v` for `M = 𝔞 e`. -/
theorem deg_of_eq_idealLine [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {𝔞 : FractionalIdealOf E}
    {e : ι → E} (h𝔞 : 𝔞 ≠ 0) (he : e ≠ 0) (line : M.carrierModule = idealLine 𝔞 e) :
    M.deg = -log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E - mean fun v => log √(M.metric.squaredNormAt v e) :=
  (congrArg M.metric.degree line).trans (M.metric.deg_idealLine h𝔞 he)

/-- PAPER. After Definition 10.4: by the product formula this number does not depend on `(𝔞, e)`. -/
theorem _root_.QL.Metric.deg_pair_congr [AllPlaces E 𝕜] (h : Metric E ι 𝕜)
    {𝔞 𝔞' : FractionalIdealOf E} {e e' : ι → E} (h𝔞' : 𝔞' ≠ 0) (he : e ≠ 0) (he' : e' ≠ 0)
    (same : idealLine 𝔞 e = idealLine 𝔞' e') :
    (-log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E - mean fun v => log √(h.squaredNormAt v e)) =
      -log (FractionalIdeal.absNorm 𝔞') / finrank ℚ E - mean fun v => log √(h.squaredNormAt v e') :=
  h.pairDeg_congr h𝔞' he he' same

/-- PAPER. Definition 10.4: `deg 0 = 0`, `μ_max(0) = -∞` and `μ_min(0) = ∞`. -/
theorem of_eq_bot [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (zero : M.carrierModule = ⊥) :
    M.deg = 0 ∧ M.muMax = ⊥ ∧ M.muMin = ⊤ := by
  have top : (⊤ : M.Saturated) = ⊥ := Sat.ext zero
  refine ⟨(congrArg M.metric.degree zero).trans M.metric.deg_bot, ?_, ?_⟩
  · rw [muMax, Degree.muMax, top, Degree.muMaxOn_self]
  · rw [muMin, Degree.muMin, top, Degree.muMinOn_self]

omit [NumberField E] [Fintype ι] in
private theorem bot_lt_top {M : HermitianLattice E ι 𝕜} (ne : M.carrierModule ≠ ⊥) : (⊥ : M.Saturated) < ⊤ :=
  bot_lt_iff_ne_bot.2 (mt Sat.eq_bot_iff.1 ne)

/-- PAPER. Definition 10.4 and the text after it: `μ_max(M)` is the greatest slope of a nonzero saturated submodule; it
exists by (Finiteness). -/
theorem isGreatest_muMax [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (ne : M.carrierModule ≠ ⊥) :
    IsGreatest {t : EReal | ∃ W : M.Saturated, W ≠ ⊥ ∧ t = W.asLattice.slopeOfLattice} M.muMax := by
  obtain ⟨W, pos, -, max⟩ := M.degree.exists_muMaxOn_eq (bot_lt_top ne)
  refine ⟨⟨W, pos.ne', max.trans (congrArg _ (M.degree_slope_bot W))⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact M.muMax_eq_iSup ▸ le_iSup₂ (f := fun (W : M.Saturated) (_ : W ≠ ⊥) => (W.asLattice.slopeOfLattice : EReal)) W hW

/-- PAPER. Definition 10.4 and the text after it: `μ_min(M)` is the least slope of a nonzero quotient by a saturated
submodule; it exists by (Finiteness) and (Additivity). -/
theorem isLeast_muMin [AllPlaces E 𝕜] [DecidableEq ι] (M : HermitianLattice E ι 𝕜)
    (ne : M.carrierModule ≠ ⊥) :
    IsLeast {t : EReal | ∃ W : M.Saturated, W ≠ ⊤ ∧ t = (M.quotient W).slopeOfLattice} M.muMin := by
  obtain ⟨W, -, lt, min⟩ := M.degree.exists_muMinOn_eq (bot_lt_top ne)
  refine ⟨⟨W, lt.ne, min.trans (congrArg _ (M.mu_quotient W).symm)⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  exact M.muMin_eq_iInf ▸ iInf₂_le (f := fun (W : M.Saturated) (_ : W ≠ ⊤) => ((M.quotient W).slopeOfLattice : EReal))
    W hW

/-- PAPER. Definition 10.4: a lattice `M ≠ 0` is semistable if `μ_max(M) = μ(M)`. -/
theorem semistable_iff_muMax [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) :
    M.Semistable ↔ M.carrierModule ≠ ⊥ ∧ M.muMax = M.slopeOfLattice := M.semistable_iff

/-- PAPER. After Definition 10.4: `∧^r M = (∏ 𝔞_i) e_1 ∧ … ∧ e_r`. -/
theorem wedge_mod {δ r : ℕ} (M : HermitianLattice E (Fin δ) 𝕜) {𝔞 : Fin r → FractionalIdealOf E} {e : Fin r → Fin δ → E}
    (basis : IsPseudoBasis M.carrierModule 𝔞 e) : (M.wedge r).carrierModule = idealLine (∏ i, 𝔞 i) (QL.wedge e) := by
  refine (basis.wedge r).eq.trans ((iSup_unique ..).trans ?_)
  rw [IndexSubset.coe_eq_univ, show default = head (le_refl r) from rfl, increasingList_head]
  rfl

/-- PAPER. With Definition 10.3: every lattice has full rank in suitable coordinates; so «full rank» in `IsDual` is a
choice of coordinates. -/
theorem exists_full [AllPlaces E 𝕜] [DecidableEq ι] (M : HermitianLattice E ι 𝕜) :
    ∃ M' : HermitianLattice E (Fin M.rank) 𝕜, M'.Full ∧ M'.Isometric M :=
  ⟨M.coords, inferInstance, M.isometric_coords⟩

/-! ## Euclidean lattices -/

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- PAPER. Before Definition 10.3: the determinant of `M` as a Euclidean lattice contains a power of the discriminant of
`E`. -/
theorem covol_imageZ [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {φ : (ι → E) →+ F}
    (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x)) :
    Euclid.covolume (imageZ φ M.carrierModule) =
      √(|(discr E : ℝ)| / (finrank ℚ E : ℝ) ^ finrank ℚ E) ^ M.rank * exp (-(finrank ℚ E * M.deg)) :=
  (Metric.Realizes.covol_imageZ isometric M.finitelyGenerated).trans (M.metric.covol_eq M.finitelyGenerated)

/-- PAPER. After Definition 10.3: a Euclidean lattice is a lattice over `𝓞 = ℤ`, and `|x|_v = ‖x‖`. -/
theorem _root_.QL.Euclid.IsDiscreteLattice.exists_rational {X : Submodule ℤ F} (h : Euclid.IsDiscreteLattice X) :
    ∃ (r : ℕ) (M : HermitianLattice ℚ (Fin r)) (φ : (Fin r → ℚ) →+ F), M.Full ∧ (∀ x, ‖φ x‖ = √(M.metric.inner x x)) ∧
      (∀ v x, ‖φ x‖ = √(M.metric.squaredNormAt v x)) ∧ imageZ φ M.carrierModule = X :=
  have ⟨r, M, φ, full, isometric, image⟩ := h.exists_lat
  ⟨r, M, φ, full, isometric, fun v x => (isometric x).trans (M.metric.norm_rat v x), image⟩

/-- PAPER. After Definition 10.3: a lattice over `𝓞 = ℤ` is a Euclidean lattice of the same rank. -/
theorem isLat_imageZ (M : HermitianLattice ℚ ι) {φ : (ι → ℚ) →+ F} (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x)) :
    Euclid.IsDiscreteLattice (imageZ φ M.carrierModule) ∧ latticeRank (imageZ φ M.carrierModule) = M.rank :=
  ⟨Metric.Realizes.isLat isometric M.finitelyGenerated, (Metric.Realizes.rk_rat isometric).symm⟩

/-- PAPER. After Definition 10.3: for `𝓞 = ℤ` the quotient `X / W` is the orthogonal projection of `X` to the orthogonal
complement of `W_ℝ`. -/
theorem quot_rational [DecidableEq ι] (M : HermitianLattice ℚ ι) {φ : (ι → ℚ) →+ F}
    (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x)) (W : M.Saturated) :
    ∃ ψ : _ →+ F, (∀ y, ‖ψ y‖ = √((M.quotient W).metric.inner y y)) ∧
      imageZ ψ (M.quotient W).carrierModule = Euclid.quotientLattice (imageZ φ W.1) (imageZ φ M.carrierModule) ∧
      ∀ x, ψ (quotientMatrix W.span *ᵥ x) = (linearSpan (imageZ φ W.1))ᗮ.starProjection (φ x) :=
  exists_realizes_subquotient isometric W ⊤

omit [FiniteDimensional ℝ F] in
/-- PAPER. After Definition 10.3: for `𝓞 = ℤ` the inner product identifies `X^∨` with `X^*`. -/
theorem dual_rational [DecidableEq ι] {M N : HermitianLattice ℚ ι} (dual : M.IsDual N) {φ : (ι → ℚ) →+ F}
    (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x)) : ∃ ψ : (ι → ℚ) →+ F, (∀ u, ‖ψ u‖ = √(N.metric.inner u u)) ∧
      imageZ ψ N.carrierModule = Euclid.dual (imageZ φ M.carrierModule) ∧ ∀ u x, ⟪ψ u, φ x⟫_ℝ = (u ⬝ᵥ x : ℚ) := by
  obtain ⟨_, mod, metric⟩ := dual
  obtain rfl : N = M.dual := HermitianLattice.ext mod metric
  exact exists_realizes_dual isometric

/-- PAPER. After (10.2): `deg X = -log covol X` for `𝓞 = ℤ`. -/
theorem deg_rational (M : HermitianLattice ℚ ι) {φ : (ι → ℚ) →+ F} (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x)) :
    M.deg = -log (Euclid.covolume (imageZ φ M.carrierModule)) := Metric.Realizes.deg_rat isometric M.finitelyGenerated

/-- PAPER. Figure 10.1, right: determinants in terms of degrees and slopes. -/
theorem determinants_rational (M : HermitianLattice ℚ ι) {φ : (ι → ℚ) →+ F}
    (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x)) :
    Euclid.covolume (imageZ φ M.carrierModule) = exp (-M.deg) ∧ Euclid.normalizedDet (imageZ φ M.carrierModule) =
      exp (-M.slopeOfLattice) ∧ Euclid.extendedMinNormalizedDet (imageZ φ M.carrierModule) = EReal.exp (-M.muMax) ∧
        .ofReal (Euclid.determinantSmoothing (imageZ φ M.carrierModule)) = EReal.exp (-M.muMin) := by
  obtain ⟨lat, rank⟩ := M.isLat_imageZ isometric
  obtain ⟨e, -⟩ := exists_iso_euclid isometric lat
  refine ⟨by rw [M.deg_rational isometric, neg_neg, exp_log lat.covol_pos], ?_, ?_, ?_⟩
  · rw [lat.nd_eq_exp, Euclid.mu, rank, slopeOfLattice, Metric.submoduleSlope, ← deg, M.deg_rational isometric,
      Euclid.deg]
  · rw [lat.ndMin_eq, show M.muMax = _ from e.muMax_eq, Degree.muMax]
  · rw [lat.ndMax_eq, show M.muMin = _ from e.muMin_eq, Degree.muMin]

/-- PAPER. Definition 10.9, last item: `nd_j(X) = exp (-μ_j(X))` for `𝓞 = ℤ`. -/
theorem ndj_rational (M : HermitianLattice ℚ ι) {φ : (ι → ℚ) →+ F} (isometric : ∀ x, ‖φ x‖ = √(M.metric.inner x x))
    {j : ℕ} (one : 1 ≤ j) (le : j ≤ M.rank) : Euclid.successiveNormalizedDet (imageZ φ M.carrierModule) j =
      exp (-M.muAt j) := by
  obtain ⟨lat, rank⟩ := M.isLat_imageZ isometric
  obtain ⟨e, -⟩ := exists_iso_euclid isometric lat
  rw [lat.ndj_eq one (le.trans rank.ge), muAt, polygon, e.polygon_eq, Degree.succSlope]

end

/-! ## Lemma 10.5 -/

/-- PAPER. Lemma 10.5 (Images): for a map `f : M → M'` with kernel `Z ≠ M`. -/
theorem images [AllPlaces E 𝕜] [DecidableEq ι] {M : HermitianLattice E ι 𝕜}
    {M' : HermitianLattice E κ 𝕜} {f : Matrix κ ι E} (maps : M.MapsTo f M') {Z : Submodule (𝓞 E) (ι → E)}
    (kernel : ∀ x, x ∈ Z ↔ x ∈ M.carrierModule ∧ f *ᵥ x = 0) (ne : Z ≠ M.carrierModule) :
    ∃ (saturated : M.IsSaturated Z) (le : imageUnder f M.carrierModule ≤ M'.carrierModule),
      (M.quotient ⟨Z, saturated⟩).slopeOfLattice ≤ (M'.sublattice _ le).slopeOfLattice +
        mean fun v => log (M.operatorNorm f M'.metric v) := by
  obtain rfl : Z = M.intersection (LinearMap.ker f.mulVecLin) := Submodule.ext kernel
  exact ⟨isSaturated_inf .., fun _ ⟨x, hx, e⟩ => e ▸ maps x hx,
    M.mu_quotient_le_mu_imageUnder_operatorNorm f M'.metric (mt Sat.eq_top_iff.1 ne)⟩

/-- PAPER. Lemma 10.5 (Duality), in coordinates in which `M` has full rank (`exists_full`). -/
theorem duality [AllPlaces E 𝕜] [DecidableEq ι] (M : HermitianLattice E ι 𝕜) (full : M.Full) :
    ∃ N perp, M.IsDuality N perp := by
  refine ⟨M.dual, M.perp, ⟨full, rfl, rfl⟩, M.mu_dual, fun _ _ hu => M.mem_perp.trans (and_iff_right hu), ?_,
    fun W => ⟨_, ⟨inferInstance, rfl, rfl⟩, _, M.isIsometry_dual_quotient W⟩, fun W => ⟨_, _,
      ⟨_, W.asLattice.isometric_coords, inferInstance, rfl, rfl⟩,
      (M.exists_isIsometry_quotient_dual W).imp fun _ => And.left⟩,
    M.muMax_dual⟩
  obtain ⟨e, perp_eq⟩ := M.exists_iso_dual
  rw [← funext perp_eq]
  exact ⟨e.toEmb.injective, range_eq_univ.1 (e.range_eq.trans Icc_bot_top)⟩

/-- PAPER. Lemma 10.5 (Scaling): `h' = u h`. A family over the Archimedean places is a family over the embeddings that
conjugation fixes, as `u` is here. -/
theorem scaling [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (ne : M.carrierModule ≠ ⊥)
    {u : Place E 𝕜 → ℝ} (pos : ∀ v, 0 < u v) (fixed : ∀ v, u (star v) = u v) :
    ∃ h' : Metric E ι 𝕜, (∀ v, h'.gram v = u v • M.metric.gram v) ∧ h'.submoduleSlope M.carrierModule =
      M.slopeOfLattice - (mean fun v => log (u v)) / 2 :=
  ⟨M.metric.smul u pos fixed, fun _ => rfl, M.metric.mu_smul M.finitelyGenerated ne u pos fixed⟩

/-- PAPER. Lemma 10.5 (Finiteness), first assertion. -/
theorem finite_lt_deg [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (c : ℝ) :
    {W : M.Saturated | c < M.metric.degree W.1}.Finite :=
  (M.finite_le_deg c).subset fun _ (lt : c < _) => lt.le

/-- PAPER. Lemma 10.5 (Finiteness): the suprema `d_M(g)`, `0 ≤ g ≤ rk M`, are attained. -/
theorem isGreatest_dSup [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {g : ℕ} (le : g ≤ M.rank) :
    IsGreatest {d | ∃ W : M.Saturated, QL.moduleRank W.1 = g ∧ M.metric.degree W.1 = d} (M.dSup g) :=
  ⟨M.degree.exists_deg_eq_dmax le, by rintro _ ⟨W, rfl, rfl⟩; exact M.degree.deg_le_dmax W⟩

/-- PAPER. After Lemma 10.5: `μ(M)` lies between `μ(W)` and `μ(M / W)`. -/
theorem mu_mem_uIcc [AllPlaces E 𝕜] [DecidableEq ι] (M : HermitianLattice E ι 𝕜) {W : M.Saturated}
    (ne_bot : W ≠ ⊥) (ne_top : W ≠ ⊤) :
    M.slopeOfLattice ∈ uIcc W.asLattice.slopeOfLattice (M.quotient W).slopeOfLattice := by
  have between := M.degree.slope_mem_uIcc ne_bot.bot_lt ne_top.lt_top
  rwa [degree_slope_bot, degree_slope_bot, ← M.mu_quotient] at between

/-- PAPER. After Lemma 10.5: `μ_min(M) ≤ μ(M) ≤ μ_max(M)`. -/
theorem muMin_le_mu_le_muMax [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)
    (ne : M.carrierModule ≠ ⊥) :
    M.muMin ≤ M.slopeOfLattice ∧ M.slopeOfLattice ≤ M.muMax :=
  ⟨M.degree_mu ▸ M.degree.muMinOn_le_slope le_rfl (bot_lt_top ne), M.mu_le_muMax le_rfl ne⟩

/-- PAPER. After Lemma 10.5: `M ≠ 0` is semistable if and only if `μ_min(M) = μ(M)`. -/
theorem semistable_iff_muMin [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜)
    (ne : M.carrierModule ≠ ⊥) :
    M.Semistable ↔ M.muMin = M.slopeOfLattice :=
  M.degree_mu ▸ M.degree.semistableOn_iff_muMinOn.trans (and_iff_right (bot_lt_top ne))

/-! ## Definition 10.9 -/

/-- PAPER. Proof of Corollary 10.8, vertices: by (Finiteness) the boundary is that of the convex hull of finitely many
points. -/
theorem exists_finite_plot [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) : ∃ S ⊆ M.plot, S.Finite ∧
    ∀ x ∈ Icc (0 : ℝ) M.rank, IsGreatest {y | (x, y) ∈ convexHull ℝ S} (upperBoundary M.plot x) ∧
      IsGreatest {y | (x, y) ∈ convexHull ℝ M.plot} (upperBoundary M.plot x) :=
  have ⟨S, finite, bot, top, same⟩ := M.degree.exists_finite_upperBoundary_eq
  ⟨M.plotPoint '' S, image_subset_range .., finite.image _, fun _ hx =>
    ⟨(same hx).subst (M.degree.isGreatest_upperBoundary bot top hx), M.degree.isGreatest_polygonR hx⟩⟩

private theorem eq_term [AllPlaces E 𝕜] [DecidableEq ι] {M : HermitianLattice E ι 𝕜} {Y : ℕ → M.Saturated} {s : ℕ}
    (chain : M.IsSlopeChain Y s) :
    s = M.degree.len ∧ ∀ i ≤ s, Y i = M.degree.term i := M.eq_term_iff.2 ⟨chain.toIsFlag, chain.semistable, chain.falls⟩

/-- PAPER. Definition 10.9: the canonical polygon, whose graph is the upper boundary, is the least concave function on
`[0, r]` with `p_M(g) ≥ d_M(g)` for all integers `g`. -/
theorem isLeast_upperBoundary [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) :
    ConcaveOn ℝ (Icc (0 : ℝ) M.rank) (upperBoundary M.plot) ∧ (∀ g ≤ M.rank, M.dSup g ≤ upperBoundary M.plot g) ∧
      ∀ u : ℝ → ℝ, ConcaveOn ℝ (Icc (0 : ℝ) M.rank) u → (∀ g ≤ M.rank, M.dSup g ≤ u g) →
        ∀ x ∈ Icc (0 : ℝ) M.rank, upperBoundary M.plot x ≤ u x :=
  M.degree.isLeast_polygonR

/-- PAPER. Definition 10.9: `HermitianLattice.polygon` gives the values of this function at the integers. -/
theorem upperBoundary_natCast [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {g : ℕ}
    (_le : g ≤ M.rank) : upperBoundary M.plot g = M.polygon g :=
  M.degree.polygonR_natCast g

/-- PAPER. After Definition 10.9: `μ_j(M) = μ(M_(i+1) / M_i)` for `rk M_i < j ≤ rk M_(i+1)`. -/
theorem muAt_eq [AllPlaces E 𝕜] [DecidableEq ι] {M : HermitianLattice E ι 𝕜}
    {Y : ℕ → M.Saturated} {s : ℕ} (chain : M.IsSlopeChain Y s) {i j : ℕ} (hi : i < s) (low : QL.moduleRank (Y i).1 < j)
    (high : j ≤ QL.moduleRank (Y (i + 1)).1) :
    M.muAt j = (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice := by
  obtain ⟨-, terms⟩ := eq_term chain
  rw [terms i hi.le, terms (i + 1) hi] at *
  exact (M.degree.succSlope_eq_muTerm low high).trans (M.mu_subquotient (M.degree.term_mono i.le_succ)).symm

/-- PAPER. After Definition 10.9: `μ_1(M) = μ_max(M)` and `μ_r(M) = μ_min(M)`. -/
theorem muAt_ends [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (one : 1 ≤ M.rank) :
    M.muAt 1 = M.muMax ∧ M.muAt M.rank = M.muMin :=
  ⟨M.degree.succSlope_one one, M.degree.succSlope_last one⟩

/-! ## Lemmas 10.10, 10.11, 10.13 and Definition 10.12 -/

/-- PAPER. Lemma 10.10 (a), with the saturation of `W + W'`. -/
theorem supermodular [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (W W' : M.Saturated) :
    M.metric.degree W.1 + M.metric.degree W'.1 ≤ M.metric.degree (W.1 ⊓ W'.1) +
      M.metric.degree (M.saturationOf (W.1 ⊔ W'.1)).1 := M.deg_add_deg_le W W'

/-- PAPER. Lemma 10.10 (b). -/
theorem le_deg_cut [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {x : ι → E}
    (mem : x ∈ M.carrierModule) (ne : x ≠ 0) :
    M.metric.degree (M.intersection (E ∙ x)) ≥ -mean fun v => log √(M.metric.squaredNormAt v x) :=
  M.neg_mean_log_le_deg_line mem ne

section
variable [DecidableEq ι]

private theorem isProperTerm_iff [AllPlaces E 𝕜] {M : HermitianLattice E ι 𝕜} {W : M.Saturated} :
    M.IsProperTerm W ↔ M.IsTerm W ∧ W ≠ ⊥ ∧ W ≠ ⊤ :=
  and_congr_left' (exists_congr fun _ => (M.eq_ge_iff W).symm)

/-- PAPER. Lemma 10.11. -/
theorem criterion [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (W : M.Saturated) {g : ℕ}
    (rank : QL.moduleRank W.1 = g) (pos : 0 < g) (lt : g < M.rank) {u : ℕ → ℝ} (concave : ConcaveUpTo M.rank u)
    (above : ∀ j ≤ M.rank, M.dSup j ≤ u j) (sum : u (g - 1) + u (g + 1) < 2 * M.metric.degree W.1) :
    M.IsProperTerm W := by
  subst rank
  exact isProperTerm_iff.2 (M.degree.isTerm_of_concave pos lt concave above sum)

omit [DecidableEq ι] in
/-- PAPER. Definition 10.12: `p_𝒲` is the least concave function on `{0, …, r}` with `p_𝒲(rk W) ≥ deg W` for `W ∈ 𝒲`. -/
theorem isLeast_polygonOf [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {𝒲 : Finset M.Saturated}
    (bot : ⊥ ∈ 𝒲) (top : ⊤ ∈ 𝒲) :
    ConcaveUpTo M.rank (M.polygonOf 𝒲) ∧ (∀ W ∈ 𝒲, M.metric.degree W.1 ≤ M.polygonOf 𝒲 (QL.moduleRank W.1)) ∧
      ∀ u, ConcaveUpTo M.rank u → (∀ W ∈ 𝒲, M.metric.degree W.1 ≤ u (QL.moduleRank W.1)) → ∀ g ≤ M.rank,
        M.polygonOf 𝒲 g ≤ u g :=
  ⟨M.degree.concave_polygonOf bot top, fun _ => M.degree.deg_le_polygonOf bot top,
    fun _ concave above _ => M.degree.polygonOf_le bot top concave above⟩

omit [DecidableEq ι] in
/-- PAPER. After Definition 10.12: `p_𝒲(0) = 0`, `p_𝒲(r) = deg M` and `p_𝒲 ≤ p_M`. -/
theorem polygonOf_ends [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {𝒲 : Finset M.Saturated}
    (bot : ⊥ ∈ 𝒲) (top : ⊤ ∈ 𝒲) :
    M.polygonOf 𝒲 0 = 0 ∧ M.polygonOf 𝒲 M.rank = M.deg ∧ ∀ g ≤ M.rank, M.polygonOf 𝒲 g ≤ M.polygon g :=
  ⟨M.degree.polygonOf_zero bot top, M.degree.polygonOf_top bot top, fun _ => M.degree.polygonOf_le_polygon bot top⟩

/-- PAPER. After Definition 10.12: for a chain `𝒲` of terms of the canonical filtration, `p_𝒲` interpolates linearly
between the points of consecutive members `a ⊊ b`. -/
theorem polygonOf_linear [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {𝒲 : Finset M.Saturated}
    (bot : ⊥ ∈ 𝒲) (top : ⊤ ∈ 𝒲) (terms : ∀ W ∈ 𝒲, ∃ t, M.IsGe t W) {a b : M.Saturated} (ha : a ∈ 𝒲) (hb : b ∈ 𝒲)
    (lt : a < b) (next : ∀ c ∈ 𝒲, a < c → b ≤ c) {g : ℕ} (low : QL.moduleRank a.1 ≤ g) (high : g ≤ QL.moduleRank b.1) :
    M.polygonOf 𝒲 g =
      M.metric.degree a.1 +
        (g - QL.moduleRank a.1) *
          ((M.metric.degree b.1 - M.metric.degree a.1) / (QL.moduleRank b.1 - QL.moduleRank a.1)) :=
  M.degree.polygonOf_eq_of_isTerm bot top (fun W hW => (terms W hW).imp fun _ => (M.eq_ge_iff W).2) ha hb lt next low
    high

/-- PAPER. Lemma 10.13. -/
theorem determined [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) {𝒲 : Finset M.Saturated}
    (bot : ⊥ ∈ 𝒲) (top : ⊤ ∈ 𝒲) {η : ℝ} (nonneg : 0 ≤ η) (le : ∀ g ≤ M.rank, M.polygon g ≤ M.polygonOf 𝒲 g + η)
    {W : M.Saturated} (term : M.IsProperTerm W) {g : ℕ} (rank : QL.moduleRank W.1 = g)
    (gap : M.muAt g - M.muAt (g + 1) > 2 * η) :
    W ∈ 𝒲 := by
  subst rank
  obtain ⟨term, ne_bot, ne_top⟩ := isProperTerm_iff.1 term
  exact M.degree.mem_of_polygon_le bot top nonneg le term ne_bot ne_top gap

end

end HermitianLattice

/-! ## Isometries of the real span; rings of integers as Euclidean lattices -/

namespace ModuleLattices

open Euclid

/-- PAPER. Definition 9.3, Theorem 10.1: an isometry of `X_ℝ` extends to the space `F`; so it makes no difference that
`ζ` in `IsModLat` is an isometry of `F`. -/
theorem exists_isometry_extend {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (X : Submodule ℤ F) (f : F →ₗ[ℝ] F) (isometry : ∀ x ∈ linearSpan X, ‖f x‖ = ‖x‖) :
    ∃ ζ : F ≃ₗᵢ[ℝ] F, ∀ x ∈ linearSpan X, ζ x = f x :=
  let g : linearSpan X →ₗᵢ[ℝ] F := ⟨f.domRestrict _, fun x => isometry x x.2⟩
  ⟨g.extend.toLinearIsometryEquiv rfl, fun x hx => g.extend_apply ⟨x, hx⟩⟩

/-- The canonical embedding. -/
private noncomputable def canonicalEmb (E : Type) [Field E] [NumberField E] :
    E →+ EuclideanSpace ℂ (Place E ℂ × Unit) :=
  (HermitianLattice.canonical E).metric.emb.toAddMonoidHom.comp (Pi.constAddMonoidHom Unit E)

private theorem isCanonicalRing : IsCanonicalRing E (canonicalEmb E) (HermitianLattice.canonical E).euclid := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · exact (congrArg (· ^ 2) ((HermitianLattice.canonical E).metric.norm_emb _)).trans
      (HermitianLattice.norm_canonical x)
  · have mem {x : Unit → E} : x ∈ (HermitianLattice.canonical E).carrierModule ↔ ∀ i, IsIntegral ℤ (x i) :=
      HermitianLattice.mem_free
    exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), mem.1 hx (), e⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, mem.2 fun _ => hx, e⟩⟩

/-- PAPER. After the proof of Theorem 10.1: the ring of integers of a cyclotomic field, with the norm induced by the
canonical embedding, is semistable. -/
theorem semistable_cyclotomic (E : Type) [Field E] [NumberField E] (n : ℕ) [NeZero n]
    [IsCyclotomicExtension {n} ℚ E] : ∃ φ X, IsCanonicalRing E φ X ∧ Semistable X :=
  ⟨_, _, isCanonicalRing, HermitianLattice.semistable_cyclotomic n⟩

/-- PAPER. After the proof of Theorem 10.1: the ring of integers `ℤ[√-5]` has the orthogonal basis `1, √-5` of norms
`√2, √10` and the canonical filtration `0 ⊊ ℤ ⊊ ℤ[√-5]`, whose term `ℤ` is no submodule. -/
theorem filtration_sqrt_neg_five {E : Type} [Field E] [NumberField E] (degree : finrank ℚ E = 2) {ω : E}
    (square : ω ^ 2 = -5) : ∃ φ X, IsCanonicalRing E φ X ∧ (∀ x : E, IsIntegral ℤ x ↔ ∃ a b : ℤ, x = a + b * ω) ∧
      ⟪φ 1, φ ω⟫_ℝ = 0 ∧ ‖φ 1‖ = √2 ∧ ‖φ ω‖ = √10 ∧ IsCanonicalList X [⊥, ℤ ∙ φ 1, X] ∧
      ∀ 𝔞 : Ideal (𝓞 E), (ℤ ∙ φ 1 : Set _) ≠ (fun x : 𝓞 E => φ x) '' 𝔞 := by
  obtain ⟨integers, orthogonal, one, root, chain, no_submodule⟩ :=
    HermitianLattice.filtration_sqrt_neg_five degree square
  refine ⟨_, _, isCanonicalRing, integers, (Metric.inner_emb ..).trans orthogonal, (Metric.norm_emb ..).trans one,
    (Metric.norm_emb ..).trans root, ⟨nofun, ?_⟩, fun 𝔞 same => ?_⟩
  · refine (congrArg (IsCanonical _ · 2) (funext ?_)).mp chain
    rintro (_ | _ | _ | _) <;> rfl
  · refine no_submodule (Submodule.map (LinearMap.pi fun _ => Algebra.linearMap (𝓞 E) E) 𝔞)
      (SetLike.coe_injective (.trans (Set.ext fun _ => ⟨?_, ?_⟩) same.symm))
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

end ModuleLattices

end QL
