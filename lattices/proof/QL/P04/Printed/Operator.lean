/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P04.Lemmas.Coords
import QL.P04.Hybrid.Haar
import QL.Gauss.Family.Tilted
import QL.P04.Prelim.Lattice
import QL.P04.Prelim.Wishart
public import QL.P04.Prelim.Basic
import QL.Prob.Measure.Density
public import QL.Gauss.Sum.Basic
import QL.Analysis.Operator.DetTrace
public import QL.Lattice.Euclid.Basic
public import QL.Analysis.Operator.Sqrt
public import Crypto.Lang.Laws
public import Mathlib.NumberTheory.NumberField.Basic
public import QL.Analysis.Measure.Integrable
public import QL.Lattice.Euclid.Sub.Quot
public import QL.Lattice.Gauss.Mass.Coords

/-! # Paper 4, Section 2 as printed: operators on Euclidean spaces, and their Gram matrices on a basis -/

public section

namespace QL.P04.Printed

open MeasureTheory Matrix Real Euclid Module
open scoped MatrixOrder InnerProductSpace

section Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι κ : Type}

theorem measurable_gramOp [Countable ι] (c : ι → V) : Measurable (gramOp c) :=
  .of_eval fun _ => .of_eval fun _ => Continuous.measurable (by simp only [gramOp_apply]; fun_prop)

variable [Fintype ι] (b : Basis ι ℝ V) {Ω : V →L[ℝ] V}

variable [DecidableEq ι]

/-- The Gaussian sum over a lattice with the basis `b`. -/
theorem formMass_gramOp (h : (gramOp b Ω).PosDef) {c : ℝ} (hc : 0 < c) : formMass (c⁻¹ • gramOp b Ω) 0 - 1 =
    ∑' w : {w // w ∈ Submodule.span ℤ (Set.range b) ∧ w ≠ 0}, exp (-π * ⟪w.1, Ω w⟫_ℝ / c) := by
  let φ := (b.restrictScalars ℤ).equivFun
  rw [formMass_zero_sub_one (h.smul (inv_pos.2 hc)), gaussianSum,
    ← (Equiv.subtypeSubtypeEquivSubtypeInter _ (· ≠ 0)).tsum_eq,
    ← (φ.toEquiv.subtypeEquiv (p := fun w => w.1 ≠ 0) (by simp)).tsum_eq]
  refine tsum_congr fun w => congrArg exp ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_eq_inv_mul, ← Operator.qf_eq, ← quad_gramOp b]
  refine congrArg (fun x => -π * (c⁻¹ * quad (gramOp b Ω) x)) (funext fun i => ?_)
  simpa [φ] using b.restrictScalars_repr_apply ℤ w.1 i

/-- The lattice with the basis `b`, with the norm that is given by `Ω`. -/
theorem dmin_gramOp {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (h : (gramOp b Ω).PosDef) {S : V →ₗ[ℝ] W}
    (hS : ∀ x y, ⟪S x, S y⟫_ℝ = ⟪x, Ω y⟫_ℝ) :
    minNormalizedDet (linearImage S (.span ℤ (Set.range b))) = dminG (gramOp b Ω) := by
  have e : gram ℝ (S ∘ b) = gramOp b Ω := Matrix.ext fun a c => hS ..
  rw [linearImage, Submodule.map_span, ← Set.range_comp, ← e]
  exact dmin_span (linearIndependent_of_posDef_gram (e ▸ h))

variable [FiniteDimensional ℝ V]

/-- The coordinates as a continuous linear equivalence. -/
@[expose] noncomputable def coordEquiv : V ≃L[ℝ] ι → ℝ :=
  (LinearEquiv.ofBijective _ (dualCoords_bijective b)).toContinuousLinearEquiv

theorem rhoM_dualCoords (Ω : V →L[ℝ] V) (y : V) : rhoM (gramOp b Ω) (dualCoords (innerₗ V) b y) = rhoOp Ω y := by
  rw [rhoM, rhoOp, Operator.qf_eq, inner_inverse b, quad_apply]

theorem measurable_gramOpEquiv_symm : Measurable (gramOpEquiv b).symm :=
  have : OpensMeasurableSpace (Matrix ι ι ℝ) := inferInstanceAs (OpensMeasurableSpace (ι → ι → ℝ))
  (gramOpEquiv b).symm.continuous.measurable

omit [Fintype ι] [DecidableEq ι] in
/-- `N^(1/2)` carries the form `N` to the inner product. -/
theorem IsPosDef.inner_sqrt {N : V →L[ℝ] V} (h : IsPosDef N) (x y : V) :
    ⟪(CFC.sqrt N).toLinearMap x, (CFC.sqrt N).toLinearMap y⟫_ℝ = ⟪x, N y⟫_ℝ :=
  Operator.inner_sqrt h.nonneg x y

variable [MeasurableSpace V] [BorelSpace V]

omit [Fintype ι] [DecidableEq ι] in
/-- PAPER. P04 Section 2.1: `D_√Σ` has the density `det(Σ)^(-1/2) ρ_√Σ`. -/
theorem normal_density {S : V →L[ℝ] V} (hS : IsPosDef S) :
    normal S = volume.withDensity fun y => .ofReal ((√S.det)⁻¹ * rhoOp S y) := by
  simp only [normal_eq_withDensity hS, inv_mul_eq_div]

theorem normal_map {H : V →L[ℝ] V} (hH : IsPosDef H) : (normal H).map (dualCoords (innerₗ V) b) = normalVec
    (gramOp b H) := by
  let o := stdOrthonormalBasis ℝ V
  have gram_one : gramOp o.toBasis 1 = 1 := by ext; simp [gramOp_apply, orthonormal_iff_ite.1 o.orthonormal, one_apply]
  have det_eq : (gramOp o.toBasis H).det = H.det := by rw [det_gramOp, gram_one, det_one, one_mul]
  have volume_eq : (volume : Measure V).map (dualCoords (innerₗ V) o.toBasis) = volume :=
    (funext fun y => funext fun a => (o.repr_apply_apply y a).symm : ⇑(dualCoords (innerₗ V) o.toBasis) = _ ∘ _) ▸
      ((PiLp.volume_preserving_ofLp _).comp o.measurePreserving_repr).map_eq
  have pos := (posDef_gramOp o.toBasis).2 hH
  have orthonormal : (normal H).map (dualCoords (innerₗ V) o.toBasis) = normalVec (gramOp o.toBasis H) := by
    simp only [normal_density hH, ← rhoM_dualCoords o.toBasis]
    rw [map_withDensity_comp _ (continuous_dualCoords _).measurable (f := fun y =>
        .ofReal ((√H.det)⁻¹ * rhoM (gramOp o.toBasis H) y))
      ((measurable_exponent_right _).exp.const_mul _).ennreal_ofReal, volume_eq, P04.normal_density pos, det_eq]
  let T : Matrix ι _ ℝ := .of fun a => o.toBasis.repr (b a)
  have change (y) : dualCoords (innerₗ V) b y = T *ᵥ dualCoords (innerₗ V) o.toBasis y :=
    funext fun a => inner_eq_dot_dualCoords o.toBasis _ _
  rw [gramOp_comb (T := T) fun a => (o.toBasis.sum_repr _).symm, ← normalVec_map pos.posSemidef, ← orthonormal,
    Measure.map_map (by fun_prop) (continuous_dualCoords _).measurable, funext change]
  rfl

/-- Definition 2.7 in coordinates. -/
theorem wishart_map (R : ℕ) {H : V →L[ℝ] V} (hH : IsPosDef H) :
    (wishart R H).map (gramOp b) = wishartLaw R (gramOp b H) := by
  have m := (continuous_dualCoords b).measurable
  have : IsProbabilityMeasure (normal H) := (Measure.isProbabilityMeasure_map_iff m.aemeasurable).1
    (normal_map b hH ▸ inferInstance)
  rw [wishart, wishart_eq ((posDef_gramOp b).2 hH).posSemidef, rows, ← normal_map b hH,
    ← Measure.pi_map_pi fun _ => m.aemeasurable,
    Measure.map_map (measurable_gramOp _)
      (continuous_finsetSum _ fun r _ => ((InnerProductSpace.rankOne ℝ).continuous.comp (continuous_apply r)).clm_apply
      (continuous_apply r)).measurable, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext Z a c
  simp only [Function.comp, gramOp_apply, _root_.sum_apply, inner_sum, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_congr rfl fun r _ =>
    (inner_smul_right ..).trans ((mul_comm ..).trans (congrArg _ (real_inner_comm ..)))

theorem isProb_wishart (R : ℕ) {H : V →L[ℝ] V} (hH : IsPosDef H) : IsProbabilityMeasure (wishart R H) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_gramOp (finBasis ℝ V)).aemeasurable).1
    (wishart_map (finBasis ℝ V) R hH ▸ inferInstance)

omit [MeasurableSpace V] [BorelSpace V] [DecidableEq ι] [Fintype ι] in
/-- A closed sum `𝒦` of a lattice and a subspace that spans `V` is `ℤ^a ⊕ ℝ^b` in suitable coordinates. -/
theorem exists_coords {Λ : Submodule ℤ V} (hΛ : Λ.FG) (W : Submodule ℝ V) {K : Submodule ℤ V}
    (hK : K = Λ ⊔ W.restrictScalars ℤ) (hc : IsClosed (K : Set V)) (hs : linearSpan K = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ V) (s : Set ι),
      ∀ y, y ∈ K ↔ ∀ a ∉ s, (round (dualCoords (innerₗ V) b y a) : ℝ) = dualCoords (innerₗ V) b y a := by
  let ϖ := Wᗮ.orthogonalProjectionOnto
  let Γ : Submodule ℤ Wᗮ := Λ.map (ϖ.toLinearMap.restrictScalars ℤ)
  have rest (y) : y - (ϖ y).1 ∈ W := W.orthogonal_orthogonal.le (Wᗮ.sub_starProjection_mem_orthogonal y)
  have mem_iff (y) : y ∈ K ↔ ϖ y ∈ Γ := by
    rw [hK, Submodule.mem_sup]
    refine ⟨fun ⟨x, hx, w, hw, e⟩ => ⟨x, hx, ?_⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, y - x, ?_, by simp⟩⟩
    · rw [← e, map_add, Wᗮ.orthogonalProjectionOnto_eq_zero_iff.2 (Submodule.le_orthogonal_orthogonal _ hw), add_zero]
      rfl
    · have := rest (y - x)
      rwa [map_sub, ← show ϖ x = ϖ y from e, sub_self, ZeroMemClass.coe_zero, sub_zero] at this
  have fixed (u : Wᗮ) : ϖ u = u := Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self u
  have closed : IsClosed (Γ : Set Wᗮ) := by
    have : (Γ : Set Wᗮ) = Subtype.val ⁻¹' K :=
      Set.ext fun u => by rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, mem_iff, fixed]
    exact this ▸ hc.preimage continuous_subtype_val
  have : Module.Finite ℤ Γ := .of_fg (hΛ.map _)
  have : Countable Γ := Finsupp.Countable.of_moduleFinite (R := ℤ)
  have : CompleteSpace Wᗮ := FiniteDimensional.complete ℝ _
  have := closed.completeSpace_coe
  have : DiscreteTopology Γ := by
    obtain ⟨x, y, hy⟩ :=
      nonempty_interior_of_iUnion_of_closed (fun x : Γ => isClosed_singleton (x := x)) (Set.iUnion_of_singleton _)
    obtain rfl : y = x := Set.mem_singleton_iff.1 (interior_subset hy)
    refine discreteTopology_of_isOpen_singleton_zero ?_
    simpa using (isOpen_singleton_iff_nhds_eq_pure y).2
      (by simpa [mem_interior_iff_mem_nhds, le_antisymm_iff, pure_le_nhds] using hy)
      |>.preimage (f := (· + y)) (by fun_prop)
  have : IsZLattice ℝ Γ := ⟨eq_top_iff.2 fun u _ => by
    have : u.1 ∈ (Submodule.span ℝ (Γ : Set Wᗮ)).comap ϖ.toLinearMap :=
      (show linearSpan K ≤ (Submodule.span ℝ (Γ : Set Wᗮ)).comap ϖ.toLinearMap from
        Submodule.span_le.2 fun y hy => Submodule.subset_span (s := (Γ : Set Wᗮ)) ((mem_iff y).1 hy)) (hs.ge trivial)
    exact fixed u ▸ this⟩
  let c₀ := Module.Free.chooseBasis ℤ Γ
  let c := ((finBasis ℝ W).prod (c₀.ofZLatticeBasis ℝ Γ)).map (W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal)
  have nd : (innerₗ V).Nondegenerate :=
    ⟨fun x hx => inner_self_eq_zero.1 (hx x), fun x hx => inner_self_eq_zero.1 (hx x)⟩
  let b := LinearMap.BilinForm.dualBasis (innerₗ V) nd c
  have coords_eq (y a) : dualCoords (innerₗ V) b y a = c.repr y a := by
    conv_lhs => rw [← c.sum_repr y]
    simp [dualCoords_apply, show ∀ d, ⟪b a, c d⟫_ℝ = _ from LinearMap.BilinForm.apply_dualBasis_left nd c a,
      -Basis.sum_repr, -Fintype.sum_sum_type]
  have repr_eq (y a) : c.repr y (.inr a) = (c₀.ofZLatticeBasis ℝ Γ).repr (ϖ y) a := by
    have e : (W.prodEquivOfIsCompl Wᗮ W.isCompl_orthogonal).symm y = (⟨_, rest y⟩, ϖ y) :=
      (LinearEquiv.symm_apply_eq _).2 (by simp)
    simp [c, e]
  refine ⟨_, inferInstance, b, Set.range .inl, fun y => ?_⟩
  rw [mem_iff, ← SetLike.ext_iff.1 (c₀.ofZLatticeBasis_span ℝ), Basis.mem_span_iff_repr_mem]
  refine ⟨fun H a ha => ?_, fun H a => ⟨_, by simpa [coords_eq, repr_eq] using H (.inr a) (by simp)⟩⟩
  rcases a with a | a
  · exact absurd ⟨a, rfl⟩ ha
  · obtain ⟨z, hz⟩ := H a
    simp [coords_eq, repr_eq, ← hz]

private theorem lineHaar_add {p : Prop} {x : ℝ} (hx : ¬p → (round x : ℝ) = x) :
    (lineHaar p).map (x + ·) = lineHaar p := by
  unfold lineHaar
  split_ifs with h
  · exact map_add_left_eq_self _ _
  · rw [Measure.map_map (by fun_prop) .of_discrete]
    nth_rw 2 [← map_add_left_eq_self Measure.count (round x)]
    rw [Measure.map_map .of_discrete .of_discrete]
    congr 1 with z
    simp [hx h]

omit [DecidableEq ι] in
/-- In these coordinates, a Haar measure of `𝒦` is a multiple of the product measure. -/
theorem haar_eq_smul {s : Set ι} {K : Submodule ℤ V} (hc : IsClosed (K : Set V))
    (hK : ∀ y, y ∈ K ↔ ∀ a ∉ s, (round (dualCoords (innerₗ V) b y a) : ℝ) = dualCoords (innerₗ V) b y a) (μ : Measure K)
    [μ.IsAddHaarMeasure] :
    ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ (c • μ.map Subtype.val).map (dualCoords (innerₗ V) b) = haar s := by
  let φ := coordEquiv b
  have he : Topology.IsClosedEmbedding fun y : K => dualCoords (innerₗ V) b y :=
    φ.toHomeomorph.isClosedEmbedding.comp hc.isClosedEmbedding_subtypeVal
  have hm := he.measurableEmbedding
  have := hc.locallyCompactSpace
  have (p : Prop) : IsLocallyFiniteMeasure (lineHaar p) := by
    unfold lineHaar
    split_ifs
    · infer_instance
    · have : IsFiniteMeasureOnCompacts ((Measure.count : Measure ℤ).map ((↑) : ℤ → ℝ)) := ⟨fun A hA => by
        rw [Measure.map_apply .of_discrete hA.measurableSet]
        exact Measure.count_apply_lt_top.2 (Int.isClosedEmbedding_coe_real.isCompact_preimage hA).finite_of_discrete⟩
      infer_instance
  have : IsLocallyFiniteMeasure (haar s) := by rw [haar_eq]; infer_instance
  let ν : Measure K := (haar s).comap fun y => dualCoords (innerₗ V) b y
  have : IsFiniteMeasureOnCompacts ν := ⟨fun A hA => by
    rw [hm.comap_apply]
    exact (hA.image he.continuous).measure_lt_top⟩
  have : ν.IsAddLeftInvariant := (forall_measure_preimage_add_iff ν).1 fun g A hA => by
    have h : (haar s).map (dualCoords (innerₗ V) b g + ·) = haar s := by
      rw [haar_eq]
      exact (measurePreserving_pi _ _ fun a => ⟨by fun_prop, lineHaar_add ((hK g).1 g.2 a)⟩).map_eq
    rw [hm.comap_apply, hm.comap_apply]
    nth_rw 2 [← h]
    rw [Measure.map_apply (by fun_prop) (hm.measurableSet_image' hA)]
    congr 1 with x
    refine ⟨fun ⟨y, hy, e⟩ => ⟨g + y, hy, e ▸ map_add φ g.1 y.1⟩, fun ⟨y, hy, e⟩ => ⟨y - g, by simpa using hy, ?_⟩⟩
    exact (map_sub φ y.1 g.1).trans (sub_eq_of_eq_add' e)
  have e : (Measure.addHaarScalarFactor ν μ • μ.map Subtype.val).map (dualCoords (innerₗ V) b) = haar s := by
    rw [← Measure.map_smul _ measurable_subtype_coe.aemeasurable, ← Measure.isAddLeftInvariant_eq_smul ν μ,
      Measure.map_map (continuous_dualCoords b).measurable measurable_subtype_coe]
    refine (hm.map_comap _).trans (Measure.restrict_eq_self_of_ae_mem ((ae_haar_int s).mono fun x hx => ?_))
    obtain ⟨y, rfl⟩ := (dualCoords_bijective b).2 x
    exact ⟨⟨y, (hK y).2 hx⟩, rfl⟩
  refine ⟨Measure.addHaarScalarFactor ν μ, fun c => NeZero.ne (haar s) ?_, ENNReal.coe_ne_top, e⟩
  rw [← e, ENNReal.coe_eq_zero.1 c]
  simp

/-- `D_(𝒦,√Ω)` in coordinates in which `𝒦` is `ℤ^a ⊕ ℝ^b`, for any Haar measure of `𝒦`. -/
theorem dgauss_map {s : Set ι} {K : Submodule ℤ V} (hc : IsClosed (K : Set V))
    (hK : ∀ y, y ∈ K ↔ ∀ a ∉ s, (round (dualCoords (innerₗ V) b y a) : ℝ) = dualCoords (innerₗ V) b y a) (μ : Measure K)
      [μ.IsAddHaarMeasure]
    (Ω : V →L[ℝ] V) : (dgauss (μ.map Subtype.val) Ω).map (dualCoords (innerₗ V) b) = P04.dgauss s (gramOp b Ω) := by
  obtain ⟨c, c₀, c₁, e⟩ := haar_eq_smul b hc hK μ
  rw [P04.dgauss, ← e, ← map_tilted_comp _ (continuous_dualCoords b).measurable (measurable_exponent_right _),
    tilted_smul c₀ c₁ ((measurable_exponent_right _).fun_comp (continuous_dualCoords b).measurable)]
  simp only [dgauss, inner_inverse b, quad_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- PAPER. P04 Section 2.1: `D_(𝒦,√Σ)` is a probability distribution, for every Haar measure of a closed subgroup `𝒦`
that is the sum of a lattice and a subspace and spans `V`. -/
theorem isProb_dgauss {Λ K : Submodule ℤ V} (hΛ : IsDiscreteLattice Λ) (W : Submodule ℝ V)
    (hK : K = Λ ⊔ W.restrictScalars ℤ) (hs : linearSpan K = ⊤) (hc : IsClosed (K : Set V)) (μ : Measure K)
    [μ.IsAddHaarMeasure] {S : V →L[ℝ] V} (hS : IsPosDef S) : IsProbabilityMeasure (dgauss (μ.map Subtype.val) S) := by
  classical
  obtain ⟨ι, _, b, s, mem⟩ := exists_coords (Module.Finite.iff_fg.1 (have := hΛ; inferInstance)) W hK hc hs
  exact (Measure.isProbabilityMeasure_map_iff (continuous_dualCoords b).measurable.aemeasurable).1
    (dgauss_map b hc mem μ S ▸ P04.isProb_dgauss s ((posDef_gramOp b).2 hS))

omit [Fintype ι] [DecidableEq ι] in
/-- PAPER. P04 Section 2.1: for a lattice `L`, `D_(L,√(s² I))` is the distribution `D_(L,s)`. -/
theorem dgauss_lattice {L : Submodule ℤ V} (h : IsDiscreteLattice L) {s : ℝ} (hs : 0 < s) :
    dgauss ((Measure.count : Measure L).map Subtype.val) (s ^ 2 • 1) =
      (latticeGaussian L s 0).toMeasure.map Subtype.val := by
  have : DiscreteTopology L := h
  have summable : GaussSummable fun y : L => ‖(y : V) - 0‖ ^ 2 / s ^ 2 := by
    simpa only [sub_zero, add_zero] using! summable_rho h hs 0
  have inverse : Ring.inverse (s ^ 2 • (1 : V →L[ℝ] V)) = (s ^ 2)⁻¹ • 1 := Operator.inv_smul_one (by positivity)
  rw [latticeGaussian, toMeasure_gaussianLaw summable, dgauss, ← map_tilted_comp _ measurable_subtype_coe (by fun_prop)]
  simp [inverse, inner_smul_right, div_eq_inv_mul]

/-- The image of `D_(𝒦,√Ω)` under a map `T` of `𝒦` onto itself is `D_(𝒦,√(TΩTᵀ))`. -/
theorem dgauss_map_mulVec {s : Set ι} {K : Submodule ℤ V} (hc : IsClosed (K : Set V))
    (hK : ∀ y, y ∈ K ↔ ∀ a ∉ s, (round (dualCoords (innerₗ V) b y a) : ℝ) = dualCoords (innerₗ V) b y a)
      {T : Matrix ι ι ℝ}
    (hT : IsUnit T.det)
    (onto : ∀ x : ι → ℝ, (∀ a ∉ s, (round (x a) : ℝ) = x a) ↔ ∀ a ∉ s, (round ((T *ᵥ x) a) : ℝ) = (T *ᵥ x) a)
    (Ω : V →L[ℝ] V) : (P04.dgauss s (gramOp b Ω)).map (T *ᵥ ·) = P04.dgauss s (T * gramOp b Ω * Tᵀ) := by
  let b' := b.map (toLinearEquiv b Tᵀ (by rwa [det_transpose]))
  have comb (a) : b' a = ∑ d, T a d • b d := toLin_self b b Tᵀ a
  have moved : ⇑(dualCoords (innerₗ V) b') = (T *ᵥ ·) ∘ dualCoords (innerₗ V) b := by
    ext y a
    simp [dualCoords_apply, comb, mulVec, dotProduct]
  have := hc.locallyCompactSpace
  rw [← dgauss_map b hc hK .addHaar, Measure.map_map (by fun_prop) (continuous_dualCoords b).measurable, ← moved,
    dgauss_map b' hc (fun y => by rw [hK, onto, moved]; rfl), gramOp_comb comb]

end Operator

/-! ## Subspaces of one Euclidean space -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι κ : Type}
  {V W : Submodule ℝ E}

/-- The projections of the vectors `c a` to `V` are a basis of `V`. -/
@[expose] def Frames (V : Submodule ℝ E) (c : ι → E) : Prop := ∃ b : Basis ι ℝ V, ⇑b = proj V c

theorem inner_tr (u : W) (y : V) : ⟪tr W V u, y⟫_ℝ = ⟪u, tr V W y⟫_ℝ :=
  (V.inner_orthogonalProjectionOnto_eq_of_mem_right y u.1).trans
    (W.inner_orthogonalProjectionOnto_eq_of_mem_left u y.1).symm

theorem inner_proj (c : ι → E) (a : ι) (y : V) : ⟪proj V c a, y⟫_ℝ = ⟪c a, y.1⟫_ℝ :=
  V.inner_orthogonalProjectionOnto_eq_of_mem_right y _

theorem coe_proj {c : ι → E} {a : ι} (h : c a ∈ V) : (proj V c a).1 = c a := Submodule.starProjection_eq_self_iff.2 h

theorem coe_tr {u : W} (h : u.1 ∈ V) : (tr W V u).1 = u.1 := Submodule.starProjection_eq_self_iff.2 h

theorem tr_proj (h : W ≤ V) (c : ι → E) (a : ι) : tr V W (proj V c a) = proj W c a :=
  Submodule.orthogonalProjectionOnto_starProjection_of_le h _

theorem tr_proj_of_mem {c : ι → E} {a : ι} (h : c a ∈ W) : tr W V (proj W c a) = proj V c a :=
  congrArg V.orthogonalProjectionOnto (coe_proj h)

theorem adjoint_tr : (tr W V).adjoint = tr V W :=
  ((ContinuousLinearMap.eq_adjoint_iff ..).2 inner_tr).symm

theorem adjoint_shearOp {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (p : V →L[ℝ] F) (X : W →L[ℝ] F) (y : V) : (shearOp p X).adjoint y = y + p.adjoint (X (tr V W y)) := by
  rw [shearOp, map_add, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
  simp [ContinuousLinearMap.adjoint_comp, adjoint_tr]

theorem conj_tr (Ω : V →L[ℝ] V) : Operator.conj (tr W V) Ω = tr V W ∘L Ω ∘L tr W V := by
  rw [Operator.conj_apply, adjoint_tr]

theorem IsPosDef.compress {Ω : V →L[ℝ] V} (h : IsPosDef Ω) (le : W ≤ V) : IsPosDef (compress W Ω) :=
  Printed.compress.eq_1 W Ω ▸ conj_tr (W := W) Ω ▸ h.conj fun x y same =>
    Subtype.ext ((coe_tr (le x.2)).symm.trans ((congrArg _ same).trans (coe_tr (le y.2))))

/-- The compression to a subspace that contains the vectors `c (e a)`. -/
theorem gramOp_compress {c : ι → E} {e : κ → ι} (h : ∀ a, c (e a) ∈ W) (Ω : V →L[ℝ] V) :
    gramOp (proj W (c ∘ e)) (compress W Ω) = (gramOp (proj V c) Ω).submatrix e e := by
  ext a d
  simp only [gramOp_apply, submatrix_apply, compress, ContinuousLinearMap.comp_apply, ← inner_tr]
  rw [tr_proj_of_mem (c := c ∘ e) (h a), tr_proj_of_mem (c := c ∘ e) (h d)]
  rfl

/-- An operator on the block `W`, to which the vectors `c (inr a)` are orthogonal, as an operator on `V`. -/
theorem gramOp_extend (le : W ≤ V) {c : ι ⊕ κ → E} (ortho : ∀ a, proj W c (.inr a) = 0) (D : W →L[ℝ] W) :
    gramOp (proj V c) (tr W V ∘L D ∘L tr V W) = fromBlocks (gramOp (proj W (c ∘ .inl)) D) 0 0 0 := by
  ext a d
  rw [gramOp_apply, ContinuousLinearMap.comp_apply, ← inner_tr, ContinuousLinearMap.comp_apply, tr_proj le,
    tr_proj le]
  rcases a with a | a <;> rcases d with d | d
  exacts [rfl, by simp [ortho], by simp [ortho], by simp [ortho]]

theorem frames_span {c : ι → E} (h : LinearIndependent ℝ c) (e : V = .span ℝ (Set.range c)) : Frames V c := by
  subst e
  refine ⟨.span h, funext fun a => Subtype.ext ?_⟩
  rw [Basis.span_apply, coe_proj (Submodule.subset_span (Set.mem_range_self a))]

theorem inside_span {c : ι → E} {X : Submodule ℤ E} (e : X = .span ℤ (Set.range c)) :
    inside X = .span ℤ (Set.range (proj (linearSpan X) c)) := by
  have hc (a) : (proj (linearSpan X) c a).1 = c a :=
    coe_proj (Submodule.subset_span (e ▸ Submodule.subset_span ⟨a, rfl⟩))
  refine Submodule.map_injective_of_injective (f := (linearSpan X).subtype.restrictScalars ℤ) Subtype.val_injective ?_
  rw [inside, Submodule.map_comap_eq_self fun x hx => ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩, Submodule.map_span,
    ← Set.range_comp]
  exact e.trans (congrArg (Submodule.span ℤ <| Set.range ·) (funext hc).symm)

theorem proj_eq_zero {c : ι → E} {a : ι} {s : Set E} (le : W ≤ .span ℝ s) (h : ∀ x ∈ s, ⟪c a, x⟫_ℝ = 0) :
    proj W c a = 0 :=
  W.orthogonalProjectionOnto_eq_zero_iff.2 (Submodule.orthogonal_le le
    (Submodule.isOrtho_span.2 (fun _ hx _ hy => hx ▸ h _ hy) (Submodule.mem_span_singleton_self _)))

theorem measurable_compress : Measurable (compress W : (V →L[ℝ] V) → W →L[ℝ] W) :=
  (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).measurable

section Wishart

variable [MeasurableSpace E] [BorelSpace E]

/-- Lemma 2.8 (a) for the compression of an operator. -/
theorem wishart_compress (R : ℕ) (le : W ≤ V) {H : V →L[ℝ] V} (hH : IsPosDef H) :
    (wishart R H).map (compress W) = wishart R (compress W H) := by
  let b := finBasis ℝ V
  let c := finBasis ℝ W
  let T : Matrix _ _ ℝ := .of fun a => b.repr (tr W V (c a))
  have gram (Ω) : gramOp c (compress W Ω) = T * gramOp b Ω * Tᵀ := by
    rw [← gramOp_comb (c' := fun a => tr W V (c a)) (T := T) fun a => (b.sum_repr _).symm]
    exact Matrix.ext fun _ _ => (inner_tr ..).symm
  have : MeasurableSpace.CountablySeparated (Matrix (Fin (finrank ℝ W)) (Fin (finrank ℝ W)) ℝ) :=
    inferInstanceAs (MeasurableSpace.CountablySeparated (_ → _ → ℝ))
  refine ((measurable_gramOp c).measurableEmbedding (gramOpEquiv c).injective).map_injective ?_
  rw [wishart_map c R (hH.compress le), gram, ← wi_image R ((posDef_gramOp b).2 hH).posSemidef, ← wishart_map b R hH,
    Measure.map_map (measurable_gramOp c) measurable_compress, Measure.map_map (by fun_prop) (measurable_gramOp b)]
  exact congrArg (Measure.map · _) (funext gram)

end Wishart

section Along

variable {Λ' Λ : Submodule ℤ E}

/-- `V''`, the span of `pr(Λ)`, is orthogonal to `V' = span Λ'`. -/
theorem sp_along_le_orthogonal : linearSpan (quotientLattice Λ' Λ) ≤ (linearSpan Λ')ᗮ :=
  Submodule.span_le.2 fun _ ⟨x, _, e⟩ => e ▸ Submodule.starProjection_apply_mem _ x

theorem sp_along_le (h : Λ' ≤ Λ) : linearSpan (quotientLattice Λ' Λ) ≤ linearSpan Λ :=
  (sp_along _ _ h).le.trans inf_le_left

/-- If the vectors `c a`, `a ∈ s`, are a basis of `Λ'`, the other basis vectors of `Λ` project to a basis of `pr(Λ)`. -/
theorem frames_along {c : ι → E} (hc : LinearIndependent ℝ c) {s : Set ι} {σ : κ → ι} (hσ : σ.Injective)
    (hs : Disjoint (Set.range σ) s) (h' : Λ' = .span ℤ (c '' s)) (h : Λ = .span ℤ (c '' (Set.range σ ∪ s))) :
    Frames (linearSpan (quotientLattice Λ' Λ)) (c ∘ σ) ∧
      inside (quotientLattice Λ' Λ) = .span ℤ (Set.range (proj (linearSpan (quotientLattice Λ' Λ)) (c ∘ σ))) := by
  let ϖ := (linearSpan Λ')ᗮ.starProjection
  have ker : LinearMap.ker (ϖ : E →ₗ[ℝ] E) = .span ℝ (c '' s) := by
    ext x
    exact projAlong_eq_zero_iff.trans (by rw [h', Submodule.span_span_of_tower])
  have li : LinearIndependent ℝ (ϖ ∘ c ∘ σ) :=
    (hc.comp σ hσ).map (f := (ϖ : E →ₗ[ℝ] E)) (by rw [ker, Set.range_comp]; exact hc.disjoint_span_image hs)
  have basis : quotientLattice Λ' Λ = .span ℤ (Set.range (ϖ ∘ c ∘ σ)) := by
    rw [quotientLattice, linearImage, h, Submodule.map_span, Set.image_union, Set.image_union, Submodule.span_union,
      ← Set.range_comp, ← Set.range_comp]
    refine sup_eq_left.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    have : ϖ x = 0 := ker.ge (Submodule.subset_span hx)
    exact this.symm ▸ zero_mem _
  have same : proj (linearSpan (quotientLattice Λ' Λ)) (ϖ ∘ c ∘ σ) = proj (linearSpan (quotientLattice Λ' Λ)) (c ∘ σ) :=
    funext fun a =>
    Submodule.orthogonalProjectionOnto_starProjection_of_le sp_along_le_orthogonal _
  refine ⟨?_, same ▸ inside_span basis⟩
  rw [Frames, ← same]
  exact frames_span li (by rw [basis, linearSpan, Submodule.span_span_of_tower])

end Along

variable [Fintype ι] [Fintype κ] {c : ι → E} {σ : κ → ι}

theorem Frames.posDef_iff (h : Frames V c) {Ω : V →L[ℝ] V} : (gramOp (proj V c) Ω).PosDef ↔ IsPosDef Ω := by
  obtain ⟨b, e⟩ := h
  rw [← e, posDef_gramOp]

theorem Frames.le_iff (h : Frames V c) {Ω Ω' : V →L[ℝ] V} : gramOp (proj V c) Ω ≤ gramOp (proj V c) Ω' ↔ Ω ≤ Ω' := by
  obtain ⟨b, e⟩ := h
  rw [← e, gramOp_le_iff]

theorem Frames.injective (h : Frames V c) : Function.Injective (gramOp (proj V c)) := by
  obtain ⟨b, e⟩ := h
  classical
  exact e ▸ (gramOpEquiv b).injective

theorem Frames.surjective [DecidableEq ι] (h : Frames V c) : Function.Surjective (gramOp (proj V c)) := by
  obtain ⟨b, e⟩ := h
  exact e ▸ (gramOpEquiv b).surjective

/-- The Schur complement onto a block `W` that is orthogonal to the basis vectors outside `σ`. -/
theorem Frames.gramOp_schur [DecidableEq ι] [DecidableEq κ] (h : Frames V c) (h' : Frames W (c ∘ σ)) (le : W ≤ V)
    (hσ : σ.Injective) (h0 : ∀ a ∉ Set.range σ, proj W c a = 0) (Ω : V →L[ℝ] V) :
    gramOp (proj W (c ∘ σ)) (schur W Ω) = sch σ (gramOp (proj V c) Ω) := by
  obtain ⟨b, eb⟩ := h
  obtain ⟨b', eb'⟩ := h'
  have down (a) : tr V W (b a) = proj W c a := eb ▸ tr_proj le c a
  have hb (a) : tr V W (b (σ a)) = b' a := (down _).trans (congrFun eb' a).symm
  have pull (a) (x : ι → ℝ) : dualCoords (innerₗ V) b (tr W V (b' a)) ⬝ᵥ x = ∑ d, gramOp b' 1 a d * x (σ d) := by
    refine (Fintype.sum_of_injective σ hσ _ _ (fun d hd => ?_) fun d => ?_).symm
    · rw [dualCoords_apply, innerₗ_apply_apply, real_inner_comm, inner_tr, down, h0 d hd, inner_zero_right, zero_mul]
    · rw [dualCoords_apply, innerₗ_apply_apply, real_inner_comm, inner_tr, hb]
      rfl
  have symm (a d) : gramOp b' 1 a d = gramOp b' 1 d a := real_inner_comm ..
  have block : gramOp b' (compress W (Ring.inverse Ω)) = gramOp b' 1 * (gramOp b Ω)⁻¹.submatrix σ σ * gramOp b' 1 := by
    ext a d
    refine ((inner_tr ..).symm.trans (inner_inverse b Ω _ (tr W V (b' d)))).trans ?_
    simp only [pull, mulVec, dotProduct_comm _ (dualCoords (innerₗ V) b _), Matrix.mul_assoc]
    simp only [Matrix.mul_apply, symm _ d, submatrix_apply, mul_comm _ (gramOp b' 1 d _)]
  rw [← eb, ← eb', schur, gramOp_inverse, block, Matrix.mul_inv_rev, Matrix.mul_inv_rev, sch, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_det_gramOp_one b'), Matrix.one_mul,
    nonsing_inv_mul_cancel_right _ _ (isUnit_det_gramOp_one b')]

end QL.P04.Printed

namespace QL.P04

open Density

open NumberField Module MeasureTheory Real

/-! ## Covariances -/

section
open ProbabilityTheory
open scoped InnerProductSpace

/-- PAPER. P04 Section 2.1: the covariance operator of `D_√Σ` is `Σ / (2 π)`. -/
theorem normal_covariance {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) (a : E) :
    ∫ x, ⟪a, x⟫_ℝ ∂QL.normal T = 0 ∧ ∫ x, ⟪a, x⟫_ℝ ^ 2 ∂QL.normal T = ⟪a, T a⟫_ℝ / (2 * π) :=
  ⟨integral_odd (by simp), integral_inner_sq_normal hT a⟩

end

end QL.P04
