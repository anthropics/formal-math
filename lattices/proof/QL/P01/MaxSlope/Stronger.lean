/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MaxSlope.Exterior
public import QL.P01.Absolute.Tensor
import QL.LinAlg.Gram.Schur
import QL.P01.Weyl.Dim
public import QL.P01.WeylLattice.Duality
import QL.P01.Absolute.Zhang
import QL.P01.MaxSlope.Main
import QL.P01.MaxSlope.Exist
import QL.LinAlg.Tensor.Exterior
import QL.P01.Square.PurityCore
import QL.Lattice.Hermitian.Isometry
import QL.P01.Weyl.Tab
import QL.Analysis.Asymp.Tactic.Rules
import QL.Lattice.Euclid.Sub.Primitive
import QL.Lattice.Hermitian.Degree.Product
import QL.LinAlg.Tensor.Family
import QL.LinAlg.Field.Rank
import QL.LinAlg.Tensor.Two
import QL.LinAlg.Matrix.Inverse
import QL.Lattice.Hermitian.Module.Adapted

/-! # Maximal slopes of exterior powers; the stronger bounds of Remark 25.18 -/

public section

namespace QL

open NumberField Matrix
open scoped Kronecker ComplexOrder

/-! ## Tensor products with a lattice of rank one -/

namespace Degree

variable {α : Type} [Lattice α] [BoundedOrder α] (D : Degree α) (s : ℝ)

/-- The degree function in which all slopes are raised by `s`. -/
@[expose] def shift : Degree α :=
  { D with
    deg x := D.deg x + s * D.rk x
    deg_bot := by simp [D.deg_bot, D.rk_bot]
    supermodular a b := by linarith [D.supermodular a b, D.mul_rk_modular s a b]
    finite_le c := by simpa using D.finite_le_sub (-s) c }

theorem slope_shift {a b : α} (h : a < b) : (D.shift s).slope a b = D.slope a b + s := by
  have := (D.rk_sub_pos h).ne'
  simp only [slope, shift]
  field_simp
  ring

theorem muMaxOn_shift (a b : α) : (D.shift s).muMaxOn a b = D.muMaxOn a b + s := by
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · rw [slope_shift _ _ hx.1, EReal.coe_add]
    exact add_le_add_left (D.slope_le_muMaxOn hx.1 hx.2) _
  · rw [← EReal.le_sub_iff_add_le (by simp) (by simp)]
    refine iSup₂_le fun x hx => (EReal.le_sub_iff_add_le (by simp) (by simp)).2 ?_
    rw [← EReal.coe_add, ← slope_shift _ _ hx.1]
    exact slope_le_muMaxOn _ hx.1 hx.2

end Degree

section Line

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The saturated submodules of `M ⊗ L`, for `L` of rank one, are the `W ⊗ L`, of slope `μ(W) + deg L`. -/
theorem HermitianLattice.exists_iso_tensor_line (M : HermitianLattice E ι 𝕜) {L : HermitianLattice E κ 𝕜}
    (hL : L.rank = 1) :
    ∃ e : Degree.Iso (M.degree.shift L.deg) (M.tensor L).degree, ∀ W, (e W).1 = tensorSpan W.1 L.carrierModule := by
  obtain ⟨w, hw, spans⟩ := finrank_eq_one_iff'.1 hL
  let f : (ι → E) →ₗ[E] ι × κ → E := tensorOfTwo.flip w.1
  have inj : Function.Injective f := fun x y e => funext fun i => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (mt Subtype.ext hw)
    exact mul_right_cancel₀ hj (congrFun e (i, j))
  have span_eq (X : Submodule (𝓞 E) (ι → E)) : Submodule.span E (tensorSpan X L.carrierModule : Set (ι × κ → E)) =
      (Submodule.span E (X : Set (ι → E))).map f := by
    rw [span_tensorSpan]
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨c, hc⟩ := spans ⟨y, hy⟩
      refine ⟨c • x, Submodule.smul_mem _ _ hx, funext fun p => ?_⟩
      simp [f, tensorOfTwo, ← show c • w.1 = y from congrArg Subtype.val hc]
    · rintro _ ⟨x, hx, rfl⟩
      exact Submodule.subset_span ⟨x, hx, w, w.2, rfl⟩
  let T (W : M.Saturated) : (M.tensor L).Saturated := ⟨_, isSat_tensor W (⊤ : L.Saturated)⟩
  have span_T (W : M.Saturated) : (T W).span = W.span.map f := span_eq _
  have le_iff (W W') : T W ≤ T W' ↔ W ≤ W' := by
    rw [← Sat.span_le_span, span_T, span_T, Submodule.map_le_map_iff_of_injective inj,
      Sat.span_le_span]
  have onto (Y) : T (M.saturatedCut (Y.span.comap f)) = Y := Sat.eq_of_span_eq <| by
    rw [span_T, show (M.saturatedCut _).span = _ from M.span_intersection _, ← Submodule.map_inf_eq_map_inf_comap,
      inf_eq_right]
    exact Y.span_le.trans (span_eq _).le
  have rk_L : QL.moduleRank L.carrierModule = 1 := hL
  have rk_T (W : M.Saturated) : QL.moduleRank (T W).1 = QL.moduleRank W.1 :=
    (rk_tensorSpan (M.fg_of_le W.2.le) L.finitelyGenerated).trans (by rw [rk_L, mul_one])
  have deg_T (W : M.Saturated) : (M.tensor L).metric.degree (T W).1 = M.metric.degree W.1 + L.deg * QL.moduleRank W.1 :=
    (M.metric.deg_tensorSpan L.metric (M.fg_of_le W.2.le) L.finitelyGenerated).trans (by simp [rk_L, mul_comm])
  refine ⟨⟨.ofMapLEIff T le_iff, Set.ext fun Y => iff_of_true ⟨_, onto Y⟩ (by simp), fun W => ?_, fun W => ?_⟩,
    fun _ => rfl⟩
  · exact (congrArg _ (Degree.rk_bot _)).trans (rk_T W).symm
  · exact (congrArg _ (Degree.deg_bot _)).trans ((add_zero _).trans (deg_T W).symm)

omit [DecidableEq ι] [DecidableEq κ] in
theorem HermitianLattice.muMax_tensor_line (M : HermitianLattice E ι 𝕜) {L : HermitianLattice E κ 𝕜} (hL : L.rank = 1) :
    (M.tensor L).muMax = M.muMax + L.deg :=
  (M.exists_iso_tensor_line hL).choose.muMax_eq.symm.trans (M.degree.muMaxOn_shift ..)

end Line

/-! ## The isometry `∧^a U → (∧^b U)^∨ ⊗ ∧^δ U` -/

variable {δ a b : ℕ} {E : Type} [Field E]

private theorem mapMat_idealPi {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {A : Matrix κ ι ℤ} (hA : A * Aᵀ = 1)
    {𝔞 : ι → FractionalIdealOf E} {𝔟 : κ → FractionalIdealOf E} (h : ∀ j i, A j i ≠ 0 → 𝔟 j = 𝔞 i) :
    imageUnder (A.map Int.cast) (directSumOfIdeals 𝔞) = directSumOfIdeals 𝔟 := by
  refine le_antisymm (fun _ ⟨x, hx, e⟩ => e ▸ intCast_mulVec_mem_idealPi h hx) fun y hy =>
    mem_imageUnder.2 ⟨_, intCast_mulVec_mem_idealPi (π := Aᵀ) (fun i j h0 => (h j i h0).symm) hy, ?_⟩
  have unit : A.map Int.cast * Aᵀ.map Int.cast = (1 : Matrix κ κ E) :=
    (Matrix.map_mul (f := Int.castRingHom E)).symm.trans (hA ▸ Matrix.map_one _ (map_zero _) (map_one _))
  rw [mulVec_mulVec, unit, one_mulVec]

variable [NumberField E] {𝕜 : Type} [RCLike 𝕜]

/-- For `a + b = δ` the exterior product induces an isometry of `∧^a U` onto `(∧^b U)^∨ ⊗ ∧^δ U`. -/
theorem HermitianLattice.hodge_isometry (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (h : a + b = δ) :
    (U.wedge a).IsIsometryOnto ((hodgeMat δ a b).map Int.cast) ((U.wedge b).dual.tensor (U.wedge δ)) := by
  refine ⟨?_, fun v x _ => ?_⟩
  · obtain ⟨𝔞, γ, hγ, hb⟩ := U.exists_isPseudoBasis_col
    have wedge_eq (c) :
        exteriorPowerModule c U.carrierModule =
          imageUnder (compound c γ) (directSumOfIdeals fun S => ∏ i ∈ S.1, 𝔞 i) := by
      rw [← exteriorPowerModule_directSumOfIdeals, ← exteriorPowerModule_imageUnder, ← hb.eq_mapMat_col]
    have prod_ne {c} (S : IndexSubset δ c) : ∏ i ∈ S.1, 𝔞 i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hb.ne i
    have unit := isUnit_det_compound (c := b) hγ
    change imageUnder _ (exteriorPowerModule a U.carrierModule) =
      tensorSpan (dualModule (exteriorPowerModule b U.carrierModule))
      (exteriorPowerModule δ U.carrierModule)
    have dual_eq : dualModule (exteriorPowerModule b U.carrierModule) =
        imageUnder (compound b γ)⁻¹ᵀ (directSumOfIdeals fun S => (∏ i ∈ S.1, 𝔞 i)⁻¹) := by
      rw [wedge_eq, dualModule_imageUnder, dualModule_directSumOfIdeals prod_ne]
      exact preimageUnder_eq_imageUnder (by rw [← transpose_mul, nonsing_inv_mul _ unit, transpose_one])
        (by rw [← transpose_mul, mul_nonsing_inv _ unit, transpose_one]) _
    rw [dual_eq, wedge_eq, wedge_eq, tensorSpan_imageUnder, tensorSpan_directSumOfIdeals, imageUnder_imageUnder,
      hodgeMat_mul_compound hγ, ← imageUnder_imageUnder, mapMat_idealPi (hodgeMat_mul_transpose h)]
    intro p S h0
    rw [IndexSubset.coe_eq_univ, ← Finset.prod_compl_mul_prod S.1, ← hodgeMat_ne_zero.1 h0,
      inv_mul_cancel_left₀ (prod_ne _)]
  · have map_eq : ((hodgeMat δ a b).map (Int.cast : ℤ → E)).map v = (hodgeMat δ a b).map Int.cast := by
      ext; simp
    have orthogonal : ((hodgeMat δ a b).map (Int.cast : ℤ → 𝕜))ᴴ * (hodgeMat δ a b).map (Int.cast : ℤ → 𝕜) = 1 := by
      rw [show ((hodgeMat δ a b).map (Int.cast : ℤ → 𝕜))ᴴ = (hodgeMat δ a b)ᵀ.map (Int.castRingHom 𝕜) by ext; simp]
      exact (Matrix.map_mul (f := Int.castRingHom 𝕜)).symm.trans
        (transpose_mul_hodgeMat h ▸ Matrix.map_one _ (map_zero _) (map_one _))
    refine congrArg RCLike.re (?_ : star _ ⬝ᵥ (_ ⊗ₖ _) *ᵥ _ = star _ ⬝ᵥ compound a (U.metric.gram v) *ᵥ _)
    rw [atPlace_mulVec, map_eq, mulVec_mulVec]
    refine (congrArg (fun A => _ ⬝ᵥ A *ᵥ _) (hodgeMat_mul_compound (U.metric.posDef v).isUnit)).symm.trans ?_
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, orthogonal, Matrix.one_mul]

/-- PAPER. Remark 25.18, fourth item: the exterior product `∧² U × ∧² U → ∧⁴ U` induces an isometry `A` of `∧² U` onto
`(∧² U)^∨ ⊗ ∧⁴ U`, namely `x ↦ (y ↦ x ∧ y)`. -/
theorem HermitianLattice.exists_isometry_wedge_two (U : HermitianLattice E (Fin 4) 𝕜) [U.Full] :
    ∃ N A, (U.wedge 2).IsDual N ∧ (U.wedge 2).IsIsometryOnto A (N.tensor (U.wedge 4)) ∧
      ∀ x y W, wedgeMul 4 x y W = y ⬝ᵥ fun T => (A *ᵥ x) (T, W) :=
  ⟨_, _, ⟨inferInstance, rfl, rfl⟩, U.hodge_isometry rfl, wedgeMul_apply⟩

/-- `μ_max(∧^a U) = deg U - μ_min(∧^b U)` for `a + b = δ`. -/
theorem HermitianLattice.muMax_wedge_eq_neg_muMin (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] [AllPlaces E 𝕜]
    (h : a + b = δ) :
    (U.wedge a).muMax = -(U.wedge b).muMin + U.deg := by
  have hodge := U.hodge_isometry h
  obtain ⟨e, -⟩ := (U.wedge a).exists_iso_of_isometry hodge.imageUnder_eq hodge.squaredNormAt_eq
  rw [← muMax_dual, ← deg_wedge_fin, ← muMax_tensor_line _ ((U.rk_wedge δ).trans δ.choose_self)]
  exact e.muMax_eq

section
open Nat
variable [AllPlaces E 𝕜]

private theorem HermitianLattice.nonempty_iso_wedge_one (U : HermitianLattice E (Fin δ) 𝕜) :
    Nonempty (Degree.Iso U.degree (U.wedge 1).degree) := by
  let A : Matrix (IndexSubset δ 1) (Fin δ) E := .of fun S => Pi.single (S.increasingList 0) 1
  have hA (x : Fin 1 → Fin δ → E) : A.mulVec (x 0) = QL.wedge x := by
    ext S
    simp [A, wedge_apply, Matrix.mulVec]
  refine ⟨(U.exists_iso_of_isometry (A := A) (le_antisymm ?_ (Submodule.span_le.2 ?_)) fun v x _ => ?_).choose⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (congrArg (· ∈ _) (hA fun _ => x)).mpr (wedge_mem_exteriorPowerModule fun _ => hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x 0, hx 0, hA x⟩
  · rw [hA fun _ => x]
    exact congrArg RCLike.re ((U.metric.bilinearAt_wedge v ..).trans (Matrix.det_fin_one _))

/-- PAPER. Remark 25.18, third item, first sentence: `μ_max(∧^c U) = p_U(c)` for `c ∈ {1, δ - 1, δ}`. -/
theorem HermitianLattice.muMax_wedge {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (U : HermitianLattice E (Fin δ) 𝕜) [U.Full]
    (hδ : 1 ≤ δ) {c : ℕ} (hc : c = 1 ∨ c = δ - 1 ∨ c = δ) :
    (U.wedge c).muMax = U.polygon c := by
  have rk_eq := U.rk_fin
  have deg_eq : U.deg = U.polygon δ := by rw [← degree_deg_top, ← Degree.polygon_top, degree_rk_top, rk_eq]
  obtain ⟨iso⟩ := U.nonempty_iso_wedge_one
  rcases hc with rfl | rfl | rfl
  · exact iso.muMax_eq.symm.trans (U.degree.polygon_one (hδ.trans rk_eq.ge)).symm
  · have last_slope : (U.wedge 1).muMin = (U.polygon δ - U.polygon (δ - 1) : ℝ) := by
      rw [show (U.wedge 1).muMin = U.muMin from iso.muMin_eq.symm, muMin, ← U.degree.succSlope_last (hδ.trans rk_eq.ge),
        degree_rk_top, rk_eq, Degree.succSlope]
    rw [U.muMax_wedge_eq_neg_muMin (Nat.sub_add_cancel hδ), last_slope, deg_eq, ← EReal.coe_neg, ← EReal.coe_add,
      neg_sub, sub_add_cancel]
  · rw [muMax_of_rk_one ((U.rk_wedge c).trans (choose_self c)), deg_wedge_fin, deg_eq]

/-- PAPER. Remark 25.19, second paragraph: `μ_max(∧^e G) = e μ(G)` for a semistable lattice `G` and
`e ∈ {0, 1, rk G - 1, rk G}`. -/
theorem HermitianLattice.muMax_wedge_of_semistable {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜]
    (G : HermitianLattice E (Fin δ) 𝕜) [G.Full] (h : G.Semistable) {e : ℕ} (he : e = 0 ∨ e = 1 ∨ e = δ - 1 ∨ e = δ) :
    (G.wedge e).muMax = (e * G.slopeOfLattice : ℝ) := by
  have hδ : 1 ≤ δ := G.rk_fin ▸ Nat.pos_of_ne_zero (moduleRank_eq_zero_iff.not.2 (G.semistable_iff.1 h).1)
  rcases he with rfl | he
  · rw [muMax_of_rk_one ((G.rk_wedge 0).trans (choose_zero_right _)),
      show (G.wedge 0).deg = 0 from G.metric.deg_exteriorPowerModule_zero _, Nat.cast_zero, zero_mul]
  · rw [G.muMax_wedge hδ he, h.polygon_eq (by rw [rk_fin]; omega)]

end

/-! ## Totally isotropic submodules of `∧² U` and their slopes -/

section SelfDual

variable [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
  {M : HermitianLattice E ι 𝕜} [M.Full] {L : HermitianLattice E κ 𝕜} {A : Matrix (ι × κ) ι E}

omit [DecidableEq ι] in
private theorem HermitianLattice.len_pos (M : HermitianLattice E ι 𝕜) [M.Full] : 0 < M.degree.len :=
  Nat.pos_of_ne_zero fun zero =>
  Fintype.card_ne_zero (M.rk_eq_card.symm.trans (M.degree_rk_top.symm.trans
    (by rw [← M.degree.len_eq_zero_iff.1 zero, Degree.rk_bot])))

omit [DecidableEq κ] in
/-- If `M` is isometric to `M^∨ ⊗ L` and not semistable, the slope `μ₁` of the first nonzero term exceeds the slope
`deg L / 2` of `M`. -/
private theorem HermitianLattice.deg_sub_lt_muTerm (hL : L.rank = 1) (isometry : M.IsIsometryOnto A (M.dual.tensor L))
    (h : ¬M.Semistable) : L.deg - M.degree.muTerm 1 < M.degree.muTerm 1 := by
  have rk_pos : (0 : ℝ) < M.rank := mod_cast M.rk_eq_card ▸ Fintype.card_pos
  have deg_eq : (M.dual.tensor L).deg = M.deg := Isometric.deg_eq ⟨A, isometry⟩
  have deg_tensor : (M.dual.tensor L).deg = -M.deg + L.deg * M.rank :=
    (M.dual.metric.deg_tensorSpan L.metric M.dual.finitelyGenerated L.finitelyGenerated).trans (by
      rw [show QL.moduleRank L.carrierModule = 1 from hL,
        show QL.moduleRank M.dual.carrierModule = M.rank from M.dual.rk_eq_card.trans M.rk_eq_card.symm,
        show M.dual.metric.degree M.dual.carrierModule = -M.deg from M.deg_dual]
      simp [mul_comm])
  have mu_eq : M.slopeOfLattice = L.deg / 2 := (div_eq_iff rk_pos.ne').2 (show M.deg = L.deg / 2 * M.rank by linarith)
  have bot_lt : (⊥ : M.Saturated) < ⊤ := bot_lt_iff_ne_bot.2 (Ne.symm (M.degree.len_eq_zero_iff.not.1 M.len_pos.ne'))
  have mu_lt := (M.degree.slope_le_muMaxOn bot_lt le_top).lt_of_ne fun same =>
    h (M.degree.semistableOn_iff_muMaxOn.2 ⟨bot_lt, same.symm⟩)
  have first := M.degree.muMaxOn_term M.len_pos
  rw [Degree.term_zero] at first
  rw [first, EReal.coe_lt_coe_iff, ← Degree.mu, degree_mu, mu_eq] at mu_lt
  linarith

omit [DecidableEq κ] in
/-- The isometry maps the first nonzero term `Y` into `Y^⊥ ⊗ L`, as the slopes show. -/
private theorem HermitianLattice.mulVec_mem_perp (hL : L.rank = 1) (isometry : M.IsIsometryOnto A (M.dual.tensor L))
    (h : ¬M.Semistable) {x} (hx : x ∈ (M.degree.term 1).1) :
    A *ᵥ x ∈ tensorSpan (M.perp (M.degree.term 1)).1 L.carrierModule := by
  have slope_lt := deg_sub_lt_muTerm hL isometry h
  obtain ⟨iso, iso_eq⟩ := M.exists_iso_of_isometry isometry.imageUnder_eq isometry.squaredNormAt_eq
  obtain ⟨line, line_eq⟩ := M.dual.exists_iso_tensor_line hL
  obtain ⟨dual, dual_eq⟩ := M.exists_iso_dual
  have le_perp : (M.dual.degree.shift L.deg).ge (M.degree.muTerm 1) ≤ M.perp (M.degree.term 1) := by
    refine Degree.ge_le _ ?_
    have quotient := dual.muMaxOn_eq (OrderDual.toDual (M.degree.term 1)) ⊤
    rw [dual.map_top, dual_eq, show ⊤ = OrderDual.toDual (⊥ : M.Saturated) from rfl, Degree.muMaxOn_dual,
      M.degree.muMinOn_term M.len_pos] at quotient
    rw [Degree.muMaxOn_shift, ← quotient, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
    linarith
  have image := (iso_eq (M.degree.term 1)).ge (mem_imageUnder.2 ⟨x, hx, rfl⟩)
  rw [← M.degree.ge_muTerm le_rfl M.len_pos, iso.map_ge, ← line.map_ge, line_eq] at image
  exact tensorBy_mono le_perp le_rfl image

end SelfDual

/-- PAPER. [Cou23, Corollary 4.3], as Remark 25.18, fourth item, uses it: let `A` be an isometry of `M ≠ 0` onto
`M^∨ ⊗ L`, for a lattice `L` of rank one, with a symmetric pairing `(x, y) ↦ (A x)(y)`. If `M` is not semistable, the
first nonzero term of its canonical filtration `Y` is totally isotropic. -/
theorem HermitianLattice.isotropic_of_isSlopeChain [AllPlaces E 𝕜] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] [Nonempty ι] {M N : HermitianLattice E ι 𝕜} {L : HermitianLattice E κ 𝕜} {A : Matrix (ι × κ) ι E}
    (dual : M.IsDual N) (hL : L.rank = 1) (isometry : M.IsIsometryOnto A (N.tensor L))
    (_symmetric : ∀ x y k, (y ⬝ᵥ fun i => (A *ᵥ x) (i, k)) = x ⬝ᵥ fun i => (A *ᵥ y) (i, k)) (h : ¬M.Semistable) {Y s}
    (chain : M.IsSlopeChain Y s) : ∀ x ∈ (Y 1).1, ∀ y ∈ (Y 1).1, ∀ k, (y ⬝ᵥ fun i => (A *ᵥ x) (i, k)) = 0 := by
  have full := dual.1
  obtain rfl : N = M.dual := HermitianLattice.ext dual.2.1 dual.2.2
  obtain ⟨len_eq, term_eq⟩ := M.eq_term_iff.2 ⟨chain.toIsFlag, chain.semistable, chain.falls⟩
  rw [term_eq 1 (len_eq ▸ M.len_pos)]
  intro x hx y hy k
  refine (Submodule.span_le (p := (LinearMap.ker (dotProductBilin E E y ∘ₗ .funLeft E E (·, k))).restrictScalars _)).2
    ?_ (mulVec_mem_perp hL isometry h hx)
  rintro _ ⟨u, hu, w, -, rfl⟩
  have slice : (fun i => tensorOfTwo u w (i, k)) = w k • u := by ext; simp [tensorOfTwo_apply, mul_comm]
  change y ⬝ᵥ (fun i => tensorOfTwo u w (i, k)) = 0
  rw [slice, dotProduct_smul, dotProduct_comm, (M.mem_perp.1 hu).2 y hy, smul_zero]

private instance : Nonempty (IndexSubset 4 2) := ⟨head (by norm_num)⟩

/-- PAPER. Remark 25.18, fourth item: if `∧² U` is not semistable, the first nonzero term of its canonical filtration
`Y`, the chain with semistable quotients of decreasing slopes, is totally isotropic. -/
theorem HermitianLattice.totIsotropic_of_isSlopeChain [AllPlaces E 𝕜] (U : HermitianLattice E (Fin 4) 𝕜) [U.Full]
    (h : ¬(U.wedge 2).Semistable) {Y s} (chain : (U.wedge 2).IsSlopeChain Y s) : TotIsotropic (Y 1).1 :=
  fun x hx y hy => by
  obtain ⟨N, A, dual, isometry, induced⟩ := U.exists_isometry_wedge_two
  have symmetric (x y W) : (y ⬝ᵥ fun T => (A *ᵥ x) (T, W)) = x ⬝ᵥ fun T => (A *ᵥ y) (T, W) := by
    rw [← induced, ← induced, wedgeMul_comm]
  ext W
  exact (induced x y W).trans (isotropic_of_isSlopeChain dual (U.rk_wedge 4) isometry symmetric h chain x hx y hy W)

section Pair
omit [NumberField E]
variable {X T : Submodule (𝓞 E) (Fin δ → E)}

theorem wedgeBil_mem_wedgePair {x y : Fin δ → E} (hx : x ∈ X) (hy : y ∈ T) : wedgeBil E δ x y ∈ wedgePair X T :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem wedgePair_le_wedgeMod (h : X ≤ T) : wedgePair X T ≤ exteriorPowerModule 2 T := Submodule.span_le.2 <| by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact wedge_mem_exteriorPowerModule (Fin.forall_fin_two.2 ⟨h hx, hy⟩)

theorem wedgePair_self (T : Submodule (𝓞 E) (Fin δ → E)) : wedgePair T T = exteriorPowerModule 2 T :=
  (wedgePair_le_wedgeMod le_rfl).antisymm <| Submodule.span_le.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.subset_span ⟨_, hx 0, _, hx 1, congrArg wedge (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))⟩

theorem span_wedgePair (X T : Submodule (𝓞 E) (Fin δ → E)) :
    Submodule.span E (wedgePair X T : Set (IndexSubset δ 2 → E)) =
    Submodule.map₂ (wedgeBil E δ) (Submodule.span E X) (Submodule.span E T) := by
  rw [wedgePair, Submodule.span_span_of_tower, Submodule.map₂_span_span]
  congr 1
  ext z
  simp [wedgeBil_apply, eq_comm]

private theorem mem_span_of_wedgeBil_eq_zero {a u : Fin δ → E} (ha : a ≠ 0) (h : wedgeBil E δ a u = 0) :
    u ∈ Submodule.span E {a} := by
  by_contra hu
  have indep : LinearIndependent E ![a, u] := by
    rw [LinearIndependent.pair_symm_iff]
    exact linearIndependent_finCons.2 ⟨by simpa using ha, by simpa using hu⟩
  obtain ⟨B, hB⟩ := exists_mul_eq_one_of_col (A := (of ![a, u])ᵀ) indep
  have minor := congrFun (compound_mulVec_wedgeBil B a u) (head le_rfl)
  have first : B *ᵥ a = Pi.single 0 1 := funext fun i => by simpa [one_apply, Pi.single_apply] using! congrFun₂ hB i 0
  have second : B *ᵥ u = Pi.single 1 1 := funext fun i => by simpa [one_apply, Pi.single_apply] using! congrFun₂ hB i 1
  simp [h, first, second, wedgeBil_apply, wedge_pair_apply, increasingList_head] at minor

/-- The pseudo-basis `(𝔞 𝔟_j, x ∧ f_j)` of `X ∧ T` for a line `X = 𝔞 x` and `T = X ⊕ ⨁ 𝔟_j f_j`. -/
private theorem isPseudoBasis_wedgePair [NumberField E] {σ : Type} [Fintype σ] {𝔞 : FractionalIdealOf E} {x : Fin δ → E}
    {𝔟 : σ → FractionalIdealOf E} {f : σ → Fin δ → E}
    (b : IsPseudoBasis T (Sum.elim (fun _ : Unit => 𝔞) 𝔟) (Sum.elim (fun _ => x) f)) :
    IsPseudoBasis (wedgePair (idealLine 𝔞 x) T) (fun j => 𝔞 * 𝔟 j) fun j => wedgeBil E δ x (f j) := by
  refine ⟨fun j => mul_ne_zero (b.ne (.inl ())) (b.ne (.inr j)), Fintype.linearIndependent_iff.2 fun c hc j => ?_,
    le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun j => ?_)⟩
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (mem_span_of_wedgeBil_eq_zero (a := x) (u := ∑ j, c j • f j)
      (b.indep.ne_zero (Sum.inl ()) :) (by simpa only [map_sum, map_smul] using hc))
    exact Fintype.linearIndependent_iff.1 b.indep (Sum.elim (fun _ => -a) c) (by simp [← ha]) (.inr j)
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, y, hy, rfl⟩
    obtain ⟨c, hc, rfl⟩ := b.mem_iff.1 hy
    change wedgeBil E δ (a • x) _ ∈ _
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, map_add, map_sum, map_smul, LinearMap.smul_apply,
      wedgeBil_self, smul_zero, Finset.sum_const_zero, zero_add, smul_smul]
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j
      (smul_mem_idealLine (mul_comm a _ ▸ FractionalIdeal.mul_mem_mul ha (hc (.inr j))) _)
  · rintro _ ⟨a, ha, rfl⟩
    refine FractionalIdeal.mul_induction_on ha (C := fun a => a • wedgeBil E δ x (f j) ∈ _) (fun p hp q hq => ?_)
      fun p q hp hq => by rw [add_smul]; exact Submodule.add_mem _ hp hq
    simpa [smul_smul, mul_comm] using wedgeBil_mem_wedgePair (smul_mem_idealLine hp x) (b.smul_mem (i := .inr j) hq)

/-- The determinant of the minors `G_00 G_jl - G_0l G_j0`, through the Schur complement of `G_00`. -/
private theorem det_schur {σ : Type} [Fintype σ] [DecidableEq σ] (G : Matrix (Unit ⊕ σ) (Unit ⊕ σ) E)
    (h : G (.inl ()) (.inl ()) ≠ 0) :
    G (.inl ()) (.inl ()) * (of fun j l => G (.inl ()) (.inl ()) * G (.inr j) (.inr l) -
      G (.inl ()) (.inr l) * G (.inr j) (.inl ())).det = G (.inl ()) (.inl ()) ^ Fintype.card σ * G.det := by
  have hA : G.toBlocks₁₁.det = G (.inl ()) (.inl ()) := det_unique _
  rw [det_eq_mul_det_schurComplement (hA ▸ h.isUnit), hA, mul_left_comm, ← det_smul]
  congr 2
  ext j l
  simp [schurComplement, mul_apply, inv_subsingleton, toBlocks₁₁, toBlocks₂₂, toBlocks₁₂, toBlocks₂₁]
  field

end Pair

namespace HermitianLattice

variable {U : HermitianLattice E (Fin δ) 𝕜} {X T : U.Saturated}

/-- `X ∧ T` is saturated in `∧² U`. -/
theorem isSat_wedgePair (h : X ≤ T) : (U.wedge 2).IsSaturated (wedgePair X.1 T.1) := by
  obtain ⟨P, onto_X, fixes_X⟩ := X.exists_proj
  obtain ⟨Q, onto_T, fixes_T⟩ := T.exists_proj
  have apply_wedge (u w) : ((1 - compound 2 (1 - P)) * compound 2 Q) *ᵥ wedgeBil E δ u w =
      wedgeBil E δ (Q *ᵥ u) (Q *ᵥ w) - wedgeBil E δ ((1 - P) *ᵥ Q *ᵥ u) ((1 - P) *ᵥ Q *ᵥ w) := by
    rw [← mulVec_mulVec, compound_mulVec_wedgeBil, sub_mulVec, one_mulVec, compound_mulVec_wedgeBil]
  refine (U.wedge 2).isSat_of_proj (P := (1 - compound 2 (1 - P)) * compound 2 Q)
    ((wedgePair_le_wedgeMod h).trans (exteriorPowerModule_mono T.2.le)) (fun z hz => ?_) ?_
  · refine (Submodule.span_le (p := preimageUnder _ (wedgePair X.1 T.1))).2 ?_ ((wedgePair_self U.carrierModule).ge hz)
    rintro _ ⟨u, hu, w, hw, rfl⟩
    have hu' := onto_X _ (T.2.le (onto_T u hu))
    have hw' := onto_X _ (T.2.le (onto_T w hw))
    rw [SetLike.mem_coe, mem_preimageUnder, ← wedgeBil_apply, apply_wedge]
    convert Submodule.sub_mem _ (wedgeBil_mem_wedgePair hu' (Submodule.sub_mem _ (onto_T w hw) (h hw')))
      (wedgeBil_mem_wedgePair hw' (onto_T u hu)) using 1
    simp only [sub_mulVec, one_mulVec, map_sub, LinearMap.sub_apply, wedgeBil_swap (P *ᵥ Q *ᵥ w) (Q *ᵥ u)]
    abel
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    have killed : (1 - P) *ᵥ x = 0 := by rw [sub_mulVec, one_mulVec, fixes_X x (Submodule.subset_span hx), sub_self]
    rw [← wedgeBil_apply, apply_wedge, fixes_T x (Submodule.subset_span (h hx)), fixes_T y (Submodule.subset_span hy),
      killed, map_zero, LinearMap.zero_apply, sub_zero]

variable [AllPlaces E 𝕜]

/-- Rank and degree of `X ∧ T` for a line `X` of `T`. -/
theorem rk_deg_wedgePair (hX : QL.moduleRank X.1 = 1) (h : X ≤ T) :
    QL.moduleRank (wedgePair X.1 T.1) + 1 = QL.moduleRank T.1 ∧
    (U.metric.wedge 2).degree (wedgePair X.1 T.1) = (QL.moduleRank T.1 - 2) * U.metric.degree X.1 +
      U.metric.degree T.1 := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := X.1) fun line_eq => by simp [line_eq] at hX
  obtain ⟨𝔞, h𝔞, line_eq⟩ := exists_eq_idealLine (U.fg_of_le X.2.le) hX (Submodule.subset_span hx) h0
  have line := isPseudoBasis_idealLine h𝔞 h0
  obtain ⟨𝔟, f, b⟩ := line.exists_extend (M := T.asLattice) (line_eq ▸ ⟨h, fun y hy => X.2.mem y (T.2.le hy)⟩)
  generalize T.asLattice.rank - QL.moduleRank (idealLine 𝔞 x) = n at 𝔟 f b
  replace b : IsPseudoBasis T.1 _ _ := b
  have pair := isPseudoBasis_wedgePair b
  have log_det (v) : Real.log ((U.metric.wedge 2).gramDeterminant v fun j => wedgeBil E δ x (f j)) =
      (n - 1) * Real.log (U.metric.gramDeterminant v fun _ : Unit => x) +
        Real.log (U.metric.gramDeterminant v (Sum.elim (fun _ : Unit => x) f)) := by
    have det_pos := U.metric.gramDeterminant_pos v line.indep
    have det_line : (U.metric.gramDeterminant v fun _ : Unit => x : 𝕜) = U.metric.bilinearAt v x x :=
      (U.metric.coe_gramDeterminant ..).trans (det_unique _)
    have schur := det_schur (U.metric.gramOf v (Sum.elim (fun _ : Unit => x) f))
      (det_line.subst (motive := (· ≠ 0)) (mod_cast det_pos.ne'))
    have det_pair :
        (U.metric.gramDeterminant v fun _ : Unit => x) *
          ((U.metric.wedge 2).gramDeterminant v fun j => wedgeBil E δ x (f j)) =
        (U.metric.gramDeterminant v fun _ : Unit => x) ^ n * U.metric.gramDeterminant v
          (Sum.elim (fun _ : Unit => x) f) := by
      refine RCLike.ofReal_injective (K := 𝕜) ?_
      rw [RCLike.ofReal_mul, RCLike.ofReal_mul, RCLike.ofReal_pow, det_line, Metric.coe_gramDeterminant,
        Metric.coe_gramDeterminant]
      refine Eq.trans (congrArg (_ * det ·) (Matrix.ext fun j l => ?_)) (schur.trans (by simp [Metric.gramOf]))
      simp [Metric.gramOf, wedgeBil_apply, Metric.bilinearAt_wedge, det_fin_two]
    have logs_eq := congrArg Real.log det_pair
    rw [Real.log_mul det_pos.ne' ((U.metric.wedge 2).gramDeterminant_pos v pair.indep).ne', Real.log_mul
      (pow_pos det_pos n).ne' (U.metric.gramDeterminant_pos v b.indep).ne', Real.log_pow] at logs_eq
    linarith
  have norm_ne (𝔠 : FractionalIdealOf E) (h : 𝔠 ≠ 0) : ((FractionalIdeal.absNorm 𝔠 : ℚ) : ℝ) ≠ 0 := by simpa using h
  rw [line_eq, pair.rk_eq, pair.deg_eq, b.rk_eq, b.deg_eq, line.deg_eq]
  refine ⟨by simp [add_comm], ?_⟩
  simp only [log_det, mean_add, mean_mul_left, map_mul, Rat.cast_mul,
    fun j => Real.log_mul (norm_ne 𝔞 h𝔞) (norm_ne (𝔟 j) (b.ne (.inr j))), Finset.sum_add_distrib]
  simp
  ring

/-- `X ∧ W = ∧² W` for a line `X` of a saturated submodule `W` of rank two. -/
theorem wedgePair_eq_wedgeMod (hX : QL.moduleRank X.1 = 1) (h : X ≤ T) (hT : QL.moduleRank T.1 = 2) :
    wedgePair X.1 T.1 = exteriorPowerModule 2 T.1 :=
  congrArg Subtype.val <| Saturated.eq_of_le_of_rk_le (a := ⟨_, isSat_wedgePair h⟩) (b := ⟨_, isSat_wedge T 2⟩)
    (wedgePair_le_wedgeMod h) <| by
      have := (rk_deg_wedgePair hX h).1
      rw [rk_wedgeMod (U.fg_of_le T.2.le), hT] at *
      simp only [Nat.choose_self]
      omega

/-- PAPER. Remark 25.18, fourth item: the slope of `∧² W` is `deg W`. -/
theorem mu_wedgeMod_of_rk_two {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜} [AllPlaces E 𝕜] {W : U.Saturated}
    (hW : QL.moduleRank W.1 = 2) :
    (U.metric.wedge 2).submoduleSlope (exteriorPowerModule 2 W.1) = U.metric.degree W.1 := by
  simp [Metric.submoduleSlope, U.metric.deg_exteriorPowerModule_top (U.fg_of_le W.2.le) hW, rk_wedgeMod
    (U.fg_of_le W.2.le), hW]

/-- PAPER. Remark 25.18, fourth item: the slope of `X ∧ H` is `(deg X + deg H) / 2`. -/
theorem mu_wedgePair_of_rk_three {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜} {X : U.Saturated}
    [AllPlaces E 𝕜] {H : U.Saturated} (hX : QL.moduleRank X.1 = 1) (hH : QL.moduleRank H.1 = 3) (h : X ≤ H) :
    (U.metric.wedge 2).submoduleSlope (wedgePair X.1 H.1) = (U.metric.degree X.1 + U.metric.degree H.1) / 2 := by
  obtain ⟨rk_eq, deg_eq⟩ := rk_deg_wedgePair hX h
  rw [Metric.submoduleSlope, deg_eq, hH, show QL.moduleRank (wedgePair X.1 H.1) = 2 by omega]
  norm_num

/-- PAPER. Remark 25.18, fourth item: the slope of `∧² H` is `2 deg H / 3`. -/
theorem mu_wedgeMod_of_rk_three {𝕜 : Type} [RCLike 𝕜] {U : HermitianLattice E (Fin δ) 𝕜} [AllPlaces E 𝕜]
    {H : U.Saturated} (hH : QL.moduleRank H.1 = 3) :
    (U.metric.wedge 2).submoduleSlope (exteriorPowerModule 2 H.1) = 2 / 3 * U.metric.degree H.1 := by
  rw [Metric.submoduleSlope, U.metric.deg_exteriorPowerModule (U.fg_of_le H.2.le) one_le_two, rk_wedgeMod
    (U.fg_of_le H.2.le), hH]
  norm_num
  ring

variable {U : HermitianLattice E (Fin 4) 𝕜} [U.Full] {X : U.Saturated}

/-- PAPER. Remark 25.18, fourth item: the slope of `X ∧ U` is `(2 deg X + deg U) / 3`. -/
theorem mu_wedgePair_top {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] {U : HermitianLattice E (Fin 4) 𝕜} [U.Full]
    {X : U.Saturated} (hX : QL.moduleRank X.1 = 1) :
    (U.metric.wedge 2).submoduleSlope (wedgePair X.1 U.carrierModule) = (2 * U.metric.degree X.1 + U.deg) / 3 := by
  obtain ⟨rk_eq, deg_eq⟩ := rk_deg_wedgePair hX le_top
  have hU : QL.moduleRank U.carrierModule = 4 := U.rk_fin
  rw [Sat.coe_top] at rk_eq deg_eq
  change QL.moduleRank (wedgePair X.1 U.carrierModule) + 1 = QL.moduleRank U.carrierModule at rk_eq
  rw [Metric.submoduleSlope, show QL.moduleRank (wedgePair X.1 U.carrierModule) = 3 by omega]
  exact congrArg₂ _ (deg_eq.trans (by rw [hU]; norm_num)) (by norm_num)

/-- PAPER. Remark 25.18, fourth item: the slope of `∧² U` is `deg U / 2`. -/
theorem mu_wedge_two {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (U : HermitianLattice E (Fin 4) 𝕜) [U.Full] :
    (U.wedge 2).slopeOfLattice = U.deg / 2 := by
  have hU : U.rank = 4 := U.rk_fin
  rw [U.mu_wedge one_le_two (by omega), slopeOfLattice, Metric.submoduleSlope,
    show QL.moduleRank U.carrierModule = 4 from hU]
  push_cast
  ring

/-- PAPER. Remark 25.18, fourth item: a nonzero saturated submodule of `∧² U` that is totally isotropic is `∧² W`,
`X ∧ H`, `X ∧ U` or `∧² H`. -/
theorem eq_of_totIsotropic {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] {U : HermitianLattice E (Fin 4) 𝕜} [U.Full]
    {Y : (U.wedge 2).Saturated} (h0 : Y ≠ ⊥) (h : TotIsotropic Y.1) :
    (∃ W : U.Saturated, QL.moduleRank W.1 = 2 ∧ Y.1 = exteriorPowerModule 2 W.1) ∨
      (∃ X H : U.Saturated, QL.moduleRank X.1 = 1 ∧ QL.moduleRank H.1 = 3 ∧ X ≤ H ∧ Y.1 = wedgePair X.1 H.1) ∨
      (∃ X : U.Saturated, QL.moduleRank X.1 = 1 ∧ Y.1 = wedgePair X.1 U.carrierModule) ∨
      ∃ H : U.Saturated, QL.moduleRank H.1 = 3 ∧ Y.1 = exteriorPowerModule 2 H.1 := by
  have eq_pair {A B : U.Saturated} (hAB : A ≤ B) (e : Y.span = Submodule.map₂ (wedgeBil E 4) A.span B.span) :
      Y.1 = wedgePair A.1 B.1 := by
    replace e : Y.span = Sat.span ⟨_, isSat_wedgePair hAB⟩ := e.trans (span_wedgePair ..).symm
    exact congrArg Subtype.val (Sat.eq_of_span_eq e)
  have isotropic : ∀ x ∈ Y.span, ∀ y ∈ Y.span, wedgeMul 4 x y = 0 := fun x hx y hy => by
    obtain ⟨m, hm, hx⟩ := exists_nsmul_mem hx
    obtain ⟨n, hn, hy⟩ := exists_nsmul_mem hy
    have zero := h _ hx _ hy
    rw [wedgeMul, show tensorOfTwo ((m : E) • x) ((n : E) • y) = ((m : E) * n) • tensorOfTwo x y from
      funext fun p => by simp [tensorOfTwo_apply]; ring, mulVec_smul] at zero
    exact (smul_eq_zero.1 zero).resolve_left (by simp [hm, hn])
  rcases isotropic_subspace (mt (Submodule.span_eq_bot.1 · |> fun e => Sat.eq_bot_iff.2
    ((Submodule.eq_bot_iff _).2 e)) h0) isotropic with ⟨a, ha, hS⟩ | ⟨H, hH, hS⟩
  · have hX : QL.moduleRank (U.line a).1 = 1 := U.rk_line (U.mem_span a) ha
    set T := U.saturatedCut (Y.span.comap (wedgeBil E 4 a))
    have le_T : U.line a ≤ T := Sat.span_le_span.1 <| by
      rw [span_saturatedCut, show (U.line a).span = _ from span_saturatedCut _, Submodule.span_singleton_le_iff_mem,
        Submodule.mem_comap, wedgeBil_self]
      exact zero_mem _
    have Y_eq := eq_pair le_T <| by
      rw [span_saturatedCut, show (U.line a).span = _ from span_saturatedCut _, Submodule.map₂_span_singleton_eq_map]
      exact (Submodule.map_comap_eq_self hS).symm
    have rk_eq := (rk_deg_wedgePair hX le_T).1
    have rk_ne : QL.moduleRank Y.1 ≠ 0 := fun Y_eq => h0 (Sat.eq_bot_iff.2 (moduleRank_eq_zero_iff.1 Y_eq))
    have rk_U : QL.moduleRank U.carrierModule = 4 := U.rk_fin
    have rk_le : QL.moduleRank T.1 ≤ QL.moduleRank U.carrierModule := moduleRank_mono T.2.le
    rw [← Y_eq] at rk_eq
    obtain r | r | r : QL.moduleRank T.1 = 2 ∨ QL.moduleRank T.1 = 3 ∨ QL.moduleRank T.1 = 4 := by omega
    · exact .inl ⟨T, r, Y_eq.trans (wedgePair_eq_wedgeMod hX le_T r)⟩
    · exact .inr (.inl ⟨_, T, hX, r, le_T, Y_eq⟩)
    · exact .inr (.inr (.inl ⟨_, hX,
        Y_eq.trans (by rw [Saturated.eq_of_le_of_rk_le (a := T) le_top (rk_U.trans r.symm).le]; rfl)⟩))
  · refine .inr (.inr (.inr ⟨U.saturatedCut H, (rk_saturatedCut H).trans hH, ?_⟩))
    rw [← wedgePair_self]
    exact eq_pair le_rfl (by rwa [span_saturatedCut])

/-- PAPER. Remark 25.18, fourth item: each of the five numbers is at most `p_U(2)`, as `p_U` is concave and
`p_U(0) = 0`. -/
theorem slopes_le_polygon_two {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (U : HermitianLattice E (Fin 4) 𝕜) [U.Full] :
    (∀ W : U.Saturated, QL.moduleRank W.1 = 2 → U.metric.degree W.1 ≤ U.polygon 2) ∧
      (∀ X H : U.Saturated, QL.moduleRank X.1 = 1 → QL.moduleRank H.1 = 3 →
        (U.metric.degree X.1 + U.metric.degree H.1) / 2 ≤ U.polygon 2) ∧
      (∀ X : U.Saturated, QL.moduleRank X.1 = 1 → (2 * U.metric.degree X.1 + U.deg) / 3 ≤ U.polygon 2) ∧
      (∀ H : U.Saturated, QL.moduleRank H.1 = 3 → 2 / 3 * U.metric.degree H.1 ≤ U.polygon 2) ∧
        U.deg / 2 ≤ U.polygon 2 := by
  have rk_eq : U.rank = 4 := U.rk_fin
  have concave (g) (hg : g + 2 ≤ 4) : U.polygon g + U.polygon (g + 2) ≤ 2 * U.polygon (g + 1) :=
    U.degree.concave_polygon g (hg.trans (U.degree_rk_top.trans rk_eq).ge)
  have at_one : U.polygon 0 + U.polygon 2 ≤ 2 * U.polygon 1 := concave 0 (by norm_num)
  have at_two : U.polygon 1 + U.polygon 3 ≤ 2 * U.polygon 2 := concave 1 (by norm_num)
  have at_three : U.polygon 2 + U.polygon 4 ≤ 2 * U.polygon 3 := concave 2 (by norm_num)
  have zero : U.polygon 0 = 0 := U.degree.polygon_zero
  have deg_le (W : U.Saturated) {g} (hW : QL.moduleRank W.1 = g) : U.metric.degree W.1 ≤ U.polygon g :=
    hW ▸ U.deg_le_polygon W.2.le
  have top : U.deg ≤ U.polygon 4 := deg_le ⊤ rk_eq
  refine ⟨fun W => deg_le W, fun X H hX hH => ?_, fun X hX => ?_, fun H hH => ?_, by linarith⟩
  · linarith [deg_le X hX, deg_le H hH]
  · linarith [deg_le X hX]
  · linarith [deg_le H hH]

/-- PAPER. Remark 25.18, fourth item: `μ_max(∧² U) ≤ p_U(2)` for `δ = 4`. -/
theorem muMax_wedge_two {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] (U : HermitianLattice E (Fin 4) 𝕜) [U.Full] :
    (U.wedge 2).muMax ≤ U.polygon 2 := by
  obtain ⟨plane, line_space, line_top, space, top⟩ := U.slopes_le_polygon_two
  by_cases h : (U.wedge 2).Semistable
  · rwa [((U.wedge 2).semistable_iff.1 h).2, mu_wedge_two, EReal.coe_le_coe_iff]
  have first := (U.wedge 2).degree.muMaxOn_term (U.wedge 2).len_pos
  rw [Degree.muTerm, zero_add, Nat.sub_self, Degree.term_zero, degree_slope_bot] at first
  refine first.trans_le (EReal.coe_le_coe_iff.2 ?_)
  obtain ⟨flag, semistable, falls⟩ := (U.wedge 2).eq_term_iff.1 ⟨rfl, fun _ _ => rfl⟩
  rcases eq_of_totIsotropic ((U.wedge 2).degree.term_lt_term one_pos (U.wedge 2).len_pos).ne'
    (U.totIsotropic_of_isSlopeChain h ⟨flag, semistable, falls⟩) with
    ⟨W, hW, e⟩ | ⟨X, H, hX, hH, le, e⟩ | ⟨X, hX, e⟩ | ⟨H, hH, e⟩ <;> rw [e]
  · exact (mu_wedgeMod_of_rk_two hW).trans_le (plane W hW)
  · exact (mu_wedgePair_of_rk_three hX hH le).trans_le (line_space X H hX hH)
  · exact (mu_wedgePair_top hX).trans_le (line_top X hX)
  · exact (mu_wedgeMod_of_rk_three hH).trans_le (space H hH)

end HermitianLattice

end QL

namespace QL

open NumberField Matrix Finset Nat Shape

variable {δ : ℕ}

/-! ## First item -/

namespace HermitianLattice

variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : HermitianLattice E ι} {M' : HermitianLattice E κ} {ψ : Matrix ι ι E}

omit [Fintype ι] in
private theorem isSymm_of_over (h : M.metric.Over ψ) : ψ.IsSymm := by
  obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
  exact Matrix.ext fun i j => v.injective ((h.totPos v).isSymm.apply i j)

private theorem isIntegralForm_of_over (h : M.metric.Over ψ) (h' : M.HasIntegralValues ψ) : M.IsIntegralForm ψ :=
  ⟨isSymm_of_over h, h', fun v _ _ hx => (h.totPos v).dotProduct_mulVec_pos hx⟩

/-- PAPER. Remark 25.18, first item: an integral lattice has `μ_max ≤ 0`. -/
theorem Integral.muMax_le {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {M : HermitianLattice E ι}
    (h : M.Integral) :
    M.muMax ≤ 0 := by
  obtain ⟨ψ, h, h'⟩ := h
  refine M.muMax_eq_iSup.trans_le (iSup₂_le fun W _ => EReal.coe_nonpos.2 (div_nonpos_of_nonpos_of_nonneg
    ((isIntegralForm_of_over h h').deg_nonpos W.2.le fun v _ _ => ?_) (Nat.cast_nonneg _)))
  rw [← h v]
  rfl

omit [NumberField E] [IsTotallyReal E] in
/-- `M` is unimodular if and only if the form maps it onto its dual. -/
private theorem unimodular_iff :
    M.Unimodular ↔ M.Full ∧ ∃ ψ, M.metric.Over ψ ∧ imageUnder ψ M.carrierModule = dualModule M.carrierModule := by
  refine and_congr_right fun _ => exists_congr fun ψ => and_congr_right fun _ => ?_
  rw [le_antisymm_iff]
  refine and_congr ⟨?_, fun h x hx y hy => dotProduct_comm x _ ▸ h ⟨y, hy, rfl⟩ x hx⟩
    (forall₂_congr fun u _ => exists_congr fun x => and_congr_right' eq_comm)
  rintro h _ ⟨x, hx, rfl⟩ y hy
  exact dotProduct_comm y _ ▸ h y hy x hx

/-- A unimodular lattice is isometric to its dual; so its degree is zero. -/
private theorem Unimodular.deg_eq_zero (h : M.Unimodular) : M.deg = 0 := by
  classical
  obtain ⟨_, ψ, over, onto⟩ := unimodular_iff.1 h
  have det_unit : IsUnit ψ.det := by
    obtain ⟨v⟩ : Nonempty (Place E) := inferInstance
    exact Ne.isUnit fun e => (over.totPos v).det_pos.ne' ((v.map_det ψ).symm.trans (by rw [e, map_zero]))
  have isometry : M.metric.dualMetric.degree (imageUnder ψ M.carrierModule) = M.deg :=
    M.metric.deg_imageUnder_of_isometry M.finitelyGenerated _ fun v x _ => by
    rw [over.dualMetric.squaredNormAt_eq, over.squaredNormAt_eq, inv_mulVec_cancel _ det_unit, dotProduct_comm]
  linarith [M.deg_dual.symm.trans (onto ▸ isometry)]

/-- An integral unimodular lattice is semistable, as its slope is zero and `μ_max ≤ 0`. -/
theorem Unimodular.semistable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {M : HermitianLattice E ι}
    [Nonempty ι] (h : M.Unimodular) : M.Semistable := by
  have deg_eq : M.metric.degree M.carrierModule = 0 := h.deg_eq_zero
  obtain ⟨_, ψ, over, valued, -⟩ := h
  have integral : M.Integral := ⟨ψ, over, valued⟩
  have ne : M.carrierModule ≠ ⊥ := moduleRank_eq_zero_iff.not.1 (M.rk_eq_card.trans_ne Fintype.card_ne_zero)
  have mu_eq : M.slopeOfLattice = 0 := by rw [HermitianLattice.slopeOfLattice, Metric.submoduleSlope, deg_eq, zero_div]
  refine M.semistable_iff.2 ⟨ne, le_antisymm ?_ (M.mu_le_muMax le_rfl ne)⟩
  rw [mu_eq]
  exact integral.muMax_le

/-- Tensor products of integral unimodular lattices are integral unimodular. -/
theorem Unimodular.pi {E : Type} [Field E] [NumberField E] {J : Type} [Fintype J] [DecidableEq J] {σ : J → Type}
    [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)] {M : ∀ j, HermitianLattice E (σ j)} (h : ∀ j, (M j).Unimodular) :
    (HermitianLattice.pi M).Unimodular := by
  choose full ψ over onto using fun j => unimodular_iff.1 (h j)
  refine unimodular_iff.2 ⟨inferInstance, tensorMatrixOfFamily ψ, fun v => ?_,
    .trans ?_ (congrArg HermitianLattice.carrierModule (dual_pi M)).symm⟩
  · exact (congrArg tensorMatrixOfFamily (funext fun j => over j v)).trans (tensorMatrixOfFamily_map v ψ).symm
  refine le_antisymm ?_ (multiSpan_le.2 fun u hu => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact tensorMatrixOfFamily_mulVec_mem (fun j x hx => (onto j).le ⟨x, hx, rfl⟩) hx
  · choose x hx e using fun j => (onto j).ge (hu j)
    exact ⟨tensorOfFamily x, mem_multiSpan hx,
      (tensorMatrixOfFamily_mulVec_tensorOfFamily ψ x).trans (congrArg tensorOfFamily (funext e))⟩

/-- PAPER. Remark 25.18, first item: tensor products of nonzero integral unimodular lattices are semistable. -/
theorem Unimodular.semistable_pi {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {J : Type} [Fintype J]
    [DecidableEq J] {σ : J → Type} [∀ j, Fintype (σ j)] [∀ j, DecidableEq (σ j)] [∀ j, Nonempty (σ j)]
    {M : ∀ j, HermitianLattice E (σ j)} (h : ∀ j, (M j).Unimodular) : (HermitianLattice.pi M).Semistable :=
  (Unimodular.pi h).semistable

end HermitianLattice

/-! ## The map `x_1 ∧ ⋯ ∧ x_g ↦ ∑_s sign(s) x_s(1) ⊗ ⋯ ⊗ x_s(g)` -/

section Alt

variable (R : Type) [CommRing R] {g : ℕ}

/-- The matrix of this map. -/
private def altMat (δ g : ℕ) : Matrix (Fin g → Fin δ) (IndexSubset δ g) R :=
  (of fun w S => ((1 : Matrix (Fin δ) (Fin δ) ℤ).submatrix w S.increasingList).det).map Int.cast

variable {R}

private theorem altMat_mulVec_wedge (x : Fin g → Fin δ → R) :
    altMat R δ g *ᵥ wedge x = ∑ s : Equiv.Perm (Fin g), (s.sign : ℤ) • tensorOfFamily fun r => x (s r) := by
  ext w
  have minor (S : IndexSubset δ g) :
      altMat R δ g w S = compound g ((1 : Matrix _ _ R).submatrix w id) (head le_rfl) S := by
    rw [compound_apply, increasingList_head]
    refine (RingHom.map_det (Int.castRingHom R) _).trans (congrArg det ?_)
    ext
    simp [one_apply]
  refine (sum_congr rfl fun S _ => congrArg (· * _) (minor S)).trans
    ((congrFun (compound_mulVec_wedge _ x) (head le_rfl)).trans ?_)
  rw [wedge_apply, det_apply', Finset.sum_apply, increasingList_head]
  simp [tensorOfFamily_apply, mulVec, dotProduct, one_apply]

private theorem transpose_altMat_mul (H : Matrix (Fin δ) (Fin δ) R) :
    (altMat R δ g)ᵀ * tensorMatrixOfFamily (fun _ => H) * altMat R δ g = g ! • compound g H := by
  ext S T
  have col_eq (S : IndexSubset δ g) : (altMat R δ g).col S =
      ∑ s : Equiv.Perm (Fin g),
        (s.sign : ℤ) • tensorOfFamily fun r => (1 : Matrix _ _ R).col (S.increasingList (s r)) := by
    rw [← altMat_mulVec_wedge fun r => (1 : Matrix _ _ R).col (S.increasingList r), ← mulVec_single_one]
    congr 1
    ext T
    rw [wedge_col, compound_one, one_apply, Pi.single_apply]
  have pick (a : Fin g → Fin δ) (z) : (tensorOfFamily fun r => (1 : Matrix _ _ R).col (a r)) ⬝ᵥ z = z a := by
    simp [tensorOfFamily, dotProduct, one_apply, prod_ite_zero, ← funext_iff]
  have entry (s : Equiv.Perm (Fin g)) :
      (tensorMatrixOfFamily (fun _ => H) *ᵥ (altMat R δ g).col T) (fun r => S.increasingList (s r)) =
      s.sign * compound g H S T := by
    rw [compound_apply, ← det_permute, ← det_transpose, det_apply', col_eq, mulVec_sum, Finset.sum_apply]
    refine sum_congr rfl fun t _ => ?_
    rw [mulVec_smul, tensorMatrixOfFamily_mulVec_tensorOfFamily]
    simp [tensorOfFamily, mulVec, dotProduct, one_apply]
  rw [Matrix.mul_assoc]
  change (altMat R δ g).col S ⬝ᵥ tensorMatrixOfFamily (fun _ => H) *ᵥ (altMat R δ g).col T = _
  rw [col_eq S, sum_dotProduct]
  simp only [smul_dotProduct, pick, entry]
  simp [← mul_assoc, ← Int.cast_mul, Fintype.card_perm]

end Alt

/-! ## Third and fourth items -/

namespace HermitianLattice

variable {E : Type} [Field E] [NumberField E] (U : HermitianLattice E (Fin δ) ℂ) {ν : Shape δ}

/-- PAPER. Remark 25.18, third item: this assertion is stronger than the upper bound of Theorem 25.1 (a). -/
theorem Stronger.muMax_le {U : HermitianLattice E (Fin δ) ℂ} [U.Full] (h : U.Stronger (weylLattice ν U)) :
    (weylLattice ν U).muMax ≤ (ν.eval U.polygon + Real.log ν.ddProd / 2 : ℝ) := by
  have log_le := Real.log_le_log (Nat.cast_pos.2 (rk_weylLattice (U := U) ▸ dimV_pos ν)) (U.rk_weyl_le_ddProd ν)
  exact h.2.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- A bound for the lines of `⨂_i ∧^(c_i) U` gives a bound for the maximal slope of its sublattice `L_ν(U)`. -/
private theorem muMax_weyl_le_of_absDeg {t : ℕ → ℝ}
    (h : (HermitianLattice.pi fun i => U.wedge (ν.len i)).absDeg 1 ≤ (∑ i, t (ν.len i) : ℝ)) :
    (weylLattice ν U).muMax ≤ (ν.eval t + Real.log (weylLattice ν U).rank / 2 : ℝ) :=
  have lines : (weylLattice ν U).absDeg 1 ≤ ν.eval t := (absDeg_sub_le _).trans (ν.sum_len t ▸ h)
  (muMax_le_absDeg _).trans (EReal.coe_add .. ▸ add_le_add_left lines _)

/-- Remark 25.18, third item: the step "by the second item". -/
theorem stronger_of_muMax_wedge_le (h : ∀ i, (U.wedge (ν.len i)).muMax ≤ U.polygon (ν.len i)) :
    U.Stronger (weylLattice ν U) := by
  have sum_le : ∑ i, (U.wedge (ν.len i)).muMax ≤ (∑ i, U.polygon (ν.len i) : ℝ) :=
    (sum_le_sum fun i _ => h i).trans_eq (coe_sum_ereal _).symm
  refine ⟨fun Y hY => ?_, U.muMax_weyl_le_of_absDeg ((absDeg_pi_le _).trans sum_le)⟩
  have saturated : (HermitianLattice.pi fun i => U.wedge (ν.len i)).IsSaturated Y.1 :=
    ⟨Y.2.le.trans isSat_weylLattice.le, fun x hx span =>
      Y.2.mem x (isSat_weylLattice.mem x hx (Submodule.span_mono Y.2.le span)) span⟩
  exact ν.sum_len U.polygon ▸ EReal.coe_le_coe_iff.1 ((deg_line_pi_le _ (Y := ⟨_, saturated⟩) hY).trans sum_le)

/-- PAPER. Remark 25.18, third item, and the text after Theorem 25.1: the shapes whose column lengths lie in
`{1, δ - 1, δ}`. -/
theorem stronger_of_len [U.Full] (h : ∀ i, ν.len i = 1 ∨ ν.len i = δ - 1 ∨ ν.len i = δ) :
    U.Stronger (weylLattice ν U) :=
  U.stronger_of_muMax_wedge_le fun i => (U.muMax_wedge ((ν.len_pos i).trans_le (ν.len_le i)) (h i)).le

/-- PAPER. Remark 25.18, third item: the shapes `m ω_1`. -/
theorem stronger_row [U.Full] (hδ : 1 ≤ δ) (m : ℕ) : U.Stronger (weylLattice (m • ω δ 1) U) :=
  U.stronger_of_len fun i => .inl (len_smul_ω hδ i)

/-- PAPER. Remark 25.18, third item: all shapes if `δ ≤ 3`. -/
theorem stronger_of_le_three [U.Full] (hδ : δ ≤ 3) (ν : Shape δ) : U.Stronger (weylLattice ν U) :=
  U.stronger_of_len fun i => by
    have := ν.len_pos i
    have := ν.len_le i
    omega

/-- PAPER. Remark 25.18, fourth item: all shapes if `δ = 4`. -/
theorem stronger_four (U : HermitianLattice E (Fin 4) ℂ) [U.Full] (ν : Shape 4) : U.Stronger (weylLattice ν U) := by
  refine U.stronger_of_muMax_wedge_le fun i => ?_
  have len_pos := ν.len_pos i
  have len_le := ν.len_le i
  rcases eq_or_ne (ν.len i) 2 with two | other
  · exact two ▸ U.muMax_wedge_two
  · exact (U.muMax_wedge (by norm_num) (by omega)).le

/-- PAPER. After Theorem 25.1, with Remark 25.18: all shapes if `δ ≤ 4`. -/
theorem stronger_of_le_four [U.Full] (hδ : δ ≤ 4) (ν : Shape δ) : U.Stronger (weylLattice ν U) := by
  rcases hδ.eq_or_lt with rfl | lt
  · exact U.stronger_four ν
  · exact U.stronger_of_le_three (by omega) ν

/-- The assertion passes from the complex to the real places of a totally real field. -/
private theorem Stronger.of_herm [IsTotallyReal E] {U : HermitianLattice E (Fin δ)}
    (h : U.complexify.Stronger (weylLattice ν U.complexify)) :
    U.Stronger (weylLattice ν U) := by
  rw [Stronger, ← U.herm_weylLattice, U.polygon_complexify, muMax_complexify] at h
  exact ⟨fun Y hY => ((weylLattice ν U).metric.deg_complexify (fg_of_le _ Y.2.le)).ge.trans
    (h.1 ((weylLattice ν U).complexifySat Y) hY), h.2⟩

/-- PAPER. Remark 25.18, third and fourth items, the stronger assertion, for lattices with real metrics over a totally
real field. -/
theorem stronger_real [IsTotallyReal E] (U : HermitianLattice E (Fin δ)) [U.Full]
    (h : (∀ i, ν.len i = 1 ∨ ν.len i = δ - 1 ∨ ν.len i = δ) ∨ δ ≤ 4) : U.Stronger (weylLattice ν U) :=
  .of_herm (h.elim U.complexify.stronger_of_len fun hδ => U.complexify.stronger_of_le_four hδ ν)

omit [NumberField E] in
/-- Remark 25.18, error term for semistable `U`: the map `∧^g U → U^(⊗ g)` in the proof of Théorème 7.1 of Gaudron and
Rémond multiplies all squared norms by `g !`. -/
private theorem altMat_spec (g : ℕ) : (U.wedge g).MapsTo (altMat E δ g) (U.tpow g) ∧
    ∀ v x, (U.tpow g).metric.squaredNormAt v (altMat E δ g *ᵥ x) = g ! * (U.wedge g).metric.squaredNormAt v x := by
  have squaredNormAt_eq (v) (x : IndexSubset δ g → E) : (U.tpow g).metric.squaredNormAt v (altMat E δ g *ᵥ x) =
      g ! * (U.wedge g).metric.squaredNormAt v x := by
    have map_eq : (altMat E δ g).map v = altMat ℂ δ g := Matrix.ext fun _ _ => map_intCast v _
    have real : (altMat ℂ δ g)ᴴ = (altMat ℂ δ g)ᵀ := Matrix.ext fun _ _ => star_intCast _
    simp only [Metric.squaredNormAt, Metric.squaredNormOver, Metric.form_eq, atPlace_mulVec, map_eq, star_mulVec,
      real, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.mul_assoc]
    rw [show (altMat ℂ δ g)ᵀ * (U.tpow g).metric.gram v * altMat ℂ δ g = _ from transpose_altMat_mul (U.metric.gram v),
      smul_mulVec, dotProduct_smul, nsmul_eq_mul, ← RCLike.ofReal_natCast, RCLike.re_ofReal_mul]
    rfl
  have maps : (U.wedge g).MapsTo (altMat E δ g) (U.tpow g) := fun _ hx => by
    refine (Submodule.span_le (p := preimageUnder (altMat E δ g) (U.tpow g).carrierModule)).2 ?_ hx
    rintro _ ⟨x, hx, rfl⟩
    change altMat E δ g *ᵥ QL.wedge x ∈ (U.tpow g).carrierModule
    rw [altMat_mulVec_wedge]
    exact sum_mem fun s _ => zsmul_mem (mem_multiSpan fun _ => hx _) _
  exact ⟨maps, squaredNormAt_eq⟩

/-- PAPER. Remark 25.18: the upper bound for the maximal slope in Théorème 7.1 of Gaudron and Rémond. -/
theorem muMax_wedge_le [U.Full] {t : ℝ} (ht : U.muMax ≤ t) {g : ℕ} (hg : g ≤ δ) :
    (U.wedge g).muMax ≤ (g * t + Real.log (δ ! / (δ - g)!) / 2 : ℝ) := by
  obtain ⟨maps, scales⟩ := U.altMat_spec g
  have factorial_pos : (0 : ℝ) < g ! := mod_cast factorial_pos g
  have power : (U.tpow g).absDeg 1 ≤ (g * t : ℝ) :=
    (absDeg_pi_le _).trans ((sum_le_sum fun _ _ => ht).trans_eq (by simp))
  have lines : (U.wedge g).absDeg 1 ≤ (g * t + Real.log g ! / 2 : ℝ) := by
    refine (absDeg_le_of_mapsTo maps
      (Metric.eq_zero_of_squaredNormAt_eq_mul (fun _ => factorial_pos) fun v x _ => scales v x)
      (c := fun _ => √g !) (fun _ => Real.sqrt_pos.2 factorial_pos) ((opLe_iff _ fun _ => Real.sqrt_nonneg _).2
        fun v x _ => by rw [scales, Real.sq_sqrt factorial_pos.le])).trans ((add_le_add_left power _).trans_eq ?_)
    simp [mean_const, Real.log_sqrt factorial_pos.le]
  refine (muMax_le_absDeg _).trans ((add_le_add_left lines _).trans_eq ?_)
  have := choose_pos hg
  rw [← EReal.coe_add, rk_wedge, ← choose_mul_factorial_mul_factorial hg, Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity), Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  congr 1
  ring

/-- PAPER. Remark 25.18: the same bound, for lattices with real metrics over a totally real field. -/
theorem muMax_wedge_le_real [IsTotallyReal E] (U : HermitianLattice E (Fin δ)) [U.Full] {t : ℝ}
    (ht : U.muMax ≤ t) {g : ℕ} (hg : g ≤ δ) : (U.wedge g).muMax ≤ (g * t + Real.log (δ ! / (δ - g)!) / 2 : ℝ) := by
  have herm_wedge : (U.wedge g).complexify = U.complexify.wedge g :=
    HermitianLattice.ext rfl (Metric.ext (funext fun _ => (compound_map Complex.ofRealHom _).symm))
  rw [← muMax_complexify, herm_wedge]
  exact U.complexify.muMax_wedge_le (U.muMax_complexify ▸ ht) hg

/-- PAPER. Remark 25.18: for `δ = 4` and `g = 2` the error term in Théorème 7.1 of Gaudron and Rémond is `(log 12) /
2`. -/
theorem muMax_wedge_two_le (U : HermitianLattice E (Fin 4) ℂ) [U.Full] {t : ℝ} (ht : U.muMax ≤ t) :
    (U.wedge 2).muMax ≤ (2 * t + Real.log 12 / 2 : ℝ) :=
  (U.muMax_wedge_le ht (g := 2) (by norm_num)).trans_eq (by norm_num [factorial])

/-- For semistable `U`, the factor `∧^g U` is mapped into `U^(⊗ g)` if `2 ≤ g ≤ δ - 2`, and is kept otherwise; the
maximal slopes of the factors add up to `p_U(g)`, in the second case by the equality in the third item. -/
private theorem exists_factors [U.Full] (hU : U.Semistable) (hδ : 4 ≤ δ) {g : ℕ} (h₀ : 0 < g) (hg : g ≤ δ) :
    ∃ (σ κ : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype κ) (_ : DecidableEq κ) (N : HermitianLattice E κ ℂ)
      (A : Matrix (σ → κ) (IndexSubset δ g) E), (U.wedge g).MapsTo A (HermitianLattice.pi fun _ => N) ∧
      (∀ v x, (HermitianLattice.pi fun _ => N).metric.squaredNormAt v (A *ᵥ x) =
        (if g ∈ Icc 2 (δ - 2) then g ! else 1 : ℕ) * (U.wedge g).metric.squaredNormAt v x) ∧
      ∑ _ : σ, N.muMax = U.polygon g := by
  split_ifs with middle
  · refine ⟨Fin g, _, _, _, _, inferInstance, U, _, (U.altMat_spec g).1, (U.altMat_spec g).2, ?_⟩
    rw [(U.semistable_iff.1 hU).2, ← coe_sum_ereal, hU.polygon_eq (hg.trans_eq U.rk_fin.symm)]
    simp
  · let A : Matrix (Unit → IndexSubset δ g) (IndexSubset δ g) E := (1 : Matrix _ _ E).submatrix (· ()) id
    have apply_eq (x) : A *ᵥ x = tensorOfFamily fun _ : Unit => x := by
      ext
      simp [A, mulVec, dotProduct, one_apply, tensorOfFamily_apply]
    rw [mem_Icc] at middle
    refine ⟨Unit, _, inferInstance, inferInstance, _, inferInstance, U.wedge g, A,
      fun x hx => Set.mem_of_eq_of_mem (apply_eq x) (mem_multiSpan fun _ => hx), fun v x => ?_,
      by simpa using U.muMax_wedge (by omega) (by omega)⟩
    rw [apply_eq, Nat.cast_one, one_mul, Metric.squaredNormAt, atPlace_tensorOfFamily]
    exact congrArg RCLike.re ((Metric.form_pi ..).trans (Fintype.prod_unique _))

/-- PAPER. Remark 25.18, the error term for semistable `U` and `δ ≥ 4`. -/
theorem muMax_weyl_le_of_semistable [U.Full] (hU : U.Semistable) (hδ : 4 ≤ δ) (ν : Shape δ) : (weylLattice ν U).muMax ≤
    (ν.eval U.polygon + Real.log ((weylLattice ν U).rank * ∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g : ℕ) / 2 : ℝ) := by
  choose σ κ _ _ _ _ N A maps scales slopes using fun i => U.exists_factors hU hδ (ν.len_pos i) (ν.len_le i)
  refine (U.muMax_weyl_le_of_absDeg (t := fun g => U.polygon g + if g ∈ Icc 2 (δ - 2) then Real.log g ! / 2 else 0)
    ?_).trans_eq (congrArg _ ?_)
  · refine (absDeg_pi_le_of_sqAt_eq (N := fun i _ => N i) (fun i => by split_ifs <;> positivity) maps
      fun i v x _ => scales i v x).trans_eq ?_
    simp only [slopes, ← coe_sum_ereal, ← EReal.coe_add, ← sum_add_distrib]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  · rw [rk_weylLattice, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Nat.cast_prod,
      Real.log_prod fun _ _ => by positivity]
    simp only [eval_eq, mul_add, sum_add_distrib, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
      inter_eq_right.2 (Icc_subset_Icc one_le_two (Nat.sub_le δ 2)), Nat.cast_pow, Real.log_pow, add_div, sum_div,
      mul_div_assoc]
    ring

/-- PAPER. Remark 25.18, the same error term, for lattices with real metrics over a totally real field. -/
theorem muMax_weyl_le_of_semistable_real [IsTotallyReal E] (U : HermitianLattice E (Fin δ)) [U.Full] (hU : U.Semistable)
    (hδ : 4 ≤ δ) (ν : Shape δ) : (weylLattice ν U).muMax ≤
      (ν.eval U.polygon + Real.log ((weylLattice ν U).rank * ∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g : ℕ) / 2 : ℝ) := by
  have semistable : U.complexify.Semistable := by
    obtain ⟨ne, slope⟩ := U.semistable_iff.1 hU
    refine U.complexify.semistable_iff.2 ⟨ne, ?_⟩
    rw [muMax_complexify, slope, slopeOfLattice, slopeOfLattice, Metric.submoduleSlope, Metric.submoduleSlope,
      ← U.metric.deg_complexify U.finitelyGenerated]
    rfl
  have bound := U.complexify.muMax_weyl_le_of_semistable semistable hδ ν
  rwa [← U.herm_weylLattice, U.polygon_complexify, muMax_complexify] at bound

/-- PAPER. Remark 25.18: this error term is smaller than `(log 𝖽(ν)) / 2` if `a_g ≤ 1` for `2 ≤ g ≤ δ - 2`. -/
theorem error_lt [U.Full] (hδ : 4 ≤ δ) (h : ∀ g ∈ Icc 2 (δ - 2), ν.mult g ≤ 1) :
    Real.log ((weylLattice ν U).rank * ∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g : ℕ) / 2 < Real.log ν.ddProd / 2 := by
  have prod_lt : ∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g < ∏ g ∈ range δ, g ! := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hδ
    calc _ ≤ ∏ g ∈ Icc 2 (n + 4 - 2), g ! := prod_le_prod fun g hg =>
          (Nat.pow_le_pow_right (factorial_pos g) (h g hg)).trans_eq (pow_one _)
      _ ≤ ∏ g ∈ range (n + 3), g ! := prod_le_prod_of_subset_of_one_le
          (fun g hg => by simp at hg ⊢; omega) fun g _ _ => factorial_pos g
      _ < _ := by
        rw [prod_range_succ _ (n + 3)]
        exact lt_mul_of_one_lt_right (prod_pos fun g _ => factorial_pos g) (one_lt_factorial.2 (by omega))
  have rk_pos := dimV_pos ν
  rw [rk_weylLattice, ← dimV_mul_factorial]
  gcongr
  exact_mod_cast (Nat.mul_lt_mul_left rk_pos).2 prod_lt

/-- PAPER. Remark 25.18: for `δ = 4` and `ν = ω_2` this error term is `(log 12) / 2`, whereas `𝖽(ω_2) = 72`. -/
theorem error_four (U : HermitianLattice E (Fin 4) ℂ) [U.Full] :
    Real.log ((weylLattice (ω 4 2) U).rank * ∏ g ∈ Icc 2 (4 - 2), g ! ^ (ω 4 2).mult g : ℕ) / 2 = Real.log 12 / 2 ∧
      (ω 4 2).ddProd = 72 := by
  have ddProd_eq : (ω 4 2).ddProd = 72 := by decide
  have dim_mul := dimV_mul_factorial (ω 4 2)
  rw [ddProd_eq, show ∏ k ∈ range 4, k ! = 12 from rfl] at dim_mul
  rw [rk_weylLattice, show dimV (ω 4 2) = 6 by omega, show ∏ g ∈ Icc 2 (4 - 2), g ! ^ (ω 4 2).mult g = 2 by decide]
  exact ⟨by norm_num, ddProd_eq⟩

end HermitianLattice

/-- PAPER. Remark 25.18, after the items: apart from `(log rk L_ν(U)) / 2`, the error term that comes from the theorems
of Gaudron and Rémond is linear in the number of columns with lengths in `[2, δ - 2]`. -/
theorem Shape.log_prod_factorial_linear (ν : Shape δ) : let columns : ℕ := ∑ g ∈ Icc 2 (δ - 2), ν.mult g
    Real.log (∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g : ℕ) / 2 ∈
      Set.Icc (Real.log 2 / 2 * columns) (Real.log (δ - 2)! / 2 * columns) := by
  have le_prod : 2 ^ ∑ g ∈ Icc 2 (δ - 2), ν.mult g ≤ ∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod' fun g hg => Nat.pow_le_pow_left ((mem_Icc.1 hg).1.trans (self_le_factorial g)) _
  have le_log := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 le_prod)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at le_log
  have prod_le : ∏ g ∈ Icc 2 (δ - 2), g ! ^ ν.mult g ≤ (δ - 2)! ^ ∑ g ∈ Icc 2 (δ - 2), ν.mult g := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod fun g hg => Nat.pow_le_pow_left (factorial_le (mem_Icc.1 hg).2) _
  have log_le := Real.log_le_log (by positivity) (Nat.cast_le (α := ℝ).2 prod_le)
  rw [Nat.cast_pow, Real.log_pow] at log_le
  constructor <;> linarith

open Filter Asymptotics in
theorem not_isLittleO_mul_natCast {c : ℝ} (hc : c ≠ 0) : ¬(fun m : ℕ => c * m) =o[atTop] fun m : ℕ => (m : ℝ) := by
  rw [isLittleO_const_mul_left_iff hc]
  exact isLittleO_irrefl ((eventually_ne_atTop 0).mono fun m => Nat.cast_ne_zero.2).frequently

open Filter Asymptotics in
/-- PAPER. Remark 25.18, after the items: in the family of the shapes `m ω_g` with `2 ≤ g ≤ δ - 2` the number of columns
with lengths in `[2, δ - 2]` is not `O(log ν_1)`. -/
theorem Shape.not_isBigO_log {g : ℕ} (h₂ : 2 ≤ g) (hg : g ≤ δ - 2) :
    ¬(fun m : ℕ => ((∑ c ∈ Icc 2 (δ - 2), (m • ω δ g).mult c : ℕ) : ℝ)) =O[atTop]
      fun m : ℕ => Real.log (m • ω δ g).cols := fun h => by
  have g_pos : 0 < g := by omega
  have g_le : g ≤ δ := by omega
  simp only [mult_smul, mult_ω g_pos g_le, cols_smul, cols_ω g_pos g_le, mul_one, mul_ite, mul_zero, sum_ite_eq',
    mem_Icc, h₂, hg, and_self, ite_true] at h
  have log_small : (fun m : ℕ => Real.log m) =o[atTop] fun m : ℕ => (m : ℝ) := by asymp
  exact not_isLittleO_mul_natCast one_ne_zero (by simpa using h.trans_isLittleO log_small)

/-! ## Certificates for `δ ≤ 4` -/

variable {k : ℕ}

/-- Remark 25.18, last paragraph: integral forms from the bound for lines, by transference. -/
theorem exists_isIntegralForm_of_le_four (U : HermitianLattice (EN k) (Fin δ)) [U.Full] (hδ : δ ≤ 4) (ν : Shape δ) :
    ∃ ψ, (weylLattice ν U).IsIntegralForm ψ ∧ Real.log ((weylLattice ν U).formOperatorNorm ψ) ≤
      2 * ν.eval U.polygon + Real.log (4 * (2 ^ k) ^ 3 * dimV ν ^ 3) :=
  exists_isIntegralForm_of_lines U (U.stronger_real (.inr hδ)).1

/-- PAPER. Remark 25.18, last paragraph: certificates as in Corollary 25.17 for `δ ≤ 4`, from the third and fourth items
and not from Theorem 25.1. -/
theorem exists_certificate_of_le_four {U : HermitianLattice (EN k) (Fin δ)} [U.Full] (hδ : 2 ≤ δ) (hδ' : δ ≤ 4)
    {𝒲 : Finset U.Saturated} (h𝒲 : ∀ W, W ∈ 𝒲 ↔ ∃ t, U.IsGe t W) {η : ℝ} (h₀ : 0 < η) (h₁ : η ≤ 1) {m : ℕ}
    (h : 1 ≤ m ∧ 3 * Real.log (2 * 2 ^ k) + 5 / 4 * δ ^ 2 * Real.log (m + δ) ≤ 2 * η * m ∨
      3 * δ ^ 2 * Real.log (2 * δ * 2 ^ k / η) / η ≤ m) : ∃ ψ, U.IsCertificate 𝒲 η m ψ := by
  obtain ⟨hm, first⟩ := h.elim id (first_condition_of_second hδ h₀ h₁)
  refine exists_isCertificate_of_forms hδ h𝒲 h₀ h₁ hm fun g g₀ g₁ => ?_
  obtain ⟨ψ, integral, norm_le⟩ := exists_isIntegralForm_of_le_four U hδ' (m • ω δ g)
  have log_nonneg : 0 ≤ δ ^ 2 * Real.log (m + δ) := by positivity [Real.log_nonneg (show (1 : ℝ) ≤ m + δ by num)]
  exact ⟨ψ, integral, by linarith [log_dimV_smul_ω_le (k := k) (m := m) g₀ g₁]⟩

end QL
