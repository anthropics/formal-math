/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Explore.Explore
public import QL.P04.Printed.State
import QL.P04.Prelim.Lattice
import QL.P04.State.Flat
import QL.P04.State.Smooth
import QL.Num.Logs.Basic
import QL.Lattice.Filtration.Polygon
import QL.Analysis.Operator.DetTrace
import QL.Lattice.Euclid.Flag.Basic
public import QL.Lattice.Filtration.Densest
import QL.P04.Printed.Scale

/-! # Paper 4, Section 7.1: states with definite Θ -/

public section

namespace QL.P04

open Matrix Real Euclid Module
open scoped MatrixOrder InnerProductSpace

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {K : Submodule ℤ V}
  {c : ℝ}

/-- PAPER. P04, in the proof of Lemma 7.2: the point `(r, ln det 𝒟)` of a minimizer `𝒟` of `φ` lies on the canonical
polygon. -/
theorem polygon_eq_of_minimal (hK : IsDiscreteLattice K) {D : Submodule ℤ V} (le : D ≤ K)
    (minimal : ∀ W ≤ K, log (covolume D) - log c * latticeRank D ≤ log (covolume W) - log c * latticeRank W) :
    polygon K (latticeRank D) = log (covolume D) := by
  have below := hK.line_le_polygon (a := log c) (b := log (covolume D) - log c * latticeRank D)
    (fun W hW => by linarith [minimal W hW]) (hK.rk_mem_Icc le)
  linarith [hK.polygon_le le]

/-- Proof of Lemma 7.2: the rank and the dual of a minimizer of `φ(𝒟') = ln det 𝒟' - rk 𝒟' ln c`. -/
private theorem exists_minimal (hK : IsDiscreteLattice K) (ne : K ≠ ⊥) {F : ℝ} {h : ℕ} (hc : 0 < c) (hF : 0 < F)
    (cF_le : c * F ≤ 2 ^ h) (dmin_gt : 1 / F < minNormalizedDet K) (nd_lt : normalizedDet K < c / 2) :
    ∃ D ≤ K, latticeRank K < h * latticeRank D ∧ 1 / c ≤ minNormalizedDet (dual D) := by
  let φ (W : Submodule ℤ V) : ℝ := log (covolume W) - log c * latticeRank W
  obtain ⟨D, ⟨le, -⟩, minimal⟩ : ∃ D, IsSaturated D K ∧ ∀ W ≤ K, φ D ≤ φ W := hK.exists_isSat_min_log _
  have hD := hK.mono le
  have rk_lt : latticeRank K < h * latticeRank D := by
    have covol_ge : F⁻¹ ^ latticeRank D ≤ covolume D := le_trans (by gcongr; simpa using dmin_gt.le)
      (hK.minNormalizedDet_pow_le le)
    suffices -(h * latticeRank D * log 2) < -(latticeRank K * log 2) by
      exact_mod_cast lt_of_mul_lt_mul_right (neg_lt_neg_iff.1 this) (log_pos one_lt_two).le
    calc -(h * latticeRank D * log 2) = -(latticeRank D * log (2 ^ h)) := by rw [log_pow]; ring
      _ ≤ -(latticeRank D * log (c * F)) := by gcongr
      _ = log (F⁻¹ ^ latticeRank D) - log c * latticeRank D := by rw [log_mul hc.ne' hF.ne', log_pow, log_inv]; ring
      _ ≤ φ D := sub_le_sub_right (log_le_log (by positivity) covol_ge) _
      _ ≤ φ K := minimal K le_rfl
      _ = latticeRank K * log (normalizedDet K / c) := by
          simp only [φ, ← hK.nd_pow, log_pow, log_div hK.nd_pos.ne' hc.ne']
          ring
      _ < latticeRank K * log (c / 2 / c) := by gcongr
      _ = -(latticeRank K * log 2) := by rw [div_right_comm, div_self hc.ne', one_div, log_inv, mul_neg]
  have D_ne : D ≠ ⊥ := hD.rk_eq_zero_iff.not.1 fun zero => by simp [zero] at rk_lt
  refine ⟨D, le, rk_lt, hD.isLat_dual.le_minNormalizedDet_of_isSat (hD.dual_ne_bot D_ne) (by positivity) fun W hW => ?_⟩
  obtain ⟨covol_eq, rk_add⟩ := hD.dual_det hW
  have cut_pos := (hD.mono (inf_le_left : D ⊓ (linearSpan W)ᗮ.restrictScalars ℤ ≤ D)).covol_pos
  have cut_ge : φ D ≤ φ (D ⊓ (linearSpan W)ᗮ.restrictScalars ℤ) := minimal _ (inf_le_left.trans le)
  simp only [φ] at cut_ge
  rw [← rk_add, Nat.cast_add] at cut_ge
  rw [covol_eq, ← log_le_log_iff (by positivity) (div_pos cut_pos hD.covol_pos), log_pow,
    log_div cut_pos.ne' hD.covol_pos.ne', one_div, log_inv]
  linarith

end

namespace Printed

/-! ## Lattices with the norm that is given by an operator -/

section
variable {E F F' : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] {m : ℕ}

omit [FiniteDimensional ℝ E] in
private theorem ndG_gramOp (b : Basis (Fin m) ℝ E) {N : E →L[ℝ] E} (hN : IsPosDef N) :
    ndG (gramOp b N) = N.det ^ (1 / (2 * m : ℝ)) * ndG (gramOp b 1) := by
  have one := ((posDef_gramOp b).2 Operator.pos_one).det_pos
  have det := ((posDef_gramOp b).2 hN).det_pos
  rw [det_gramOp] at det
  rw [ndG, ndG, det_gramOp b N, mul_rpow one.le ((mul_pos_iff_of_pos_left one).1 det).le, mul_comm,
    Fintype.card_fin]

variable {V : Submodule ℝ E} {N N' : V →L[ℝ] V} {R : V →ₗ[ℝ] F}

/-- The dual `D` of `Γ'`, with the norm given by `N''`, is isometric to the dual of `N^(-1/2) Γ'`; and `nd_min` does
not decrease if `N` is replaced by a larger operator. -/
private theorem dmin_dual_le {Γ D : Submodule ℤ E} (hΓ : IsDiscreteLattice Γ) (hD : D = dual Γ) (le : linearSpan D ≤ V)
    (hN : IsPosDef N) (hN' : N ≤ N') (hR : ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, Ring.inverse N y⟫_ℝ) {S : linearSpan D →ₗ[ℝ] F'}
    (hS : ∀ x y, ⟪S x, S y⟫_ℝ = ⟪x, schur (linearSpan D) N' y⟫_ℝ) :
    minNormalizedDet (dual (linearImage (R ∘ₗ V.orthogonalProjectionOnto.toLinearMap) Γ)) ≤
      minNormalizedDet (linearImage S (inside D)) := by
  subst hD
  obtain ⟨g, hg⟩ := exists_isBasis hΓ
  have span : linearSpan (dual Γ) = .span ℝ (Set.range g) := hΓ.linearSpan_dual.trans hg.linearSpan_eq
  have mem (a) : g a ∈ linearSpan (dual Γ) := span ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨b, eb⟩ := frames_span hg.indep span
  obtain ⟨d, ed⟩ := frames_span hg.dual.indep hg.dual.linearSpan_eq
  have pos := IsPosDef.compress hN.inv le
  have duals (a c) : ⟪b a, d c⟫_ℝ = if a = c then 1 else 0 := by
    rw [eb, inner_proj, ed, coe_proj
      (Submodule.subset_span (hg.dual.spannedLattice_eq.le (Submodule.subset_span ⟨c, rfl⟩))),
      real_inner_comm, inner_dualFamily hg.indep]
  have gram_eq : gram ℝ (R ∘ proj V g) = gramOp b (compress _ (Ring.inverse N)) :=
    (Matrix.ext fun a c => hR ..).trans (eb ▸ (gramOp_compress (e := id) mem _).symm)
  have image : IsBasis (R ∘ proj V g) (linearImage (R ∘ₗ V.orthogonalProjectionOnto.toLinearMap) Γ) :=
    ⟨linearIndependent_of_posDef_gram (gram_eq ▸ (posDef_gramOp b).2 pos), by
      conv_rhs => rw [← hg.spannedLattice_eq]
      rw [linearImage, spannedLattice, spannedLattice, Submodule.map_span, ← Set.range_comp]
      rfl⟩
  have larger := (posDef_gramOp d).2 (IsPosDef.schur (hN.of_le hN') le)
  rw [inside_span hg.dual.spannedLattice_eq.symm, ← ed, dmin_gramOp d larger hS, ← image.dual.spannedLattice_eq,
    spannedLattice,
    dmin_span image.dual.indep, gram_dualFamily image.indep, gram_eq, ← gramOp_dual b duals]
  exact dminG_mono ((posDef_gramOp d).2 (hN.schur le)) ((gramOp_le_iff d).2 (schur_mono le hN hN'))

/-- First part of the proof of Lemma 7.1: the primitive sublattice `Λ' = Λ ∩ V'` for a densest sublattice `Γ` of
`N^(-1/2) Λ^*`. -/
private theorem exists_sublattice {Λ : Submodule ℤ E} (hΛ : IsDiscreteLattice Λ) (ne : Λ ≠ ⊥)
    {N : linearSpan Λ →L[ℝ] linearSpan Λ} (hN : IsPosDef N) {R : linearSpan Λ →ₗ[ℝ] F}
    (hR : ∀ x y, ⟪R x, R y⟫_ℝ = ⟪x, Ring.inverse N y⟫_ℝ) :
    ∃ Λ', IsSaturated Λ' Λ ∧ Λ' ≠ Λ ∧ ∀ N', N ≤ N' →
      1 / minNormalizedDet (linearImage R (dual (inside Λ))) ≤
        minNormalizedDet (linearImage (CFC.sqrt (schur _ N') : Operator.Op
          (linearSpan (quotientLattice Λ' Λ))).toLinearMap
          (inside (quotientLattice Λ' Λ))) := by
  let R' := R ∘ₗ (linearSpan Λ).orthogonalProjectionOnto.toLinearMap
  have whole : linearImage (linearSpan Λ).subtype (inside Λ) = Λ :=
    Submodule.map_comap_eq_self fun x hx => ⟨⟨x, Submodule.subset_span hx⟩, rfl⟩
  have image : linearImage R (dual (inside Λ)) = linearImage R' (dual Λ) := by
    conv_rhs => rw [← whole, show (linearSpan Λ).subtype = (linearSpan Λ).subtypeₗᵢ.toLinearMap from rfl,
      dual_linearImage, ← linearImage_comp]
    congr 1
    ext x
    simp [R']
  have inj : Disjoint (linearSpan (dual Λ)) (LinearMap.ker R') := Submodule.disjoint_def.2 fun x hx zero => by
    have mem : x ∈ linearSpan Λ := hΛ.linearSpan_dual.le hx
    have value : R ⟨x, mem⟩ = 0 :=
      (congrArg R ((linearSpan Λ).orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, mem⟩)).symm.trans zero
    by_contra c
    simpa [Operator.qf_eq, ← hR, value] using hN.inv.qf_pos (x := ⟨x, mem⟩) fun e => c (congrArg Subtype.val e)
  have hK := hΛ.isLat_dual.isLat_linearImage inj
  have K_ne : linearImage R' (dual Λ) ≠ ⊥ :=
    hK.one_le_rk_iff.1 (hΛ.isLat_dual.rk_linearImage inj ▸ hΛ.isLat_dual.one_le_rk_iff.2 (hΛ.dual_ne_bot ne))
  obtain ⟨Γ, ⟨le, -⟩, Γ_ne, densest⟩ := hK.exists_nd_eq_dmin K_ne
  let Γ' := dual Λ ⊓ Γ.comap (R'.restrictScalars ℤ)
  have back : linearImage R' Γ' = Γ := le_antisymm (fun _ ⟨_, hx, e⟩ => e ▸ hx.2) fun y hy =>
    have ⟨x, hx, e⟩ := le hy; ⟨x, ⟨hx, Submodule.mem_comap.2 (e.symm ▸ hy)⟩, e⟩
  have primitive : IsSaturated Γ' (dual Λ) := ⟨inf_le_left, fun x hx hs => ⟨hx,
    (hK.isSat_of_nd_eq_minNormalizedDet le densest).2 _ ⟨x, hx, rfl⟩
    (back ▸ (linearSpan_linearImage R' Γ').ge ⟨x, hs, rfl⟩)⟩⟩
  have Γ'_ne : Γ' ≠ ⊥ := fun e => Γ_ne (by rw [← back, e, linearImage, Submodule.map_bot])
  have sat := isSat_ann (dual Λ) Γ'
  have quotient := primitive.along_ann hΛ.isLat_dual
  rw [hΛ.dual_dual] at sat quotient
  have latΓ' := hΛ.isLat_dual.mono primitive.le
  refine ⟨_, sat, fun e => latΓ'.dual_ne_bot Γ'_ne (quotient ▸ sat.along_eq_bot_iff.2 e), fun N' le' => ?_⟩
  have hS := (IsPosDef.schur (hN.of_le le') (sp_along_le sat.le)).inner_sqrt
  rw [image, ← densest]
  exact (hK.one_div_nd_le_dmin_dual le Γ_ne densest).trans
    (back ▸ dmin_dual_le latΓ' quotient (sp_along_le sat.le) hN le' hR hS)

end

namespace IsState

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {L : ℕ → Submodule ℤ (Amb P.k P.n)}
  {H : Space L →L[ℝ] Space L} {l f : ℕ} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)} (c : IsState B H Φ)
include c

/-- Noise in a direction `u` with `Φ u ∈ V''` does not change the compression to `V' ⊕ 𝒱_(>l)`. -/
private theorem compress_raised {Λ'} (le : Λ' ≤ L l) {u : EuclideanSpace ℝ (Fin f)} (hu : (Φ u).1 ∈ (linearSpan Λ')ᗮ)
    (ξ : ℝ) :
    compress (Space (Function.update L l Λ')) (raised H Φ (ξ • vecMulVec u.ofLp u.ofLp)) = compress _ H := by
  have ortho : Space (Function.update L l Λ') ≤ (ℝ ∙ (Φ u).1)ᗮ := by
    refine Submodule.span_le.2 (iSup_le (a := (ℝ ∙ (Φ u).1)ᗮ.restrictScalars ℤ) fun i x hx =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_)
    by_cases hi : i = l
    · rw [hi, Function.update_self] at hx
      exact hu x (Submodule.subset_span hx)
    · rw [Function.update_of_ne hi] at hx
      exact (c.fam.fam.isOrtho hi).inner_eq (Submodule.subset_span hx) (Φ u).2
  ext1 y
  have zero : ⟪u, Φ.toContinuousLinearMap.adjoint (tr _ _ (tr _ (Space L) y))⟫_ℝ = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_right, ← inner_tr, Submodule.coe_inner,
      coe_tr (le_space l (Φ.toContinuousLinearMap u).2), coe_tr (space_update_le le y.2)]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (ortho y.2)
  have none : op (ξ • vecMulVec u.ofLp u.ofLp) (Φ.toContinuousLinearMap.adjoint (tr _ _ (tr _ (Space L) y))) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at zero
    simp [op, toLpLin_apply, vecMulVec_mulVec, zero]
  simp only [compress, raised, carry, ContinuousLinearMap.comp_apply, _root_.add_apply, none, map_zero, add_zero]

/-- For a basis `b` of `Λ_l`, `nd_min(N^(-1/2) K_l)` is read off the inverse of the Gram matrix of `N`. -/
theorem dmin_scaledDual {m : ℕ} {b : Basis (Fin m) ℝ (linearSpan (L l))} (span : inside (L l) = .span ℤ (Set.range b)) :
    minNormalizedDet (scaledDual l H) = dminG (gramOp b (schur (linearSpan (L l)) H))⁻¹ :=
  have hN := c.posDef.schur (le_space l)
  (congrArg (fun X => minNormalizedDet (linearImage _ (dual X))) span).trans
    (root_dual_dmin b hN (IsPosDef.inner_sqrt hN.inv))

/-- If `nd_min(N^(-1/2) K_l) ≤ 1/F`, there is a unit vector `z` with `|B(ξ z zᵀ) - B(0)| ≤ 2 ε`. -/
private theorem exists_still (hP : P.Ok) (dense : minNormalizedDet (scaledDual l H) ≤ 1 / P.F) :
    ∃ z : Fin f → ℝ, z ⬝ᵥ z = 1 ∧ ∀ ξ : ℝ, 0 ≤ ξ → |bee O B H Φ (ξ • vecMulVec z z) - bee O B H Φ 0| ≤ 2 * P.eps := by
  obtain ⟨_, -, b, span, lat, -⟩ := c.exists_basis
  have hN := c.posDef.schur (le_space l)
  have ne : L l ≠ ⊥ := fun e => lt_irrefl l ((c.fam.eq_bot l c.le_k).1 e)
  have minNormalizedDet_pos : 0 < minNormalizedDet (scaledDual l H) :=
    (dminG_pos ((posDef_gramOp b).2 hN).inv).trans_eq (c.dmin_scaledDual span).symm
  obtain ⟨Λ', sat, proper, large⟩ := exists_sublattice lat ne hN (IsPosDef.inner_sqrt hN.inv)
  obtain ⟨w, hw, w_ne⟩ := (Submodule.ne_bot_iff _).1 (sat.along_eq_bot_iff.not.2 proper)
  let u₀ := Φ.symm ⟨w, sp_along_le sat.le (Submodule.subset_span hw)⟩
  have u₀_ne : u₀ ≠ 0 := fun e => w_ne (congrArg Subtype.val (Φ.symm.map_eq_zero_iff.1 e))
  let u := ‖u₀‖⁻¹ • u₀
  have direction : (Φ u).1 ∈ (linearSpan Λ')ᗮ := by
    simpa [u, u₀, -Submodule.smul_mem_iff'] using
      Submodule.smul_mem _ _ (sp_along_le_orthogonal (Submodule.subset_span hw))
  have forget {ξ : ℝ} (hξ : 0 ≤ ξ) : |bee O B H Φ (ξ • vecMulVec u.ofLp u.ofLp) -
      accept O B (L := Function.update L l Λ') (compress _ H)| ≤ P.eps := by
    have le := le_raised (H := H) (Φ := Φ) (posSemidef_smul_vecMulVec hξ u.ofLp)
    have dual_ge := large _ (schur_mono (le_space l) c.posDef le)
    rw [← c.compress_raised sat.le direction ξ]
    exact (forget_scale O hP c.unit c.le_k c.fam (c.posDef.of_le le) sat proper
      (((le_one_div P.F_pos minNormalizedDet_pos).2 dense).trans dual_ge)).1
  refine ⟨u.ofLp, ?_, fun ξ hξ => ?_⟩
  · have unit : ‖u‖ = 1 := norm_smul_inv_norm u₀_ne
    simpa [unit] using (EuclideanSpace.inner_eq_star_dotProduct u u).symm
  · have start := forget le_rfl
    rw [zero_smul] at start
    grw [abs_sub_le _ (accept O B (compress _ H)), forget hξ, abs_sub_comm, start, two_mul]

/-- The first assertion of Lemma 7.1. -/
private theorem lt_dmin_scaledDual (hP : P.Ok) {τ : ℝ} (hτ : 0 < τ) (hε : P.eps ≤ τ ^ 2 / (32 * P.M ^ 2)) {Θ}
    (hΘ : IsTheta O B H Φ Θ) (definite : (3 / 4 * τ) • 1 ≤ Θ ∨ Θ ≤ -(3 / 4 * τ) • 1) :
    1 / P.F < minNormalizedDet (scaledDual l H) := by
  refine not_le.1 fun dense => ?_
  obtain ⟨z, unit, still⟩ := c.exists_still (O := O) hP dense
  have large : 3 / 4 * τ ≤ |quad Θ z| := by
    rcases definite with pos | neg
    · exact le_abs.2 (.inl (by simpa [map_smul, quad_one, unit] using quad_mono pos z))
    · exact le_abs.2 (.inr (le_neg.1 (by simpa [quad_apply, neg_mulVec, smul_mulVec, unit] using quad_mono neg z)))
  have R_le : (P.R : ℝ) ≤ P.M := mod_cast P.R_le_M
  set ξ := τ / (4 * P.R ^ 2) with hξ
  have ξ_pos : 0 < ξ := by positivity
  have taylor := hΘ.2 _ (posSemidef_smul_vecMulVec ξ_pos.le z)
  simp only [Matrix.mul_smul, trace_smul, trace_mul_vecMulVec, trace_vecMulVec, unit, smul_eq_mul, mul_one] at taylor
  rw [abs_sub_comm] at taylor
  have small : |quad Θ z| ≤ τ / 2 :=
    calc |quad Θ z| = |ξ * quad Θ z| / ξ := by rw [abs_mul, abs_of_pos ξ_pos, mul_div_cancel_left₀ _ ξ_pos.ne']
      _ ≤ (2 * P.eps + P.R ^ 2 * ξ ^ 2) / ξ := by
          gcongr
          linarith [abs_sub_abs_le_abs_sub .. |>.trans taylor, still ξ ξ_pos.le]
      _ = 8 * P.R ^ 2 * P.eps / τ + τ / 4 := by rw [hξ]; field
      _ ≤ 8 * P.M ^ 2 * (τ ^ 2 / (32 * P.M ^ 2)) / τ + τ / 4 := by gcongr
      _ = τ / 2 := by field
  linarith

omit c in
/-- PAPER. P04 Lemma 7.1. -/
theorem nosmooth (c : IsState B H Φ) (hP : P.Ok) {τ : ℝ} (hτ : 0 < τ) (hε : P.eps ≤ τ ^ 2 / (32 * P.M ^ 2)) {Θ}
    (hΘ : IsTheta O B H Φ Θ) (definite : (3 / 4 * τ) • 1 ≤ Θ ∨ Θ ≤ -(3 / 4 * τ) • 1) :
    1 / P.F < minNormalizedDet (scaledDual l H) ∧
      (schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) * normalizedDet (L l) < P.F ∧
        normalizedDet (L l) < √2 * P.F / P.e l := by
  have dmin_gt := c.lt_dmin_scaledDual hP hτ hε hΘ definite
  obtain ⟨_, -, b, span, lat, nd_eq⟩ := c.exists_basis
  have hN := c.posDef.schur (le_space l)
  have hG := (posDef_gramOp b).2 hN
  have hG₁ := (posDef_gramOp b).2 Operator.pos_one
  have product : (schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) * normalizedDet (L l) =
      ndG (gramOp b (schur (linearSpan (L l)) H)) := by
    rw [ndG_gramOp b hN, nd_eq]
  have product_lt : (schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) * normalizedDet (L l) < P.F := by
    rw [product, ← inv_lt_inv₀ P.F_pos (ndG_pos hG), ← ndG_inv hG, ← one_div]
    exact (dmin_gt.trans_eq (c.dmin_scaledDual span)).trans_le (dminG_le_ndG hG.inv)
  have root_ge : P.e l / √2 ≤ (schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) := by
    refine le_of_mul_le_mul_right ?_ lat.nd_pos
    rw [product, nd_eq, ← ndG_smul hG₁ (by positivity)]
    exact ndG_mono (hG₁.smul (by positivity)).posSemidef (by
      simpa [div_pow, map_smul] using (gramOp_le_iff b).2 (c.inv l le_rfl c.le_k))
  refine ⟨dmin_gt, product_lt, ?_⟩
  rw [lt_div_iff₀' (by positivity), ← div_lt_iff₀' (by positivity), ← div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_right root_ge lat.nd_pos.le).trans_lt product_lt

omit c in
/-- PAPER. P04 (7.6), for `τ = θ_l M⁻⁴`. -/
theorem eq_after (c : IsState B H Φ) (hP : P.Ok) (hC : P.Coarse) {Θ} (hΘ : IsTheta O B H Φ Θ)
    (definite : (3 / 4 * P.τ (P.θc l) : ℝ) • 1 ≤ Θ ∨ Θ ≤ -(3 / 4 * P.τ (P.θc l) : ℝ) • 1)
    (hγ : P.γi l ≤ normalizedDet (L l)) :
    1 / P.F < minNormalizedDet (scaledDual l H) ∧
      ((2 / P.e l ^ 2 : ℝ) • schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) < √2 * P.F / (P.e l * P.γi l) ∧
      normalizedDet (L l) / P.γi l < √2 * P.F / (P.e l * P.γi l) ∧ √2 * P.F / (P.e l * P.γi l) ≤ 2 ^ P.h := by
  have eps_le : (P.eps : ℝ) ≤ P.τ (P.θc l) ^ 2 / (32 * P.M ^ 2) :=
    calc (P.eps : ℝ) ≤ P.θc l ^ 2 / P.M ^ 14 := mod_cast (hC.threshold c.one_le).1.eps_le
      _ = P.τ (P.θc l) ^ 2 / P.M ^ 6 := by
        rw [Par.τ]
        push_cast
        field
      _ ≤ _ := by logs [P.le_M']
  obtain ⟨dmin_gt, product_lt, nd_lt⟩ := c.nosmooth hP (by positivity) eps_le hΘ definite
  have bound : √2 * P.F / (P.e l * P.γi l) ≤ 2 ^ P.h := by
    grw [(sqrt_le_left (by norm_num)).2 (show (2 : ℝ) ≤ 4 ^ 2 by norm_num), hP.F_div_le c.le_k]
  refine ⟨dmin_gt, ?_, by rw [← div_div]; gcongr, bound⟩
  obtain ⟨_, -, b, -, lat, nd_eq⟩ := c.exists_basis
  have hN := c.posDef.schur (le_space l)
  have scaled : ((2 / P.e l ^ 2 : ℝ) • schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) * normalizedDet (L l) =
      √2 / P.e l * ((schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) * normalizedDet (L l)) := by
    rw [nd_eq, ← ndG_gramOp b hN, ← ndG_gramOp b (hN.smul (by positivity)), map_smul,
      ← ndG_smul ((posDef_gramOp b).2 hN) (by positivity), div_pow, sq_sqrt zero_le_two]
  calc _ = √2 / P.e l * ((schur (linearSpan (L l)) H).det ^ (1 / (2 * f : ℝ)) * normalizedDet (L l)) /
    normalizedDet (L l) :=
        eq_div_of_mul_eq lat.nd_pos.ne' scaled
    _ < √2 / P.e l * P.F / P.γi l := div_lt_div₀ (by gcongr) hγ (by positivity) (by positivity)
    _ = _ := by rw [div_mul_eq_mul_div, div_div]

/-- The lattice `𝒟` in the proof of Lemma 7.2. -/
theorem exists_flat_lattice (hP : P.Ok) (hN : 1 / P.F < minNormalizedDet (scaledDual l H))
    (hγ : P.γi l ≤ normalizedDet (L l)) :
    ∃ D ≤ linearImage Φ.symm.toLinearEquiv.toLinearMap (dual (inside (L l))), latticeRank D ≠ 0 ∧
      2 * P.T * P.σ (l - 1) ≤ minNormalizedDet (dual D) ∧
        (f : ℝ) / P.h < finrank ℝ ((linearSpan D).map (WithLp.linearEquiv 2 ℝ _).toLinearMap) := by
  obtain ⟨hK, ne, rk_eq, nd_le⟩ := c.isLat_dual rfl
  obtain ⟨-, -, b, span, -⟩ := c.exists_basis
  have pos := c.posDef.schur (le_space l)
  have dmin_gt : 1 / P.F < minNormalizedDet (linearImage Φ.symm.toLinearEquiv.toLinearMap (dual (inside (L l)))) := by
    rw [span, root_dual_dmin b c.posDef_carry c.inner_symm]
    exact (hN.trans_eq (c.dmin_scaledDual span)).trans_le (dminG_mono ((posDef_gramOp b).2 pos).inv
      (inv_anti ((posDef_gramOp b).2 c.posDef_carry) ((gramOp_le_iff b).2 c.root.2)))
  have widths : (P.e l * P.γi l : ℝ) = 8 * P.T * P.σ (l - 1) := mod_cast P.e_mul_γi c.one_le c.le_k
  have cF_le : 1 / (2 * P.T * P.σ (l - 1)) * P.F ≤ 2 ^ P.h :=
    calc _ = 4 * P.F / (P.e l * P.γi l) := by rw [widths]; ring
      _ ≤ 2 ^ P.h := hP.F_div_le c.le_k
  have nd_lt : normalizedDet (linearImage Φ.symm.toLinearEquiv.toLinearMap (dual (inside (L l)))) <
      1 / (2 * P.T * P.σ (l - 1)) / 2 :=
    calc _ ≤ 1.43 / (P.e l * P.γi l : ℝ) := nd_le hγ
      _ = 1.43 / (8 * P.T * P.σ (l - 1) : ℝ) := by rw [widths]
      _ < _ := by field_simp; norm_num
  obtain ⟨D, le, rk_lt, dual_ge⟩ := exists_minimal hK ne (by positivity) P.F_pos cF_le dmin_gt nd_lt
  refine ⟨D, le, fun zero => by simp [zero] at rk_lt, by rwa [one_div_one_div] at dual_ge, ?_⟩
  rw [LinearEquiv.finrank_map_eq, ← (hK.mono le).rk_eq_finrank_linearSpan, div_lt_iff₀' (by num [P.eight_le_h])]
  exact_mod_cast rk_eq ▸ rk_lt

omit c in
variable (O) in
/-- PAPER. P04 Lemma 7.2. -/
theorem flatspace (c : IsState B H Φ) (hP : P.Ok) (hN : 1 / P.F < minNormalizedDet (scaledDual l H))
    (hγ : P.γi l ≤ normalizedDet (L l)) :
    ∃ 𝓕 : Submodule ℝ (Fin f → ℝ), (f : ℝ) / P.h < finrank ℝ 𝓕 ∧ ∀ x, ∀ z ∈ 𝓕, ∀ u₀ ∈ rowLat B,
    0 < ‖u₀‖ → ‖u₀‖ ≤ 2 → ∀ u ∈ ℝ ∙ u₀, |aG O B H Φ (x + vecMulVec u.ofLp z) - aG O B H Φ x| ≤ P.eps := by
  obtain ⟨D, le, rk_ne, dual_ge, dim⟩ := c.exists_flat_lattice hP hN hγ
  refine ⟨_, dim, ?_⟩
  rintro x _ ⟨z, hz, rfl⟩ u₀ hu₀ pos short u hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu
  set σ := (P.σ (l - 1) : ℝ)
  have σ_pos : 0 < σ := by positivity
  let g := vecTensor (Fin P.n) (Fin f) (σ • u₀)
  obtain ⟨rk_eq, dual_eq⟩ := dmin_dual_img ((c.isLat_dual rfl).1.mono le) g (mul_pos σ_pos pos) fun y y' => by
    rw [isTensor_vecTensor, real_inner_self_eq_norm_sq, norm_smul, norm_of_nonneg σ_pos.le]
  have le_periods : linearImage g D ≤ periods B Φ := by
    rintro _ ⟨y, hy, rfl⟩
    rw [periods, tens_eq]
    exact mem_tensorBy ⟨u₀, hu₀, rfl⟩ (le hy)
  have smooth : P.T ≤ minNormalizedDet (dual (linearImage g D)) :=
    calc (P.T : ℝ) = (σ * 2)⁻¹ * (2 * P.T * σ) := by field_simp
      _ ≤ (σ * ‖u₀‖)⁻¹ * minNormalizedDet (dual D) := by gcongr
      _ = _ := dual_eq.symm
  have direction : vecMulVec (a • u₀).ofLp z.ofLp = Matrix.ofPairs (g ((a / σ) • z)).ofLp := by
    ext i j
    simp [g, vecTensor, ofPairs_apply, tensorOfTwo_apply, vecMulVec_apply]
    field_simp
  exact direction ▸ c.flat O hP ((c.isLat_periods.1.mono le_periods).rk_eq_zero_iff.not.1 (rk_eq ▸ rk_ne))
    le_periods smooth x _ (linearSpan_linearImage g D ▸ ⟨_, (linearSpan D).smul_mem _ hz, rfl⟩)

end IsState

end Printed

/-! ## Stored states -/

namespace State

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n} (h : s.Valid B)
include h

open Printed in
/-- The state that `s` represents; `nd_min(N^(-1/2) K_l)` is `dminG 𝖭⁻¹`, and `det(c N)^(1/(2f)) nd(Λ_l)`
is `ndG (c 𝖭)`. -/
theorem Valid.exists_scaled : ∃ L H Φ, Coords (L := L) B H s Φ ∧ IsState B H Φ ∧
    minNormalizedDet (scaledDual s.l H) = dminG s.N⁻¹ ∧ ∀ c : ℝ, 0 < c →
      (c • Printed.schur (linearSpan (L s.l)) H).det ^ (1 / (2 * s.f : ℝ)) * normalizedDet (L s.l) = ndG (c • s.N) := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  obtain ⟨b, eb⟩ := coords.bases.frames_lists coords.lists
  refine ⟨L, H, Φ, coords, c, ?_, fun a ha => ?_⟩
  · rw [c.dmin_scaledDual (eb ▸ inside_span (coords.bases.span_lists coords.lists)), eb, coords.gramOp_N]
  · rw [← coords.gramOp_N, ← eb, ← map_smul, ndG_gramOp b ((c.posDef.schur (le_space s.l)).smul ha), coords.nd_eq,
      eb, coords.bases.gramOp_one_lists coords.lists]
    rfl

/-- (7.6) for the state that `s` represents. -/
theorem Valid.eq_after (hP : P.Ok) (hC : P.Coarse) (hΘ : s.Definite O (3 / 4 * P.τ (P.θc s.l)))
    (hγ : P.γi s.l ≤ s.ndl B) : 1 / P.F < dminG s.N⁻¹ ∧ ndG ((2 / (P.e s.l : ℝ) ^ 2) • s.N) / s.ndl B < 2 ^ P.h ∧
      s.ndl B / P.γi s.l < 2 ^ P.h := by
  obtain ⟨L, H, Φ, coords, c, minNormalizedDet_eq, nd_eq⟩ := h.exists_scaled
  obtain ⟨Θ, isTheta⟩ := c.raise O
  have nd_pos : 0 < normalizedDet (L s.l) := lt_of_lt_of_le (Nat.cast_pos.2 (Par.γi_pos _)) (coords.nd_eq ▸ hγ)
  obtain ⟨dmin_gt, det_lt, nd_lt, bound⟩ :=
    c.eq_after hP hC isTheta (hΘ Θ ((coords.isTheta_iff O c).1 isTheta)) (coords.nd_eq ▸ hγ)
  rw [← minNormalizedDet_eq, ← nd_eq _ (by positivity), ← coords.nd_eq, mul_div_cancel_right₀ _ nd_pos.ne']
  exact ⟨dmin_gt, det_lt.trans_le bound, nd_lt.trans_le bound⟩

/-- Lemma 7.2 for the state that `s` represents. -/
theorem Valid.flatspace (hP : P.Ok) (hN : 1 / P.F < dminG s.N⁻¹) (hγ : P.γi s.l ≤ s.ndl B) :
    ∃ 𝓕 : Submodule ℝ (Fin s.f → ℝ), (s.f : ℝ) / P.h < finrank ℝ 𝓕 ∧ ∀ x, ∀ z ∈ 𝓕, ∀ u₀ ∈ rowLat B,
      0 < ‖u₀‖ → ‖u₀‖ ≤ 2 → ∀ u ∈ ℝ ∙ u₀, |s.aG O B (x + vecMulVec u.ofLp z) - s.aG O B x| ≤ P.eps := by
  obtain ⟨L, H, Φ, coords, c, minNormalizedDet_eq, -⟩ := h.exists_scaled
  simpa only [coords.aG_eq c] using c.flatspace O hP (minNormalizedDet_eq ▸ hN) (coords.nd_eq ▸ hγ)

end State

end QL.P04
