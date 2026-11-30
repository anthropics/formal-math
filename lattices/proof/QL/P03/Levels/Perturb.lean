/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Challenge
import QL.Lattice.Smoothing.Moment
import QL.Gauss.Family.Score
import QL.Prob.Measure.Interval
public import QL.P03.Quotient.Accept
import QL.P03.Levels.Center
import QL.Lattice.Smoothing.Smooth
import QL.Analysis.Measure.Integrable
import QL.Lattice.Gauss.Law.Basic
import QL.Prob.Distance.Rules
import QL.Prob.Distance.Score
import QL.Gauss.Continuous.Perturb
import QL.LinAlg.Matrix.Inverse

/-! # Paper 3, Appendix B.2: small changes of centers and covariances; cells of the grid -/

public section

namespace QL.P03

open P02 Euclid MeasureTheory ProbabilityTheory Real Matrix
open scoped InnerProductSpace ENNReal Pointwise

/-! ## The distribution of `z̄` -/

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The second moment about the center, by Lemma 1.6. -/
private theorem ex_sq_le {Y : Submodule ℤ V} {s ε : ℝ} (h : IsFullRankLattice Y) (hs : 0 < s) (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) (le : √2 * smoothingParameter ε Y ≤ s) (c v : V) :
    ((latticeGaussian Y s c).HasEx fun z => ⟪(z : V) - c, v⟫_ℝ ^ 2) ∧
      ((latticeGaussian Y s c).expectation fun z => ⟪(z : V) - c, v⟫_ℝ ^ 2) ≤ (√2 * s * ‖v‖) ^ 2 := by
  have inv : 0 < s⁻¹ := inv_pos.2 hs
  have top : linearSpan (s⁻¹ • Y) = ⊤ := (linearSpan_smul inv.ne' Y).trans h.top
  have smooth : gaussianMass √2 ((dual (s⁻¹ • Y) : Set V) \ {0}) ≤ ε := by
    rw [← inv_inv √2, ← flatness_eq, ← inv_mul_cancel_left₀ hs.ne' (√2)⁻¹, flatness_smul inv,
      flatness_le_iff h.isLattice (by positivity) h0]
    exact (le_div_iff₀' (by positivity)).2 le
  have law : cosetLaw (s⁻¹ • Y) 1 (s⁻¹ • -c) = (latticeGaussian Y s c).map fun z : Y => s⁻¹ • ((z : V) - c) := by
    rw [← inv_mul_cancel₀ hs.ne', ← map_smul_cosetLaw h.isLattice hs inv, cosetLaw_eq, neg_neg, PMF.map_comp]
    simp only [Function.comp_def, sub_eq_add_neg]
  have finite : (cosetLaw Y s (-c)).HasEx fun x => ⟪x, v⟫_ℝ ^ 2 := Mild.summable_cosetLaw h.isLattice hs (by fun_prop) _
  refine ⟨by simpa only [cosetLaw_eq, neg_neg, PMF.HasEx.map_iff, sub_eq_add_neg] using finite, ?_⟩
  obtain ⟨-, moment, -⟩ :=
    moments_cosetLaw (h.isLattice.smul s⁻¹) smooth h1 (c := s⁻¹ • -c) (top ▸ Submodule.mem_top) v v
  rw [law, PMF.ex_map_eq, top, Submodule.starProjection_top, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    ← sq ‖v‖] at moment
  simp only [real_inner_comm _ v, real_inner_smul_left, ← sq, mul_pow, PMF.ex_const_mul] at moment
  have main : ‖v‖ ^ 2 / (2 * π) ≤ ‖v‖ ^ 2 := div_le_self (sq_nonneg _) (by linarith [pi_gt_three])
  rw [mul_pow, mul_pow, sq_sqrt zero_le_two, mul_comm 2, mul_assoc, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]
  nlinarith [sq_nonneg ‖v‖, (abs_le.1 moment).2]

/-- P03 Appendix B.2: the derivative of `ln (ρ_(1/√2)(z₀ - y) / ρ_(1/√2)(σ⁻¹ Y - y))` in the direction `u` is `4π` times
the difference of `⟨z₀ - y, u⟩` and the mean of `⟨z̄ - y, u⟩` given `G_V = y`. -/
theorem hasDerivAt_log_bar {Y : Submodule ℤ V} (h : IsFullRankLattice Y) (σ : ℝ) (z₀ : ↥(σ⁻¹ • Y)) (y u : V) :
    HasDerivAt (fun t : ℝ =>
      log (gaussianWeight (1 / √2) (z₀ - (y + t • u)) / rhoCoset (1 / √2) (σ⁻¹ • Y) (-(y + t • u))))
      (4 * π * (⟪z₀ - y, u⟫_ℝ - (latticeGaussian (σ⁻¹ • Y) (1 / √2) y).expectation fun z => ⟪z - y, u⟫_ℝ)) 0 := by
  have lattice := h.isLattice.smul σ⁻¹
  have hs : 0 < 1 / √2 := by positivity
  have factor : 2 * π / (1 / √2) ^ 2 = 4 * π := by
    rw [div_pow, sq_sqrt zero_le_two]
    ring
  simpa only [← latticeGaussian_real lattice hs, latticeGaussian, factor, zero_smul, add_zero] using
    hasDerivAt_log_gaussianLaw_center lattice.gaussPoints hs y u z₀ 0

/-- P03 Appendix B.2: given `G_V = y`, the second moment of `⟨z̄ - y, u⟩`, and hence its variance, is at most `1` for a
unit vector `u`, because `σ ≥ 2 η_ε(Y)`. -/
theorem ex_sq_bar_le {Y : Submodule ℤ V} (h : IsFullRankLattice Y) {σ ε : ℝ} (hσ : 0 < σ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2)
    (le : 2 * smoothingParameter ε Y ≤ σ) (y u : V) :
    ((latticeGaussian (σ⁻¹ • Y) (1 / √2) y).HasEx fun z => ⟪z - y, u⟫_ℝ ^ 2) ∧
      ((latticeGaussian (σ⁻¹ • Y) (1 / √2) y).expectation fun z => ⟪z - y, u⟫_ℝ ^ 2) ≤ ‖u‖ ^ 2 := by
  have lattice := h.isLattice.smul σ⁻¹
  have spans : IsFullRankLattice (σ⁻¹ • Y) := ⟨lattice, (linearSpan_smul (inv_pos.2 hσ).ne' Y).trans h.top⟩
  have smooth : smoothingParameter ε (σ⁻¹ • Y) ≤ σ⁻¹ * (σ / 2) := by
    rw [← flatness_le_iff lattice (by positivity) h0, flatness_smul (inv_pos.2 hσ), flatness_le_iff h.isLattice
      (by positivity) h0]
    linarith
  have wide : √2 * smoothingParameter ε (σ⁻¹ • Y) ≤ 1 / √2 := by
    grw [smooth, le_div_iff₀ (by positivity), mul_right_comm, mul_self_sqrt zero_le_two]
    exact le_of_eq (by field)
  simpa using ex_sq_le spans (by positivity) h0 h1 wide y u

/-- P03 Appendix B.2: so the distribution of `z̄` changes by at most `C` times the change of `G_V`. -/
theorem tv_barLaw_le {Y : Submodule ℤ V} (h : IsFullRankLattice Y) {σ ε : ℝ} (hσ : 0 < σ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2)
    (le : 2 * smoothingParameter ε Y ≤ σ) (c c' : V) :
    (barLaw Y σ c).totalVariation (barLaw Y σ c') ≤ 2 * π * ‖c - c'‖ := by
  obtain ⟨u, rfl⟩ : ∃ u, c' = c + u := ⟨c' - c, by simp⟩
  have lattice := h.isLattice.smul σ⁻¹
  have hs : 0 < 1 / √2 := by positivity
  let law (t : ℝ) := latticeGaussian (σ⁻¹ • Y) (1 / √2) (c + t • u)
  have line : (law 0).totalVariation (law 1) ≤ 4 * π * ‖u‖ / 2 := by
    refine PMF.tv_le_of_hasDerivAt_log (f := fun t z => 4 * π * ⟪z - (c + t • u), u⟫_ℝ) (by positivity)
      (fun t z => ?pos) (fun t z => ?derivative) fun t => ?variance
    case pos =>
      rw [latticeGaussian_real lattice hs]
      exact div_pos (gaussianWeight_pos ..) (rhoCoset_pos lattice hs _)
    case derivative =>
      have here := hasDerivAt_log_bar h σ z (c + t • u) u
      rw [← sub_self t] at here
      simpa only [law, latticeGaussian_real lattice hs, PMF.ex_const_mul, mul_sub, sub_smul, add_assoc, add_sub_cancel]
        using here.comp_sub_const t t
    case variance =>
      obtain ⟨finite, le_one⟩ := ex_sq_bar_le h hσ h0 h1 le (c + t • u) u
      simp only [mul_pow, PMF.ex_const_mul]
      exact ⟨.bdd_mul (.const _) finite, mul_le_mul_of_nonneg_left le_one (by positivity)⟩
  have scale : Function.Injective fun z : Y => σ⁻¹ • (z : V) :=
    (smul_right_injective V (inv_pos.2 hσ).ne').comp Subtype.val_injective
  simp only [law, zero_smul, add_zero, one_smul] at line
  rw [← PMF.tv_map_of_injective _ _ Subtype.val_injective, ← map_barLaw h.isLattice hσ, ← map_barLaw h.isLattice hσ,
    PMF.tv_map_of_injective _ _ scale] at line
  rw [sub_add_cancel_left, norm_neg]
  exact line.trans_eq (by ring)

/-! ## The matrix `Σ'` -/

/-- P03 Appendix B.2: `Σ'` is positive definite if `‖ū‖ ≤ 1`. -/
theorem inner_sigma'_pos {ub : V} (h : ‖ub‖ ≤ 1) {G : Ext V} (hG : G ≠ 0) : 0 < ⟪sigma' ub G, G⟫_ℝ := by
  have adjoint : ‖G.fst - G.snd • ub‖ ^ 2 ≤ (‖G.fst‖ + ‖G.snd‖) ^ 2 := by
    grw [norm_sub_le, norm_smul, h, mul_one]
  have pos : 0 < ‖G‖ ^ 2 := pow_pos (norm_pos_iff.2 hG) 2
  simp only [inner_sigma', real_inner_self_eq_norm_sq, WithLp.prod_norm_sq_eq_of_L2 G] at pos ⊢
  nlinarith [sq_nonneg (‖G.fst‖ - 2 * ‖G.snd‖)]

/-- P03 Appendix B.2: for `Σ' = (A b; bᵀ d)`, where `A ū = b`, the Schur complement `d - bᵀ A⁻¹ b` is `1 - ‖ū‖² / 2`. -/
private theorem schur_sigma' (ub : V) :
    (∀ v, ⟪sigma' ub (mapK V ub), mapK V v⟫_ℝ = ⟪sigma' ub (WithLp.toLp 2 (0, 1)), mapK V v⟫_ℝ) ∧
    ⟪sigma' ub (WithLp.toLp 2 (0, 1)), WithLp.toLp 2 (0, 1)⟫_ℝ - ⟪sigma' ub (WithLp.toLp 2 (0, 1)), mapK V ub⟫_ℝ =
      1 - 1 / 2 * ‖ub‖ ^ 2 := by
  refine ⟨fun v => ?_, ?_⟩ <;> simp only [inner_sigma'] <;> simp [mapK_apply] <;> ring

/-- The quadratic form of `Σ'` splits into that of the block `A = Id / 4` and the Schur complement. -/
private theorem inner_sigma'_eq_add {ub : V} (h : ‖ub‖ ≤ 1) (G : Ext V) :
    ⟪sigma' ub G, G⟫_ℝ = 1 / 4 * ‖G.fst + G.snd • ub‖ ^ 2 + (1 - 1 / 2 * ‖ub‖ ^ 2) * G.snd ^ 2 := by
  obtain ⟨solves, schur⟩ := schur_sigma' ub
  have parts : G = mapK V G.fst + G.snd • WithLp.toLp 2 (0, 1) := by
    rw [mapK_apply, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    simp [Prod.ext_iff, ← WithLp.ofLp_injective 2 |>.eq_iff]
  have symm (x y) : ⟪sigma' ub x, y⟫_ℝ = ⟪sigma' ub y, x⟫_ℝ :=
    ((isPositive_sigma' h).isSymmetric x y).trans (real_inner_comm ..)
  have block (v : V) : ⟪sigma' ub (mapK V v), mapK V v⟫_ℝ = 1 / 4 * ‖v‖ ^ 2 := by
    rw [inner_sigma']
    simp [mapK_apply]
    ring
  rw [← schur, ← block, congrArg (fun x => ⟪sigma' ub x, x⟫_ℝ) parts]
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, solves,
    symm (mapK V G.fst) (mapK V ub), symm (mapK V G.fst) (WithLp.toLp 2 (0, 1))]
  ring

variable [MeasurableSpace V] [BorelSpace V]

/-- Given `P'_V = v`, the last entry of `P'` has mean `⟨ū, v⟩` and squared width `1 - ‖ū‖² / 2`. -/
theorem normal_sigma'_eq {ub : V} (h : ‖ub‖ ≤ 1) : normal (sigma' ub).toContinuousLinearMap =
    ((gaussianMeasure V (1 / 2)).prod (gaussianMeasure ℝ √(1 - 1 / 2 * ‖ub‖ ^ 2))).map fun w =>
      mapJ (-ub) w.1 + WithLp.toLp 2 (0, w.2) := by
  have pos : 0 ≤ 1 - 1 / 2 * ‖ub‖ ^ 2 := by linarith [pow_le_one₀ (norm_nonneg _) h (n := 2)]
  have hf : Measurable fun w : V × ℝ => mapJ (-ub) w.1 + WithLp.toLp 2 (0, w.2) := by fun_prop
  have adjoint (G : Ext V) (v : V) (r : ℝ) :
      ⟪mapJ (-ub) v + WithLp.toLp 2 (0, r), G⟫_ℝ = ⟪v, G.fst + G.snd • ub⟫_ℝ + ⟪r, G.snd⟫_ℝ := by
    rw [inner_add_left, ← LinearMap.adjoint_inner_right, adjoint_mapJ]
    simp
  refine (centered_normal (sigma'_nonneg h)).ext
    ((centered_gaussianMeasure _).map_prod (centered_gaussianMeasure _) hf _ _ adjoint) fun G => ?_
  simp only [qf_sigma']
  rw [inner_sigma'_eq_add h, sq_sqrt pos, Real.norm_eq_abs, sq_abs]
  ring

/-- The advantage is invariant under isometries. -/
theorem adv_comp {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
    [MeasurableSpace V'] [BorelSpace V'] {L : Submodule ℤ V} {L' : Submodule ℤ V'} (h : IsFullRankLattice L)
    (h' : IsFullRankLattice L') (e : V ≃ₗᵢ[ℝ] V') (he : ∀ v ∈ L, e v ∈ L') {a : V' → ℝ} (ha : IsAcceptOn L' a) (τ : ℝ) :
    IsAcceptOn L (a ∘ e) ∧ adv L (a ∘ e) τ = adv L' a τ := by
  have hm : Measurable e := e.continuous.measurable
  refine ⟨ha.comp_isometry e he, ?_⟩
  rw [adv, adv, h.mean_comp e he ha h', ← gaussianMeasure_map_isometry e,
    integral_map hm.aemeasurable ha.measurable.aestronglyMeasurable]
  rfl

/-! ## Cells, in coordinates in which the grid is `ℤ^n` -/

variable {n p : ℕ}

attribute [local fun_prop] Real.measurable_round

/-- The pairs of points that lie in the same cell. -/
private def sameCell (n : ℕ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {z | ∀ i, round (z.2 i) = round (z.1 i)}

/-- The differences of two points of a cell lie in this box. -/
private def box (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (-1) 1

/-- The uniform distribution on the cell of `w`. -/
private noncomputable def cellOf (w : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  (cube n).map fun u i => round (w i) + u i - 1 / 2

private instance (w : Fin n → ℝ) : IsProbabilityMeasure (cellOf w) := by
  unfold cellOf
  infer_instance

private theorem measurableSet_sameCell : MeasurableSet (sameCell n) := by
  simp only [sameCell, Set.ofPred_forall]
  exact .iInter fun i => measurableSet_eq_fun (by fun_prop) (by fun_prop)

private theorem measurableSet_slice (w : Fin n → ℝ) : MeasurableSet {v | (w, v) ∈ sameCell n} :=
  measurable_prodMk_left measurableSet_sameCell

private theorem measurableSet_box : MeasurableSet (box n) := .univ_pi fun _ => measurableSet_Icc

private theorem sub_mem_box {w v : Fin n → ℝ} (h : (w, v) ∈ sameCell n) : w - v ∈ box n := fun i _ => by
  have hw := abs_le.1 (abs_sub_round (w i))
  have hv := abs_le.1 (abs_sub_round (v i))
  rw [h i] at hv
  constructor <;> simp only [Pi.sub_apply] <;> linarith

private theorem cellOf_eq (w : Fin n → ℝ) : cellOf w = volume.restrict {v | (w, v) ∈ sameCell n} := by
  let corner (i : Fin n) : ℝ := round (w i) - 1 / 2
  have cell : (corner + ·) ⁻¹' {v | (w, v) ∈ sameCell n} = Set.univ.pi fun _ => Set.Ico 0 1 := by
    ext u
    simp only [sameCell, corner, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi, Pi.add_apply, round_eq (_ + _),
      Int.floor_eq_iff, Set.mem_Ico]
    exact forall_congr' fun i => and_congr ⟨fun _ => by linarith, fun _ => by linarith⟩
      ⟨fun _ => by linarith, fun _ => by linarith⟩
  rw [← map_add_left_eq_self volume corner, Measure.restrict_map (measurable_const_add _) (measurableSet_slice w),
    cell, cellOf, cube]
  congr 1 with u i
  simp only [corner, Pi.add_apply]
  ring

/-- The mean over the cell exceeds the density by at most the sum of the changes under translations in the box. -/
private theorem lintegral_cellOf_le {g : (Fin n → ℝ) → ℝ≥0∞} (hg : Measurable g) (v : Fin n → ℝ) :
    ∫⁻ w, g w ∂cellOf v ≤ g v + ∫⁻ d in box n, g (d + v) - g v :=
  calc _ ≤ ∫⁻ w, g v + (g w - g v) ∂cellOf v := lintegral_mono fun _ => le_add_tsub
    _ = g v + ∫⁻ w in {w | (v, w) ∈ sameCell n}, g w - g v := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, cellOf_eq]
    _ ≤ g v + ∫⁻ w in (· - v) ⁻¹' box n, g w - g v := by
        gcongr
        exact fun w hw => sub_mem_box fun i => (hw i).symm
    _ = _ := by
        rw [← (measurePreserving_sub_right volume v).setLIntegral_comp_preimage measurableSet_box (by fun_prop)]
        simp only [sub_add_cancel]

private theorem sum_map_cube {N : ℕ} [NeZero N] : cube n =
    ((N : ℝ≥0∞) ^ n)⁻¹ • ∑ y : Fin n → ZMod N, (cube n).map fun u i => (((y i).val : ℝ) + u i) / N := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  rw [cube_eq_pi]
  exact pi_Ico_eq_sum_map N.succ_pos

/-! ## Cells modulo a lattice -/

variable {B : Matrix (Fin n) (Fin n) ℝ}

theorem norm_mulVec_le {d : Fin n → ℝ} {c : ℝ} (h : ∀ j, |d j| ≤ c) :
    ‖(WithLp.toLp 2 (B *ᵥ d) : Vec (Fin n))‖ ≤ c * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖ := by
  have sum : (WithLp.toLp 2 (B *ᵥ d) : Vec (Fin n)) = ∑ j, d j • WithLp.toLp 2 (B.col j) := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  rw [sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  grw [norm_smul, Real.norm_eq_abs, h j]

/-- The uniform distribution on the points that are rounded to the grid point `y`. -/
@[expose] noncomputable def cellLaw (B : Matrix (Fin n) (Fin n) ℝ) (p : ℕ) (y : Grid p n) : Measure (Vec (Fin n)) :=
  (Measure.pi fun _ : Fin n => volume.restrict (Set.Ico (0 : ℝ) 1)).map fun u =>
    WithLp.toLp 2 (B *ᵥ fun i => ((y i).val + u i - 1 / 2) / 2 ^ p)

instance (y : Grid p n) : IsProbabilityMeasure (cellLaw B p y) := by
  rw [cellLaw, ← cube_eq_pi]
  infer_instance

variable {a : Vec (Fin n) → ℝ} {τ : ℝ}

private theorem integral_cellLaw (ha : Measurable a) (y : Grid p n) : ∫ z, a z ∂cellLaw B p y =
    ∫ u, a (WithLp.toLp 2 (B *ᵥ fun i => ((y i).val + u i - 1 / 2) / 2 ^ p)) ∂cube n := by
  rw [cellLaw, integral_map (Continuous.aemeasurable (by fun_prop)) ha.aestronglyMeasurable, cube_eq_pi]

private theorem integral_cellLaw_roundP (ha : Measurable a) (per : Periodic (latM B) a) (x : Fin n → ℝ) :
    ∫ z, a z ∂cellLaw B p (roundP p x) =
      ∫ u, a (WithLp.toLp 2 (B *ᵥ fun i => (round (2 ^ p * x i) + u i - 1 / 2) / 2 ^ p)) ∂cube n := by
  have division (i : Fin n) : ((roundP p x i).val : ℤ) + 2 ^ p * (round (2 ^ p * x i) / 2 ^ p) =
      round (2 ^ p * x i) := by
    rw [roundP, ZMod.val_intCast, Nat.cast_pow, Nat.cast_ofNat, Int.emod_add_mul_ediv]
  rw [integral_cellLaw ha]
  congr 1 with u
  rw [← per (WithLp.toLp 2 (B *ᵥ fun i => ((round (2 ^ p * x i) / 2 ^ p : ℤ) : ℝ))) (mem_latM_iff_mulVec.2 ⟨_, rfl⟩),
    ← WithLp.toLp_add, ← mulVec_add]
  congr 3 with i
  conv_rhs => rw [← division i]
  rw [Pi.add_apply]
  generalize round (2 ^ p * x i) / 2 ^ p = z
  push_cast
  field

variable (hB : IsUnit B.det)
include hB

/-- The coordinates in the basis `2^(-p) B`. -/
private theorem exists_coords (p : ℕ) : ∃ E : Vec (Fin n) ≃L[ℝ] (Fin n → ℝ),
    (∀ P, E P = (2 : ℝ) ^ p • B⁻¹ *ᵥ P.ofLp) ∧ ∀ v, E.symm v = WithLp.toLp 2 (B *ᵥ fun i => v i / 2 ^ p) := by
  let E : Vec (Fin n) ≃L[ℝ] (Fin n → ℝ) := ((WithLp.linearEquiv 2 ℝ _).trans
    ((B.toLinearEquiv' (B.invertibleOfIsUnitDet hB)).symm.trans
      (LinearEquiv.smulOfNeZero ℝ _ (2 ^ p) (by positivity)))).toContinuousLinearEquiv
  have hE (P) : E P = (2 : ℝ) ^ p • B⁻¹ *ᵥ P.ofLp := by
    simp [E, LinearEquiv.symm_apply_eq]
    exact show P.ofLp = B *ᵥ B⁻¹ *ᵥ P.ofLp by simp [mul_nonsing_inv _ hB]
  refine ⟨E, hE, fun v => ?_⟩
  rw [E.symm_apply_eq, hE, inv_mulVec_cancel _ hB]
  ext i
  simp [mul_div_cancel₀]

omit hB in
/-- The vectors whose coordinates lie in the box have norm at most `ϵ = 2^(-p) ∑ ‖b_i‖`. -/
private theorem norm_le_of_mem_box {E : Vec (Fin n) ≃L[ℝ] (Fin n → ℝ)}
    (hE : ∀ v, E.symm v = WithLp.toLp 2 (B *ᵥ fun i => v i / 2 ^ p)) {d} (hd : d ∈ box n) :
    ‖E.symm d‖ ≤ 2⁻¹ ^ p * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖ := by
  grw [hE, norm_mulVec_le (c := 2⁻¹ ^ p) fun j => ?_]
  grw [abs_div, abs_le.2 (hd j trivial), abs_of_pos (by positivity), inv_pow, one_div]

omit hB in
/-- PAPER. P03 Appendix B.2: two points of a cell differ, modulo `L`, by a vector of norm at most `2^(-p) ∑ ‖b_i‖`. -/
theorem exists_norm_sub_le {n p : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) {P P' : Vec (Fin n)}
    (h : roundP p (B⁻¹ *ᵥ P.ofLp) = roundP p (B⁻¹ *ᵥ P'.ofLp)) :
    ∃ y ∈ latM B, ‖P - P' - y‖ ≤ 2⁻¹ ^ p * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖ := by
  obtain ⟨E, hE, hE'⟩ := exists_coords hB p
  choose z hz using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun h i).symm
  let y : Vec (Fin n) := WithLp.toLp 2 (B *ᵥ fun i => (z i : ℝ))
  have same : (E P, E (P' + y)) ∈ sameCell n := fun i => by
    have shift : E (P' + y) i = 2 ^ p * (B⁻¹ *ᵥ P'.ofLp) i + ((2 ^ p : ℕ) * z i : ℤ) := by
      simp [hE, y, mulVec_add, nonsing_inv_mul _ hB, mul_add]
    simp only [shift, round_add_intCast, ← hz, hE P, Pi.smul_apply, smul_eq_mul, add_sub_cancel]
  refine ⟨y, mem_latM_iff_mulVec.2 ⟨z, rfl⟩, ?_⟩
  rw [sub_sub, ← E.symm_apply_apply (P - _), map_sub]
  exact norm_le_of_mem_box hE' (sub_mem_box same)

/-- The points of `cellLaw B p y` are rounded to `y`. -/
theorem ae_roundP_eq (y : Grid p n) : ∀ᵐ z ∂cellLaw B p y, roundP p (B⁻¹ *ᵥ z.ofLp) = y := by
  refine (ae_map_iff (Continuous.aemeasurable (by fun_prop)) (measurable_roundP_inv (.singleton y))).2 ?_
  rw [← cube_eq_pi]
  filter_upwards [ae_restrict_mem (.univ_pi fun _ => measurableSet_Ico)] with u hu
  ext i
  have zero : round (u i - 1 / 2) = 0 := round_eq_zero_iff.2 ⟨by linarith [(hu i trivial).1], by
    linarith [(hu i trivial).2]⟩
  rw [inv_mulVec_cancel _ hB, roundP, mul_div_cancel₀ _ (by positivity), add_sub_assoc,
    round_natCast_add, zero, add_zero, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The uniform distribution modulo `L` is the mean of the uniform distributions on the cells. -/
private theorem mean_eq_sum (ha : Measurable a) (per : Periodic (latM B) a) {C : ℝ} (le : ∀ z, |a z| ≤ C) :
    (∑ y, ∫ z, a z ∂cellLaw B p y) / (2 ^ p) ^ n = mean (latM B) a := by
  obtain ⟨b, hb, coords⟩ := exists_basis_latM hB
  let c : Vec (Fin n) := WithLp.toLp 2 (B *ᵥ fun _ => -(1 / 2) / 2 ^ p)
  have shifted : Measurable fun x : Fin n → ℝ => a (WithLp.toLp 2 (B *ᵥ x) + c) :=
    ha.comp (Continuous.measurable (by fun_prop))
  have onCube : mean (latM B) a = ∫ x, a (WithLp.toLp 2 (B *ᵥ x) + c) ∂cube n := by
    rw [mean, ← (isFullRankLattice_latM hB.ne_zero).integral_shift ha per c, ← hb,
      integral_unif_eq_cube b (ha.fun_comp (by fun_prop)) fun y hy x => ?_]
    · simp only [coords]
    · rw [add_right_comm, per y (hb ▸ hy)]
  have cell (y : Grid p n) : ∫ z, a z ∂cellLaw B p y =
      ∫ x, a (WithLp.toLp 2 (B *ᵥ x) + c) ∂(cube n).map fun u i => (((y i).val : ℝ) + u i) / (2 ^ p : ℕ) := by
    rw [integral_cellLaw ha, integral_map (Continuous.aemeasurable (by fun_prop)) shifted.aestronglyMeasurable]
    congr 1 with u
    rw [← WithLp.toLp_add, ← mulVec_add]
    congr 3 with i
    push_cast [Pi.add_apply]
    ring
  rw [onCube, sum_map_cube (N := 2 ^ p), integral_smul_measure,
    integral_finsetSum_measure fun _ _ => .of_bound shifted.aestronglyMeasurable C (.of_forall fun _ => le _)]
  simp [cell, div_eq_inv_mul]

/-- A factor that is constant on the cells. -/
private theorem integral_mul_unif (φ : Grid p n → ℝ) (ha : Measurable a) (per : Periodic (latM B) a) {C : ℝ}
    (le : ∀ z, |a z| ≤ C) : ∫ z, φ (roundP p (B⁻¹ *ᵥ z.ofLp)) * a z ∂unif (latM B) =
      (∑ y, φ y * ∫ z, a z ∂cellLaw B p y) / (2 ^ p) ^ n := by
  have rounded : Measurable fun z : Vec (Fin n) => φ (roundP p (B⁻¹ *ᵥ z.ofLp)) :=
    (measurable_of_countable φ).comp measurable_roundP_inv
  have bound (z : Vec (Fin n)) : |φ (roundP p (B⁻¹ *ᵥ z.ofLp)) * a z| ≤ (∑ y, |φ y|) * C := by
    grw [abs_mul, le, Finset.single_le_sum (f := fun y => |φ y|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)]
    exact (abs_nonneg _).trans (le z)
  rw [← mean, ← mean_eq_sum (p := p) hB (rounded.fun_mul ha) (fun y hy z => ?_) bound]
  · congr 2 with y
    rw [← integral_const_mul]
    exact integral_congr_ae ((ae_roundP_eq hB y).mono fun z hz => by simp only [hz])
  · exact congrArg₂ (φ · * ·) (periodic_roundP hB y hy z) (per y hy z)

variable (ha : IsAcceptOn (latM B) a)
include ha

/-- If `P` is uniform modulo `L`, then so is `P̂`. -/
theorem mean_cellLaw : (∑ y, ∫ z, a z ∂cellLaw B p y) / (2 ^ p) ^ n = mean (latM B) a :=
  mean_eq_sum hB ha.measurable ha.per ha.abs_le

variable (hτ : 0 < τ)
include hτ

/-- P03 Appendix B.2: if `P ∼ ν_τ`, the density of `P̂` modulo `L` at a point `z` is the mean over the cell of `z` of
the density `wrapped L τ` of `P` modulo `L`. -/
theorem integral_cellLaw_eq_density :
    ∫ P, ∫ z, a z ∂cellLaw B p (roundP p (B⁻¹ *ᵥ P.ofLp)) ∂gaussianMeasure (Vec (Fin n)) τ =
      ∫ z, (∫ w, wrapped (latM B) τ w ∂cellLaw B p (roundP p (B⁻¹ *ᵥ z.ofLp))) * a z ∂unif (latM B) := by
  have spans := isFullRankLattice_latM hB.ne_zero
  have rounded : Measurable fun P : Vec (Fin n) => ∫ z, a z ∂cellLaw B p (roundP p (B⁻¹ *ᵥ P.ofLp)) :=
    (measurable_of_countable fun y => ∫ z, a z ∂cellLaw B p y).comp measurable_roundP_inv
  rw [spans.integral_unfold hτ rounded fun y hy z => by simp only [show _ = roundP p _ from periodic_roundP hB y hy z],
    integral_mul_unif hB (fun y => ∫ z, a z ∂cellLaw B p y) (spans.continuous_wrapped hτ).measurable periodic_wrapped
      fun z => (abs_of_pos (spans.wrapped_pos hτ z)).trans_le (spans.wrapped_le hτ z),
    integral_mul_unif hB (fun y => ∫ w, wrapped (latM B) τ w ∂cellLaw B p y) ha.measurable ha.per ha.abs_le]
  simp only [mul_comm]

omit ha in
/-- `ν_τ` and its translate by `y` are within statistical distance `‖y‖/τ`; so are their images modulo `L`. -/
private theorem lintegral_wrapped_tsub_le (y : Vec (Fin n)) :
    ∫⁻ z, .ofReal (wrapped (latM B) τ (y + z)) - .ofReal (wrapped (latM B) τ z) ∂unif (latM B) ≤ .ofReal (‖y‖ / τ) := by
  have spans := isFullRankLattice_latM hB.ne_zero
  have := spans.isProbabilityMeasure_unif
  set f := wrapped (latM B) τ
  have hf : Continuous f := spans.continuous_wrapped hτ
  have per : Periodic (latM B) f := periodic_wrapped
  have bound (z) : ‖f z‖ ≤ gaussianMass τ⁻¹ (Euclid.dual (latM B) : Set (Vec (Fin n))) :=
    (abs_of_pos (spans.wrapped_pos hτ z)).trans_le (spans.wrapped_le hτ z)
  let T := {z | f z ≤ f (y + z)}
  have hT : IsAcceptOn (latM B) (T.indicator 1) := isAcceptOn_indicator (measurableSet_le (by fun_prop) (by fun_prop))
    fun x hx z => by simp only [T, Set.mem_ofPred_eq, ← add_assoc, per x hx]
  have integrable (x) : Integrable (fun z => T.indicator 1 z * f (x + z)) (unif (latM B)) :=
    .of_bound (hT.measurable.mul (by fun_prop)).aestronglyMeasurable _ (.of_forall fun z => by
      grw [norm_mul, bound, Real.norm_eq_abs, hT.abs_le, one_mul])
  have moved : ∫ z, T.indicator 1 z ∂(gaussianMeasure _ τ).map (-y + ·) =
      ∫ z, T.indicator 1 z * f (y + z) ∂unif (latM B) := by
    have shifted : Measurable fun z => T.indicator (1 : Vec (Fin n) → ℝ) (-y + z) := hT.measurable.comp (by fun_prop)
    have per' : Periodic (latM B) fun z => T.indicator (1 : Vec (Fin n) → ℝ) (-y + z) := fun x hx z => by
      simp only [← add_assoc, hT.per x hx]
    rw [integral_map (by fun_prop) hT.measurable.aestronglyMeasurable, spans.integral_unfold hτ shifted per',
      ← spans.integral_shift (shifted.fun_mul hf.measurable) (fun x hx z => by simp only [per' x hx z, per x hx]) y]
    simp only [add_comm _ y, neg_add_cancel_left]
  have distance : ((gaussianMeasure (Vec (Fin n)) τ).map (-y + ·)).totalVariation (gaussianMeasure _ τ) ≤ ‖y‖ / τ := by
    simpa using tv_gaussianMeasure_shift_le hτ (-y) 0
  have difference := (le_abs_self _).trans ((hT.toIsAcceptanceFunction.abs_integral_sub_le_tv ..).trans distance)
  rw [moved, spans.integral_unfold hτ hT.measurable hT.per, ← integral_sub (integrable y) (by simpa using integrable 0)]
    at difference
  refine le_trans (lintegral_mono fun z => ?_) ((ofReal_integral_eq_lintegral_ofReal
    ((integrable y).sub (by simpa using integrable 0)) (.of_forall fun z => ?_)).ge.trans
      (ENNReal.ofReal_le_ofReal difference))
  · by_cases hz : z ∈ T
    · simp [hz, f, ENNReal.ofReal_sub _ (spans.wrapped_pos hτ z).le]
    · simp [hz, tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (le_of_not_ge hz))]
  · by_cases hz : z ∈ T
    · simpa [hz] using show f z ≤ f (y + z) from hz
    · simp [hz]

/-- The mean of the density over the cell of `z` is compared with the density at `z`. -/
private theorem integral_cellLaw_le :
    ∫ P, ∫ z, a z ∂cellLaw B p (roundP p (B⁻¹ *ᵥ P.ofLp)) ∂gaussianMeasure (Vec (Fin n)) τ ≤
      ∫ P, a P ∂gaussianMeasure (Vec (Fin n)) τ +
        2 ^ n * (2⁻¹ ^ p * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖) / τ := by
  obtain ⟨E, hE, hE'⟩ := exists_coords hB p
  have spans := isFullRankLattice_latM hB.ne_zero
  have := spans.isProbabilityMeasure_unif
  rw [integral_cellLaw_eq_density hB ha hτ, spans.integral_unfold hτ ha.measurable ha.per]
  set ϵ := 2⁻¹ ^ p * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖
  set f := wrapped (latM B) τ
  have hf : Continuous f := spans.continuous_wrapped hτ
  have pos (z) : 0 ≤ f z := (spans.wrapped_pos hτ z).le
  have bound (z) : ‖f z‖ ≤ gaussianMass τ⁻¹ (Euclid.dual (latM B) : Set (Vec (Fin n))) :=
    (abs_of_nonneg (pos z)).trans_le (spans.wrapped_le hτ z)
  let g (v : Fin n → ℝ) := ENNReal.ofReal (f (E.symm v))
  have hg : Measurable g := by fun_prop
  have cell (z) : .ofReal (∫ w, f w ∂cellLaw B p (roundP p (B⁻¹ *ᵥ z.ofLp))) = ∫⁻ v, g v ∂cellOf (E z) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (.of_bound (by fun_prop) _ (.of_forall fun _ => bound _))
      (.of_forall fun _ => pos _), cellOf, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
      integral_cellLaw_roundP hf.measurable periodic_wrapped]
    simp only [hE', hE, Pi.smul_apply, smul_eq_mul]
  have near (d) (hd : d ∈ box n) : ‖E.symm d‖ ≤ ϵ := norm_le_of_mem_box hE' hd
  have rounded : Measurable fun z : Vec (Fin n) => ∫ w, f w ∂cellLaw B p (roundP p (B⁻¹ *ᵥ z.ofLp)) :=
    (measurable_of_countable fun y => ∫ w, f w ∂cellLaw B p y).comp measurable_roundP_inv
  have integrable : Integrable (fun z => a z * f z) (unif (latM B)) :=
    .of_bound (ha.measurable.mul hf.measurable).aestronglyMeasurable _ (.of_forall fun z => by
      grw [norm_mul, bound, Real.norm_eq_abs, ha.abs_le, one_mul])
  have nonneg : 0 ≤ᵐ[unif (latM B)] fun z => a z * f z := .of_forall fun z => mul_nonneg (ha.nonneg z) (pos z)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => mul_nonneg (integral_nonneg pos) (ha.nonneg z))
    (rounded.fun_mul ha.measurable).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (integral_nonneg_of_ae nonneg) (by positivity)) ?_
  calc _ ≤ ∫⁻ z, (.ofReal (a z * f z) + ∫⁻ d in box n, g (d + E z) - g (E z)) ∂unif (latM B) := by
        refine lintegral_mono fun z => ?_
        have le_one : ENNReal.ofReal (a z) ≤ 1 := ENNReal.ofReal_le_one.2 (ha.le_one z)
        dsimp only
        grw [ENNReal.ofReal_mul (integral_nonneg pos), cell, lintegral_cellOf_le hg, add_mul,
          mul_le_of_le_one_right' le_one (a := ∫⁻ d in _, _), ENNReal.ofReal_mul (ha.nonneg z), mul_comm]
        simp [g]
    _ = .ofReal (∫ z, a z * f z ∂unif (latM B)) + ∫⁻ d in box n, ∫⁻ z, g (d + E z) - g (E z) ∂unif (latM B) := by
        rw [lintegral_add_left (ha.measurable.fun_mul hf.measurable).ennreal_ofReal,
          ofReal_integral_eq_lintegral_ofReal integrable nonneg, lintegral_lintegral_swap (by fun_prop)]
    _ ≤ .ofReal (∫ z, a z * f z ∂unif (latM B)) + ∫⁻ _ in box n, .ofReal (ϵ / τ) := by
        gcongr 1
        refine setLIntegral_mono' measurableSet_box fun d hd => ?_
        simp only [g, map_add, E.symm_apply_apply]
        exact (lintegral_wrapped_tsub_le hB hτ _).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact near d hd))
    _ = _ := by
        rw [setLIntegral_const, box, volume_pi_pi, ENNReal.ofReal_add (integral_nonneg_of_ae nonneg) (by positivity),
          mul_div_assoc (2 ^ n), ENNReal.ofReal_mul (p := 2 ^ n) (by positivity), mul_comm (ENNReal.ofReal (ϵ / τ))]
        norm_num [ENNReal.ofReal_pow]

/-- P03 Appendix B.2: if `P ∼ ν_τ`, the distributions of `P̂` and of `P` modulo `L` are within `2^n ϵ/τ`. -/
theorem abs_integral_cellLaw_sub_le :
    |∫ P, ∫ z, a z ∂cellLaw B p (roundP p (B⁻¹ *ᵥ P.ofLp)) ∂gaussianMeasure (Vec (Fin n)) τ -
      ∫ P, a P ∂gaussianMeasure (Vec (Fin n)) τ| ≤
      2 ^ n * (2⁻¹ ^ p * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖) / τ := by
  have rest : IsAcceptOn (latM B) fun z => 1 - a z :=
    ⟨ha.toIsAcceptanceFunction.one_sub, fun y hy z => by rw [ha.per y hy]⟩
  have rounded : IsAcceptanceFunction fun P : Vec (Fin n) => ∫ z, a z ∂cellLaw B p (roundP p (B⁻¹ *ᵥ P.ofLp)) :=
    ⟨(measurable_of_countable fun y => ∫ z, a z ∂cellLaw B p y).comp measurable_roundP_inv,
      fun _ => (ha.integral_mem _).1, fun _ => (ha.integral_mem _).2⟩
  have upper := integral_cellLaw_le (p := p) hB ha hτ
  have lower := integral_cellLaw_le (p := p) hB rest hτ
  simp only [integral_sub (integrable_const _) ha.integrable, integral_sub (integrable_const _) rounded.integrable,
    integral_const, probReal_univ, one_smul] at lower
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A distinguisher whose acceptance probabilities are within `e` of the means of `a` over the cells. -/
theorem abs_gridAdv_sub_le {e : ℝ} {acc : Grid p n → ℝ} (h : ∀ y, |acc y - ∫ z, a z ∂cellLaw B p y| ≤ e) :
    |gridAdv B p acc τ - adv (latM B) a τ| ≤
      2 ^ n * (2⁻¹ ^ p * ∑ j, ‖(WithLp.toLp 2 (B.col j) : Vec (Fin n))‖) / τ + 2 * e := by
  refine (abs_sub_le _ (gridAdv B p (fun y => ∫ z, a z ∂cellLaw B p y) τ) _).trans
    ((add_le_add (abs_gridAdv_sub_gridAdv_le h) ?_).trans_eq (add_comm ..))
  rw [gridAdv, mean_cellLaw hB ha]
  exact (abs_abs_sub_abs_le ..).trans
    ((congrArg abs (sub_sub_sub_cancel_right ..)).trans_le (abs_integral_cellLaw_sub_le hB ha hτ))

end QL.P03
