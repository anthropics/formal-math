/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Smoothing.Smooth
import QL.Gauss.Form.Hyperplane
import QL.Lattice.Gauss.Law.Basic
import QL.LinAlg.Matrix.Inverse

/-! # Discrete Gaussians and proper subspaces -/

public section

namespace QL

open Euclid Module Real Submodule Set
open scoped InnerProductSpace Matrix

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}
  {s a ε : ℝ} {c p : F}

private theorem exists_pr_subspace_eq {ι : Type} [Fintype ι] [DecidableEq ι] {b : ι → F} (hb : IsBasis b L)
    (hs : 0 < s) {V : Submodule ℝ F} (hV : ¬ linearSpan L ≤ V) :
    ∃ V' : Submodule ℝ (ι → ℝ), V' ≠ ⊤ ∧
      (latticeGaussian L s 0).prob {y | (y : F) ∈ V} =
      (formLaw (gramWidth b s) 0).prob {z | (fun i => (z i : ℝ)) ∈ V'} := by
  refine ⟨V.comap (Fintype.linearCombination ℝ b), fun e => hV fun y hy => ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hb.exists_coords hy
    simpa [Fintype.linearCombination_apply] using e.ge (Submodule.mem_top (x := t))
  · simpa [Fintype.linearCombination_apply] using hb.pr_latticeGaussian hs 0 (· ∈ V)

/-- PAPER. P01 Lemma A.6 (b), without coordinates: `formLaw_subspace_le`. -/
theorem latticeLaw_subspace_le (h : IsDiscreteLattice L) (hs : 0 < s) {V : Submodule ℝ F}
    (hV : ¬ linearSpan L ≤ V) :
    (latticeGaussian L s 0).prob {y | (y : F) ∈ V} ≤ 1 / 2 * gaussianMass (2 / s) (dual L : Set F) := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨V', hV', e⟩ := exists_pr_subspace_eq hb hs hV
  rw [e, ← inv_div s, hb.gaussianMass_dual_eq_formMass (half_pos hs)]
  refine (formLaw_subspace_le (hb.posDef_gramWidth hs) hV').trans_eq ?_
  rw [Matrix.inv_smul_of_ne (by positivity), Matrix.inv_smul_of_ne (by positivity), smul_smul, inv_inv, inv_inv]
  congr 3
  ring

/-- `formLaw_subspace_le_of_dual`; `l` is a lower bound for `λ₁(M*)`. -/
theorem latticeGaussian_subspace_le_of_dual (h : IsDiscreteLattice L) (hs : 0 < s) {l : ℝ}
    (hl : ∀ y ∈ dual L, y ≠ 0 → l ≤ ‖y‖) (hls : √(latticeRank L) + 5 ≤ √(2 * π) * s * l) {V : Submodule ℝ F}
    (hV : ¬ linearSpan L ≤ V) : (latticeGaussian L s 0).prob {y | (y : F) ∈ V} ≤ 3 / 4 := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨V', hV', e⟩ := exists_pr_subspace_eq hb hs hV
  obtain ⟨d, hd, -⟩ := hb.exists_dual_coords hs
  have hS := hb.posDef_gramWidth hs
  have h0 : 0 ≤ l := nonneg_of_mul_nonneg_right (le_trans (by positivity) hls) (by positivity)
  rw [e]
  refine formLaw_subspace_le_of_dual hS (l := s * l) (fun w hw => ?_) (by rwa [Fintype.card_fin, ← mul_assoc]) hV'
  have hq := (posDef_iff_quad.1 hS.inv).2 (fun i => (w i : ℝ)) fun e => hw (funext fun i => by simpa using congrFun e i)
  rw [← hd] at hq ⊢
  rw [inv_pow, div_inv_eq_mul, mul_pow, mul_comm]
  gcongr
  exact hl _ (d w).2 fun e => by simp [e] at hq

/-- The mass of an affine hyperplane: `tsum_hyperplane_form_le_smul` in a basis of `L`, for the factor `a`. -/
theorem tsum_hyperplane_le (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) (hp : p ∈ linearSpan L)
    (p0 : p ≠ 0) (ha : 1 ≤ a) (t : ℝ) :
    ∑' y : L, {x | ⟪x, p⟫_ℝ = t}.indicator (gaussianWeight s) (y + c) ≤
      (1 + flatness L (s / a)) / a * (s ^ latticeRank L / covolume L) := by
  have a0 : 0 < a := one_pos.trans_le ha
  obtain ⟨b, hb⟩ := exists_isBasis h
  obtain ⟨u, hu⟩ := hb.exists_coords (neg_mem hc)
  obtain rfl : c = -∑ i, u i • b i := by rw [hu, neg_neg]
  have w0 : (fun i => ⟪p, b i⟫_ℝ) ≠ 0 := fun e => p0 <| by
    obtain ⟨v, hv⟩ := hb.exists_coords hp
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← congrArg (inner ℝ p) hv, inner_sum_smul, e, zero_dotProduct]
  have mass := tsum_hyperplane_form_le_smul (hb.posDef_gramWidth hs) w0 (one_le_pow₀ (n := 2) ha) u t
  rw [hb.inv_sqrt_det hs, sqrt_sq a0.le, ← Matrix.inv_smul_of_ne (by positivity), smul_smul, ← div_eq_mul_inv,
    ← div_pow, ← inv_div s, inv_pow, ← hb.gaussianMass_dual_eq_formMass (div_pos hs a0)] at mass
  rw [flatness_eq_sub_one h (div_pos hs a0), add_sub_cancel, ← hb.point.toEquiv.tsum_eq]
  refine le_of_eq_of_le ?_ (mass.trans_eq (by ring))
  rw [gaussianSum, tsum_subtype _ fun z : _ → ℤ => exp (-π * quad _ fun i => z i - u i)]
  refine tsum_congr fun z => ?_
  simp only [indicator, mem_ofPred_eq, LinearEquiv.coe_toEquiv, ← hb.normSq_point, ← inner_sum_smul, ← hb.point_sub,
    ← sub_eq_add_neg, real_inner_comm p, gaussianWeight]

/-- An affine subspace that does not contain the span of `L` has small mass. -/
theorem tsum_affine_le (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) (ha : 1 ≤ a) {V : Submodule ℝ F}
    (hV : ¬linearSpan L ≤ V) (x : F) :
    ∑' y : L, {y | y - x ∈ V}.indicator (gaussianWeight s) (y + c) ≤
      (1 + flatness L (s / a)) / a * (s ^ latticeRank L / covolume L) := by
  obtain ⟨q, hq, h0⟩ := exists_normal hV
  by_cases hx : ∃ y : L, y + c - x ∈ V
  · obtain ⟨y₀, hy₀⟩ := hx
    refine le_trans ((summable_indicator_gaussianWeight h hs c _).tsum_le_tsum (fun y => ?_)
      (summable_indicator_gaussianWeight h hs c _))
      (tsum_hyperplane_le h hs hc hq.2 h0 ha ⟪y₀ + c, q⟫_ℝ)
    refine indicator_apply_le' (fun hy => (indicator_of_mem ?_ _).ge) fun _ =>
        indicator_nonneg (fun _ _ => (gaussianWeight_pos ..).le) _
    rw [mem_ofPred_eq, ← sub_eq_zero, ← inner_sub_left]
    refine inner_right_of_mem_orthogonal (K := V ⊓ linearSpan L) ⟨by simpa using sub_mem hy hy₀, ?_⟩ hq.1
    simpa using sub_mem (subset_span y.2 : (y : F) ∈ linearSpan L) (subset_span y₀.2)
  · rw [tsum_congr fun y : L => indicator_of_notMem (s := {y | y - x ∈ V}) (not_exists.1 hx y) _, tsum_zero]
    positivity

theorem pr_cosetLaw_affine_le (h : IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) (ha : 1 ≤ a)
    (le : flatness L (s / a) ≤ ε) (h1 : ε < 1) {V : Submodule ℝ F} (hV : ¬linearSpan L ≤ V) (x : F) :
    (cosetLaw L s c).prob {y | y - x ∈ V} ≤ (1 + ε) / (1 - ε) / a := by
  have a0 : 0 < a := one_pos.trans_le ha
  have low := (rhoCoset_mem_Icc h hs ((flatness_anti h (div_pos hs a0) (div_le_self hs.le ha)).trans le) hc).1
  have hD : 0 < s ^ latticeRank L / covolume L := div_pos (pow_pos hs _) h.covol_pos
  have h0 := (flatness_nonneg ..).trans le
  rw [pr_cosetLaw h hs]
  calc _ ≤ (1 + ε) / a * (s ^ latticeRank L / covolume L) /
    ((1 - ε) * (s ^ latticeRank L / covolume L)) :=
        div_le_div₀ (by positivity) ((tsum_affine_le h hs hc ha hV x).trans (by gcongr)) (by positivity) low
    _ = _ := by rw [mul_div_mul_right _ _ hD.ne', div_right_comm]

/-- A centered sample lies in a proper subspace with probability at most `(1 + ε) / a`, if `s ≥ a η_ε`. -/
theorem pr_cosetLaw_subspace_le (h : IsDiscreteLattice L) (hs : 0 < s) (ha : 1 ≤ a) {V : Submodule ℝ F}
    (hV : ¬linearSpan L ≤ V) :
    (cosetLaw L s 0).prob V ≤ (1 + flatness L (s / a)) / a := by
  rw [pr_cosetLaw h hs, div_le_iff₀ (rhoCoset_pos h hs 0), rhoCoset_zero]
  refine le_trans (by simpa using tsum_affine_le h hs (zero_mem _) ha hV 0) ?_
  exact mul_le_mul_of_nonneg_left (pow_div_covol_le_gaussianMass h hs) (by positivity)

/-- PAPER. [Reg09, Lemma 3.15]: a
sample of width at least `√2 η_ε`, `ε ≤ 1/10`, lies outside a proper subspace with probability at least `1/10`. -/
theorem outside_subspace (h : IsDiscreteLattice L) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hs : √2 * smoothingParameter ε L ≤ s) {V : Submodule ℝ F} (hV : ¬linearSpan L ≤ V) :
    1 / 10 ≤ (latticeGaussian L s 0).prob {y | (y : F) ∉ V} := by
  have hη := eta_pos h (fun e => hV (by simp [e, linearSpan])) hε
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have smooth := (flatness_le_iff h (s := s / √2) (by positivity) hε).2 ((le_div_iff₀' (by positivity)).2 hs)
  have root : (1.4 : ℝ) ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  have inside := (pr_cosetLaw_subspace_le h s0 (a := √2) (by linarith) hV).trans
    ((div_le_iff₀ (by positivity)).2 (show _ ≤ 0.9 * √2 by linarith))
  rw [cosetLaw_zero, PMF.pr_map] at inside
  rw [show {y : L | (y : F) ∉ V} = (Subtype.val ⁻¹' V)ᶜ from rfl, PMF.pr_compl]
  linarith

/-- PAPER. P02 Lemma 5.3 (c). -/
theorem pr_cosetLaw_affineSubspace_le (h : IsDiscreteLattice L) (he : gaussianMass √2 ((dual L : Set F) \ {0}) ≤ 0.009)
    (hc : c ∈ linearSpan L) {X : AffineSubspace ℝ F} (lt : X < (linearSpan L).toAffineSubspace) :
    (cosetLaw L 1 c).prob X ≤ 0.72 := by
  rcases X.eq_bot_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [AffineSubspace.bot_coe, PMF.pr_empty]
    norm_num
  have lt' := AffineSubspace.direction_lt_of_nonempty lt ⟨x₀, hx₀⟩
  rw [toAffineSubspace_direction] at lt'
  have root : 1.4142 ≤ √2 := le_sqrt_of_sq_le (by norm_num)
  refine (PMF.pr_mono _ fun x hx => X.vsub_mem_direction hx hx₀).trans ((pr_cosetLaw_affine_le h one_pos hc (a := √2)
    (ε := 0.009) (by linarith) (by rwa [flatness_eq, one_div, inv_inv]) (by norm_num) lt'.not_ge x₀).trans ?_)
  rw [div_le_iff₀ (by positivity)]
  linarith

end QL
