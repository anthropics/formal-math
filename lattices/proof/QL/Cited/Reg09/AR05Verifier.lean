/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Basic
public import QLStatement.Cited.Text.LWE.Reg09Gap
import QL.Cited.AR05.Net
import QL.Prob.Tail.Hoeffding
import QL.Lattice.Euclid.Short.Minima
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Lattice.Gauss.Tail.Quadratic

/-! # AR05, Section 6: the verifier

The verifier for "the target is far from the lattice", for lattice and target scaled by `1/(100 d)`: soundness,
completeness for Gaussian samples of the dual lattice, and the error for `256 n⁴` samples. -/

public section

namespace QL.AR05

open Common Reg09 Real Euclid
open Matrix hiding one_div_pow
open scoped RealInnerProductSpace

variable {n N : ℕ} {B : RatMatrix n n} {t : RatVector n} {d : ℚ} {W : List (RatVector n)}

/-- The three tests of `verifier` are passed (`party_verifier`). -/
@[expose] def Accepts (B : RatMatrix n n) (t : RatVector n) (d : ℚ) (W : List (RatVector n)) : Prop :=
  sumCos t W < W.length / 2 ∧ (∀ w ∈ W, toSpace w ∈ latticeOf (dualB B)) ∧
    ((3 * W.length : ℚ) • (1 : RatMatrix n n) - (100 * d) ^ 2 • outer W).PosSemidef

private theorem dotProduct_outer_mulVec (x : RatVector n) : x ⬝ᵥ outer W *ᵥ x = (W.map fun w => (x ⬝ᵥ w) ^ 2).sum := by
  unfold outer
  induction W with
  | nil => simp
  | cons w W ih => simp [add_mulVec, ih, vecMulVec_mulVec, sq, dotProduct_comm w]

private theorem isHermitian_outer : (outer W).IsHermitian := by
  unfold outer
  induction W with
  | nil => simp
  | cons w W ih =>
    refine IsHermitian.add ?_ ih
    ext
    simp [vecMulVec_apply, mul_comm]

/-- The third test bounds `∑ ⟨x, w⟩²`. -/
private theorem posSemidef_iff : ((3 * W.length : ℚ) • (1 : RatMatrix n n) - (100 * d) ^ 2 • outer W).PosSemidef ↔
    ∀ x : RatVector n, (100 * d) ^ 2 * (W.map fun w => (x ⬝ᵥ w) ^ 2).sum ≤ 3 * W.length * (x ⬝ᵥ x) := by
  have hermitian : ((3 * W.length : ℚ) • (1 : RatMatrix n n) - (100 * d) ^ 2 • outer W).IsHermitian :=
    (isHermitian_one.smul (.all _)).sub (isHermitian_outer.smul (.all _))
  rw [posSemidef_iff_dotProduct_mulVec, and_iff_right hermitian]
  simp [sub_mulVec, smul_mulVec, dotProduct_outer_mulVec]

private theorem abs_sumCos_sub_le (t : RatVector n) (W : List (RatVector n)) :
    |sumCos t W - (W.map fun w => cos (2 * π * (t ⬝ᵥ w : ℚ))).sum| ≤ W.length / 32 := by
  unfold sumCos
  induction W with
  | nil => simp
  | cons w W ih =>
    have head := abs_le.1 (cosTurn_spec (t ⬝ᵥ w) 5)
    simp only [List.map_cons, List.sum_cons, List.length_cons, abs_le] at ih ⊢
    push_cast at *
    constructor <;> linarith

/-! ## Soundness -/

/-- For `w` in the dual lattice the cosine is periodic in `t`, and `cos x ≥ 1 - x²/2`. -/
private theorem le_cos (h : HasIndependentColumns B) (z : Fin n → ℤ) {w : RatVector n}
    (hw : toSpace w ∈ latticeOf (dualB B)) :
    1 - 2 * π ^ 2 * (((point B z - t) ⬝ᵥ w) ^ 2 : ℚ) ≤ cos (2 * π * (t ⬝ᵥ w : ℚ)) := by
  have split : t ⬝ᵥ w = (latCoef (dualB B) w ⬝ᵥ z : ℤ) - (point B z - t) ⬝ᵥ w := by
    rw [← point_dotProduct_point h, point_latCoef (isBasis_dualB h) hw, sub_dotProduct, dotProduct_comm w]
    ring
  calc 1 - 2 * π ^ 2 * (((point B z - t) ⬝ᵥ w) ^ 2 : ℚ)
      = 1 - (2 * π * ((point B z - t) ⬝ᵥ w : ℚ)) ^ 2 / 2 := by
        push_cast
        ring
    _ ≤ cos (2 * π * ((point B z - t) ⬝ᵥ w : ℚ)) := one_sub_sq_div_two_le_cos
    _ = cos ((latCoef (dualB B) w ⬝ᵥ z : ℤ) * (2 * π) - 2 * π * ((point B z - t) ⬝ᵥ w : ℚ)) :=
        (cos_int_mul_two_pi_sub ..).symm
    _ = cos (2 * π * (t ⬝ᵥ w : ℚ)) := by
        rw [split, Rat.cast_sub, Rat.cast_intCast, mul_sub (2 * π), mul_comm (2 * π) (Int.cast _)]

private theorem le_sum_cos (h : HasIndependentColumns B) (z : Fin n → ℤ)
    (dual : ∀ w ∈ W, toSpace w ∈ latticeOf (dualB B)) :
    W.length - 2 * π ^ 2 * (W.map fun w => ((point B z - t) ⬝ᵥ w) ^ 2).sum ≤
      (W.map fun w => cos (2 * π * (t ⬝ᵥ w : ℚ))).sum := by
  induction W with
  | nil => simp
  | cons w W ih =>
    have head := le_cos (t := t) h z (dual w (by simp))
    have tail := ih fun w hw => dual w (by simp [hw])
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.cast_add, Nat.cast_succ]
    linarith

/-- AR05 Section 6.1, soundness. -/
theorem not_accepts (h : HasIndependentColumns B) (hd : 0 < d)
    (le : Metric.infDist (toSpace t) (latticeOf B) ≤ d) :
    ¬Accepts B t d W := by
  rintro ⟨sum_lt, dual, spread⟩
  obtain ⟨y, hy, closest⟩ := exists_closest (isLat_latP B) (toSpace t)
  obtain ⟨z, rfl⟩ := mem_latP_iff.1 hy
  have hd : (0 : ℝ) < d := mod_cast hd
  set Q : ℚ := (W.map fun w => ((point B z - t) ⬝ᵥ w) ^ 2).sum
  have near : ((point B z - t) ⬝ᵥ (point B z - t) : ℚ) ≤ (d : ℝ) ^ 2 := by
    rw [← norm_pt_two_sq, map_sub toSpace]
    exact pow_le_pow_left₀ (norm_nonneg _) (closest.trans_le le) 2
  have scaled_le : 10000 * (Q : ℝ) * d ^ 2 ≤ 3 * W.length * (d : ℝ) ^ 2 :=
    calc 10000 * (Q : ℝ) * d ^ 2 = (100 * d : ℝ) ^ 2 * Q := by ring
      _ ≤ (3 * W.length : ℝ) * ((point B z - t) ⬝ᵥ (point B z - t) : ℚ) :=
          mod_cast posSemidef_iff.1 spread (point B z - t)
      _ ≤ 3 * W.length * (d : ℝ) ^ 2 := by gcongr
  have squares_le : (Q : ℝ) ≤ 3 * W.length / 10000 := by linarith [le_of_mul_le_mul_right scaled_le (pow_pos hd 2)]
  have loss_le : π ^ 2 * Q ≤ 4 ^ 2 * (3 * W.length / 10000) :=
    calc π ^ 2 * Q ≤ π ^ 2 * (3 * W.length / 10000 : ℝ) := by gcongr
      _ ≤ 4 ^ 2 * (3 * W.length / 10000 : ℝ) := by
          gcongr
          exact pi_le_four
  have cos_large : W.length - 2 * π ^ 2 * Q ≤ (W.map fun w => cos (2 * π * (t ⬝ᵥ w : ℚ))).sum := le_sum_cos h z dual
  have cos_small : (sumCos t W : ℝ) < W.length / 2 := by simpa using (Rat.cast_lt (K := ℝ)).2 sum_lt
  linarith [(abs_le.1 (abs_sumCos_sub_le t W)).1, W.length.cast_nonneg (α := ℝ)]

/-! ## Completeness -/

/-- The probability that `N` samples are rejected. -/
@[expose] noncomputable def err (n N : ℕ) : ℝ := exp (-N / 128) + (2 * exp (-N / n ^ 2) * ⌈4 * √n * n⌉₊ ^ n + N / 4 ^ n)

section
variable {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {s : ℝ} {c : EuclideanSpace ℝ (Fin n)}

/-- AR05 Claim 4.1: `f` is an expectation. -/
theorem ex_cos (h : Euclid.IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) :
    ((latticeGaussian (Euclid.dual L) s⁻¹ 0).expectation fun w => cos (2 * π * ⟪(w : EuclideanSpace ℝ (Fin n)), c⟫)) =
      rhoCoset s L c / gaussianMass s (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [QL.rhoCoset_eq_cos h hs hc, gaussianMass_eq_dual h hs, mul_div_mul_left _ _ (by positivity), ← tsum_div_const]
  refine tsum_congr fun w => ?_
  rw [latticeGaussian_real h.isLat_dual (inv_pos.2 hs), sub_zero, neg_zero, rhoCoset_zero, div_mul_eq_mul_div]

/-- AR05 Lemma 3.1 at the distance `√n s` from the point `c`; `latticeGaussian_norm_tail` gives the rate `9/8`. -/
theorem rhoCoset_div_le (h : Euclid.IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L)
    (rk : latticeRank L = n) (le : √n * s ≤ Metric.infDist c L) :
    rhoCoset s L c / gaussianMass s (L : Set (EuclideanSpace ℝ (Fin n))) ≤ exp (-(9 / 8 * n)) := by
  have root : √(2 * (9 / 8 * n)) = 3 / 2 * √n := by
    rw [show 2 * (9 / 8 * n : ℝ) = (3 / 2) ^ 2 * n by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
  have far (y : L) : s ^ 2 / (2 * π) * (√n + √(2 * (9 / 8 * n))) ^ 2 ≤ ‖(y : EuclideanSpace ℝ (Fin n)) - -c‖ ^ 2 :=
    calc _ = 25 / (8 * π) * (√n * s) ^ 2 := by
          rw [root]
          field_simp
          ring
      _ ≤ 1 * (√n * s) ^ 2 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith [pi_gt_d2]
      _ ≤ 1 * ‖(y : EuclideanSpace ℝ (Fin n)) - -c‖ ^ 2 := by
          gcongr
          exact (le.trans_eq (distanceTo_neg L c).symm).trans (distanceTo_le y.2 _)
      _ = _ := one_mul _
  have tail := latticeGaussian_norm_tail h hs (neg_mem hc) (x := 9 / 8 * n) (by positivity)
  rw [rk, neg_neg, Set.eq_univ_of_forall (s := {y : L | _}) fun y => by exact far y, PMF.pr_univ, div_mul_eq_mul_div,
    one_le_div (rhoCoset_pos h hs c)] at tail
  rwa [div_le_iff₀' (rhoCoset_zero s L ▸ rhoCoset_pos h hs 0)]

private theorem exp_neg_le_third (hn : 1 ≤ n) : exp (-(9 / 8 * n)) ≤ 1 / 3 := by
  have hn : (1 : ℝ) ≤ n := mod_cast hn
  have three_le : 3 ≤ exp (9 / 8 * n) :=
    calc (3 : ℝ) ≤ 2.7182818283 * (1 / 8 + 1) := by norm_num
      _ ≤ exp 1 * exp (1 / 8) := by
          gcongr
          exacts [exp_one_gt_d9.le, add_one_le_exp _]
      _ ≤ exp (9 / 8 * n) := by
          rw [← exp_add]
          gcongr
          linarith
  rw [exp_neg, ← one_div]
  gcongr

/-- AR05 Claim 6.1, with Lemma 1.3 for one point. -/
theorem pr_le_sum_cos_le (h : Euclid.IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L)
    (rk : latticeRank L = n) (hn : 1 ≤ n) (le : √n * s ≤ Metric.infDist c L) :
    ((latticeGaussian (Euclid.dual L) s⁻¹ 0).samples N).prob
      {l | (1 / 2 - 1 / 32) * N ≤ (l.map fun w : Euclid.dual L =>
        cos (2 * π * ⟪(w : EuclideanSpace ℝ (Fin n)), c⟫)).sum} ≤
        exp (-N / 128) := by
  have mean : ((latticeGaussian (Euclid.dual L) s⁻¹ 0).expectation fun w =>
    cos (2 * π * ⟪(w : EuclideanSpace ℝ (Fin n)), c⟫)) ≤
      1 / 3 := by
    rw [ex_cos h hs hc]
    exact (rhoCoset_div_le h hs hc rk le).trans (exp_neg_le_third hn)
  have threshold : (N : ℝ) * (1 / 3 + 1 / 8) ≤ (1 / 2 - 1 / 32) * N := by linarith [N.cast_nonneg (α := ℝ)]
  have hoeffding := PMF.pr_samples_le_sum _ N (t := 1 / 8) (fun _ => cos_mem_Icc _) mean (by norm_num)
  refine (PMF.pr_mono _ fun l hl => threshold.trans hl).trans (hoeffding.trans_eq ?_)
  congr 1
  ring

/-- AR05 Lemma 6.3; the second moment (Lemma 2.6 there) by the subgaussian bound. -/
theorem pr_not_spread_le (h : Euclid.IsDiscreteLattice L) (hs : 0 < s) (rk : latticeRank L = n) (hn : 1 ≤ n) :
    ((latticeGaussian L s⁻¹ 0).samples N).prob
      {l | ¬∀ u, ‖u‖ = 1 → (l.map fun w : L => ⟪u, s • (w : EuclideanSpace ℝ (Fin n))⟫ ^ 2).sum ≤ 3 * N} ≤
      2 * exp (-N / n ^ 2) * ⌈4 * √n * n⌉₊ ^ n + N / 4 ^ n := by
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have moment (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
      (Summable fun w : L => (latticeGaussian L s⁻¹ 0).real w * ⟪u, s • (w : EuclideanSpace ℝ (Fin n))⟫ ^ 2) ∧
        ((latticeGaussian L s⁻¹ 0).expectation fun w => ⟪u, s • (w : EuclideanSpace ℝ (Fin n))⟫ ^ 2) ≤ 1 ^ 2 := by
    have swap (w : EuclideanSpace ℝ (Fin n)) : ⟪u, s • w⟫ = ⟪w, s • u⟫ := by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm]
    simp only [swap]
    refine ((subgauss_latticeGaussian h hs').ex_inner_sq_le _).imp_right fun le => le.trans ?_
    rw [norm_smul, hu, norm_of_nonneg hs.le]
    field_simp
    linarith [two_le_pi]
  have tail : (latticeGaussian L s⁻¹ 0).prob {w | √n * 1 < ‖s • (w : EuclideanSpace ℝ (Fin n))‖} ≤ 1 / 4 ^ n := by
    refine le_trans (PMF.pr_mono _ fun y hy => ?_) ((pr_latticeGaussian_tail_one h hs' rk.le).trans_eq (one_div_pow ..))
    rw [Set.mem_ofPred_eq, norm_smul, norm_of_nonneg hs.le, mul_one] at hy
    exact (mul_inv_le_iff₀' hs).2 hy.le
  have bounded := pr_not_bounded_le (N := N) (by positivity) one_pos moment tail
  rwa [show √n ^ 4 = (√n ^ 2) ^ 2 by ring, sq_sqrt n.cast_nonneg, mul_one_div, one_pow, mul_one] at bounded

end

/-- The lists of dual vectors that fail the first or the third test, as real vectors. -/
private def rejected (N : ℕ) (s : ℝ) (c : EuclideanSpace ℝ (Fin n)) : Set (List (EuclideanSpace ℝ (Fin n))) :=
  {l | (1 / 2 - 1 / 32) * N ≤ (l.map fun w => cos (2 * π * ⟪w, c⟫)).sum} ∪
    {l | ¬∀ u, ‖u‖ = 1 → (l.map fun w => ⟪u, s • w⟫ ^ 2).sum ≤ 3 * N}

private theorem pr_rejected_le {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {s : ℝ} {c : EuclideanSpace ℝ (Fin n)}
    (h : Euclid.IsDiscreteLattice L) (hs : 0 < s) (hc : c ∈ linearSpan L) (rk : latticeRank L = n)
    (hn : 1 ≤ n) (le : √n * s ≤ Metric.infDist c L) :
    (((latticeGaussian (Euclid.dual L) s⁻¹ 0).map Subtype.val).samples N).prob (rejected N s c) ≤ err n N := by
  have first_test := pr_le_sum_cos_le (N := N) h hs hc rk hn le
  have third_test := pr_not_spread_le (N := N) h.isLat_dual hs (h.rk_dual.trans rk) hn
  rw [← PMF.map_samples, PMF.pr_map]
  refine le_trans (PMF.pr_mono _ fun l => ?_) ((PMF.pr_union_le ..).trans (add_le_add first_test third_test))
  simp [rejected]

private theorem accepts_of_notMem_rejected (dual : ∀ w ∈ W, toSpace w ∈ latticeOf (dualB B))
    (good : W.map toSpace ∉ rejected W.length (100 * d) (toSpace t)) : Accepts B t d W := by
  simp only [rejected, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not, List.map_map,
    Function.comp_def] at good
  obtain ⟨cos_small, spread⟩ := good
  refine ⟨?_, dual, posSemidef_iff.2 fun x => ?_⟩
  · have approx := (abs_le.1 (abs_sumCos_sub_le t W)).2
    simp only [inner_toSpace, dotProduct_comm t] at approx cos_small
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    linarith
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    have x_ne : toSpace x ≠ 0 := (toSpace_eq_zero).not.2 hx
    have norm_pos : 0 < ‖toSpace x‖ := norm_pos_iff.2 x_ne
    have unit := spread (‖toSpace x‖⁻¹ • toSpace x) (norm_smul_inv_norm (𝕜 := ℝ) x_ne)
    simp only [real_inner_smul_left, real_inner_smul_right, inner_toSpace, mul_pow, List.sum_map_mul_left,
      inv_pow] at unit
    rw [← Rat.cast_le (K := ℝ), Rat.cast_mul (3 * _), ← norm_pt_two_sq]
    simp only [List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_pow, Rat.cast_list_sum, Rat.cast_ofNat,
      Rat.cast_natCast, mul_pow]
    field_simp at unit ⊢
    exact unit

/-- AR05 Section 6.2, completeness. -/
theorem pr_not_accepts_le (h : HasIndependentColumns B) (hd : 0 < d)
    (lt : 100 * √n * d < Metric.infDist (toSpace t) (latticeOf B)) :
    ((Reg09.gauss (dualB B) (1 / (100 * d))).samples N).prob {l | ¬Accepts B t d (l.map (point (dualB B)))} ≤
      err n N := by
  have hs : (0 : ℝ) < 100 * d := by positivity
  have hn : 1 ≤ n := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    simpa using (lt.trans_le (distanceTo_le (zero_mem _) _)).trans_eq (norm_eq_zero.2 (Subsingleton.elim ..))
  have real_form := pr_rejected_le (N := N) (c := toSpace t) (isLat_latP B) hs
    (h.span_latP_eq_top.ge trivial) h.rk_latP hn (by linarith)
  have same_law := gauss_map_point (isBasis_dualB h) (inv_pos.2 hs)
  rw [show latticeOf (dualB B) = _ from h.lat_inv_transpose] at same_law
  rw [← same_law, ← PMF.map_samples, PMF.pr_map] at real_form
  rw [one_div]
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)) real_form
  rintro l ⟨not_accepted, hl⟩
  by_contra good
  refine not_accepted (accepts_of_notMem_rejected (List.forall_mem_map.2 fun a _ => point_mem _ a) ?_)
  rwa [List.length_map, PMF.length_of_mem_support_samples hl, List.map_map]

/-! ## The number of vectors -/

private theorem exp_witnesses_le (n : ℕ) : exp (-(witnesses n : ℝ) / 128) ≤ 1 / 4 ^ n := by
  have le_pow : (n : ℝ) ≤ n ^ 4 := mod_cast Nat.le_self_pow four_ne_zero n
  have exponent : ((2 * n : ℕ) : ℝ) ≤ witnesses n / 128 := by
    rw [witnesses]
    push_cast
    linarith
  calc exp (-(witnesses n : ℝ) / 128) = exp (-(witnesses n / 128)) := by rw [neg_div]
    _ ≤ 1 / 2 ^ (2 * n) := (exp_neg_le_half_pow exponent).trans_eq (half_pow_eq _)
    _ = 1 / 4 ^ n := by norm_num [pow_mul]

private theorem exp_witnesses_mul_le (n : ℕ) : exp (-(witnesses n : ℝ) / n ^ 2) * ⌈4 * √n * n⌉₊ ^ n ≤ 1 / 4 ^ n := by
  have ceil_le : (⌈4 * √n * n⌉₊ : ℝ) ≤ 4 * n * n := by
    have root_le : √n ≤ n := sqrt_natCast_le n
    exact_mod_cast Nat.ceil_le.2 (show 4 * √n * n ≤ (4 * n * n : ℕ) by push_cast; gcongr)
  have exponent : -(witnesses n : ℝ) / n ^ 2 = n * -(256 * n) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [witnesses]
      push_cast
      field_simp
  have le_exp : 4 * n * n ≤ exp (256 * n) * (1 / 4) :=
    calc 4 * (n : ℝ) * n ≤ (128 * n + 1) ^ 2 * (1 / 4) := by nlinarith [n.cast_nonneg (α := ℝ)]
      _ ≤ exp (128 * n) ^ 2 * (1 / 4) := by
          gcongr
          exact add_one_le_exp _
      _ = exp (256 * n) * (1 / 4) := by
          rw [← exp_nat_mul]
          ring_nf
  rw [exponent, exp_nat_mul, ← mul_pow, ← one_div_pow]
  gcongr
  rw [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  exact ceil_le.trans le_exp

theorem err_witnesses_le (n : ℕ) : err n (witnesses n) ≤ (256 * n ^ 4 + 3) / 4 ^ n :=
  calc err n (witnesses n)
      = exp (-(witnesses n : ℝ) / 128) + 2 * (exp (-(witnesses n : ℝ) / n ^ 2) * ⌈4 * √n * n⌉₊ ^ n) +
          witnesses n / 4 ^ n := by
        rw [err]
        ring
    _ ≤ 1 / 4 ^ n + 2 * (1 / 4 ^ n) + witnesses n / 4 ^ n := by
        gcongr
        exacts [exp_witnesses_le n, exp_witnesses_mul_le n]
    _ = (256 * n ^ 4 + 3) / 4 ^ n := by
        rw [witnesses]
        push_cast
        ring

end QL.AR05
