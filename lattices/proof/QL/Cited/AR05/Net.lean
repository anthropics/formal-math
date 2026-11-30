/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Tail.Hoeffding
import QL.Prob.Pmf.Indep
public import PaperDetails.Common.Probability
public import PaperDefs.Common.Probability

/-! # Aharonov and Regev, Lattice problems in NP ∩ coNP [AR05]: Claim 2.8 and Lemma 6.2

An ε-net of the unit sphere, and with it: `N` samples of a law with bounded second moments have, except with small
probability, second moments at most three times as large in every direction. -/

public section

namespace QL.AR05

open Real
open scoped RealInnerProductSpace

variable {n N : ℕ} {ε δ K r : ℝ}

/-! ## The net -/

/-- The small cube of edge `ε/√n` in `[-1, 1]ⁿ` that holds `u`. -/
private noncomputable def cube (ε : ℝ) (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℕ := ⌈(u i + 1) * √n / ε⌉₊ - 1

private theorem abs_natCeil_pred_sub_le {x : ℝ} (hx : 0 ≤ x) : |x - (⌈x⌉₊ - 1 : ℕ) - 1 / 2| ≤ 1 / 2 := by
  have le_ceil : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  have ceil_lt : ⌈x⌉₊ < x + 1 := Nat.ceil_lt_add_one hx
  rw [abs_le]
  cases hc : ⌈x⌉₊ with
  | zero =>
    simp only [hc, Nat.zero_sub, Nat.cast_zero] at le_ceil ⊢
    constructor <;> linarith
  | succ c =>
    simp only [hc, Nat.add_sub_cancel, Nat.cast_succ] at le_ceil ceil_lt ⊢
    constructor <;> linarith

section
variable {u a : EuclideanSpace ℝ (Fin n)}

private theorem apply_add_one_mem (hu : ‖u‖ = 1) (i : Fin n) : 0 ≤ u i + 1 ∧ u i + 1 ≤ 2 := by
  obtain ⟨lower, upper⟩ := abs_le.1 ((PiLp.norm_apply_le u i).trans_eq hu)
  constructor <;> linarith

private theorem cube_lt (hε : 0 < ε) (hu : ‖u‖ = 1) (i : Fin n) : cube ε u i < ⌈2 * √n / ε⌉₊ := by
  have hn : (0 : ℝ) < n := mod_cast i.pos
  have ceil_le : ⌈(u i + 1) * √n / ε⌉₊ ≤ ⌈2 * √n / ε⌉₊ := by
    gcongr
    exact (apply_add_one_mem hu i).2
  have ceil_pos : 0 < ⌈2 * √n / ε⌉₊ := Nat.ceil_pos.2 (by positivity)
  unfold cube
  omega

/-- Two points of one cube are within `ε/√n` in each coordinate. -/
private theorem sq_sub_le_of_cube_eq (hε : 0 < ε) (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (same : cube ε a = cube ε u)
    (i : Fin n) : (a i - u i) ^ 2 ≤ ε ^ 2 / n := by
  have hn : (0 : ℝ) < n := mod_cast i.pos
  have near_center {w : EuclideanSpace ℝ (Fin n)} (hw : ‖w‖ = 1) :
      |(w i + 1) * √n / ε - cube ε w i - 1 / 2| ≤ 1 / 2 :=
    abs_natCeil_pred_sub_le (div_nonneg (mul_nonneg (apply_add_one_mem hw i).1 (sqrt_nonneg _)) hε.le)
  have scaled_le : |(a i - u i) * √n / ε| ≤ 1 :=
    calc |(a i - u i) * √n / ε|
        = |((a i + 1) * √n / ε - cube ε a i - 1 / 2) - ((u i + 1) * √n / ε - cube ε u i - 1 / 2)| := by
          rw [same]
          ring_nf
      _ ≤ 1 / 2 + 1 / 2 := (abs_sub ..).trans (add_le_add (near_center ha) (near_center hu))
      _ = 1 := by norm_num
  calc (a i - u i) ^ 2 = ((a i - u i) * √n / ε) ^ 2 * (ε ^ 2 / n) := by
        rw [div_pow, mul_pow, sq_sqrt hn.le]
        field_simp
    _ ≤ 1 * (ε ^ 2 / n) := by
        gcongr
        exact (sq_le_one_iff_abs_le_one _).2 scaled_le
    _ = ε ^ 2 / n := one_mul _

private theorem norm_sub_le_of_cube_eq (hε : 0 < ε) (ha : ‖a‖ = 1) (hu : ‖u‖ = 1) (same : cube ε a = cube ε u) :
    ‖a - u‖ ≤ ε := by
  rw [EuclideanSpace.norm_eq, sqrt_le_left hε.le]
  calc ∑ i, ‖(a - u) i‖ ^ 2 ≤ ∑ _ : Fin n, ε ^ 2 / n :=
        Finset.sum_le_sum fun i _ => by simpa using sq_sub_le_of_cube_eq hε ha hu same i
    _ = ε ^ 2 * (n / n) := by simp [mul_div_left_comm]
    _ ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg _) (div_self_le_one _)

end

/-- AR05 Claim 2.8; the number of small cubes along an edge is rounded up. -/
theorem exists_net (n : ℕ) (hε : 0 < ε) : ∃ A : Finset (EuclideanSpace ℝ (Fin n)), A.card ≤ ⌈2 * √n / ε⌉₊ ^ n ∧
    (∀ a ∈ A, ‖a‖ = 1) ∧ ∀ u, ‖u‖ = 1 → ∃ a ∈ A, ‖a - u‖ ≤ ε := by
  classical
  let sphere : Set (EuclideanSpace ℝ (Fin n)) := {u | ‖u‖ = 1}
  let cubes : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range ⌈2 * √n / ε⌉₊
  let met : Finset (Fin n → ℕ) := {c ∈ cubes | c ∈ cube ε '' sphere}
  let pick : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) := Function.invFunOn (cube ε) sphere
  refine ⟨met.image pick, ?_, fun a ha => ?_, fun u hu => ?_⟩
  · calc (met.image pick).card ≤ met.card := Finset.card_image_le
      _ ≤ cubes.card := Finset.card_filter_le ..
      _ = ⌈2 * √n / ε⌉₊ ^ n := by simp [cubes]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
    exact Function.invFunOn_mem (Finset.mem_filter.1 hc).2
  · have meets : ∃ a ∈ sphere, cube ε a = cube ε u := ⟨u, hu, rfl⟩
    have mem_cubes : cube ε u ∈ cubes := Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (cube_lt hε hu i)
    refine ⟨pick (cube ε u), Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨mem_cubes, meets⟩), ?_⟩
    exact norm_sub_le_of_cube_eq hε (Function.invFunOn_mem meets) hu (Function.invFunOn_eq meets)

/-! ## Second moments of samples -/

variable {α : Type} {D : PMF α}

private theorem pr_exists_mem_le {S : Set α} (h : D.prob S ≤ δ) : (D.samples N).prob {l | ∃ a ∈ l, a ∈ S} ≤ N * δ :=
  (D.pr_samples_exists_le N S).trans (by gcongr)

variable {u a w : EuclideanSpace ℝ (Fin n)}

/-- `⟨u, w⟩²`, cut off where `w` is longer than `R`. -/
private noncomputable def cutSq (R : ℝ) (u w : EuclideanSpace ℝ (Fin n)) : ℝ := if ‖w‖ ≤ R then ⟪u, w⟫ ^ 2 else 0

private theorem cutSq_le {R : ℝ} : cutSq R u w ≤ ⟪u, w⟫ ^ 2 := by
  unfold cutSq
  split_ifs
  exacts [le_rfl, sq_nonneg _]

private theorem cutSq_mem {R : ℝ} (hu : ‖u‖ = 1) : cutSq R u w ∈ Set.Icc 0 (R ^ 2) := by
  unfold cutSq
  split_ifs with short
  · have abs_le : |⟪u, w⟫| ≤ R := (abs_real_inner_le_norm u w).trans (by rwa [hu, one_mul])
    exact ⟨sq_nonneg _, sq_le_sq.2 (abs_le.trans (le_abs_self R))⟩
  · exact ⟨le_rfl, sq_nonneg _⟩

/-- From a direction `u` to a point `a` within `1/(2 K²)`, `⟨·, w⟩²` moves by at most `r²`. -/
private theorem inner_sq_le_of_near (hK : 0 < K) (hr : 0 < r) (hu : ‖u‖ = 1) (ha : ‖a‖ = 1)
    (near : ‖a - u‖ ≤ 1 / (2 * K ^ 2)) (short : ‖w‖ ≤ K * r) : ⟪u, w⟫ ^ 2 ≤ ⟪a, w⟫ ^ 2 + r ^ 2 := by
  have add_le : ‖u + a‖ ≤ 2 := (norm_add_le ..).trans_eq (by rw [hu, ha, one_add_one_eq_two])
  rw [norm_sub_rev] at near
  calc ⟪u, w⟫ ^ 2 = ⟪a, w⟫ ^ 2 + ⟪u - a, w⟫ * ⟪u + a, w⟫ := by
        rw [inner_sub_left, inner_add_left]
        ring
    _ ≤ ⟪a, w⟫ ^ 2 + |⟪u - a, w⟫| * |⟪u + a, w⟫| := by
        rw [← abs_mul]
        gcongr
        exact le_abs_self _
    _ ≤ ⟪a, w⟫ ^ 2 + ‖u - a‖ * ‖w‖ * (‖u + a‖ * ‖w‖) := by gcongr <;> exact abs_real_inner_le_norm ..
    _ ≤ ⟪a, w⟫ ^ 2 + 1 / (2 * K ^ 2) * (K * r) * (2 * (K * r)) := by gcongr
    _ = ⟪a, w⟫ ^ 2 + r ^ 2 := by field_simp

variable {v : α → EuclideanSpace ℝ (Fin n)}

/-- In one direction `u`, the cut squares of `N` samples rarely sum to `2 N r²`. -/
private theorem pr_le_sum_cutSq_le (hK : 0 < K) (hr : 0 < r) (hu : ‖u‖ = 1)
    (summable : Summable fun a => D.real a * ⟪u, v a⟫ ^ 2) (moment : (D.expectation fun a => ⟪u, v a⟫ ^ 2) ≤ r ^ 2) :
    (D.samples N).prob {W | N * (r ^ 2 + r ^ 2) ≤ (W.map fun a => cutSq (K * r) u (v a)).sum} ≤
      2 * exp (-N / K ^ 4) := by
  have term_le (a) : D.real a * cutSq (K * r) u (v a) ≤ D.real a * ⟪u, v a⟫ ^ 2 :=
    mul_le_mul_of_nonneg_left cutSq_le (D.real_nonneg a)
  have summable_cut : Summable fun a => D.real a * cutSq (K * r) u (v a) :=
    summable.of_nonneg_of_le (fun a => mul_nonneg (D.real_nonneg a) (cutSq_mem hu).1) term_le
  have mean : (D.expectation fun a => cutSq (K * r) u (v a)) ≤ r ^ 2 :=
    (summable_cut.tsum_le_tsum term_le summable).trans moment
  calc _ ≤ exp (-2 * (r ^ 2) ^ 2 * N / ((K * r) ^ 2 - 0) ^ 2) :=
        D.pr_samples_le_sum N (fun _ => cutSq_mem hu) mean (by positivity)
    _ = exp (2 * (-N / K ^ 4)) := by
        congr 1
        field_simp
        ring
    _ ≤ exp (-N / K ^ 4) := by
        have exponent_nonpos : -N / K ^ 4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)
        gcongr
        linarith
    _ ≤ 2 * exp (-N / K ^ 4) := by linarith [exp_pos (-N / K ^ 4)]

/-- AR05 Lemma 6.2, for the vectors `v a` with `a ∼ D`. -/
theorem pr_not_bounded_le (hK : 0 < K) (hr : 0 < r)
    (moment : ∀ u, ‖u‖ = 1 → (Summable fun a => D.real a * ⟪u, v a⟫ ^ 2) ∧
      (D.expectation fun a => ⟪u, v a⟫ ^ 2) ≤ r ^ 2) (tail : D.prob {a | K * r < ‖v a‖} ≤ δ) :
    (D.samples N).prob {W | ¬∀ u, ‖u‖ = 1 → (W.map fun a => ⟪u, v a⟫ ^ 2).sum ≤ 3 * N * r ^ 2} ≤
      2 * exp (-N / K ^ 4) * ⌈4 * √n * K ^ 2⌉₊ ^ n + N * δ := by
  obtain ⟨A, card, unit, net⟩ := exists_net n (ε := 1 / (2 * K ^ 2)) (by positivity)
  rw [show 2 * √n / (1 / (2 * K ^ 2)) = 4 * √n * K ^ 2 by field_simp; ring] at card
  let heavy (u) : Set (List α) := {W | N * (r ^ 2 + r ^ 2) ≤ (W.map fun a => cutSq (K * r) u (v a)).sum}
  let long : Set (List α) := {W | ∃ a ∈ W, a ∈ {a | K * r < ‖v a‖}}
  have pr_heavy : (D.samples N).prob (⋃ u ∈ A, heavy u) ≤ 2 * exp (-N / K ^ 4) * ⌈4 * √n * K ^ 2⌉₊ ^ n :=
    calc _ ≤ ∑ u ∈ A, (D.samples N).prob (heavy u) := PMF.pr_biUnion_le ..
      _ ≤ ∑ _ ∈ A, 2 * exp (-N / K ^ 4) := Finset.sum_le_sum fun u hu =>
          pr_le_sum_cutSq_le hK hr (unit u hu) (moment u (unit u hu)).1 (moment u (unit u hu)).2
      _ = 2 * exp (-N / K ^ 4) * A.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := by
          gcongr
          exact_mod_cast card
  have pr_long : (D.samples N).prob long ≤ N * δ := pr_exists_mem_le tail
  refine le_trans ?_ ((PMF.pr_union_le ..).trans (add_le_add pr_heavy pr_long))
  refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
  rintro W ⟨unbounded, hW⟩
  have length_eq : W.length = N := PMF.length_of_mem_support_samples hW
  by_contra good
  obtain ⟨light, short⟩ : (∀ a ∈ A, W ∉ heavy a) ∧ ∀ x ∈ W, ‖v x‖ ≤ K * r := by simpa [long] using good
  refine unbounded fun u hu => ?_
  obtain ⟨a, ha, near⟩ := net u hu
  have step (x) (hx : x ∈ W) : ⟪u, v x⟫ ^ 2 ≤ cutSq (K * r) a (v x) + r ^ 2 := by
    rw [cutSq, ite_eq_left (short x hx)]
    exact inner_sq_le_of_near hK hr hu (unit a ha) near (short x hx)
  calc (W.map fun x => ⟪u, v x⟫ ^ 2).sum ≤ (W.map fun x => cutSq (K * r) a (v x) + r ^ 2).sum := List.sum_le_sum step
    _ = (W.map fun x => cutSq (K * r) a (v x)).sum + N * r ^ 2 := by
        simp [List.sum_map_add, length_eq]
    _ ≤ N * (r ^ 2 + r ^ 2) + N * r ^ 2 := by
        gcongr
        exact (not_le.1 (light a ha)).le
    _ = 3 * N * r ^ 2 := by ring

end QL.AR05
