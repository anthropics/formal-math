/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Basic

/-! # Statistical distance of discrete distributions -/

public section

namespace PMF

variable {α β : Type*} (μ ν κ : PMF α) {A B : Set α}

@[sign] theorem tv_nonneg : 0 ≤ μ.totalVariation ν :=
  mul_nonneg (by norm_num) (tsum_nonneg fun _ => abs_nonneg _)

theorem tv_comm : μ.totalVariation ν = ν.totalVariation μ := by simp only [totalVariation, abs_sub_comm]

@[simp] theorem tv_self : μ.totalVariation μ = 0 := by simp [totalVariation]

private theorem pr_sub_pr (A : Set α) :
    μ.prob A - ν.prob A = ∑' a, A.indicator (fun a => μ.real a - ν.real a) a := by
  rw [pr_eq_tsum, pr_eq_tsum, ← (μ.summable_real.indicator A).tsum_sub (ν.summable_real.indicator A)]
  exact tsum_congr fun a => by by_cases ha : a ∈ A <;> simp [ha]

/-- The distance is attained at the event on which `μ` has the larger weights. -/
theorem tv_eq_pr_sub :
    μ.totalVariation ν = μ.prob {a | ν.real a ≤ μ.real a} - ν.prob {a | ν.real a ≤ μ.real a} := by
  set A := {a | ν.real a ≤ μ.real a}
  have hd := μ.summable_real.sub ν.summable_real
  have split : ∑' a, |μ.real a - ν.real a| = (μ.prob A - ν.prob A) - (μ.prob Aᶜ - ν.prob Aᶜ) := by
    rw [pr_sub_pr, pr_sub_pr, ← (hd.indicator A).tsum_sub (hd.indicator Aᶜ)]
    exact tsum_congr fun a => by by_cases h : ν.real a ≤ μ.real a <;> simp [A, h, abs_eq_neg_self.2, le_of_not_ge]
  rw [totalVariation, split, pr_compl, pr_compl]
  ring

/-- Probabilities of one event differ by at most the statistical distance. -/
theorem pr_le_add_tv (A : Set α) : μ.prob A ≤ ν.prob A + μ.totalVariation ν := by
  have hd := μ.summable_real.sub ν.summable_real
  rw [← sub_le_iff_le_add', tv_eq_pr_sub, pr_sub_pr, pr_sub_pr]
  refine (hd.indicator _).tsum_le_tsum (fun a => ?_) (hd.indicator _)
  by_cases h : ν.real a ≤ μ.real a <;> by_cases ha : a ∈ A <;> simp [h, ha, le_of_not_ge]

theorem abs_pr_sub_le_tv (A : Set α) : |μ.prob A - ν.prob A| ≤ μ.totalVariation ν :=
  abs_le.2 ⟨by linarith [ν.pr_le_add_tv μ A, μ.tv_comm ν], by linarith [μ.pr_le_add_tv ν A]⟩

theorem tv_le_of_pr {ε : ℝ} (h : ∀ A, μ.prob A ≤ ν.prob A + ε) : μ.totalVariation ν ≤ ε := by
  linarith [μ.tv_eq_pr_sub ν, h {a | ν.real a ≤ μ.real a}]

/-- It is enough to compare the probabilities of finite events. -/
theorem tv_le_of_finset {μ ν : PMF α} {C : ℝ} (h : ∀ s : Finset α, μ.prob s ≤ ν.prob s + C) :
    μ.totalVariation ν ≤ C := by
  classical
  refine tv_le_of_pr _ _ fun A => le_of_tendsto' (μ.hasSum_pr A) fun s => ?_
  calc ∑ x ∈ s, A.indicator μ.real x = μ.prob (s.filter (· ∈ A)) := by
        rw [pr_finset, Finset.sum_filter]
        simp only [Set.indicator_apply]
    _ ≤ ν.prob (s.filter (· ∈ A)) + C := h _
    _ ≤ ν.prob A + C := by
        gcongr
        exact fun x hx => (Finset.mem_filter.1 hx).2

theorem tv_triangle : μ.totalVariation κ ≤ μ.totalVariation ν + ν.totalVariation κ :=
  μ.tv_le_of_pr κ fun A => by linarith [μ.pr_le_add_tv ν A, ν.pr_le_add_tv κ A]

theorem tv_le_one : μ.totalVariation ν ≤ 1 := μ.tv_le_of_pr ν fun A => by linarith [μ.pr_le_one A, ν.pr_nonneg A]

theorem tv_map_le (g : α → β) : (μ.map g).totalVariation (ν.map g) ≤ μ.totalVariation ν :=
  tv_le_of_pr _ _ fun A => by simpa using μ.pr_le_add_tv ν (g ⁻¹' A)

theorem abs_tv_le_one : |μ.totalVariation ν| ≤ 1 := (abs_of_nonneg (μ.tv_nonneg ν)).trans_le (μ.tv_le_one ν)

theorem tv_bool (μ ν : PMF Bool) : μ.totalVariation ν = |μ.real true - ν.real true| := by
  rw [totalVariation, tsum_bool, real_false, real_false, sub_sub_sub_cancel_left, abs_sub_comm]
  ring

/-- PAPER. P02 Section 2.1, P03 Section 1.1: the statistical distance of discrete distributions is
`sup_B |μ(B) - ν(B)|`. -/
theorem tv_eq_iSup (μ ν : PMF α) : μ.totalVariation ν = ⨆ B : Set α, |μ.prob B - ν.prob B| := by
  have bdd : BddAbove (Set.range fun B : Set α => |μ.prob B - ν.prob B|) :=
    ⟨μ.totalVariation ν, Set.forall_mem_range.2 (μ.abs_pr_sub_le_tv ν)⟩
  refine le_antisymm ?_ (ciSup_le (μ.abs_pr_sub_le_tv ν))
  exact (μ.tv_eq_pr_sub ν).trans_le ((le_abs_self _).trans (le_ciSup bdd _))

theorem tv_map_map_le_pr {f g : α → β} (h : ∀ a ∈ μ.support, a ∉ A → f a = g a) :
    (μ.map f).totalVariation (μ.map g) ≤ μ.prob A :=
  tv_le_of_pr _ _ fun B => by
    rw [pr_map, pr_map]
    exact pr_le_add_pr fun a ha hB hA => (h a ha hA ▸ hB : g a ∈ B)

theorem tv_map_map_le (f g : α → β) : (μ.map f).totalVariation (μ.map g) ≤ μ.prob {a | f a ≠ g a} :=
  μ.tv_map_map_le_pr fun _ _ => not_not.1

section
variable {μ ν} {ε : ℝ}

theorem eq_of_tv_le_zero (h : μ.totalVariation ν ≤ 0) : μ = ν :=
  ext_real fun a => by simpa [sub_eq_zero] using (μ.abs_pr_sub_le_tv ν {a}).trans h

theorem tv_le_of_hasSum {g : α → ℝ} (hg : HasSum g ε) (h0 : ∀ a, 0 ≤ g a) (h : ∀ a, μ.real a ≤ ν.real a + g a) :
    μ.totalVariation ν ≤ ε := by
  refine tv_le_of_pr _ _ fun A => ?_
  rw [ν.pr_eq_tsum, ← hg.tsum_eq, ← (ν.summable_real.indicator A).tsum_add hg.summable]
  refine μ.pr_le_tsum ((ν.summable_real.indicator A).add hg.summable) (fun a => ?_) fun a ha => ?_
  · exact add_nonneg (Set.indicator_nonneg (fun a _ => ν.real_nonneg a) a) (h0 a)
  · simpa [ha] using h a

/-- Outside `A` one distribution is nearly below the other. -/
theorem tv_le_add_pr_of_mul_le {δ : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h : ∀ a ∉ A, (1 - δ) * μ.real a ≤ (1 + ε) * ν.real a) : μ.totalVariation ν ≤ δ + ε + μ.prob A := by
  have bound := (μ.hasSum_real.mul_left (δ + ε)).add (μ.hasSum_pr A)
  rw [mul_one] at bound
  refine tv_le_of_hasSum bound (fun a => add_nonneg (mul_nonneg (add_nonneg hδ hε) (μ.real_nonneg a))
    (Set.indicator_nonneg (fun a _ => μ.real_nonneg a) a)) fun a => ?_
  have excess := mul_nonneg (add_nonneg hδ hε) (μ.real_nonneg a)
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha]
    linarith [ν.real_nonneg a]
  rw [Set.indicator_of_notMem ha]
  obtain le | le := le_total (ν.real a) (μ.real a)
  · linarith [h a ha, mul_le_mul_of_nonneg_left le hε]
  · linarith

theorem tv_le_of_real_le (h : ∀ a, (1 - ε) * ν.real a ≤ μ.real a) : μ.totalVariation ν ≤ ε := by
  have hε : 0 ≤ ε := by simpa using hasSum_le h (ν.hasSum_real.mul_left _) μ.hasSum_real
  exact (μ.tv_comm ν).trans_le (tv_le_of_hasSum (by simpa using ν.hasSum_real.mul_left ε)
    (fun a => mul_nonneg hε (ν.real_nonneg a)) fun a => by linarith [h a])

theorem eq_of_le (h : ∀ a, ν a ≤ μ a) : μ = ν :=
  eq_of_tv_le_zero (tv_le_of_real_le fun a => by simpa [real] using ENNReal.toReal_mono (μ.apply_ne_top a) (h a))

end

theorem eq_of_real_le {μ ν : PMF α} (h : ∀ a, ν.real a ≤ μ.real a) : μ = ν :=
  eq_of_le fun a => (ENNReal.toReal_le_toReal (ν.apply_ne_top a) (μ.apply_ne_top a)).1 (h a)

theorem tv_filter (h) : (μ.filter A h).totalVariation μ ≤ μ.prob Aᶜ := by
  rw [tv_comm]
  refine tv_le_of_hasSum (μ.hasSum_pr Aᶜ) (Set.indicator_nonneg fun a _ => μ.real_nonneg a) fun a => ?_
  by_cases e : a ∈ A <;> simp [e, real_filter, le_div_self (μ.real_nonneg a) (μ.pr_pos h) (μ.pr_le_one A)]

end PMF
