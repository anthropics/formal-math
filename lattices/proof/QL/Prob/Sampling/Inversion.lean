/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Range

/-! # Inversion of a distribution function -/

public section

namespace QL

open Set

variable {α : Type} [LinearOrder α] [LocallyFiniteOrder α] [Add α] [One α] [SuccAddOrder α] [NoMaxOrder α]
  {ν : PMF α} {lo hi : α} {δ : ℝ}

private theorem tv_le_of_pr_Iio {μ : PMF α} (hδ : 0 ≤ δ) (hμ : μ.support ⊆ Icc lo hi) (hν : ν.support ⊆ Icc lo hi)
    (h : ∀ m ∈ Ioc lo hi, |μ.prob (Iio m) - ν.prob (Iio m)| ≤ δ) :
    μ.totalVariation ν ≤ (Finset.Icc lo hi).card * δ := by
  have near m : |μ.prob (Iio m) - ν.prob (Iio m)| ≤ δ := by
    obtain le | lo_lt := le_or_gt m lo
    · rwa [μ.pr_eq_zero (A := Iio m) fun x hx => (le.trans (hμ hx).1).not_gt,
        ν.pr_eq_zero (A := Iio m) fun x hx => (le.trans (hν hx).1).not_gt, sub_self, abs_zero]
    obtain lt | le_hi := lt_or_ge hi m
    · rwa [μ.pr_eq_one (A := Iio m) fun x hx => (hμ hx).2.trans_lt lt,
        ν.pr_eq_one (A := Iio m) fun x hx => (hν hx).2.trans_lt lt, sub_self, abs_zero]
    exact h m ⟨lo_lt, le_hi⟩
  have step x : |μ.real x - ν.real x| ≤ 2 * δ := by
    rw [μ.real_eq_pr_Iio_sub, ν.real_eq_pr_Iio_sub, sub_sub_sub_comm, two_mul]
    exact (abs_sub ..).trans (add_le_add (near _) (near _))
  rw [PMF.totalVariation, tsum_eq_sum (s := .Icc lo hi) fun x hx => ?_]
  · linarith [(Finset.sum_le_card_nsmul (.Icc lo hi) _ _ fun x _ => step x).trans_eq (nsmul_eq_mul ..)]
  · rw [← Finset.mem_coe, Finset.coe_Icc] at hx
    simp [PMF.real_eq_zero (mt (hμ ·) hx), PMF.real_eq_zero (mt (hν ·) hx)]

/-- Any search `f` that locates the point `u / n` of a grid among approximations of the distribution function of `ν`. -/
theorem tv_located {f : ℕ → α} {n : ℕ} (hn : 1 ≤ n) (hδ : 0 ≤ δ) (mem : ∀ u, f u ∈ Icc lo hi)
    (below : ∀ u, f u ≠ lo → ν.prob (Iio (f u)) - δ ≤ u / n)
    (above : ∀ u, f u ≠ hi → (u + 1) / n ≤ ν.prob (Iio (f u + 1)) + δ) :
    ((uniformBelow n).map f).totalVariation ν ≤ (Finset.Icc lo hi).card * δ + ν.prob (Icc lo hi)ᶜ := by
  let clamp (x : α) := max lo (min x hi)
  have clamp_mem x : clamp x ∈ Icc lo hi := ⟨le_max_left .., max_le ((mem 0).1.trans (mem 0).2) (min_le_right ..)⟩
  have outside : (ν.map clamp).totalVariation (ν.map id) ≤ ν.prob (Icc lo hi)ᶜ :=
    ν.tv_map_map_le_pr fun x _ hx => by simp_all [clamp]
  rw [PMF.map_id] at outside
  refine (PMF.tv_triangle ..).trans (add_le_add (tv_le_of_pr_Iio hδ (by simp [subset_def, -mem_Icc, mem])
    (by simp [subset_def, -mem_Icc, clamp_mem]) fun m ⟨lo_lt, le_hi⟩ => ?_) outside)
  have upper : (uniformBelow n).prob (f ⁻¹' Iio m) ≤ ν.prob (Iio m) + δ := by
    have pos : (0 : ℝ) < n := mod_cast hn
    have nonneg : 0 ≤ (ν.prob (Iio m) + δ) * n := by positivity
    refine (PMF.pr_mono _ (B := Iio ⌊(ν.prob (Iio m) + δ) * n⌋₊) fun u (lt : f u < m) => ?_).trans ?_
    · refine Nat.le_floor ((Nat.cast_succ u).trans_le ((div_le_iff₀ pos).1 ?_))
      grw [above u (lt.trans_le le_hi).ne, Order.add_one_le_of_lt lt]
    · grw [pr_uniformBelow_Iio hn, min_le_right, Nat.floor_le nonneg, mul_div_cancel_right₀ _ pos.ne']
  have lower : ν.prob (Iio m) - δ ≤ (uniformBelow n).prob (f ⁻¹' Iio m) := by
    refine (le_pr_uniformBelow_lt hn (by linarith [ν.pr_le_one (Iio m)])).trans
      (PMF.pr_mono _ fun u (hu : _ < _) => not_le.1 fun le => hu.not_ge ?_)
    linarith [below u (lo_lt.trans_le le).ne', ν.pr_mono (Iio_subset_Iio le)]
  rw [PMF.pr_map, PMF.pr_map, show clamp ⁻¹' Iio m = Iio m by ext; simp [clamp, lo_lt, le_hi.not_gt], abs_le]
  exact ⟨by linarith, by linarith⟩

end QL
