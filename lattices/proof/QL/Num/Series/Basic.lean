/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Field.Half
import Mathlib.Analysis.RCLike.Lemmas

/-! # Series: geometric bounds, rearrangements -/

public section

namespace Real

theorem tsum_le_geometric {u : ℕ → ℝ} {a r : ℝ} (h₀ : ∀ n, 0 ≤ u n) (hr₀ : 0 ≤ r) (hr : r < 1)
    (h : ∀ n, u n ≤ a * r ^ n) : Summable u ∧ ∑' n, u n ≤ a * (1 - r)⁻¹ :=
  have geo := (hasSum_geometric_of_lt_one hr₀ hr).mul_left a
  have sum := geo.summable.of_nonneg_of_le h₀ h
  ⟨sum, hasSum_le h sum.hasSum geo⟩

theorem abs_sum_range_sub_le {a : ℕ → ℝ} {s : ℝ} (hs : HasSum a s) {N : ℕ} (h : ∀ n, N ≤ n → |a n| ≤ 2⁻¹ ^ n)
    (k : ℕ) : |∑ n ∈ Finset.range (N + k + 1), a n - s| ≤ 2⁻¹ ^ k := by
  have tail := norm_sub_le_of_geometric_bound_of_hasSum (C := 1) two_inv_lt_one
    (fun n => (h (n + N) (by omega)).trans ((half_pow_le (by omega)).trans_eq (one_mul _).symm))
    ((hasSum_nat_add_iff' N).2 hs) (k + 1)
  rw [add_assoc, Finset.sum_range_add]
  simp only [add_comm N]
  exact (congrArg _ (by ring)).trans_le (tail.trans_eq (by ring))

theorem tsum_rpow_le {ι : Type*} {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i) (hf : Summable f) {p : ℝ} (hp : 1 ≤ p) :
    ∑' i, f i ^ p ≤ (∑' i, f i) ^ p := by
  have hS : 0 ≤ ∑' i, f i := tsum_nonneg h0
  have e {x : ℝ} (hx : 0 ≤ x) : x ^ p = x ^ (p - 1) * x := by
    rw [← rpow_add_one' hx (by linarith), sub_add_cancel]
  have le (i) : f i ^ p ≤ (∑' i, f i) ^ (p - 1) * f i := by
    rw [e (h0 i)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (h0 i) (hf.le_tsum i fun j _ => h0 j) (sub_nonneg.2 hp)) (h0 i)
  have hg := hf.mul_left ((∑' i, f i) ^ (p - 1))
  exact ((hg.of_nonneg_of_le (fun i => rpow_nonneg (h0 i) _) le).tsum_le_tsum le hg).trans_eq
    (by rw [tsum_mul_left, ← e hS])

end Real

/-- A series over `X` is the series over a subset `Y` and that over the rest. -/
theorem Summable.tsum_add_tsum_sdiff {α E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : α → E} {X Y : Set α}
    (hf : Summable fun x : X => f x) (h : Y ⊆ X) : ∑' x : Y, f x + ∑' x : ↥(X \ Y), f x = ∑' x : X, f x := by
  have part {Z} (hZ : Z ⊆ X) : Summable fun x : Z => f x := hf.comp_injective (Set.inclusion_injective hZ)
  rw [← Summable.tsum_union_disjoint Set.disjoint_sdiff_right (part h) (part Set.sdiff_subset),
    Set.union_sdiff_cancel h]

/-- The sum of products over all choices is the product of the sums. -/
theorem tsum_prod_pi {α 𝕜 : Type*} [RCLike 𝕜] :
    ∀ {N : ℕ} {u : Fin N → α → 𝕜}, (∀ j, Summable fun i => ‖u j i‖) →
    (Summable fun x : Fin N → α => ‖∏ j, u j (x j)‖) ∧ ∑' x : Fin N → α, ∏ j, u j (x j) = ∏ j, ∑' i, u j i
  | 0, _, _ => ⟨.of_finite, by simp⟩
  | _ + 1, u, h => by
    obtain ⟨h₁, h₂⟩ := tsum_prod_pi fun j => h (.succ j)
    rw [← (Fin.consEquiv fun _ => α).summable_iff, ← (Fin.consEquiv fun _ => α).tsum_eq, Fin.prod_univ_succ, ← h₂,
      tsum_mul_tsum_of_summable_norm (h 0) h₁]
    simpa [Function.comp_def, Fin.prod_univ_succ, -norm_mul] using (h 0).mul_norm h₁
