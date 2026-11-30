/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Mass.Coset
import Mathlib.Analysis.Real.Pi.Bounds
import QL.Lattice.Euclid.Volume.Covolume
import QL.Lattice.ReverseMinkowski.Count

/-! # The reverse Minkowski theorem

The proof follows Letwin, Reis and Rothvoss [LRR26]: a lattice subspace with a discrete Gaussian of large covariance
(Lemma 3.4: `Potential`, `Critical`, `Subspace`), the lift (Theorem 1.1: `Density`, `Lift`), the number of short vectors
(Lemma 4.3: `Approximation`, `Count`), and here the sum over dyadic shells of Section 4.4. The source leaves the
constants of Section 4.4 unnamed; the numbers 100 and 130 are one possible choice. -/

public section

namespace QL.ReverseMinkowski

open Real Euclid Finset

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {L : Submodule ℤ V} {t : ℝ}

/-- The count for the radius `2^(i+1)` times the weight at the radius `2^i`; here `N = n + 1`. -/
private theorem count_mul_weight_le {N : ℕ} (hN : 2 ≤ N) (wide : 130 * log N ≤ t ^ 2) (i : ℕ) :
    2 * N ^ (400 * 4 ^ i) * exp (-π * (t ^ 2 * 4 ^ i)) ≤ 1 / 4 * (1 / 2) ^ i := by
  have N_pos : (0 : ℝ) < N := by positivity
  have weight : exp (-π * (t ^ 2 * 4 ^ i)) ≤ 1 / N ^ (400 * 4 ^ i + 3 * 4 ^ i) := by
    have : 403 * log N ≤ π * t ^ 2 := by nlinarith [pi_gt_d2, log_natCast_nonneg N]
    rw [one_div, ← exp_log N_pos, ← exp_nat_mul, ← exp_neg, exp_le_exp]
    push_cast
    nlinarith [show (0 : ℝ) < 4 ^ i by positivity]
  have exponent : i + 3 ≤ 3 * 4 ^ i := by linarith [Nat.lt_pow_self (n := i) (show 1 < 4 by norm_num)]
  have gain : (2 : ℝ) ^ (i + 3) ≤ N ^ (3 * 4 ^ i) :=
    mod_cast (Nat.pow_le_pow_right two_pos exponent).trans (Nat.pow_le_pow_left hN _)
  calc 2 * N ^ (400 * 4 ^ i) * exp (-π * (t ^ 2 * 4 ^ i))
      ≤ 2 * N ^ (400 * 4 ^ i) * (1 / N ^ (400 * 4 ^ i + 3 * 4 ^ i) : ℝ) := by gcongr
    _ = (2 / N ^ (3 * 4 ^ i) : ℝ) := by field
    _ ≤ 2 / 2 ^ (i + 3) := by gcongr
    _ = 1 / 4 * (1 / 2) ^ i := by rw [one_div_pow]; field

variable (h : IsDiscreteLattice L) (stable : ∀ W ≤ L, 1 ≤ covolume W) (ht : 0 < t)
  (wide : 130 * log (latticeRank L + 1) ≤ t ^ 2)
include h stable ht wide

/-- The mass of points in the shell `2^i ≤ ‖w‖ ≤ 2^(i+1)`. -/
private theorem shell_le (h0 : L ≠ ⊥) (i : ℕ) (S : Finset L)
    (mem : ∀ w ∈ S, ‖(w : V)‖ ∈ Set.Icc (2 ^ i) (2 ^ (i + 1))) :
    ∑ w ∈ S, gaussianWeight (1 / t) (w : V) ≤ 1 / 4 * (1 / 2) ^ i := by
  have count := card_le h stable (one_le_pow₀ one_le_two) S fun w hw => (mem w hw).2
  have radius : ⌊100 * ((2 : ℝ) ^ (i + 1)) ^ 2⌋₊ = 400 * 4 ^ i := by
    rw [← Nat.floor_natCast (R := ℝ) (400 * 4 ^ i), ← pow_mul', pow_mul]
    congr 1
    push_cast
    ring
  have weight (w) (hw : w ∈ S) : gaussianWeight (1 / t) (w : V) ≤ exp (-π * (t ^ 2 * 4 ^ i)) := by
    have : (4 : ℝ) ^ i ≤ ‖(w : V)‖ ^ 2 :=
      (show (4 : ℝ) ^ i = (2 ^ i) ^ 2 by rw [← pow_mul', pow_mul]; norm_num).trans_le (by gcongr; exact (mem w hw).1)
    rw [gaussianWeight, show ‖(w : V)‖ ^ 2 / (1 / t) ^ 2 = t ^ 2 * ‖(w : V)‖ ^ 2 by field, neg_mul, neg_mul]
    gcongr
  calc ∑ w ∈ S, gaussianWeight (1 / t) (w : V) ≤ S.card * exp (-π * (t ^ 2 * 4 ^ i)) :=
        (sum_le_card_nsmul _ _ _ weight).trans_eq (nsmul_eq_mul ..)
    _ ≤ 2 * (latticeRank L + 1 : ℕ) ^ (400 * 4 ^ i) * exp (-π * (t ^ 2 * 4 ^ i)) := by
        gcongr
        exact_mod_cast radius ▸ count
    _ ≤ 1 / 4 * (1 / 2) ^ i := count_mul_weight_le (by linarith [h.one_le_rk h0]) (mod_cast wide) i

/-- The reverse Minkowski theorem: if `det W ≥ 1` for all `W ⊆ L`, then `ρ_{1/t}(L) ≤ 3/2` for
`t² ≥ 130 log (n + 1)`, where `n` is the rank. -/
theorem gaussianMass_le : gaussianMass (1 / t) (L : Set V) ≤ 3 / 2 := by
  classical
  rcases eq_or_ne L ⊥ with rfl | h0
  · rw [gaussianMass, Submodule.bot_coe, tsum_singleton, gaussianWeight_zero]
    norm_num
  refine Real.tsum_le_of_sum_le (fun _ => (gaussianWeight_pos ..).le) fun (S : Finset L) => ?_
  have long (w : L) (hw : w ≠ 0) : 1 ≤ ‖(w : V)‖ :=
    covol_span_singleton (x := (w : V)) (by simpa using hw) ▸ stable _ ((Submodule.span_singleton_le_iff_mem ..).2 w.2)
  choose! shell lower upper using fun w hw => exists_nat_pow_near (long w hw) one_lt_two
  obtain ⟨N, hN⟩ : ∃ N, ∀ w ∈ S.erase 0, shell w ∈ range N :=
    ⟨S.sup shell + 1, fun w hw => mem_range_succ_iff.2 (le_sup (mem_of_mem_erase hw))⟩
  have shells (i : ℕ) : ∑ w ∈ S.erase 0 with shell w = i, gaussianWeight (1 / t) (w : V) ≤ 1 / 4 * (1 / 2) ^ i := by
    refine shell_le h stable ht wide h0 i _ fun w hw => ?_
    obtain ⟨mem, rfl⟩ := mem_filter.1 hw
    exact ⟨lower w (ne_of_mem_erase mem), (upper w (ne_of_mem_erase mem)).le⟩
  calc ∑ w ∈ S, gaussianWeight (1 / t) (w : V)
      ≤ ∑ w ∈ insert 0 (S.erase 0), gaussianWeight (1 / t) (w : V) :=
        sum_le_sum_of_subset_of_nonneg (subset_insert_iff.2 subset_rfl) fun _ _ _ => (gaussianWeight_pos ..).le
    _ = 1 + ∑ i ∈ range N, ∑ w ∈ S.erase 0 with shell w = i, gaussianWeight (1 / t) (w : V) := by
        rw [sum_insert (notMem_erase 0 S), sum_fiberwise_of_maps_to hN, Submodule.coe_zero, gaussianWeight_zero]
    _ ≤ 1 + 1 / 4 * ∑ i ∈ range N, (1 / 2) ^ i := by
        rw [mul_sum]
        gcongr with i
        exact shells i
    _ ≤ 3 / 2 := by linarith [sum_geometric_two_le N]

end QL.ReverseMinkowski
