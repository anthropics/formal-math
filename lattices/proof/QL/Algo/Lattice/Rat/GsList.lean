/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.LLL
import QL.LinAlg.Positive.Factor

/-! # From the last coordinate to the first: rounding (size reduction, nearest plane) and enumeration as loops -/

public section

namespace QL

variable {n : ℕ}

/-- A bound for a vector whose coordinates are near a combination of the later ones. -/
theorem sum_abs_le_of_later : ∀ {n : ℕ} {m : Fin n → Fin n → ℚ} {x : Fin n → ℚ} {c M : ℚ}, 0 ≤ c → 0 ≤ M →
    (∀ j i, j ≤ i → m j i = 0) → (∀ j i, |m j i| ≤ M) → (∀ i, |x i| ≤ c + |∑ j, m j i * x j|) →
    ∑ i, |x i| ≤ c * (2 + M) ^ n
  | 0, _, _, _, _, hc, _, _, _, _ => by simpa
  | n + 1, m, x, c, M, hc, hM, h0, hm, h => by
    have ih := sum_abs_le_of_later (m := fun j i => m j.succ i.succ) (x := fun i => x i.succ) hc hM
      (fun j i l => h0 _ _ (Fin.succ_le_succ_iff.2 l)) (fun _ _ => hm _ _) fun i => by
        simpa [Fin.sum_univ_succ, h0 0 _ (Fin.zero_le _)] using h i.succ
    have h1 : |∑ j, m j 0 * x j| ≤ M * ∑ j : Fin n, |x j.succ| := by
      rw [Fin.sum_univ_succ, h0 0 0 le_rfl, zero_mul, zero_add, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hm _ _)
    have h2 : c ≤ c * (2 + M) ^ n := le_mul_of_one_le_right hc (one_le_pow₀ (by linarith))
    rw [Fin.sum_univ_succ, pow_succ]
    nlinarith [h 0, mul_le_mul_of_nonneg_left ih hM]

/-- The same with bounds that are computed from the data. -/
theorem abs_le_of_later {m : Fin n → Fin n → ℚ} {x u : Fin n → ℚ} (hu : ∀ i, 0 ≤ u i) (h0 : ∀ j i, j ≤ i → m j i = 0)
    (h : ∀ i, |x i| ≤ u i + 1 + |∑ j, m j i * x j|) (i : Fin n) :
    |x i| ≤ (∑ k, u k + 1) * (2 + ∑ j, ∑ k, |m j k|) ^ n := by
  have le {f : Fin n → ℚ} (hf : ∀ i, 0 ≤ f i) (i) : f i ≤ ∑ k, f k := Finset.single_le_sum (fun i _ => hf i) (by simp)
  have pos (j) : 0 ≤ ∑ k, |m j k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (le (fun _ => abs_nonneg _) i).trans (sum_abs_le_of_later
    (add_nonneg (Finset.sum_nonneg fun i _ => hu i) one_pos.le) (Finset.sum_nonneg fun j _ => pos j) h0
    (fun j i => (le (fun _ => abs_nonneg _) i).trans (le pos j))
    fun i => (h i).trans (by gcongr; exact le hu i))

theorem nearestPlane_apply {K : Type*} [Field K] [LinearOrder K] [FloorRing K] :
    ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) (i : Fin n),
    nearestPlane G t i = ⌈t i + ∑ j, gsMu G j i * t j - ∑ j, gsMu G j i * nearestPlane G t j - 1 / 2⌉
  | 0, _, _, i => i.elim0
  | n + 1, G, t, i => by
    induction i using Fin.cases with
    | zero => simp [nearestPlane, Fin.sum_univ_succ, mul_sub, add_sub_assoc]
    | succ i => simpa [nearestPlane, Fin.sum_univ_succ, Fin.tail] using nearestPlane_apply (schur G) (Fin.tail t) i

theorem sizeRed_apply {K : Type*} [Field K] [LinearOrder K] [FloorRing K] [IsStrictOrderedRing K] :
    ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) K) (k i : Fin n),
    sizeRed G k i = ⌈(Pi.single k 1 : Fin n → K) i - ∑ j, gsMu G j i * sizeRed G k j - 1 / 2⌉
  | 0, _, _, i => i.elim0
  | n + 1, G, k, i => by
    have h0 : ⌈(-2⁻¹ : K)⌉ = 0 := Int.ceil_eq_iff.2 (by norm_num)
    have h1 : ⌈(1 - 2⁻¹ : K)⌉ = 1 := Int.ceil_eq_iff.2 (by norm_num)
    induction k using Fin.cases with
    | zero => induction i using Fin.cases <;> simp [sizeRed, Fin.sum_univ_succ, h0, h1]
    | succ k =>
      induction i using Fin.cases with
      | zero =>
        simp only [sizeRed, lowerCons_succ_zero, round_eq, ← Int.ceil_neg, Fin.sum_univ_succ, gsMu_zero_left,
          lowerCons_succ_succ, mul_comm (gsMu G _ _)]
        congr 1
        simp [sub_eq_add_neg, add_comm]
      | succ i => simpa [sizeRed, Fin.sum_univ_succ, Pi.single_apply] using sizeRed_apply (schur G) k i

theorem mem_intsNear {c ρ : ℚ} {k : ℤ} : k ∈ intsNear c ρ ↔ (k - c) ^ 2 ≤ ρ := by
  simp only [intsNear, List.mem_filter, List.mem_map, List.mem_range, decide_eq_true_eq, and_iff_right_iff_imp]
  intro h
  have root : ρ ≤ (⌈ρ⌉₊.sqrt + 1 : ℕ) ^ 2 := (Nat.le_ceil ρ).trans (mod_cast (Nat.lt_succ_sqrt' _).le)
  obtain ⟨lower, upper⟩ := abs_le_of_sq_le_sq' (h.trans root) (by positivity)
  have h1 : ⌊c⌋ - (⌈ρ⌉₊.sqrt + 1 : ℕ) ≤ k := by
    qify at lower ⊢
    linarith [Int.floor_le c]
  have h2 : k < ⌊c⌋ + (⌈ρ⌉₊.sqrt + 2 : ℕ) := by
    qify at upper ⊢
    linarith [Int.lt_floor_add_one c]
  exact ⟨(k - (⌊c⌋ - (⌈ρ⌉₊.sqrt + 1 : ℕ))).toNat, by omega, by omega⟩

theorem nodup_intsNear (c ρ : ℚ) : (intsNear c ρ).Nodup :=
  (List.nodup_range.map fun _ _ h => by omega).filter _

theorem length_intsNear_le (c ρ : ℚ) : (intsNear c ρ).length ≤ 2 * ⌈ρ⌉₊ + 3 :=
  (List.length_filter_le ..).trans (by simpa using Nat.sqrt_le_self _)

variable (G : Matrix (Fin n) (Fin n) ℚ) (t : Fin n → ℚ) (R : ℚ)

/-- The enumeration of the coordinates from the last to the `k`-th; the earlier ones are zero. -/
@[expose] def gsPart (k : ℕ) : List (Fin n → ℤ) := ((List.finRange n).drop k).foldr (gsStep G t R) [0]

/-- The enumeration from the last coordinate to the first (P01 Construction 11.13). -/
@[expose] def gsList : List (Fin n → ℤ) := gsPart G t R 0

theorem gsPart_eq (k : Fin n) : gsPart G t R k = gsStep G t R k (gsPart G t R (k + 1)) := by
  rw [gsPart, List.drop_eq_getElem_cons (by simp)]
  simp [gsPart]

theorem gsPart_top : gsPart G t R n = [0] := by rw [gsPart, List.drop_of_length_le (by simp), List.foldr_nil]

variable {G t R}

theorem mem_gsPart {k : ℕ} (hk : k ≤ n) {z : Fin n → ℤ} : z ∈ gsPart G t R k ↔ ∀ i : Fin n,
    if i < k then z i = 0 else (z i - (t i + gsCenter G (fun j => z j - t j) i)) ^ 2 ≤ R / gsSq G i := by
  induction hk using Nat.decreasingInduction generalizing z with
  | self => simp [gsPart_top, funext_iff]
  | of_succ k hk ih =>
    lift k to Fin n using hk
    have hc (z : Fin n → ℤ) (a : ℤ) {i} (hi : k ≤ i) :
        gsCenter G (fun j => Function.update z k a j - t j) i = gsCenter G (fun j => z j - t j) i :=
      congrArg _ (Finset.sum_congr rfl fun j _ => by
        rcases eq_or_ne j k with rfl | h <;> simp [gsMu_eq_zero G hi, *])
    simp only [gsPart_eq, gsStep, List.mem_flatMap, List.mem_map, mem_intsNear, ih]
    refine ⟨?_, fun h => ⟨Function.update z k 0, fun i => ?_, z k, by simpa [hc] using h k, by simp⟩⟩
    · rintro ⟨z, hz, a, ha, rfl⟩ i
      rcases lt_trichotomy i k with l | rfl | l
      · simpa [l, l.ne, l.le, Nat.lt_succ_iff] using hz i
      · simpa [hc]
      · simpa [l.not_gt, l.not_ge, l.ne', hc _ _ l.le, Nat.lt_succ_iff] using hz i
    · rcases lt_trichotomy i k with l | rfl | l
      · simpa [l, l.ne, l.le, Nat.lt_succ_iff] using h i
      · simp
      · simpa [l.not_gt, l.not_ge, l.ne', hc _ _ l.le, Nat.lt_succ_iff] using h i

theorem abs_le_of_mem_gsPart {k : ℕ} (hk : k ≤ n) {z : Fin n → ℤ} (hz : z ∈ gsPart G t R k) (i : Fin n) : |(z i : ℚ)| ≤
    (∑ k, (|t k + ∑ j, gsMu G j k * t j| + |R / gsSq G k|) + 1) * (2 + ∑ j, ∑ k, |gsMu G j k|) ^ n := by
  refine abs_le_of_later (x := fun i => z i) (fun _ => by positivity) (fun _ _ => gsMu_eq_zero G) (fun i => ?_) i
  have h := (mem_gsPart hk).1 hz i
  split_ifs at h
  · rw [h, Int.cast_zero, abs_zero]
    positivity
  · simp only [gsCenter, mul_sub, Finset.sum_sub_distrib] at h
    generalize ∑ j, gsMu G j i * z j = a, ∑ j, gsMu G j i * t j = b, R / gsSq G i = ρ at *
    have : |z i - (t i + -(a - b))| ≤ ρ + 1 := abs_le.2 ⟨by nlinarith [sq_nonneg (z i - (t i + -(a - b)) + 1 / 2)],
      by nlinarith [sq_nonneg (z i - (t i + -(a - b)) - 1 / 2)]⟩
    grind

/-- The list holds the `z` for which every component of `z - t` along a Gram-Schmidt vector has squared norm at most
`R`. -/
theorem mem_gsList (h0 : ∀ i, 0 < gsSq G i) {z : Fin n → ℤ} :
    z ∈ gsList G t R ↔ ∀ i, gsSq G i * (z i - t i - gsCenter G (fun j => z j - t j) i) ^ 2 ≤ R := by
  simp [gsList, mem_gsPart, le_div_iff₀' (h0 _), sub_add_eq_sub_sub]

theorem mem_gsList_of_quad_le (hG : G.PosDef) {z : Fin n → ℤ} (h : quad G (fun j => z j - t j) ≤ R) :
    z ∈ gsList G t R :=
  (mem_gsList (gsSq_pos hG)).2 fun i => (gsSq_mul_sub_sq_le_quad hG (fun j => z j - t j) i).trans h

theorem nodup_gsPart {k : ℕ} (hk : k ≤ n) : (gsPart G t R k).Nodup := by
  induction hk using Nat.decreasingInduction with
  | self => simp [gsPart_top]
  | of_succ k hk ih =>
    lift k to Fin n using hk
    rw [gsPart_eq, gsStep, List.nodup_flatMap]
    refine ⟨fun z _ => (nodup_intsNear ..).map (Function.update_injective z k), ih.imp_of_mem fun {z z'} h h' ne => ?_⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_map]
    rintro _ ⟨a, -, rfl⟩ ⟨a', -, e⟩
    refine ne (funext fun i => ?_)
    rcases eq_or_ne i k with rfl | hi
    · have h := (mem_gsPart i.2).1 h i
      have h' := (mem_gsPart i.2).1 h' i
      simp_all
    · simpa [hi] using congrFun e.symm i

theorem nodup_gsList : (gsList G t R).Nodup := nodup_gsPart n.zero_le

end QL
