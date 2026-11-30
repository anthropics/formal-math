/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Field.Half
import Mathlib.Data.Fintype.Order
import QL.Num.Nat.Pow

/-! # How errors propagate through sums, products, quotients and suprema -/

public section

open Finset

variable {ι : Type*} {s : Finset ι} {α β ε A B M c : ℝ}

theorem Finset.norm_sum_sub_sum_le {E : Type*} [SeminormedAddCommGroup E] {f g : ι → E} (h : ∀ i ∈ s, ‖f i - g i‖ ≤ ε) :
    ‖∑ i ∈ s, f i - ∑ i ∈ s, g i‖ ≤ #s * ε := by
  simpa [dist_eq_norm] using dist_sum_sum_le_of_le s (d := fun _ => ε) (by simpa [dist_eq_norm] using h)

theorem norm_mul_sub_mul_le {R : Type*} [SeminormedRing R] {a b a' b' : R} (ha : ‖a' - a‖ ≤ α)
    (hb : ‖b' - b‖ ≤ β) (hA : ‖a‖ ≤ A) (hB : ‖b'‖ ≤ B) : ‖a' * b' - a * b‖ ≤ α * B + A * β := by
  rw [show a' * b' - a * b = (a' - a) * b' + a * (b' - b) by noncomm_ring]
  exact norm_add_le_of_le (norm_mul_le_of_le ha hB) (norm_mul_le_of_le hA hb)

/-- The error of a quotient `u / v`, where `u` is near `q v₀` and `v` is near `v₀`. -/
theorem norm_div_sub_le {F : Type*} [NormedField F] {u v v₀ q : F} (hu : ‖u - q * v₀‖ ≤ α) (hv : ‖v - v₀‖ ≤ β)
    (hc : 0 < c) (le : c ≤ ‖v‖) : ‖u / v - q‖ ≤ (α + ‖q‖ * β) / c := by
  have ne := norm_pos_iff.1 (hc.trans_le le)
  have numerator : ‖u - q * v₀ - q * (v - v₀)‖ ≤ α + ‖q‖ * β := norm_sub_le_of_le hu (norm_mul_le_of_le le_rfl hv)
  rw [show u / v - q = (u - q * v₀ - q * (v - v₀)) / v by field_simp; ring, norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans numerator) numerator hc le

theorem norm_inv_sub_inv_le {F : Type*} [NormedField F] {x y : F} (h : ‖x - y‖ ≤ ε) (hc : 0 < c) (hy : c ≤ ‖y‖)
    (hε : 2 * ε ≤ c) : ‖x⁻¹ - y⁻¹‖ ≤ ε * (2 / c ^ 2) := by
  have hx : c / 2 ≤ ‖x‖ := by linarith [norm_sub_norm_le y x, norm_sub_rev y x]
  have exact : ‖1 - y⁻¹ * y‖ ≤ 0 := by simp [norm_pos_iff.1 (hc.trans_le hy)]
  calc ‖x⁻¹ - y⁻¹‖ ≤ (0 + ‖y⁻¹‖ * ε) / (c / 2) := one_div x ▸ norm_div_sub_le exact h (half_pos hc) hx
    _ ≤ (0 + c⁻¹ * ε) / (c / 2) := by rw [norm_inv]; gcongr; exact (norm_nonneg _).trans h
    _ = _ := by field

section
variable {R : Type*} [NormedCommRing R] [NormOneClass R] {f g : ι → R}

theorem Finset.norm_prod_sub_prod_le (hM : 1 ≤ M) (hf : ∀ i ∈ s, ‖f i‖ ≤ M) (hg : ∀ i ∈ s, ‖g i‖ ≤ M) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ M ^ #s * ∑ i ∈ s, ‖f i - g i‖ := by
  induction s using cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [forall_mem_cons] at hf hg
    have hprod : ‖∏ i ∈ s, g i‖ ≤ M ^ #s * M :=
      calc _ ≤ ∏ i ∈ s, ‖g i‖ := s.norm_prod_le g
        _ ≤ ∏ _i ∈ s, M := prod_le_prod₀ (fun _ _ => norm_nonneg _) hg.2
        _ ≤ _ := prod_const M ▸ le_mul_of_one_le_right (by positivity) hM
    rw [prod_cons, prod_cons, sum_cons, card_cons]
    rw [mul_comm (f a), mul_comm (g a)]
    exact (norm_mul_sub_mul_le (ih hf.2 hg.2) le_rfl hprod hf.1).trans_eq (by ring)

/-! ## Errors at most one, numbers at most `M` -/

theorem Finset.norm_prod_sub_prod_le_pow (h : ∀ j ∈ s, ‖f j - g j‖ ≤ ε) (h0 : 0 ≤ ε) (hε : ε ≤ 1)
    (hg : ∀ j ∈ s, ‖g j‖ ≤ M) (hM : 1 ≤ M) : ‖∏ j ∈ s, f j - ∏ j ∈ s, g j‖ ≤ ε * (4 * M) ^ #s := by
  have hf (j) (hj : j ∈ s) : ‖f j‖ ≤ 2 * M := by linarith [norm_sub_norm_le (f j) (g j), h j hj, hg j hj]
  calc _ ≤ (2 * M) ^ #s * ∑ j ∈ s, ‖f j - g j‖ :=
        norm_prod_sub_prod_le (by linarith) hf fun j hj => by linarith [hg j hj]
    _ ≤ (2 * M) ^ #s * (#s * ε) := by gcongr; exact (sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul ..)
    _ ≤ (2 * M) ^ #s * (2 ^ #s * ε) := by gcongr; exact (#s).cast_le_two_pow
    _ = _ := by rw [show 4 * M = 2 * M * 2 by ring, mul_pow (2 * M)]; ring

end

theorem norm_mul_sub_mul_le_mul {R : Type*} [SeminormedRing R] {x y a b : R} (h : ‖x - a‖ ≤ ε) (h' : ‖y - b‖ ≤ ε)
    (hε : ε ≤ 1) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (hM : 1 ≤ M) : ‖x * y - a * b‖ ≤ ε * (4 * M) := by
  have hy : ‖y‖ ≤ 2 * M := by linarith [norm_sub_norm_le y b]
  refine (norm_mul_sub_mul_le h h' ha hy).trans ?_
  nlinarith [(norm_nonneg _).trans h]

/-! ## Binary digits -/

/-- An approximation has at most one binary digit more than a bound for the number. -/
theorem norm_le_two_pow_succ {E : Type*} [SeminormedAddCommGroup E] {x y : E} {k m : ℕ} (near : ‖y - x‖ ≤ 2⁻¹ ^ k)
    (le : ‖x‖ ≤ 2 ^ m) : ‖y‖ ≤ 2 ^ (m + 1) := by
  linarith [norm_sub_norm_le y x, half_pow_le_one (K := ℝ) k, one_le_pow₀ (n := m) (one_le_two (α := ℝ)),
    pow_succ (2 : ℝ) m]

theorem List.abs_sum_le_two_pow {K : Type*} [Ring K] [LinearOrder K] [IsStrictOrderedRing K] {l : List K} {m : ℕ}
    (h : ∀ x ∈ l, |x| ≤ 2 ^ m) : |l.sum| ≤ 2 ^ (l.length + m) :=
  calc |l.sum| ≤ (l.map abs).sum := le_sum_of_subadditive _ abs_zero.le abs_add_le l
    _ ≤ (l.map abs).length • 2 ^ m := sum_le_length_nsmul _ _ (forall_mem_map.2 h)
    _ ≤ _ := by grw [length_map, nsmul_eq_mul, Nat.cast_le_two_pow, pow_add]

/-! ## Real numbers -/

/-- The hybrid argument for numbers. -/
theorem abs_sub_le_mul_of_steps {a : ℕ → ℝ} {n : ℕ} (h : ∀ i < n, |a i - a (i + 1)| ≤ ε) : |a 0 - a n| ≤ n * ε := by
  simpa [Real.dist_eq] using dist_le_range_sum_of_dist_le (f := a) n (d := fun _ => ε) (h _)

/-- Two families, each term of which is near a term of the other one, have nearly the same supremum. -/
theorem abs_iSup_sub_iSup_le {κ : Type*} [Nonempty ι] [Finite κ] {f : ι → ℝ} {f' : κ → ℝ}
    (near : ∀ a, ∃ b, |f a - f' b| ≤ c) (near' : ∀ b, ∃ a, |f a - f' b| ≤ c) : |(⨆ a, f a) - ⨆ b, f' b| ≤ c := by
  have := (near (Classical.arbitrary ι)).nonempty
  have le (a) : f a ≤ (⨆ b, f' b) + c :=
    have ⟨b, hb⟩ := near a
    by linarith [(abs_le.1 hb).2, Finite.le_ciSup f' b]
  have le' (b) : f' b ≤ (⨆ a, f a) + c :=
    have ⟨a, ha⟩ := near' b
    by linarith [(abs_le.1 ha).1, le_ciSup ⟨_, Set.forall_mem_range.2 le⟩ a]
  exact abs_le.2 ⟨by linarith [ciSup_le le'], by linarith [ciSup_le le]⟩
