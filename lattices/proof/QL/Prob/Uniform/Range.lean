/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Set
import QL.Prob.Pmf.Bits
import Mathlib.Data.Int.CardIntervalMod

/-! # Uniform numbers below a bound -/

public section

open scoped ENNReal

namespace QL

variable {a p : ℕ}

theorem uniformBelow_eq (a : ℕ) [NeZero a] : uniformBelow a = (PMF.uniformOfFintype (Fin a)).map (↑) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
  rfl

/-- A type that is numbered by `0, …, a - 1`. -/
theorem map_uniformBelow {β : Type} [Fintype β] [Nonempty β] (ha : a ≠ 0) {f : ℕ → β}
    (hf : Function.Bijective fun i : Fin a => f i) :
    (uniformBelow a).map f = .uniformOfFintype β := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  exact (PMF.map_comp ..).trans (PMF.map_uniform_of_bijective hf)

theorem map_uniformBelow_zmod (q : ℕ) [NeZero q] : (uniformBelow q).map (↑) = PMF.uniformOfFintype (ZMod q) :=
  map_uniformBelow (NeZero.ne q) ((Fintype.bijective_iff_surjective_and_card _).2
    ⟨fun x => ⟨⟨x.val, x.val_lt⟩, ZMod.natCast_zmod_val x⟩, by simp⟩)

theorem uniformBelow_eq_uniformOnSet (ha : 1 ≤ a) : uniformBelow a = PMF.uniformOnSet (Finset.range a) := by
  have : NeZero a := ⟨by omega⟩
  rw [uniformBelow_eq, PMF.map_uniform_of_injective Fin.val_injective]
  exact PMF.uniformOnSet_congr (by simp)

theorem uniformBelow_apply (ha : 1 ≤ a) (x : ℕ) : uniformBelow a x = if x < a then (a : ℝ≥0∞)⁻¹ else 0 := by
  simp [uniformBelow_eq_uniformOnSet ha, PMF.uniformOnSet_apply ⟨0, Finset.mem_range.2 ha⟩]

theorem mem_support_uniformBelow (ha : 1 ≤ a) {x : ℕ} : x ∈ (uniformBelow a).support ↔ x < a := by
  simp [uniformBelow_apply ha]

theorem real_uniformBelow (ha : 1 ≤ a) (x : ℕ) : (uniformBelow a).real x = if x < a then (a : ℝ)⁻¹ else 0 := by
  simp [uniformBelow_eq_uniformOnSet ha, PMF.real_uniformOnSet ⟨0, Finset.mem_range.2 ha⟩]

open Classical in
theorem pr_uniformBelow (ha : 1 ≤ a) (A : Set ℕ) :
    (uniformBelow a).prob A = ((Finset.range a).filter (· ∈ A)).card / a := by
  rw [uniformBelow_eq_uniformOnSet ha, PMF.pr_uniformOnSet ⟨0, Finset.mem_range.2 ha⟩, Finset.card_range]

theorem pr_uniformBelow_Iio (ha : 1 ≤ a) (k : ℕ) : (uniformBelow a).prob (.Iio k) = (min a k : ℕ) / a := by
  rw [pr_uniformBelow ha, ← Finset.card_range (min a k)]
  congr 3
  ext
  simp

/-- A uniform point of the grid `a⁻¹ ℤ ∩ [0, 1)` is less than `θ` about as often as a uniform real number. -/
theorem le_pr_uniformBelow_lt (ha : 1 ≤ a) {θ : ℝ} (h : θ ≤ 1) : θ ≤ (uniformBelow a).prob {u | (u / a : ℝ) < θ} := by
  have pos : (0 : ℝ) < a := mod_cast ha
  simp only [div_lt_iff₀ pos, ← Nat.lt_ceil, Set.Iio_def, pr_uniformBelow_Iio ha, le_div_iff₀ pos, Nat.cast_min]
  exact le_min (mul_le_of_le_one_left pos.le h) (Nat.le_ceil _)

theorem pr_uniformBelow_le_le (ha : 1 ≤ a) {θ : ℝ} (h : 0 ≤ θ) :
    (uniformBelow a).prob {u | (u / a : ℝ) ≤ θ} ≤ θ + 1 / a := by
  have pos : (0 : ℝ) < a := mod_cast ha
  have scaled := mul_nonneg h pos.le
  simp only [div_le_iff₀ pos, ← Nat.le_floor_iff scaled, ← Nat.lt_add_one_iff, Set.Iio_def, pr_uniformBelow_Iio ha,
    add_mul, div_mul_cancel₀ _ pos.ne']
  push_cast
  exact (min_le_right ..).trans (add_le_add_left (Nat.floor_le scaled) 1)

theorem le_pr_uniformBelow_Ico (ha : 1 ≤ a) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 1) :
    y - x - 1 / a ≤ (uniformBelow a).prob {u | (u / a : ℝ) ∈ Set.Ico x y} := by
  have cover : {u : ℕ | (u / a : ℝ) < y} ⊆ {u | (u / a : ℝ) ≤ x} ∪ {u | (u / a : ℝ) ∈ Set.Ico x y} :=
    fun u hu => (le_total _ x).imp_right (⟨·, hu⟩)
  linarith [le_pr_uniformBelow_lt ha hy, pr_uniformBelow_le_le ha hx, ((uniformBelow a).pr_mono cover).trans
    (PMF.pr_union_le ..)]

/-- A uniform integer in `[0, M)`, reduced modulo `a`: each residue has at least `M/a - 1` preimages. -/
theorem tv_map_mod (ha : 1 ≤ a) {M : ℕ} (hM : 1 ≤ M) :
    ((uniformBelow M).map (· % a)).totalVariation (uniformBelow a) ≤ a / M := by
  refine PMF.tv_le_of_real_le fun r => ?_
  rw [real_uniformBelow ha]
  split_ifs with lt
  · have count : M / a ≤ ((Finset.range M).filter (· % a = r)).card := by
      refine (Nat.le_add_right ..).trans ((Nat.count_modEq_card M ha r).ge.trans_eq ?_)
      simp [Nat.count_eq_card_filter_range, Nat.ModEq, Nat.mod_eq_of_lt lt]
    have floor : (M / a : ℝ) - 1 ≤ (M / a : ℕ) := by
      rw [sub_le_iff_le_add, div_le_iff₀' (by positivity)]
      exact_mod_cast (Nat.lt_mul_div_succ M ha).le
    rw [PMF.real_map, pr_uniformBelow hM]
    calc _ = ((M / a : ℝ) - 1) / M := by field_simp
      _ ≤ _ := by grw [floor, count]; simp
  · simpa using PMF.real_nonneg ..

/-- P02 Fact A.1 (a), Bernoulli variables, for a real threshold `θ'`. -/
theorem tv_bernoulliReal_real {θ θ' e : ℝ} (h : θ ∈ Set.Icc 0 1) (he : |θ' - θ| ≤ e) (p : ℕ) :
    ((uniformBelow (2 ^ p)).map fun x : ℕ => decide ((x : ℝ) / 2 ^ p < θ')).totalVariation (PMF.bernoulliReal θ) ≤
      e + 2⁻¹ ^ p := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 he
  let below : Set ℕ := {u | (u / (2 ^ p : ℕ) : ℝ) < θ'}
  have lower : θ - e ≤ (uniformBelow (2 ^ p)).prob below :=
    (le_pr_uniformBelow_lt Nat.one_le_two_pow (by linarith [h.2])).trans
      (PMF.pr_mono _ fun u hu => lt_of_lt_of_le (b := θ - e) hu (by linarith))
  have upper : (uniformBelow (2 ^ p)).prob below ≤ θ + e + 1 / (2 ^ p : ℕ) :=
    (PMF.pr_mono _ fun u hu => (le_of_lt hu).trans (sub_le_iff_le_add'.1 h₂)).trans
      (pr_uniformBelow_le_le Nat.one_le_two_pow (by linarith [h.1]))
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, ← inv_pow] at upper
  rw [PMF.tv_bool, (PMF.real_bernoulliReal h).1, ← PMF.pr_singleton, PMF.pr_map,
    show _ ⁻¹' {true} = below by ext; simp [below], abs_le]
  constructor <;> linarith [pow_pos (inv_pos.2 (two_pos (α := ℝ))) p]

end QL
