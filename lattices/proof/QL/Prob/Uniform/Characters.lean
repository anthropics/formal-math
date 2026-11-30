/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Group
public import QL.Algebra.Circle.Characters
import QL.Prob.Uniform.Residues

/-! # The value of a character at a uniform element: for a character of order `o` it is uniform on `o⁻¹ℤ/ℤ` -/

public section

open Finset

namespace PMF

variable {α : Type*} [AddGroup α] [Fintype α] (χ : α →+ UnitAddCircle) {θ : ℝ}

/-- A character with `o` values is uniform on `o⁻¹ℤ/ℤ`. -/
theorem map_uniform_char {o : ℕ} [NeZero o] (card : Nat.card χ.range = o) :
    (uniformOfFintype α).map χ = (uniformOfFintype (ZMod o)).map ZMod.toAddCircle :=
  map_uniform_hom_congr χ (QL.eq_range_toAddCircle card)

private theorem pr_char_le {S : Set UnitAddCircle} {T : ℕ}
    (small : ∀ t ∈ S, ‖t‖ * Nat.card χ.range < T + 1) :
    (uniformOfFintype α).prob {a | χ a ∈ S} ≤ (2 * T + 1) / Nat.card χ.range := by
  have : Finite χ.range := Set.finite_range χ
  have : NeZero (Nat.card χ.range) := ⟨Nat.card_pos.ne'⟩
  refine ((pr_map ..).symm.trans (congrArg (·.prob S) (map_uniform_char χ rfl))).trans_le ?_
  refine (pr_map ..).trans_le (le_trans (pr_mono _ fun k hk => ?_) (QL.pr_uniformLaw_near 0 T))
  have abs_lt := small _ hk
  rw [ZMod.norm_toAddCircle, div_mul_cancel₀ _ (NeZero.ne _)] at abs_lt
  exact ⟨k.valMinAbs, mem_Icc.2 (abs_le.1 (Int.lt_add_one_iff.1 (mod_cast abs_lt))), by simp⟩

/-- At most `2 ⌈θ o⌉ - 1` elements of `o⁻¹ℤ/ℤ` are at distance below `θ` from `0`. -/
theorem pr_norm_char_lt (hθ : 0 < θ) : (uniformOfFintype α).prob {a | ‖χ a‖ < θ} ≤
    (2 * ⌈θ * Nat.card χ.range⌉₊ - 1) / Nat.card χ.range := by
  have : Finite χ.range := Set.finite_range χ
  have card_pos : (0 : ℝ) < Nat.card χ.range := mod_cast Nat.card_pos
  obtain ⟨T, hT⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (mul_pos hθ card_pos))
  refine (pr_char_le χ (S := {t | ‖t‖ < θ}) (T := T) fun t ht => ?_).trans_eq (by rw [hT]; push_cast; ring)
  exact (mul_lt_mul_of_pos_right ht card_pos).trans_le ((Nat.le_ceil _).trans_eq (mod_cast hT))

/-- Of `o⁻¹ℤ/ℤ`, `o ≥ 2`, only `2 ⌈o/8⌉ - 1 ≤ o/2` elements are at distance below `1/8` from `0`. -/
theorem pr_norm_char_lt_eighth (ne : χ ≠ 0) : (uniformOfFintype α).prob {a | ‖χ a‖ < 1 / 8} ≤ 1 / 2 := by
  have : Finite χ.range := Set.finite_range χ
  have two_le : 2 ≤ Nat.card χ.range := χ.range.one_lt_card_iff_ne_bot.2 (mt AddMonoidHom.range_eq_bot_iff.1 ne)
  refine (pr_norm_char_lt χ (by norm_num)).trans ?_
  generalize Nat.card χ.range = o at *
  have ceil : ⌈1 / 8 * (o : ℝ)⌉₊ ≤ (o + 7) / 8 := Nat.ceil_le.2 (by
    rw [one_div_mul_eq_div, div_le_iff₀ (by norm_num)]
    exact_mod_cast by omega)
  have count : (2 * (2 * ⌈1 / 8 * (o : ℝ)⌉₊) : ℝ) ≤ o + 2 := mod_cast by omega
  rw [div_le_iff₀ (by positivity)]
  linarith

end PMF
