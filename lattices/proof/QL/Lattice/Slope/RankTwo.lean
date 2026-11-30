/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Slope.Polygon

/-! # Rank two and degree zero (P01 Section 18, Example 25.3) -/

public section

namespace QL.Degree

variable {α : Type} [Lattice α] [BoundedOrder α] (D : Degree α) {w : α} (hr : D.rk ⊤ = 2)
include hr

theorem rk_eq_one (h0 : w ≠ ⊥) (h1 : w ≠ ⊤) : D.rk w = 1 := by
  have above := D.rk_strictMono h0.bot_lt
  have below := D.rk_strictMono h1.lt_top
  have zero := D.rk_bot
  omega

variable (hd : D.deg ⊤ = 0)
include hd

/-- A line of positive degree is a term (P01 Lemma 10.11), the only one between `⊥` and `⊤`. -/
theorem term_one_eq (h1 : D.rk w = 1) (h : 0 < D.deg w) : D.len = 2 ∧ D.term 1 = w := by
  obtain ⟨isTerm, ne_bot, ne_top⟩ :=
    D.isTerm_of_concave (w := w) (by omega) (by omega) D.concave_polygon (fun g => D.dmax_le_polygon)
    (by rw [h1, D.polygon_zero, ← hr.trans one_add_one_eq_two.symm, D.polygon_top, hd]; linarith)
  obtain ⟨i, hi, rfl⟩ := D.isTerm_iff.1 isTerm
  have i_ne : i ≠ 0 := by rintro rfl; exact ne_bot rfl
  have i_lt : ¬D.len ≤ i := mt D.term_eq_top_iff.2 ne_top
  have len_le := D.len_le_rk
  obtain rfl : i = 1 := by omega
  exact ⟨by omega, rfl⟩

theorem semistable_of_lines (h : ∀ w, D.rk w = 1 → D.deg w ≤ 0) : D.Semistable := by
  refine ⟨bot_lt_iff_ne_bot.2 fun e => by simpa [← e, hr] using D.rk_bot, fun w h0 _ => ?_⟩
  obtain rfl | h1 := eq_or_ne w ⊤
  · rfl
  rw [slope_bot, slope_bot, hd, zero_div]
  exact div_nonpos_of_nonpos_of_nonneg (h w (D.rk_eq_one hr h0.ne' h1)) (Nat.cast_nonneg _)

end QL.Degree
