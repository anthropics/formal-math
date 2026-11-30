/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Polygon.Interp

/-! # The vertices of the graph of a concave interpolation -/

public section

namespace QL

open Set

variable {n : ℕ} {p : ℕ → ℝ} {x : ℝ}

section

variable {q : ℝ → ℝ} (hp : ConcaveUpTo n p) (hq : ∀ x ∈ Icc 0 (n : ℝ), q x = interp p x)
include hp hq

/-- An extreme point of the region below the graph lies over an end or a break. -/
private theorem ConcaveUpTo.exists_break_of_extreme (h : (x, q x) ∈ (under n q).extremePoints ℝ) :
    ∃ g ≤ n, x = g ∧ IsVertex n p g := by
  have val {g : ℕ} (hg : g ≤ n) : q g = p g := (hq _ (natCast_mem_Icc hg)).trans (interp_nat p g)
  have point_mem {g : ℕ} (hg : g ≤ n) : ((g : ℝ), p g) ∈ under n q := ⟨natCast_mem_Icc hg, (val hg).ge⟩
  obtain ⟨⟨hx, -⟩, h⟩ := mem_extremePoints_iff_left.1 h
  by_cases hn : n = 0
  · exact ⟨0, n.zero_le, by simpa [hn] using hx, .inl rfl⟩
  obtain ⟨j, hj, h₁, h₂⟩ := exists_mem_step hn hx
  have mid {g : ℕ} (h₀ : g ≠ 0) (hg : g < n) (e : x = g) : p (g - 1) + p (g + 1) < 2 * p g := by
    obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h₀
    refine (hp g (by omega)).lt_of_ne fun e' => ?_
    have midpoint : (x, q x) ∈ openSegment ℝ ((g : ℝ), p g) (((g + 2 : ℕ) : ℝ), p (g + 2)) := by
      refine ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, add_halves 1, ?_⟩
      rw [e, val hg.le]
      ext <;> simp <;> linarith
    simpa [e] using congrArg Prod.fst (h _ (point_mem (by omega)) _ (point_mem (by omega)) midpoint)
  rcases h₁.eq_or_lt with e | h₁
  · exact ⟨j, hj.le, e.symm, (em (j = 0)).imp_right fun h₀ => .inr (mid h₀ hj e.symm)⟩
  rcases h₂.eq_or_lt with e | h₂
  · exact ⟨j + 1, hj, by simpa using e, .inr ((em (j + 1 = n)).imp_right fun h₀ =>
      mid j.succ_ne_zero (by omega) (by simpa using e))⟩
  have inside : (x, q x) ∈ openSegment ℝ ((j : ℝ), p j) (((j + 1 : ℕ) : ℝ), p (j + 1)) :=
    ⟨j + 1 - x, x - j, sub_pos.2 h₂, sub_pos.2 h₁, by ring, hq x hx ▸ graph_interp h₁.le h₂.le⟩
  exact absurd (congrArg Prod.fst (h _ (point_mem hj.le) _ (point_mem hj) inside)) h₁.ne

/-- The points of the graph over the ends and the breaks are extreme: each is alone on a supporting line. -/
private theorem ConcaveUpTo.extreme_of_break {g : ℕ} (hg : g ≤ n) (h : IsVertex n p g) :
    ((g : ℝ), p g) ∈ (under n q).extremePoints ℝ := by
  obtain ⟨t, strict⟩ := hp.exists_slope hg h
  let ℓ : ℝ × ℝ →ₗ[ℝ] ℝ := .snd .. - t • .fst ..
  have convex : Convex ℝ (insert ((g : ℝ), p g) {z | ℓ z < ℓ (g, p g)}) := by
    refine convex_iff_openSegment_subset.2 ?_
    rintro z hz w hw _ ⟨a, b, ha, hb, hab, rfl⟩
    have split : ℓ (g, p g) = a * ℓ (g, p g) + b * ℓ (g, p g) := by rw [← add_mul, hab, one_mul]
    rcases hz with rfl | hz <;> rcases hw with rfl | hw
    · exact .inl (Convex.combo_self hab _)
    all_goals
      refine .inr ?_
      simp only [mem_ofPred, map_add, map_smul, smul_eq_mul] at *
      nlinarith
  have below (z) (hz : z ∈ under n q) : z = (↑g, p g) ∨ ℓ z < ℓ (g, p g) := by
    have top := graph_interp_mem convex (fun k hk => (em (k = g)).imp (by rintro rfl; rfl) (strict k hk)) hz.1
    rcases (hz.2.trans_eq (hq _ hz.1)).eq_or_lt with on | lt
    · rwa [← on] at top
    · have lower : ℓ z < ℓ (z.1, interp p z.1) := sub_lt_sub_right lt _
      exact .inr (top.elim (· ▸ lower) lower.trans)
  refine mem_extremePoints_iff_left.2 ⟨⟨natCast_mem_Icc hg, (hq _ (natCast_mem_Icc hg)).trans (interp_nat p g) |>.ge⟩,
    fun z hz w hw ⟨a, b, ha, hb, hab, e⟩ => (below z hz).resolve_right fun lt => ?_⟩
  have le : ℓ w ≤ ℓ (g, p g) := (below w hw).elim (fun e => (congrArg ℓ e).le) le_of_lt
  have mean : a * ℓ z + b * ℓ w = (a + b) * ℓ (g, p g) := by simp [hab, ← e]
  nlinarith

end

/-- The vertices of the graph of the interpolation. -/
theorem ConcaveUpTo.mem_extremePoints_iff (hp : ConcaveUpTo n p) {q : ℝ → ℝ}
    (hq : ∀ x ∈ Icc 0 (n : ℝ), q x = interp p x) {z : ℝ × ℝ} :
    z ∈ (under n q).extremePoints ℝ ↔ ∃ g ≤ n, IsVertex n p g ∧ z = ((g : ℝ), p g) := by
  obtain ⟨x, y⟩ := z
  refine ⟨fun h => ?_, ?_⟩
  · have below : y ≤ q x := h.1.2
    have midpoint : (x, y) ∈ openSegment ℝ (x, q x) (x, 2 * y - q x) :=
      ⟨1 / 2, 1 / 2, one_half_pos, one_half_pos, add_halves 1, by ext <;> simp <;> ring⟩
    have end_eq : (x, q x) = (x, y) :=
      h.2 (x₁ := (x, q x)) ⟨h.1.1, le_rfl⟩ (x₂ := (x, 2 * y - q x)) ⟨h.1.1, by linarith⟩ midpoint
    obtain rfl : q x = y := (Prod.mk.inj end_eq).2
    obtain ⟨g, hg, rfl, hv⟩ := hp.exists_break_of_extreme hq h
    exact ⟨g, hg, hv, by rw [hq _ h.1.1, interp_nat]⟩
  · rintro ⟨g, hg, hv, ⟨⟩⟩
    exact hp.extreme_of_break hq hg hv

end QL
