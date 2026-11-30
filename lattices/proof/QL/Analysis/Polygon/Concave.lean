/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Slopes

/-! # Concave functions on `{0, …, r}` (P01 Definition 10.9) -/

public section

namespace QL

namespace ConcaveUpTo

variable {r a g b : ℕ} {u v : ℕ → ℝ}

theorem add (hu : ConcaveUpTo r u) (hv : ConcaveUpTo r v) : ConcaveUpTo r fun g => u g + v g :=
  fun g hg => by linarith [hu g hg, hv g hg]

theorem const_mul (hu : ConcaveUpTo r u) {c : ℝ} (hc : 0 ≤ c) : ConcaveUpTo r fun g => c * u g :=
  fun g hg => by nlinarith [hu g hg]

theorem mono (hu : ConcaveUpTo r u) {r' : ℕ} (h : r' ≤ r) : ConcaveUpTo r' u :=
  fun g hg => hu g (hg.trans h)

/-- The differences decrease. -/
theorem diff_le (hu : ConcaveUpTo r u) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ r) :
    u (b + 1) - u b ≤ u (a + 1) - u a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => linarith [hu b hb, ih (by omega)]

/-- Of two pairs of points with the same sum, the outer pair has the smaller sum of values. -/
theorem outer_le_inner (hu : ConcaveUpTo r u) {m a b M : ℕ} (ha : m ≤ a) (hb : m ≤ b) (sum : M + m = a + b)
    (hM : M ≤ r) : u m + u M ≤ u a + u b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain rfl : M = b + k := by omega
  clear ha sum
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [← add_assoc, ← add_assoc]
    linarith [ih (by omega), hu.diff_le (Nat.add_le_add_right hb k) hM]

/-- `u(g - c) + u(g + c) ≤ 2 u(g)` -/
theorem pair_le (hu : ConcaveUpTo r u) {g c : ℕ} (hc : c ≤ g) (h : g + c ≤ r) :
    u (g - c) + u (g + c) ≤ 2 * u g :=
  two_mul (u g) ▸ hu.outer_le_inner (by omega) (by omega) (by omega) h

theorem affine (r : ℕ) (x t : ℝ) : ConcaveUpTo r fun g => x + t * g := fun g _ => by push_cast; linarith

/-- To the right of `a` the function stays below the line through its points at `a` and `a + 1`. -/
theorem le_right (hu : ConcaveUpTo r u) (hab : a ≤ b) (hb : b ≤ r) :
    u b ≤ u a + ((b : ℝ) - a) * (u (a + 1) - u a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h ih => push_cast; linarith [hu.diff_le h hb, ih (by omega)]

/-- To the left of `b + 1` it stays below the line through its points at `b` and `b + 1`. -/
theorem le_left (hu : ConcaveUpTo r u) (hab : a ≤ b + 1) (hb : b + 1 ≤ r) :
    u a ≤ u (b + 1) - ((b : ℝ) + 1 - a) * (u (b + 1) - u b) := by
  induction hab using Nat.decreasingInduction with
  | self => simp
  | of_succ a h ih => push_cast at ih; linarith [hu.diff_le (Nat.le_of_lt_succ h) hb]

/-- A concave function lies above its chords. -/
theorem chord_le (hu : ConcaveUpTo r u) (ha : a ≤ g) (hb : g ≤ b) (hr : b ≤ r) :
    ((b : ℝ) - g) * u a + ((g : ℝ) - a) * u b ≤ ((b : ℝ) - a) * u g := by
  rcases hb.eq_or_lt with rfl | hb
  · simp
  have left_le := hu.le_left (ha.trans g.le_succ) (hb.trans_le hr)
  have right_le := hu.le_right hb.le hr
  have left : (0 : ℝ) ≤ (g : ℝ) - a := sub_nonneg.2 (by exact_mod_cast ha)
  have right : (0 : ℝ) ≤ (b : ℝ) - g := sub_nonneg.2 (by exact_mod_cast hb.le)
  nlinarith [mul_le_mul_of_nonneg_left left_le right, mul_le_mul_of_nonneg_left right_le left]

/-- At a vertex it lies strictly above them. -/
theorem chord_lt (hu : ConcaveUpTo r u) (ha : a < g) (hb : g < b) (hr : b ≤ r) (hv : IsVertex r u g) :
    ((b : ℝ) - g) * u a + ((g : ℝ) - a) * u b < ((b : ℝ) - a) * u g := by
  obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  have chord_left := hu.chord_le (a := a) (g := g) (b := g + 1) (by omega) (by omega) (by omega)
  have chord_right := hu.chord_le (a := g + 1) (g := g + 1 + 1) (b := b) (by omega) (by omega) hr
  have strict : u g + u (g + 1 + 1) < 2 * u (g + 1) := by rcases hv with h | h | h; exacts [by omega, by omega, h]
  have left : (0 : ℝ) < g + 1 - a := by rw [sub_pos]; exact_mod_cast ha
  have right : (0 : ℝ) < b - (g + 1) := by rw [sub_pos]; exact_mod_cast hb
  push_cast at *
  nlinarith [mul_pos left right, mul_le_mul_of_nonneg_left chord_left right.le,
    mul_le_mul_of_nonneg_left chord_right left.le]

/-- A vertex is the only point of the graph on the supporting line of some slope `t` (P01, proof of Corollary 10.8
(Characterization)). -/
theorem exists_slope (hu : ConcaveUpTo r u) (hg : g ≤ r) (hv : IsVertex r u g) :
    ∃ t : ℝ, ∀ k ≤ r, k ≠ g → u k - t * k < u g - t * g := by
  obtain ⟨t, t₁, t₂⟩ : ∃ t : ℝ, (g < r → u (g + 1) - u g < t) ∧
      (0 < g → t < u g - u (g - 1)) := by
    rcases hv with rfl | rfl | hv
    · exact ⟨_, fun _ => lt_add_one _, fun h => absurd h (lt_irrefl 0)⟩
    · exact ⟨_, fun h => absurd h (lt_irrefl _), fun _ => sub_one_lt _⟩
    · exact ⟨(u (g + 1) - u (g - 1)) / 2, fun _ => by linarith, fun _ => by linarith⟩
  refine ⟨t, fun k hk hne => ?_⟩
  rcases hne.lt_or_gt with h | h
  · obtain ⟨g, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := g) (by omega)
    have chord := hu.chord_le (Nat.lt_succ_iff.1 h) g.le_succ hg
    have gap := mul_pos (sub_pos.2 (t₂ g.succ_pos)) (sub_pos.2 (Nat.cast_lt (α := ℝ).2 h))
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at gap chord ⊢
    push_cast at gap chord ⊢
    linarith
  · have chord := hu.chord_le g.le_succ h hk
    have gap := mul_pos (sub_pos.2 (t₁ (h.trans_le hk))) (sub_pos.2 (Nat.cast_lt (α := ℝ).2 h))
    push_cast at chord
    linarith

/-- A concave function is linear between two points with no vertex between them. -/
theorem chord_eq (hu : ConcaveUpTo r u) (ha : a ≤ g) (hb : g ≤ b) (hr : b ≤ r)
    (h : ∀ c, a < c → c < b → ¬IsVertex r u c) :
    ((b : ℝ) - a) * u g = ((b : ℝ) - g) * u a + ((g : ℝ) - a) * u b := by
  refine le_antisymm ?_ (hu.chord_le ha hb hr)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  have convex : ConcaveUpTo (i + j) fun k => -u (a + k) := fun k hk => by
    have no_break : 2 * u (a + (k + 1)) ≤ u (a + (k + 1) - 1) + u (a + (k + 1) + 1) :=
      not_lt.1 fun lt => h _ (by omega) (by omega) (.inr (.inr lt))
    rw [show a + (k + 1) - 1 = a + k by omega, add_assoc a] at no_break
    linarith
  have chord := convex.chord_le i.zero_le (i.le_add_right j) le_rfl
  rw [add_assoc]
  push_cast at chord ⊢
  simp only [add_zero] at chord
  linarith

/-- Every value lies on the chord between two consecutive vertices. -/
theorem exists_chord (hu : ConcaveUpTo r u) (hg : g ≤ r) :
    ∃ a b, a ≤ g ∧ g ≤ b ∧ b ≤ r ∧ IsVertex r u a ∧ IsVertex r u b ∧ (∀ c, a < c → c < b → ¬IsVertex r u c) ∧
      ((b : ℝ) - a) * u g = ((b : ℝ) - g) * u a + ((g : ℝ) - a) * u b := by
  classical
  have hb : ∃ b, g ≤ b ∧ b ≤ r ∧ IsVertex r u b := ⟨r, hg, le_rfl, .inr (.inl rfl)⟩
  have ha := Nat.findGreatest_le (P := IsVertex r u) g
  obtain ⟨hb₁, hb₂, hb₃⟩ := Nat.find_spec hb
  have hc : ∀ c, Nat.findGreatest (IsVertex r u) g < c → c < Nat.find hb → ¬IsVertex r u c := fun c h₁ h₂ hv => by
    rcases le_total c g with h | h
    · exact Nat.findGreatest_is_greatest h₁ h hv
    · exact Nat.find_min hb h₂ ⟨h, by omega, hv⟩
  exact ⟨_, _, ha, hb₁, hb₂, Nat.findGreatest_spec (m := 0) g.zero_le (.inl rfl), hb₃, hc,
    hu.chord_eq ha hb₁ hb₂ hc⟩

end ConcaveUpTo

theorem isVertex_congr {r g : ℕ} {u v : ℕ → ℝ} (h : ∀ g ≤ r, u g = v g) (hg : g ≤ r) :
    IsVertex r u g ↔ IsVertex r v g := by
  refine or_congr_right (or_congr_right' fun ne => ?_)
  rw [h g hg, h (g - 1) (by omega), h (g + 1) (by omega)]

end QL
