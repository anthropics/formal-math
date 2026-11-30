/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Read.Spells
public import QL.Poly.Bound.Quasi
public import QL.Algo.Lattice.Given.Enc

/-! The bound `2^(C log² m_*)` and the ranks of the queries to a filtration oracle. -/

public section

namespace QL

instance : InterfaceCode.Inj filtSig := ⟨Enc.Injective.inj (α := FiltQuery)⟩

/-- `2^((k² log 2n + k⁴)²)`: the numbers `2^(C ln² m_*)` are bounded by powers of it. -/
@[expose] def budget (n k : ℕ) : ℕ := 2 ^ (k ^ 2 * (n.log2 + 1) + k ^ 4) ^ 2

theorem budget_mono {n n' k k' : ℕ} (hn : n ≤ n') (hk : k ≤ k') : budget n k ≤ budget n' k' := by
  have : n.log2 ≤ n'.log2 := by simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right hn
  unfold budget
  gcongr

/-- The exponent of `budget n k`. -/
@[expose] def budgetExp (n k : ℕ) : ℕ := (k ^ 2 * (n.log2 + 1) + k ^ 4) ^ 2

/-- For `k ≥ 2` we have `k + 1 ≤ 3k/2`. -/
theorem succ_pow_le {k : ℕ} (hk : 2 ≤ k) (j : ℕ) : 2 ^ j * (k + 1) ^ j ≤ 3 ^ j * k ^ j := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) j

/-- The ratio of the two numbers under the squares is at most `(3/2)⁴ + (3/2)²/4 = 45/8`, and `(45/8)² < 32`. -/
theorem budgetExp_succ_le {n k : ℕ} (hk : 2 ≤ k) : budgetExp n (k + 1) ≤ 2 * 16 * (k ^ 2 * n.log2 + k ^ 4) ^ 2 := by
  have square := succ_pow_le hk 2
  have fourth := succ_pow_le hk 4
  have slope := Nat.mul_le_mul_right n.log2 square
  have large : 2 ^ 2 * k ^ 2 ≤ k ^ 4 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)).trans_eq (by ring)
  have ratio : 8 * ((k + 1) ^ 2 * (n.log2 + 1) + (k + 1) ^ 4) ≤ 45 * (k ^ 2 * n.log2 + k ^ 4) := by
    rw [mul_assoc, mul_assoc] at slope
    rw [mul_add_one]
    omega
  have squares := Nat.pow_le_pow_left ratio 2
  rw [mul_pow, mul_pow] at squares
  unfold budgetExp
  omega

/-- The rank two in place of the rank one. -/
theorem budget_max_two_le {n k : ℕ} (hk : 1 ≤ k) : budget n (max k 2) ≤ budget n k ^ 100 := by
  rw [budget, budget, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ((Nat.pow_le_pow_left (?_ : _ ≤ (k ^ 2 * (n.log2 + 1) + k ^ 4) * 10) 2).trans_eq
    (by ring))
  obtain rfl | two_le := hk.eq_or_lt
  · simp only [max_eq_right one_le_two]
    omega
  · rw [max_eq_left two_le]
    omega

theorem budget_le_of_le {n k k' : ℕ} (h : k ≤ k') : budget n k ≤ 2 ^ budgetExp n k' := budget_mono le_rfl h

theorem two_pow_budgetExp_le {n k k' c : ℕ} (h : k' ≤ c * k) : 2 ^ budgetExp n k' ≤ budget n k ^ c ^ 8 := by
  rw [budget, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (?_ : _ ≤ (k ^ 2 * (n.log2 + 1) + k ^ 4) * c ^ 4) 2).trans_eq
    (by ring))
  rcases c.eq_zero_or_pos with rfl | hc
  · simp_all
  have h₂ : k' ^ 2 ≤ k ^ 2 * c ^ 4 := (Nat.pow_le_pow_left h 2).trans (by
    rw [mul_pow, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (by omega)))
  have h₄ : k' ^ 4 ≤ k ^ 4 * c ^ 4 := (Nat.pow_le_pow_left h 4).trans_eq (by ring)
  nlinarith [Nat.mul_le_mul_right (n.log2 + 1) h₂]

theorem Poly.budgetExp {Γ : Ctx} {n k : Γ.ι → ℕ} (hn : Poly Γ n) (hk : Poly Γ k) :
    Poly Γ fun i => budgetExp (n i) (k i) := by
  poly [QL.budgetExp]

/-- The queries are module lattices of ring degree at most `n` and rank at most `k`. -/
@[expose] def FiltQuery.Within (n k : ℕ) (x : FiltQuery) : Prop := x.Valid ∧ 1 ≤ x.k ∧ x.n ≤ n ∧ x.k ≤ k

theorem Given.Valid.within {r n k k' : ℕ} {q : Given r} (h : q.Valid n k) (hk : 1 ≤ k) (le : k ≤ k') :
    FiltQuery.Within n k' ⟨n, r, q⟩ := by
  obtain rfl := h.div_eq
  exact ⟨h, hk, le_rfl, le⟩

end QL
