/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Decode.Lattice.VJ
public import QL.Close.Format.Printed
public import QL.P01.Exact.Numbers

/-! # The bound for the steps in the trusted statements of Part 2 -/

public section

namespace QL

section Budgeted

variable {ι : Type} {n k : ι → ℕ} {x : ι → BinaryTree}

/-- The object `x i` is given; time is polynomial in its size and in `2^((k² lg 2n + k⁴)²)`. -/
@[expose, reducible] def budgeted (n k : ι → ℕ) (x : ι → BinaryTree) : Ctx :=
  .two ι x (fun i => budget (n i) (k i)) fun i => (x i).size

theorem polyT_budgeted : PolyT (budgeted n k x) x := ⟨.inp, .two_of_two⟩

theorem pbd_budgeted : PBd (budgeted n k x) fun i => budget (n i) (k i) := .one_of_two

end Budgeted

/-- The bound `2^(C log² m_*) β^C` for an input of `κ` words, its two exponents being named apart. -/
@[expose] def budgetTime (C : ℕ × ℕ) (n k κ : ℕ) : ℕ := budget n k ^ C.1 * (64 * κ) ^ C.2

theorem le_budget {n k : ℕ} (hk : 1 ≤ k) : 2 ^ 4 ≤ budget n k :=
  have two : 2 ≤ k ^ 2 * (n.log2 + 1) + k ^ 4 :=
    Nat.add_le_add (Nat.mul_pos (Nat.pow_pos hk) n.log2.succ_pos) (Nat.pow_pos hk)
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left two 2)

/-- A polynomial in `X ≥ 16` and `κ ≥ 1`, with the two exponents apart. -/
theorem PBd.exists_pow_mul {ι : Type} {inp : ι → BinaryTree} {X κ N : ι → ℕ} (h : PBd (.two ι inp X κ) N)
    (hX : ∀ i, 2 ^ 4 ≤ X i) (pos : ∀ i, 1 ≤ κ i) : ∃ᵈ C : ℕ × ℕ, ∀ i, N i ≤ X i ^ C.1 * (64 * κ i) ^ C.2 :=
  have ⟨a, b, le⟩ := h.exists_pow_mul_pow four_pos hX pos
  ⟨(a, b), fun i => (le i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))⟩

/-- One constant for both exponents. It is also the constant in `m_*`, so that `C log² m_*` grows like its cube. -/
@[expose] def stepsConst (C : ℕ × ℕ) : ℕ := max C.2 (Nat.nthRoot 3 (3 * C.1) + 1)

theorem one_le_kStar (k : ℕ) (γ : ℚ) : 1 ≤ decodingRank k γ := k.succ_pos.trans_le (le_max_left ..)

namespace ModuleLattices

variable {C C' n k κ : ℕ}

theorem steps_mono (hn : 1 ≤ n) (hκ : 1 ≤ κ) (h : C ≤ C') : steps C n k κ ≤ steps C' n k κ := by
  have h₂ : samplingRank C n k ≤ samplingRank C' n k := mStar_mono hn h
  have h₄ : (1 : ℝ) ≤ 64 * κ := by exact_mod_cast (by omega : 1 ≤ 64 * κ)
  unfold steps
  gcongr
  exact one_le_two

theorem budgetTime_le_steps {C : ℕ × ℕ} (hn : 1 ≤ n) (hκ : 1 ≤ κ) (h : stepsConst C ≤ C') :
    (budgetTime C n k κ : ℝ) ≤ steps C' n k κ := by
  have cube : 3 * C.1 ≤ C' * C' ^ 2 := (Nat.lt_pow_nthRoot_add_one three_ne_zero _).le.trans
    ((Nat.pow_le_pow_left (le_of_max_le_right h) 3).trans_eq (pow_succ' ..))
  have h₁ := budget_pow_le (C := C') (C' := C') (k := k) hn C'.cast_nonneg (mod_cast cube)
  have h₂ : (64 * κ) ^ C.2 ≤ (64 * κ) ^ C' := Nat.pow_le_pow_right (by omega) (le_of_max_le_left h)
  rw [budgetTime, Nat.cast_mul]
  exact mul_le_mul h₁ (mod_cast h₂) (by positivity) (by positivity)

theorem steps_le_budgetTime (hn : 1 ≤ n) : steps C' n k κ ≤ budgetTime (2 * C' ^ 3, C') n k κ := by
  rw [budgetTime, Nat.cast_mul]
  refine mul_le_mul (le_budget_pow hn C'.cast_nonneg ?_) (le_of_eq (by push_cast; rfl)) (by positivity) (by positivity)
  push_cast
  nlinarith [show (0 : ℝ) ≤ C' ^ 3 by positivity]

theorem un_budgetTime {Γ : Ctx} {n k κ : Γ.ι → ℕ} (C : ℕ × ℕ) (exponent : Poly Γ fun i => budgetExp (n i) (k i))
    (room : PBd Γ fun i => budget (n i) (k i)) (bits : PolyU Γ fun i => 64 * κ i) :
    PolyU Γ fun i => budgetTime C (n i) (k i) (κ i) :=
  have power := (Poly.const 2).nat_pow (.of_bd exponent (room.of_le fun _ => Nat.lt_two_pow_self.le))
  ((PolyU.of_bd power room).un_pow C.1).un_mul (bits.un_pow C.2)

end ModuleLattices

end QL
