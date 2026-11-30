/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.MacroSound

/-! # Division of an address by a constant is correct -/

namespace Crypto.Asm

open Prog (Store)
open Code Code.Reaches WriteSet

variable {T N a td ta B : ℕ} {b : AOp} {C : Store}

namespace Macro

attribute [local simp] wordBits eval_update half_mod
attribute [-simp] Nat.reducePow

theorem stride_spec {k : ℕ} (hk : 0 < k) : 0 < stride k ∧ stride k < 2 ^ 64 ∧ 2 ^ 63 ≤ k * stride k ∧
    if k < 2 ^ 64 then k * stride k < 2 ^ 64 else stride k = 1 := by
  have := Nat.div_add_mod (2 ^ 64 - 1) k; have := Nat.mod_lt (2 ^ 64 - 1) hk; have := Nat.div_le_self (2 ^ 64 - 1) k
  split
  · next h =>
    have pos := Nat.div_pos (Nat.le_sub_one_of_lt h) hk
    have := Nat.le_mul_of_pos_right k pos
    rw [stride, maxWord, max_eq_right pos]; omega
  · rw [show stride k = 1 by rw [stride, maxWord, Nat.div_eq_of_lt (by omega)]; rfl]; omega

/-- The steps for subtracting the literal `n`: two if it is a word. -/
def lessSteps (n : ℕ) : ℕ := if n < 2 ^ 64 then 2 else 4 + 6 * (n / 2 ^ 64)

theorem reaches_less {n A : ℕ} (ha : a < ta) (eA : C.aregs a = A) :
    Reaches (.addr a td ta) (orInWords (.asub a) (sub a (.lit n) td ta) (.lit n)) C fun D m =>
      D.aregs a = A - n ∧ m ≤ lessSteps n := by
  refine (reaches_subA (b := .lit n) (T := n) ha (by simp) eA rfl (.inl le_rfl) le_rfl).mono
    fun _ _ h => ⟨h.1, h.2.trans ?_⟩
  simp only [cost, addSteps, shortLit, maxWord, lessSteps]
  split <;> split <;> omega

/-- The quotient counts the multiples of `k * s` in strides of `s`, then divides the rest. -/
theorem div_eq_strides {k : ℕ} (hk : 0 < k) (s B : ℕ) : B / k = B / (k * s) * s + B % (k * s) / k := by
  conv_lhs => rw [← Nat.div_add_mod' B (k * s), Nat.mul_left_comm, Nat.mul_add_div hk]

/-- The rounds and their subtractions are paid by the multiples of `2^64` in `B` and `K`. -/
theorem rounds_le {K L : ℕ} (hK : 2 ^ 63 ≤ K) (KL : K / 2 ^ 64 ≤ L) (BL : B / 2 ^ 64 ≤ L) :
    lessSteps K + B / K * (2 * lessSteps K + 3) ≤ 11 + 28 * L := by
  unfold lessSteps; split
  · have : B / K ≤ B / 2 ^ 63 := Nat.div_le_div_left hK (by decide)
    omega
  have rounds : B / K * (K / 2 ^ 64) * 2 ^ 64 ≤ B := by
    rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)).trans (Nat.div_mul_le_self ..)
  obtain ⟨κ, hκ⟩ : ∃ κ, K / 2 ^ 64 = κ + 1 := ⟨K / 2 ^ 64 - 1, by omega⟩
  rw [hκ] at rounds KL ⊢
  replace rounds := ((Nat.le_div_iff_mul_le (by decide)).2 rounds).trans BL
  generalize B / K = ρ at rounds
  cases ρ <;> ring_nf at rounds ⊢ <;> omega

public theorem reaches_div {k : ℕ} (hk : 0 < k) (ha : a < ta) (hb : b ≠ .reg a) (hb' : b ≠ .reg ta)
    (eB : b.eval C.aregs = B) (hK : Cheap T k) (hB : Cheap T B) (hN : max k B ≤ N) :
    Reaches (.addr a td ta) (div a b k td ta) C fun D n => D.aregs a = B / k ∧ n ≤ 20 + 30 * (min T N / 2 ^ 64) := by
  have fresh {r} (hr : ta ≤ r) : (.addr, a) ∉ (addr r td (ta + 2)).cells := by simp; omega
  obtain ⟨m₀, m₁, K₀, K₁⟩ := stride_spec hk
  have quot := div_eq_strides hk (stride k) B
  have KL : k * stride k / 2 ^ 64 ≤ min T N / 2 ^ 64 := by
    split at K₁
    exacts [Nat.div_eq_of_lt K₁ ▸ Nat.zero_le _, by simpa [K₁] using (hK.min (le_of_max_le_left hN)).div_le]
  have BL := (Prog.awt_le_div B).trans (hB.min (le_of_max_le_right hN)).div_le
  have total := rounds_le K₀ KL (hB.min (le_of_max_le_right hN)).div_le
  clear hN hK hB
  unfold div
  generalize eK : k * stride k = K, min T N / 2 ^ 64 = L at *
  have hd := Nat.div_add_mod' B K; have hr := Nat.mod_lt B (show 0 < K by omega)
  -- After `i` rounds, `i` strides are counted and `i * K` is subtracted.
  refine atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| seq <| .use
    (reaches_less (A := B) (Nat.lt_succ_self _) (by simp [hb, hb', eB])) addr_le
    fun D₁ n₁ h₁ f₁ => seq <| whileNot (fun i D n =>
      D.aregs ta = B - i * K ∧ D.aregs a = i * stride k ∧ D.aregs (ta + 1) = B - i * K - (K - 1) ∧
        n ≤ i * (2 * lessSteps K + 3)) (B / K)
      (by simp [f₁.aregs ta, f₁.aregs a (fresh ta.le_succ), h₁.1, ha.ne', ne_add ha 1, eB]) ?round ?exit
  case round =>
    rintro i hi D n ⟨g₁, g₂, g₃, hn⟩
    have := (Nat.mul_le_mul_right K hi).trans (Nat.div_mul_le_self ..)
    simp only [Nat.succ_eq_add_one, Nat.add_one_mul i] at *
    refine ⟨by simp [g₃]; omega, seq <| .use (reaches_less (Nat.lt_succ_self _) g₃) addr_le fun E _ ahead f =>
      seq <| .use (reaches_less (by omega) ((f.aregs ta (by simp)).trans g₁)) addr_le fun F _ rest f' =>
        .atom (by simp) ?_⟩
    simp [rest.1, ahead.1, f'.aregs (ta + 1), f'.aregs a (fresh le_rfl), f.aregs a (fresh ta.le_succ), ha.ne', g₂,
      (ne_add ha 1).symm, Nat.mod_eq_of_lt m₁]
    omega
  rintro D n ⟨g₁, g₂, g₃, hn⟩
  have rem : D.aregs ta = B % K := by omega
  have first : n₁ ≤ lessSteps K := h₁.2.trans (by unfold lessSteps; split <;> split <;> omega)
  refine ⟨by simp [g₃]; omega, ?_⟩
  split
  · next h =>
    refine atom_seq (by simp) <| atom_seq (by simp) <| .atom (by simp) ?_
    simp [Op.eval, hb, hb', eB, rem, g₂, show k % 2 ^ 64 = _ from Nat.mod_eq_of_lt h, ← quot,
      show B % K % 2 ^ 64 = _ from Nat.mod_eq_of_lt (by rw [ite_eq_left h] at K₁; omega)]
    omega
  · next h =>
    simp only [h, ite_false] at K₁
    refine .skip ⟨by rw [g₂, quot, Nat.div_eq_of_lt (show B % K < k by rw [K₁] at eK; omega), Nat.add_zero], ?_⟩
    simp [hb, hb', eB]; omega

end Macro

end Crypto.Asm
