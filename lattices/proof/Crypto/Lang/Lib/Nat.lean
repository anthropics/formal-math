/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Lib.Vec

/-! # Naturals of many words: addition, comparison -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {m n : ℕ} (x y : Fin n → Word) (c : Word)

/-- A carry chain for `u + x` in place of `x`. -/
theorem foldl_carry {f : (Fin n → Word) × Word × Unit → Fin n → (Fin n → Word) × Word × Unit}
    (u : Fin n → Word) {x y : Fin n → Word} {c c' : Word}
    (round : ∀ i z c, z i = x i → ∃ d c', f (z, c, ()) i = (Function.update z i d, c', ()) ∧
      d.toNat + 2 ^ 64 * c'.toNat = (u i).toNat + (x i).toNat + c.toNat)
    (result : ∀ z d, natOfWords z + 2 ^ (64 * n) * d.toNat = natOfWords u + natOfWords x + c.toNat → z = y ∧ d = c') :
    Fin.foldl n f (x, c, ()) = (y, c', ()) := by
  obtain ⟨z, d, hs, -, h⟩ := foldl_inv (f := f) (s := (x, c, ())) (fun k s => ∃ z d, s = (z, d, ()) ∧
      (∀ j : Fin n, k ≤ j → z j = x j) ∧ natOfWords z % 2 ^ (64 * k) + 2 ^ (64 * k) * d.toNat =
        natOfWords u % 2 ^ (64 * k) + natOfWords x % 2 ^ (64 * k) + c.toNat)
    ⟨_, _, rfl, by simp [Nat.mod_one]⟩ fun i _ ⟨z, c, hs, hz, hS⟩ => by
      obtain ⟨d, c', e, h⟩ := round i z c (hz i le_rfl)
      have low : natOfWords (Function.update z i d) % 2 ^ (64 * i.1) = natOfWords z % 2 ^ (64 * i.1) :=
        Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_mod_two_pow, testBit_natOfWords]; grind
      refine ⟨_, _, hs ▸ e, by grind, ?_⟩
      simp only [natOfWords_mod_succ, low, Function.update_self]
      rw [Nat.mul_succ, pow_add]; grind
  obtain ⟨rfl, rfl⟩ := result z d (by simpa using h)
  exact hs

/-- The digits and the carry bit of a sum. -/
theorem eq_of_add {z : Fin n → Word} {c : Word} {v : ℕ} (h : natOfWords z + 2 ^ (64 * n) * c.toNat = v)
    (hv : v < 2 * 2 ^ (64 * n)) : z = wordsOfNat n v ∧ c = bitW (2 ^ (64 * n) ≤ v) := by
  obtain ⟨hz, hc⟩ := eq_wordsOfNat h
  refine ⟨hz, BitVec.eq_of_toNat_eq ?_⟩
  by_cases h : 2 ^ (64 * n) ≤ v <;> simp [hc, h, Nat.div_eq_iff] <;> index_bound

/-- `y := y + x`, with the carry in `c`. -/
@[expose] public proc addInto {n : ℕ} (size n) (in x : vec n) (var y : vec n) (var c : word) :=
  c := 0
  for a in x, b in y do
    let s : word := b + a
    let t : word := s + c
    c := ult s a + ult t c
    b := t

@[den] public theorem den_addInto : ⟦addInto⟧ { x } { y, c } =
    .done {
      y := wordsOfNat n (natOfWords y + natOfWords x), c := bitW (2 ^ (64 * n) ≤ natOfWords y + natOfWords x) } := by
  simp only [addInto, den]
  refine congrArg _ (foldl_carry x (fun i z c h => ⟨_, _, rfl, ?_⟩) fun z d h => eq_of_add ?_ ?_)
  · have := add_step (y i) (x i) c; simp only [h]; omega
  · simpa [add_comm] using h
  · have := natOfWords_lt x; have := natOfWords_lt y; index_bound

/-- `c := [x < y]` -/
@[expose] public proc less {n : ℕ} (size n) (in x y : vec n) (var c : word) :=
  c := 0
  for a in x, b in y do
    let u : word := a
    let v : word := b
    c := ult u v ||| (weq u v &&& c)

@[den] public theorem den_less :
    ⟦less⟧ { x, y } { c } = .done { c := bitW (natOfWords x < natOfWords y) } := by
  simp only [less, den]
  refine congrArg _ ((foldl_eq (fun k => (bitW (natOfWords x % 2 ^ (64 * k) < natOfWords y % 2 ^ (64 * k)), ()))
    (by simp [Nat.mod_one]) fun i => ?_).trans (by simp))
  have hx := Nat.mod_lt (natOfWords x) (Nat.two_pow_pos (64 * i))
  have hy := Nat.mod_lt (natOfWords y) (Nat.two_pow_pos (64 * i))
  have := Nat.mul_le_mul_left (2 ^ (64 * i.1)) (m := (y i).toNat) (n := (x i).toNat + 1)
  have := Nat.mul_le_mul_left (2 ^ (64 * i.1)) (m := (x i).toNat) (n := (y i).toNat + 1)
  simp only [natOfWords_mod_succ, bitW_and, bitW_or, BitVec.ult, Bool.beq_eq_decide_eq, ← BitVec.toNat_inj]
  congr 2; grind

end Crypto.Lang
