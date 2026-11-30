/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! # Concatenation of blocks: `pack` and `blocks` are inverse -/

namespace Crypto

theorem getLsbD_pack_go {w t : ℕ} (y : Fin t → BitVec w) {n : ℕ} (hn : n < w * t) :
    ∀ (i : ℕ) (h : i ≤ t) (acc : BitVec (w * t)), (pack.go y i h acc).getLsbD n =
      if n < w * i then (y ⟨n / w, Nat.div_lt_of_lt_mul hn⟩).getLsbD (n % w) else acc.getLsbD (n - w * i)
  | 0, _, acc => by simp [pack.go]
  | i + 1, h, acc => by
    rw [pack.go, getLsbD_pack_go y hn i, Nat.mul_succ]
    by_cases h₁ : n < w * i
    · rw [ite_eq_left h₁, ite_eq_left (by omega)]
    by_cases h₂ : n < w * i + w
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h₁)
      have hk : k < w := by omega
      simp [hk, Nat.mul_add_div (Nat.zero_lt_of_lt hk), Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk,
        show k < w * t by omega]
    · simp [h₁, h₂, BitVec.getLsbD_of_ge _ _ (show w ≤ n - w * i by omega), show ¬n - w * i < w by omega, Nat.sub_sub,
        show n - w * i < w * t by omega, -BitVec.getLsbD_eq_getElem]

public theorem getLsbD_pack {w t : ℕ} (y : Fin t → BitVec w) (n : ℕ) : (pack y).getLsbD n =
    if h : n < w * t then (y ⟨n / w, Nat.div_lt_of_lt_mul h⟩).getLsbD (n % w) else false := by
  split
  · rw [pack, getLsbD_pack_go y ‹_›, ite_eq_left ‹_›]
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

/-- Bit `b` of block `e` of packed blocks is bit `b` of that block. -/
public theorem getLsbD_pack_fin {w t : ℕ} (y : Fin t → BitVec w) (e : Fin t) {b : ℕ} (hb : b < w) :
    (pack y).getLsbD (w * e + b) = (y e).getLsbD b := by
  have inside : w * e + b < w * t := (Nat.add_lt_add_left hb _).trans_le (Nat.mul_le_mul_left w e.isLt)
  simp [getLsbD_pack, inside, Nat.mul_add_div (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hb, Nat.mod_eq_of_lt hb,
    -BitVec.getLsbD_eq_getElem]

/-- Packing then cutting into blocks is the identity. -/
@[simp] public theorem blocks_pack {w t : ℕ} (y : Fin t → BitVec w) : blocks (pack y) = y :=
  funext fun i => BitVec.eq_of_getLsbD_eq fun j hj => by
    rw [blocks, BitVec.getLsbD_extractLsb', getLsbD_pack_fin y i hj, decide_eq_true hj, Bool.true_and]

/-- Cutting a word into blocks and packing them back is the identity. -/
@[simp] public theorem pack_blocks {k n : ℕ} (x : BitVec (k * n)) : pack (blocks x) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hb
  rw [getLsbD_pack, dite_eq_left hb, blocks, BitVec.getLsbD_extractLsb', decide_eq_true (Nat.mod_lt _ hk),
    Bool.true_and, Nat.div_add_mod]

end Crypto
