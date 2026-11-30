/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.MacroSound
import CryptoMeta.IndexBound
import Mathlib.Data.Nat.Size

/-! # The logarithm and the next power of two of an address are correct -/

namespace Crypto.Asm

open Prog (Store)
open Code Code.Reaches WriteSet

variable {M : WriteSet} {T N a td ta B : ℕ} {b : AOp} {C : Store}

namespace Macro

attribute [local simp] wordBits eval_update half_mod
attribute [-simp] Nat.reducePow

theorem log2_eq_add (h : 2 ^ 64 ≤ B) : B.log2 = (B / 2 ^ 64).log2 + 64 := by
  have := Nat.log2_self_le (n := B / 2 ^ 64) (by omega); have := Nat.lt_log2_self (n := B / 2 ^ 64)
  rw [Nat.log2_eq_iff (by omega), Nat.add_right_comm, Nat.pow_add, Nat.pow_add 2 (_ + 1)]; index_bound

theorem reaches_topWord {x : Word} (ha : a < ta) (eB : b.eval C.aregs = B) :
    Reaches (.addr a td ta) (topWord a b x td ta) C fun D n => D.aregs a = B.log2 / 64 * x.toNat ∧
      (D.regs td).toNat.log2 = B.log2 % 64 ∧ n ≤ 5 + 15 * (B / 2 ^ 64) := by
  have := Prog.awt_le_div B
  -- After `i` rounds, `r` is `B` without its `i` lowest words.
  refine atom_seq (by simp) <| atom_seq (by simp) <| seq <| atom_seq (by simp) <| .atom (by simp) <| whileNot
    (fun i D n => ∃ r ≤ B, D.aregs ta = r ∧ r.log2 + 64 * i = B.log2 ∧ D.aregs a = i * x.toNat ∧
      D.aregs (ta + 1) = r % 2 ^ 64 ∧ (D.regs td).toNat = r % 2 ^ 64 ∧
      n + 14 * (r / 2 ^ 64) ≤ 14 * (B / 2 ^ 64)) (B.log2 / 64)
    ⟨B, le_rfl, by simp [ha.ne', ne_add ha 1, eB]⟩ ?round ?exit
  case round =>
    rintro i hi D n ⟨r, hr, g₁, g₂, g₃, g₄, g₅, hn⟩
    have big : 2 ^ 64 ≤ r := (Nat.le_log2 (by rintro rfl; simp at g₂; index_bound)).1 (by index_bound)
    have := Prog.awt_le_div (r / 2 ^ 64)
    refine ⟨by simp [g₁, g₄]; index_bound, atom_seq (by simp) <| seq <| .mono (reaches_timesHigh (B := r)
      (k := 1) (fun j E => E.aregs (ta + 2) = j ∧ E.aregs ta = r ∧ E.aregs a = i * x.toNat) (by simp)
      (by simp [g₄]) (by simp [g₁, g₃, ne_add ha 2]) (fun _ _ h => h.2.1)
      fun j hj E v ⟨k₁, k₂, k₃⟩ => .atom (by simp) (by simp [*, ne_add ha 2, ne_add ha 1])) ?_⟩
    rintro E m ⟨⟨k₁, k₂, k₃⟩, hm⟩
    refine atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| .atom (by simp)
      ⟨r / 2 ^ 64, by index_bound, ?_⟩
    have := log2_eq_add big
    simp [ha.ne, ha.ne', ne_add ha 1, k₁, k₃, Nat.succ_mul i]
    grind
  case exit =>
    rintro D n ⟨r, hr, g₁, g₂, g₃, g₄, g₅, hn⟩
    have small : r < 2 ^ 64 := by
      rcases Nat.eq_zero_or_pos r with rfl | h
      exacts [by decide, (Nat.log2_lt h.ne').1 (by index_bound)]
    rw [Nat.mod_eq_of_lt small] at g₄ g₅
    simp [g₁, g₃, g₄, g₅, eB]
    grind

theorem reaches_logWord (h : td ∈ M.regs) : Reaches M (logWord td) C fun D n =>
    D = C.setReg td (.ofNat _ (C.regs td).toNat.log2) ∧ n = 3 := by
  refine atom_seq h <| atom_seq h <| .atom h ⟨?_, rfl⟩
  have size : (C.regs td ||| 1).toNat.size = (C.regs td).toNat.log2 + 1 := by
    refine (Nat.size_le.2 (Nat.or_lt_two_pow Nat.lt_log2_self (Nat.one_lt_two_pow (by omega)))).antisymm
      (Nat.lt_size.2 ?_)
    rcases Nat.eq_zero_or_pos (C.regs td).toNat with h | h
    exacts [by simp [h], (Nat.log2_self_le h.ne').trans Nat.left_le_or]
  have : (C.regs td).toNat.log2 < 64 := by
    rcases Nat.eq_zero_or_pos (C.regs td).toNat with h | h
    exacts [by simp [h], (Nat.log2_lt h.ne').2 (BitVec.isLt _)]
  simp only [Atom.act, Store.setReg, Operand.eval_reg, Operand.eval_lit, Function.update_self, Function.update_idem,
    Op.eval, size]
  congr 2
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_sub]; index_bound)

public theorem reaches_log2 (ha : a < ta) (eB : b.eval C.aregs = B) (hB : Cheap T B) (hN : B ≤ N) :
    Reaches (.addr a td ta) (log2 a b td ta) C fun D n =>
      D.aregs a = B.log2 ∧ n ≤ 9 + 15 * (min T N / 2 ^ 64) := by
  refine seq <| .mono (reaches_topWord ha eB) ?_
  rintro D n ⟨g₁, g₂, hn⟩
  refine seq <| .mono (reaches_logWord (by simp)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have := (hB.min hN).div_le
  have e : B.log2 / 64 * 64 + B.log2 % 64 % 2 ^ 64 = B.log2 := by index_bound
  refine .atom (by simp) ?_
  simp [g₁, g₂, e]; grind

public theorem reaches_nextPow2 (ha : a < ta) (eB : b.eval C.aregs = B) (hB : Cheap T (Crypto.nextPow2 B))
    (hN : Crypto.nextPow2 B ≤ N) : Reaches (.addr a td ta) (nextPow2 a b td ta) C fun D n =>
      D.aregs a = Crypto.nextPow2 B ∧ n ≤ 12 + 27 * (min T N / 2 ^ 64) := by
  have lt : B < Crypto.nextPow2 B := Nat.lt_log2_self
  refine seq <| .use (reaches_topWord (by omega) eB) addr_le ?_
  rintro D n ⟨g₁, g₂, hn⟩ -
  refine seq <| .mono (reaches_logWord (by simp)) ?_
  rintro _ _ ⟨rfl, rfl⟩
  have pow (i : ℕ) (hi : i ≤ B.log2 / 64) : 2 ^ (B.log2 % 64 + 1 + 64 * i) ≤ Crypto.nextPow2 B :=
    Nat.pow_le_pow_right (by decide) (by unfold bitLen; index_bound)
  have shl : (1#64 <<< (B.log2 % 64)).toNat = 2 ^ (B.log2 % 64) := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) (Nat.mod_lt B.log2 (show 0 < 64 by decide))
    simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt this]
  have md : (BitVec.ofNat 64 (B.log2 % 64)).toNat = B.log2 % 64 := by simp; index_bound
  -- The top bit is doubled, then moved up by one word in each round.
  refine atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| whileNot (fun i D n =>
    D.aregs ta = B.log2 / 64 - i ∧ D.aregs a = 2 ^ (B.log2 % 64 + 1 + 64 * i) ∧
      n ≤ 12 * (D.aregs a / 2 ^ 64)) (B.log2 / 64)
    (by simp [Op.eval, ha.ne', g₁, g₂, md, shl, -BitVec.toNat_shiftLeft, -BitVec.toNat_ofNat]; index_bound)
    ?round ?exit
  case round =>
    rintro i hi D m ⟨k₁, k₂, hm⟩
    have := pow (i + 1) hi
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add _ _ 64, ← k₂] at this
    have two : 2 ≤ D.aregs a := k₂ ▸ Nat.le_self_pow (by index_bound) 2
    have := Prog.awt_le_div (D.aregs a)
    refine ⟨by simp [k₁]; index_bound, atom_seq (by simp) <| atom_seq (by simp) <| atom_seq (by simp) <| .use
      (reaches_addShifted (td := td) (A := 0) (B := D.aregs a) (by omega)
        (by simp [(ne_add ha 1).symm]; omega) (by simp)
        (by simp [ha.ne, (ne_add ha 1).symm])) addr_le ?_⟩
    rintro E m' ⟨-, v, c⟩ f
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add _ _ 64, ← k₂]
    simp [f.aregs ta (by simp; omega), v, ha.ne, ha.ne', k₁]
    grind
  case exit =>
    rintro D m ⟨k₁, k₂, hm⟩
    have e : D.aregs a = Crypto.nextPow2 B := k₂.trans (congrArg _ (by unfold bitLen; index_bound))
    have := (hB.min hN).div_le
    have := ((hB.min hN).of_le lt.le).div_le
    generalize min T N = N' at *
    simp [Op.eval, g₂, md, shl, k₁, e, -BitVec.toNat_shiftLeft, -BitVec.toNat_ofNat]
    simp only [e] at hm; omega

end Macro

end Crypto.Asm
