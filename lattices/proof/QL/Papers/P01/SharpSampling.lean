/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Five
public import QL.Papers.P01.Runs
import QL.P01.Sharp.Circuit.Written
import QL.Papers.P01.Loop
import QL.Papers.P01.Hermite

/-! # Paper 1: Proposition 38.2, from the statements on programs -/

public section

namespace QL.P01

open Matrix Iso

private theorem bitSize_le {α β : Type} [Enc α] [Enc β] {x : α} {y : β} {e : ℕ}
    (h : leafCount y ≤ (leafCount x + 2) ^ e) :
    bitSize y ≤ (bitSize x + 2) ^ (e + 1) := by
  have := length_bitsOf x
  have := length_bitsOf y
  have : (leafCount x + 2) ^ e ≤ (bitSize x + 2) ^ e := Nat.pow_le_pow_left (by unfold bitSize; omega) _
  rw [pow_succ, bitSize]
  nlinarith

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {P : Crypto.Prog Empty Empty} {C : ℕ}

theorem proposition_38_2a_of (h : SharpSamples P C) : Proposition_38_2a := by
  obtain ⟨_, h⟩ := h
  refine .of (P := P) (C := C) (fun _ _ => by positivity) (fun 𝒢 elementary => ?_)
    fun q k hm ok ⟨hk, small, rank⟩ κ input given => ?_
  · obtain ⟨_, words⟩ := elementary.exists_worded
    obtain ⟨s, C, written⟩ := sharpSamples_fromData words
    refine ⟨s.det, C, fun q k hm ok ⟨hk, _, rank⟩ => ?_⟩
    simpa only [T, ite_eq_right (Nat.ne_of_gt hk), pow_zero, mul_one] using written q k hm ok hk rank
  · simpa only [T, ite_eq_right (Nat.ne_of_gt hk)] using (h q k hm hk small ok rank κ input given).2

theorem proposition_38_2b_of (h : SharpDual P C) : Proposition_38_2b := by
  obtain ⟨short, _, h⟩ := h
  refine ⟨P, C, C + 1, fun m hm G ε hG pos le κ => ?_⟩
  rw [← T_eq le_rfl]
  exact returns_of_solves (h m hm G ε hG.posDef ⟨pos, le⟩) rfl
    (fun o ok => ⟨o, fun X mem =>
      ⟨(isShortDualSet_iff hG).2 (ok X mem), bitSize_le (short m G X hG.posDef (ok X mem))⟩, rfl⟩)
    (fun o good => ⟨o, good, rfl⟩) κ

theorem proposition_38_2c_of (h : SharpShape P C) : Proposition_38_2c := by
  obtain ⟨_, h⟩ := h
  refine ⟨P, C, fun m hm G X H sSq ε => ?_⟩
  intro _ hG even short posDef pos le width κ
  rw [← T_eq le_rfl]
  exact returns_of_solves
    (h ⟨m, G, X, H, sSq, ε⟩ hm ⟨hG.posDef, (isShortDualSet_iff hG).1 short, posDef, ⟨pos, le⟩, width⟩ even)
    (congrArg (· ⫶ _) (enc_unary m)) (fun o ok => ⟨o, ok, rfl⟩) (fun o good => ⟨o, good, rfl⟩) κ

end QL.P01
