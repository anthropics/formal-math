/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Written
public import QL.P01.Zero.Trusted.Approx

/-! # Theorem 14.1 in its minimal form -/

public section

namespace QL.P01

open Real ModuleLattices Part3

/-- The outputs of Approx are of bounded length, for all sampling oracles. -/
private theorem exists_short (c : ℕ) (x : Approx.Input) :
    ∃ w, (Approx.approxN x.k x.δ x.U x.η).Sure ((IsBrief c).add ⊤) (bitSize · < w) := by
  obtain ⟨_, e, _, runs⟩ := theoremR (2 * c)
  refine ⟨2 * powers (mStarOver Const.CR x.k x.δ x.η) (bits (x.U, x.η)) e.out, fun o out => ?_⟩
  have heard : (Approx.approxN x.k x.δ x.U x.η).Out (QL.gaussian (2 * c)).ans o := by
    refine (Alg.mono_of_asked fun q asked a brief => ?_).1 _ out
    have posed := (Approx.approxN_asks x.U x.ok).of_top q asked
    obtain I | n := q
    exacts [sampAns_of_bitSize_le (brief posed.1 posed.2.1), trivial]
  exact (length_bitsOf o).trans_le (Nat.mul_le_mul_left 2 ((runs x _ le_rfl).out o heard))

theorem theorem_14_1_of {F C₀ C} (h : Part3.TheoremR F C₀ C) : Theorem_14_1 := by
  refine ⟨F, fun c => ⟨2 * C c, forCosineFields_of fun k δ x U η two given pos le => ?_⟩⟩
  intro β m
  obtain ⟨D, rfl, string, rows⟩ := given.exists_data
  have input : enc (D, η) = enc (x, η) := congrArg (BinaryTree.cons · _) string
  have written : 2 * leafCount (D, η) ≤ β + 1 := by
    rw [← length_bitsOf, bitsOf, input]
    exact le_rfl
  have long : 2 ≤ β := two_le_bitSize
  have printed : bits (D, η) ≤ 2 * β := (BitsLe.le _).trans (by omega)
  have larger : mStarOver (C c) k δ η ≤ m := by
    simpa [m, rankBound, mStarOver] using mStarOver_mono (k := k) (δ := δ) pos le (by omega : C c ≤ 2 * C c)
  have one : 0 < mStarOver (C c) k δ η := mStarOver_pos pos
  have power : (mStarOver (C c) k δ η * (2 * β)) ^ C c ≤ (m * β) ^ (2 * C c) :=
    (Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul (one.trans_le larger) long, Nat.mul_le_mul_right β larger])
      _).trans_eq (pow_mul ..).symm
  obtain ⟨w, brief⟩ := exists_short c ⟨k, δ, D, η, Nat.one_le_two_pow, two, pos, le⟩
  have run := ((h.approximator c).2 k δ D η _ two pos le printed).mono
    (fun _ good => good.mono pos le ((h.approximator c).1.trans (by omega : C c ≤ 2 * C c))) larger power
    (T' := 2 ^ ((2 * C c : ℕ) * log (2 * 2 ^ k) ^ 2) * (m * β) ^ (2 * C c)) (mul_le_mul
      (rpow_le_rpow_of_exponent_le one_le_two (by gcongr; omega)) (mod_cast power) (by positivity) (by positivity))
  exact (run.withSamplingOracle brief).recode input fun o good => ⟨_, enc_writtenOutput o, _, good.written rows⟩

end QL.P01
