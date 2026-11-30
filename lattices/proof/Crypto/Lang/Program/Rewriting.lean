/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Strings
public import Crypto.Lang.Lib.BitArray
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas

/-! # Programs that rewrite the bits of their input in place and return a length -/

namespace Crypto.Lang

/-- Statements that tell a length and change `m` bits, kept one in each word. -/
public abbrev Editing (m : ℕ) : Type 1 := Stmt noOracle [.nat m, .nat (m + 1)] [.idx (m + 1), .vec m] []

/-- Unpack, edit, pack. -/
proc rewrite {m a : ℕ} (edit : Editing m) (h : m ≤ a * 64) (size m a (m + 1)) (var k : idx (m + 1)) (var x : vec a)
    using noOracle :=
  var bits : vec m
  unpackBits h x bits
  edit k bits
  packBits h bits x

namespace StrAlg

/-- The program at level `m`, for an input of `m` bits. -/
public def rewriting {edit : ∀ m, Editing m} (poly : Stmt.Poly edit 0) : StrAlg words 0 where
  bound m := m
  layout m :=
    { r := .cons (.len .var) <| .cons (.len (.words .var)) <| .cons (.len (.add .var (.const 1))) .nil
      w := .cons .counter <| .cons (.mem (.words .var) (by simp [LenExpr.eval, words])) .nil }
  body m := rewrite (edit m) (le_words_mul m)
  polyBd_bound := .var
  fits m := Nat.mul_comm .. ▸ le_words_mul m

variable {edit : ∀ m, Editing m} (poly : Stmt.Poly edit 0)

/-- If the edit tells `k` and turns the bits of `q` into `z`, the program returns `k` and words with the bits `z`. -/
public theorem den_rewriting {m : ℕ} (q : BitVec m) {k : Fin (m + 1)} {z : ℕ → Bool} (past : ∀ i, m ≤ i → z i = false)
    (edits : ⟦edit m⟧ {} (0, fun i => bitW (q.getLsbD i), ()) = .done (k, fun i => bitW (z i), ())) :
    ∃ out, (rewriting poly).den m (toWords q) = .done out ∧ out.1.1 = k ∧
      ∀ M : ℕ → Word, (∀ j, M j.1 = out.2 j) → ∀ j < words m, ∀ i < 64, (M j).getLsbD i = z (64 * j + i) := by
  have input : ((rewriting poly).layout m).readW (Prog.memOf (toWords q)) = ((0 : Fin _), wordsOfBits _ q, ()) :=
    Prod.ext rfl (Prod.ext (.trans (by simp [rewriting, Layout.readW]) (read_memOf_words q)) rfl)
  have den (h) : ⟦rewrite (edit m) h⟧ {} { k := 0, x := wordsOfBits (words m) q } =
      .done { k, x := wordsOfBits _ (.ofFnLE fun i : Fin m => z i) } := by
    run_proc [rewrite, den_unpackBits, natOfWords_wordsOfBits q (Nat.mul_comm .. ▸ le_words_mul m),
      BitVec.testBit_toNat, edits, den_packBits]
  refine ⟨_, by rw [StrAlg.den, input]; exact congrArg (ITree.map _) (den ..), rfl, fun M mem j hj i hi => ?_⟩
  rw [mem ⟨j, hj⟩]
  simpa [hi, BitVec.getLsbD_ofFnLE] using fun one => by_contra fun far => by simp [past _ (not_lt.1 far)] at one

end StrAlg

end Crypto.Lang
