/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Strings.Input
public import Crypto.Lang.Program.Strings
import Crypto.Lang.Program.Rewriting
import Crypto.Words.Memory
public import Crypto.Util.Foldl

/-! # An input followed by a random string is split again

A string of `n + poly c n` bits determines `n`. The algorithm finds `n` by trying each length, and clears the 64 bits
after the first `n`, so that these stand alone in their words. -/

namespace Crypto.Complexity.Coins

open ITree Crypto.Comp Prog Lang
open scoped PolyBd

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- `k :=` the length `n` with `n + poly c n = m`. -/
proc findLength (c : ℕ) {m : ℕ} (size m (m + 1)) (var k : idx (m + 1)) :=
  for i in range (m + 1) do
    if i + (LenExpr.poly c).eval i = m then k := i

theorem den_findLength {m c n : ℕ} (total : m = n + poly c n) (k : Fin (m + 1)) :
    ⟦findLength (Θ := Θ) c⟧ {} { k } = .done { k := ⟨n, by omega⟩ } := by
  subst total
  run_proc [findLength]
  refine congrArg (fun k => ITree.done (k, ())) (Fin.ext (foldl_inv
    (fun i (k : Fin (n + poly c n + 1)) => n < i → k.1 = n) nofun (fun i k found lt => ?_) (by omega)))
  have grows : StrictMono fun i => i + poly c i := strictMono_id.add_monotone (poly_mono c)
  split
  · next sum => exact grows.injective sum
  · next other => exact found (lt_of_le_of_ne (by omega) fun e => other (e ▸ rfl))

/-- Find the length, and clear the 64 bits from there on. -/
proc split (c : ℕ) {m : ℕ} (size m (m + 1)) (var k : idx (m + 1)) (var bits : vec m) using noOracle :=
  (findLength c (m := m)) k
  for u in bits, i in range m do
    if k ≤ i then if i < k + 64 then u := 0

theorem poly_split (c : ℕ) : Stmt.Poly (fun m => split c (m := m)) 0 := by poly_stmt

/-- The algorithm: the words of the string, cleared after the input, and the length of the input. -/
public noncomputable def splitter (c : ℕ) : StrAlg words 0 := .rewriting (poly_split c)

/-- On an input followed by a random string: the input stands alone in its words, and later words are kept. -/
public theorem den_splitter {c : ℕ} (x r : List Bool) (len : r.length = poly c x.length) : ∃ out,
    (splitter c).den (x ++ r).length (inputWords (x ++ r)) = .done out ∧ out.1.1 = x.length ∧
      ∀ M : ℕ → Word, (∀ j, M j.1 = out.2 j) → readWords M 0 (words x.length) = inputWords x ∧
        ∀ j < words (x ++ r).length, words x.length < j → M j = memOf (inputWords (x ++ r)) j := by
  generalize hz : x ++ r = z
  have total : z.length = x.length + poly c x.length := by simp [← hz, len]
  obtain ⟨out, den, length, bits⟩ := StrAlg.den_rewriting (poly_split c) (.ofBoolListLE z) (k := ⟨x.length, by omega⟩)
    (z := fun i => z.getD i false && (i < x.length || x.length + 64 ≤ i)) (by grind) <| by
      run_proc [split, den_findLength total, BitVec.getLsbD_ofBoolListLE]
      exact congrArg (fun bits => ITree.done (_, bits, ())) (funext fun i => by grind [bitW])
  refine ⟨out, den, length, fun M mem => ⟨readWords_eq_input x fun j hj i hi => ?_,
    fun j hj late => BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩⟩
  · rw [bits M mem j (hj.trans_le (words_mono (by omega))) i hi]
    grind [words_eq]
  · rw [bits M mem j hj i hi, getLsbD_input_add z j hi]
    grind [words_eq]

end Crypto.Complexity.Coins
