/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Deciding
import CryptoConsistency.Deterministic.P
import CryptoConsistency.Strings.Input
import Crypto.Lang.Lib.BitArray
import Crypto.Lang.Lib.Oracle
import Crypto.Lang.Program.Poly
import Crypto.Lang.Program.Run
import Crypto.Lang.Program.Surface
import Crypto.Probability.Bits
import Crypto.Words.Memory
import Crypto.World.Tape

/-! # The coin draws a random string

A program without coins that runs on the input followed by a random string becomes a program that draws the string
with the coin. It keeps to its time whatever the coin returns. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Lang Quantum
open scoped PolyBd

namespace Coins

/-- The `n` bits of `y`, followed by the lowest bits of `T` coins. -/
proc appendCoins {n T k : ℕ} (h : n + T ≤ k * 64) (size n T k (n + T)) (var y : vec k) using coinArity.qsig :=
  var b : vec (n + T)
  unpackBits (show n ≤ k * 64 by omega) y b[0 ..+ n]
  Lang.coins none (show 0 = words 0 from rfl) (show 1 = words wordBits from rfl) b[n ..+ T]
  for u in b do u := u &&& 1
  packBits h b y

theorem den_appendCoins {T k : ℕ} (x : List Bool) (h : x.length + T ≤ k * 64) {y : Fin k → Word}
    (input : y = fun j => memOf (inputWords x) j.1) : ⟦appendCoins h⟧ {} { y } =
      (replicateM (perform (.call none) 0) T).map fun c : Fin T → Word => { y := wordsOfBits k (.ofFnLE
        fun j : Fin (x.length + T) => (x ++ List.ofFn fun i => (c i).getLsbD 0).getD j false) } := by
  run_proc [appendCoins, den_unpackBits, input,
    testBit_natOfWords_input x (show words x.length ≤ k by rw [words_eq]; omega)]
  rw [← bind_done_comp]
  refine congrArg _ (funext fun c => congrArg (map _) (den_packBits_of _ _ (fun j => ?_) _))
  rw [← BitVec.ushiftRight_zero (splice ..), shiftRight_and_one]
  by_cases low : j.1 < x.length
  · cases e : x[j.1] <;> simp [splice, low, low.not_ge, e]
  · simp [splice, not_lt.1 low, j.2]

/-- Append `T` random bits to the input and run `G` on the string. -/
proc drawAndRun {n T k : ℕ} (h : n + T ≤ k * 64) (G : Stmt coinArity.qsig (RunR k 1 (n + T)) (RunW k 1) [])
    (size n T k 1 (n + T)) (var y : vec k × vec 1) using coinArity.qsig :=
  appendCoins h y.1
  G y

/-- The result bit of `D` on the string `z`, in time `poly c`. -/
noncomputable abbrev resultOn (D : Prog Empty Empty) (c : ℕ) (z : List Bool) : BitVec 1 :=
  D.result .empty (fun o => nomatch o) [z.length] (inputWords z) 1 (poly c z.length)

variable {D : Prog Empty Empty} {c : ℕ} (cl : D.Classical) (within : ∀ n, D.Within .empty [n] 0 (poly c n))
  (T : LenExpr)

/-- The program that runs `D` on the input followed by `T` random bits. -/
noncomputable def drawer : PolyProgram (fun _ => coinArity.qsig) (fun _ => []) fun _ => 1 where
  main n := main% (size n (T.eval n) (words (n + T.eval n)) 1 (n + T.eval n))
      (var y : vec (words (n + T.eval n)) × vec 1) =>
    drawAndRun (le_words_mul (n + T.eval n))
      (.runTotal _ _ cl (within (n + T.eval n))) y
    return y.2
  poly := by have := T.polyBd; poly_stmt
  sizes := by have := T.polyBd; poly_static

theorem mean_coins (T : ℕ) (f : (Fin T → Word) → ℝ) :
    mean (replicateM (perform (.call none) 0) T) f = Ex (uniform (Fin T → Word)) f := by
  have := val_simulate_replicateM (A := coins) (t := perform (.call none) 0) (top := 0) (s := []) (ψ := Ket.zero 0)
    (fun _ => trivial) (fun _ => by
      simp only [simulate, Oracle.withCoin, place, rename_map, rename_sample, bind_map, ITree.bind_assoc, done_bind,
        val_sample]) T fun r => .done (f r.1)
  rw [bind_done_comp] at this
  exact this.trans (Ex_congr _ fun _ => by simp [nsq_pi_single])

theorem mean_drawer (x : List Bool) (f : BitVec 1 → ℝ) :
    mean ((((drawer cl within T).main x.length).den (memOf (inputWords x))).map (bitsOfWords _)) f =
      Ex (uniform (Fin (T.eval x.length) → Bool)) fun r => f (resultOn D c (x ++ .ofFn r)) := by
  run_proc [drawer, Main.den, drawAndRun]
  rw [den_appendCoins x _ (funext fun j => by simp [Layout.readW, Homes.read, Home.read, Homes.cells, Home.cells]),
    mean, meanUnder_map, meanUnder_map, ← mean, mean_coins, ← IsUniform.lowBits.Ex_eq]
  refine Ex_congr _ fun τ => congrArg f ?_
  generalize hz : x ++ List.ofFn _ = z
  have len : z.length = x.length + T.eval x.length := by simp [← hz]
  rw [resultOn, (within _).result_eq_final cl trivial, Store.bitsOfWords_words _ (m := 1) (by decide), len,
    ofFn_wordsOfBits, toWords_ofFnLE z len]

include cl within in
/-- A polynomial-time program with the coin whose result is that of `D` on the input and a random string. -/
theorem exists_drawer : ∃ (P : Prog (Adjoin Empty) Empty) (e : ℕ), P.Classical ∧
    (∀ n, P.Within coinArity [n] 0 (poly e n)) ∧ ∀ (x : List Bool) (f : BitVec 1 → ℝ),
      mean (P.timed coinArity [x.length] 0 (poly e x.length) (inputWords x) _) f =
        Ex (uniform (Fin (T.eval x.length) → Bool)) fun r => f (resultOn D c (x ++ .ofFn r)) := by
  let P := drawer cl within T
  obtain ⟨e, timed⟩ := P.exists_timed (ar := fun _ => coinArity) (fun _ => rfl) fun _ => prices_coin
  exact ⟨P.program.prog, e, P.program.classical rfl, fun n => (timed n).1,
    fun x f => (congrArg (mean · f) ((timed _).2 _ _ le_rfl)).trans (mean_drawer ..)⟩

end Coins

open Classical Coins in
/-- What a language in P decides on the input followed by a random string is solved with the coin. -/
public theorem SolvedBy.of_predicate {p : ℕ → ℝ} {K L : Language Bool} (hK : K ∈ Machine.P) {c : ℕ}
    (h : ∀ x : List Bool,
      p x.length ≤ (Pr (uniform (Fin (poly c x.length) → Bool)) fun r => x ++ List.ofFn r ∈ K ↔ x ∈ L : ℚ)) :
    SolvedBy .classical p (decision L) := by
  obtain ⟨D, a, cl, within, hD⟩ := mem_P_iff.1 hK
  obtain ⟨P, e, clP, time, law⟩ := exists_drawer cl within (.poly c)
  refine solvedBy_decision.2 ⟨P, e, clP, time, fun x => (h x).trans_eq (.symm ((law x _).trans ?_))⟩
  simp only [show ∀ z, resultOn D a z = verdictBit K z from hD]
  exact Ex_verdictBit x

end Crypto.Complexity
