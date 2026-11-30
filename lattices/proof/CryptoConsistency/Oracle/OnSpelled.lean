/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Hosting.Call
public import CryptoConsistency.Languages.Deciding
public import CryptoConsistency.Oracle.Spelled
import CryptoConsistency.Hosting.Feed
import Crypto.Lang.Program.Rewriting
import Crypto.Words.Memory
public import Crypto.Util.Foldl

/-! # A decider run on the string that a query spells

An algorithm strips the highest 1 off the input; the decider is called on what is left, at its length. -/

namespace Crypto.Complexity

open Crypto.Comp Prog Lang
open Hosting
open scoped PolyBd

namespace Oracles

/-- `k :=` the position of the highest 1 (0 if there is none), which is cleared. -/
proc stripMark {n : ℕ} (size n (n + 1)) (var k : idx (n + 1)) (var bits : vec n) using noOracle :=
  for u in bits, i in range n do
    if u ≠ 0 then k := i
  for u in bits, i in range n do
    if i = k then u := 0

theorem poly_stripMark : Stmt.Poly (fun n => stripMark (n := n)) 0 := by poly_stmt

theorem den_stripMark {n : ℕ} (q : BitVec n) : ⟦stripMark⟧ {} { k := 0, bits := fun i => bitW (q.getLsbD i) } = .done
    { k := ⟨_, Nat.lt_succ_of_le (length_spelled_le q)⟩, bits := fun i => bitW ((spelled q).getD i false) } := by
  run_proc [stripMark]
  generalize e : Fin.foldl n _ _ = k
  obtain rfl : k = ⟨_, Nat.lt_succ_of_le (length_spelled_le q)⟩ := by
    refine Fin.ext (.trans ?_ ((congrArg Nat.log2 (Nat.mod_eq_of_lt q.isLt)).trans (length_spelled q).symm))
    refine e ▸ foldl_inv (fun i (k : Fin (n + 1)) => k.1 = (q.toNat % 2 ^ i).log2) (by simp [Nat.mod_one])
      fun i k hk => ?_
    have := Nat.mod_lt q.toNat (Nat.two_pow_pos i)
    rw [Nat.mod_pow_succ, ← Nat.toNat_testBit, BitVec.testBit_toNat]
    cases q.getLsbD i
    exacts [by simpa using hk, by simpa using ((Nat.log2_eq_iff (by omega)).2 (by omega)).symm]
  refine congrArg (fun bits => ITree.done (_, bits, ())) (funext fun i => ?_)
  rw [getD_spelled]
  grind [bitW]

/-- The string that the input spells. -/
noncomputable abbrev readSpelled : StrAlg words 0 := .rewriting poly_stripMark

theorem den_readSpelled {n : ℕ} (q : BitVec n) : ∃ out, readSpelled.den n (toWords q) = .done out ∧
    out.1.1 = (spelled q).length ∧ ∀ M : ℕ → Word, (∀ j, M j.1 = out.2 j) →
      readWords M 0 (words (spelled q).length) = inputWords (spelled q) :=
  have short := length_spelled_le q
  have ⟨out, den, length, bits⟩ := StrAlg.den_rewriting poly_stripMark q (z := ((spelled q).getD · false)) (by grind)
    (den_stripMark q)
  ⟨out, den, length, fun M mem => readWords_eq_input _ fun j hj => bits M mem j (hj.trans_le (words_mono short))⟩

section
variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ] [DecidableEq Ω] [DecidableEq Ξ]

/-- Run `A`, whose names, if any, are coins, on the string that the input spells. -/
public noncomputable def onSpelled (emb : Ξ → Ω) (A : Prog Ω Ξ) : Asm.Code Ω Ξ :=
  host (feed readSpelled {}) point (fun _ => true) emb .same .qsame A

/-- The host is classical. -/
public theorem classical_onSpelled {emb : Ξ → Ω} {A : Prog Ω Ξ} (h : A.Classical) :
    (onSpelled emb A).assemble.Classical :=
  classical_host (classical_feed ..) h (fun _ => id) trivial

/-- What `A` delivers on the spelled string, within a bound read at the width, is delivered on the query. -/
public theorem delivers_onSpelled {ar : Arity Ω Ξ} (shape : Shaped ar (fun _ => true) 0) (A : Prog Ω Ξ) {B : ℕ → ℕ}
    (hB : PolyBd B) : ∃ B', PolyBd B' ∧ ∀ {μ n} (q : BitVec n) {t : Comp ar.qsig (BitVec 1)},
      A.Delivers μ ar.qsig (spelled q).length (inputWords (spelled q)) t (B n) →
        (onSpelled ar.emb A).assemble.Delivers μ ar.qsig n (toWords q) t (B' n) := by
  obtain ⟨P, hP, first⟩ := prepares_feed readSpelled {}
  refine ⟨_, polyBd_hostBound (onSpelled ar.emb A) (Fintype.card Ω) .var hP hB (.const 0), fun {μ n} q {t} run => ?_⟩
  obtain ⟨out, den, len, input⟩ := den_readSpelled q
  exact t.map_id ▸ (tracks_relay (len ▸ first den) shape rfl concludes_point
    fun M mem => (input M mem).symm ▸ run).delivers

end

end Oracles

open Oracles

variable {k : Model} {L : Language Bool}

/-- A decider of `L` decides the queries that spell a member of `L`. -/
public theorem WonBy.onSpelled {p : ℝ} (h : WonBy k (fun _ => p) (decision L)) :
    WonBy k (fun _ => p) (decision (spellings L)) := by
  obtain ⟨A, c, kind, good⟩ := wonBy_decision.1 h
  obtain ⟨B, hB, run⟩ := delivers_onSpelled shaped_coin A (.poly c)
  exact wonBy_of_delivers (kind.imp classical_onSpelled) hB fun y =>
    ⟨_, run (.ofBoolListLE y) (delivers_timed.mono_bound (poly_mono c (length_spelled_le _))), good _⟩

end Crypto.Complexity
