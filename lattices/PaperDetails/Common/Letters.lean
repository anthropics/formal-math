/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs

/-! Further notions for programs whose queries and answers travel bit by bit: the oracle for a function, success without
coins for randomized oracles, the calls that have ended, the outputs of the runs that halt. -/

@[expose] public section

namespace QL.Common

open Crypto
open scoped ENNReal

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]

namespace Letter

/-- The oracle for `F`, after the calls `log`: a call that fetches gets the next bit of `F y`, where `y` is the query
that has been sent, and no bit after the last one; a call that sends gets no bit. -/
noncomputable def reply (F : ∀ y, O y) (log : List (BitVec 64 × BitVec 64)) (q : BitVec 64) :
    BitVec 64 :=
  word 64 (bitsOf
    ((bit q).elim ((read (pending log).1).bind fun y => (bitsOf (F y))[(pending log).2.length]?) fun _ => none))

end Letter

open Letter

/-- A program with a coin and an oracle, and the exponent of its time. Probabilities are zero unless it is classical. -/
structure BitwiseOracleProgram : Type 1 where
  prog : OracleProgram
  timeExponent : ℕ

/-- `T` is at least `u^C (|x| + w + 2)^C`, with the exponent `C` of the program and `|x|` in bits; `w` is the length of
a query or an answer. -/
def BitwiseOracleProgram.Allows (P : BitwiseOracleProgram) (u : ℝ) (x : α) (w : ℕ) (T : ℕ) : Prop :=
  u ^ P.timeExponent * (bitSize x + w + 2) ^ P.timeExponent ≤ T

variable (P : BitwiseOracleProgram) (x : α) (L : OracleClass I O)

/-- With every oracle of `L`, however long its answers may be, the program halts with a `good` output, having tossed no
coin, with probability at least `p`. -/
def BitwiseOracleProgram.FindsWithEvery (p : ℝ) (good : γ → Prop) : Prop :=
  ∀ K : AnswerLaw 64,
    AnswersByLetters K L → .ofReal p ≤ ⨆ T, K.law.prob (m := T) P.prog [(wordsOf x).length] T (wordsOf x)
    fun r => r.side.log = [] ∧ ∃ y, good y ∧ Says r.out y

/-- The same, and there are oracles of `L`. -/
def BitwiseOracleProgram.Finds (p : ℝ) (good : γ → Prop) : Prop := L.Total ∧ P.FindsWithEvery x L p good

/-- The strings of the queries and answers of the calls that have ended, the latest first. -/
noncomputable def Letter.endedCalls : List (BitVec 64 × BitVec 64) → List (List Bool × List Bool)
  | [] => []
  | e :: log => (if bit e.1 = none ∧ bit e.2 = none then [pending log] else []) ++ endedCalls log

/-- The exchanges are these calls, the latest first: no message is under way, and each call that has ended spells its
query and its answer (`none`: a string that spells no answer). -/
def Letter.AreCalls {β : Type} [Enc β] (calls : List (I × Option β))
    (log : List (BitVec 64 × BitVec 64)) : Prop :=
  pending log = ([], []) ∧ List.Forall₂ (fun c e => e.1 = bitsOf c.1 ∧ read e.2 = c.2) calls (endedCalls log)

/-- Every run that halts, and in which the answers are possible for `L`, writes a `good` output `y`, and its exchanges
satisfy `after y`; the output is read from any number `m` of bits that can hold it. -/
def BitwiseOracleProgram.Returns (P : BitwiseOracleProgram) (x : α) (L : OracleClass I O)
    (good : γ → Prop) (after : γ → List (BitVec 64 × BitVec 64) → Prop := ⊤) : Prop :=
  let runs T 𝒪 m := runsWith (ar := oracleAndCoin 64) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 m
  ∀ u T 𝒪, ∀ r ∈ runs T 𝒪 0, r.halted → AnswersFit L (fun _ => u) r.side.base.log →
    ∃ y, good y ∧ after y r.side.base.log ∧ ∀ m > bitSize y, ∀ r' ∈ runs T 𝒪 m, Says r'.out y

end QL.Common
