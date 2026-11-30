/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Letters

/-! Programs that call a subroutine bit by bit: their time, their queries, the number of calls, and what they
return if the calls that they make are answered well. -/

public section

namespace QL.Common

open Crypto Letter

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]

/-- As long as the answers are possible for `L`: the classical program halts in time polynomial in `v`, the length of
`x` and the length `u` of the longest answer, neither `v` nor `u` being told; in a run that ends, all queries are `ok`
and at most `calls` answers have ended (a call that fetches and gets no bit ends an answer). -/
@[expose] def BitwiseOracleProgram.RunsOver (P : BitwiseOracleProgram) (v : ℝ) (x : α) (L : OracleClass I O)
    (ok : I → Prop) (calls : ℕ) : Prop :=
  P.prog.classical ∧
    ∀ u T 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin 64) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 0,
    let log := r.side.base.log
    AnswersFit L (fun _ => u) log → (P.Allows v x u T → r.halted) ∧
      (r.weight ≠ 0 → QueriesSpelled ok log ∧ log.countP (fun e => (bit e.1).isNone && (bit e.2).isNone) ≤ calls)

/-- Let `K` be an oracle whose answers end with probability one. If the answer solves `A` with probability at least `p`
whenever the program, in a run that halts, begins to fetch an answer after exchanges `t` that are possible for `K`, then
the program tosses no coin and halts with a `good` output with probability at least `p'`. -/
@[expose] def BitwiseOracleProgram.FindsIfSolved (P : BitwiseOracleProgram) (x : α) (A : Search I O) (p p' : ℝ)
    (good : γ → Prop) : Prop :=
  ∀ K : AnswerLaw 64, AnswersByLetters K (fun q => (.univ : Set (PMF (Option (O q))))) →
    (∀ T 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin 64) P.prog [(wordsOf x).length] T (wordsOf x) 𝒪 0, r.halted →
      ∀ (t : Transcript (oracleAndCoin 64)) (sent reply : BitVec 64),
        ⟨some none, sent, reply⟩ :: t <:+ r.side → bit sent = none → K.law.chance t ≠ 0 →
        ∀ q, pending t.base.log = (bitsOf q, []) →
          .ofReal p ≤ ∑' y : {y // A.IsSolution q y}, answerProbability K t (bitsOf y.1)) →
    .ofReal p' ≤ ⨆ T, K.law.prob (m := T) P.prog [(wordsOf x).length] T (wordsOf x)
      fun r => r.side.log = [] ∧ ∃ y, good y ∧ Says r.out y

end QL.Common
