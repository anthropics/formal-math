/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs

/-! Paper 1: Las Vegas programs whose queries and answers travel bit by bit, in the form in which they are composed. -/

@[expose] public section

namespace QL

open Crypto
open scoped ENNReal

section

variable {Ω : Type} {ar : Arity Ω Empty} [DecidableEq Ω] (K : OracleLaw ar) (P : Prog Ω Empty) (ps : List ℕ)
  (input : List Word)

/-- The program halts with probability one, after at most `N` steps on average. -/
structure OracleLaw.LasVegas (N : ℝ≥0∞) : Prop where
  terminates : K.Terminates P ps input
  steps : ∀ T, (K.mean (m := 0) P ps T input fun r => r.cost) ≤ N

open Classical in
/-- The exchanges `earlier` are repeated; after them `K` answers, and sees the later exchanges only. -/
noncomputable def OracleLaw.afterRepeating (earlier : Transcript ar) : OracleLaw ar := fun t o q =>
  if h : ∃ a, ⟨o, q, a⟩ :: t <:+ earlier then .pure h.choose else K (t.take (t.length - earlier.length)) o q

end

namespace Common

open Letter

variable {I α β : Type} [Enc I] [Enc α] [Enc β] {O : I → Type} [∀ y, Enc (O y)] (P : OracleProgram) (x : α)

section

variable (L : OracleClass I O)

/-- With every oracle of `L` whose answer to a query `y` has at most `u y` bits, the program, given `x`,
halts with probability one, after at most `N` steps on average. It is told neither `u` nor `N`. That there are such
oracles is stated apart (`GaussianOraclesExist`), as the theorems hold for every bound `u`. -/
def VegasByLetters (u : I → ℕ) (N : ℝ≥0∞) : Prop :=
  ∀ K : AnswerLaw 64, AnswersByLetters K L → (∀ t, K.law.chance t ≠ 0 → AnswersFit L u t.base.log) →
    K.law.LasVegas P [(wordsOf x).length] (wordsOf x) N

end

variable (L L' : OracleClass I O) (u : I → ℕ)

/-- Given `x`, the classical program asks queries that are `ok` and, if it halts, returns a `good` output between two
messages, as long as the answers are possible for `L`; the outputs have fewer than `b` bits, for a bound `b` that holds
for all runs, and `m` bits of them are read. With the oracles of `L'` whose answer to a query `y` has at most `u y`
bits, it halts with probability one, after at most `N` steps on average. -/
structure SolvesByLetters (ok : I → Prop) (good : β → Prop) (N : ℝ≥0∞) : Prop where
  classical : P.classical
  sure : ∃ b, ∀ 𝒪 T m, ∀ r ∈ runsWith (ar := oracleAndCoin 64) P [(wordsOf x).length] T (wordsOf x) 𝒪 m,
    (∃ u, AnswersFit L (fun _ => u) r.side.base.log) → QueriesSpelled ok r.side.base.log ∧
      (r.halted → pending r.side.base.log = ([], []) ∧ ∃ y, good y ∧ bitSize y < b ∧ (bitSize y < m → Says r.out y))
  steps : VegasByLetters P x L' u N

end Common

namespace P01

open Common

/-- The bound `steps` of a Las Vegas program holds for a run that begins after any history `earlier` of exchanges with
the oracle in which the last message has ended. -/
def AfterEveryHistory {I α : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc α]
    (program : OracleProgram) (x : α) (L : OracleClass I O) (length : I → ℕ) (steps : ℝ) : Prop :=
  ∀ K : AnswerLaw 64, Letter.AnswersByLetters K L →
    (∀ t, K.law.chance t ≠ 0 → Letter.AnswersFit L length t.base.log) →
    ∀ earlier, K.law.chance earlier ≠ 0 → Letter.pending earlier.base.log = ([], []) →
      (AnswerLaw.law fun t => K (t ++ earlier)).LasVegas program [(wordsOf x).length] (wordsOf x) (.ofReal steps)

open Classical in
/-- Let `K` be an oracle of `L` whose answers to `q` have at most `length q` bits, and `earlier` a history in which the
last message has ended. The oracle after this history is again such an oracle; and conditionally on the history, the
rest of a run is a run with that oracle: the mean of `f` over the runs that begin with `earlier` is the probability of
`earlier` times the mean for the oracle that repeats `earlier` and then answers as `K` does after it. These two facts
are what the conditional bounds on a call, or on a part of a run, use; `f` counts steps or is the indicator of an
event. -/
def ConditionallyOnHistory {I : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] (L : OracleClass I O) (length : I → ℕ) :
    Prop :=
  let IsOracle (K : AnswerLaw 64) :=
    Letter.AnswersByLetters K L ∧ ∀ t, K.law.chance t ≠ 0 → Letter.AnswersFit L length t.base.log
  ∀ K, IsOracle K → ∀ earlier, K.law.chance earlier ≠ 0 → Letter.pending earlier.base.log = ([], []) →
    let later : AnswerLaw 64 := fun t => K (t ++ earlier)
    IsOracle later ∧ ∀ (program : OracleProgram) told T input m (f : RunOutcome (oracleAndCoin 64) m → ℝ≥0∞),
      let part (r : RunOutcome (oracleAndCoin 64) m) := if earlier <:+ r.side then f r else 0
      K.law.mean program told T input part =
        K.law.chance earlier * (later.law.afterRepeating earlier).mean program told T input part

end P01

end QL
