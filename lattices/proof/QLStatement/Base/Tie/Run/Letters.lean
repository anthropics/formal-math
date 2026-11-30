/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Strays
public import QLStatement.Base.Tie.Run.Untold
public import QLStatement.Base.Tie.Text.Loops

/-! TRUSTED. The clause on texts for programs whose queries and answers travel bit by bit (`PaperDefs/Common/Programs`
and `PaperDetails/Common/Letters`). The clauses here excuse a run in which an answer ends that `L` does not allow. -/

public section

namespace QL.Common

open Crypto
open scoped ENNReal

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]

namespace Letter

/-- A call sends a bit, or it fetches a bit (`none`); an answer without a bit ends the message. -/
abbrev sig : Interface := Ask (Option Bool) fun _ => Option Bool

/-- The bits of the query are sent; then bits are fetched until the message ends. -/
@[expose] noncomputable def exchange (x : I) : Alg sig (Option (O x)) :=
  (Alg.forEach (bitsOf x) () fun b _ => (query (some b)).bind fun _ => .pure ()).bind fun _ =>
    .loop (fun l => (query none).bind fun o => .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) []

/-- Coins are tossed; a query and its answer are exchanged. -/
@[expose] noncomputable def chat : ∀ q, Alg sig ((Ask I O).Answer q) := Alg.either (S₁ := coinSig) toss exchange

end Letter

open Letter

section

variable (P : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (L : OracleClass I O)

/-- Given `x`, the program executes `t` as long as the answers are possible for `L`. The exception is the oracle's doing
alone if no `L x` is empty and the codes are injective. The output is read from `m` bits, for every `m`; the exchanges
of a run fix the answers that `t` gets, hence one output for all `m` (`ByLetters.says`). -/
@[expose] def ByLetters (t : Alg (Ask I O) γ) : Prop :=
  ∀ m, QL.Executes (oracleAndCoin (64 * 1)) ⊤ [(wordsOf x).length] (wordsOf x) P
    (((t.subst chat).Shown (askDisplay (fun _ => 32) _)).unless
      fun e => ∀ u, ¬AnswersFit L (fun _ => u) (Transcript.base e.reverse).log) (m := m)
    fun r o => ∀ y ∈ o, bitSize y < m → Says r y

/-- At every time, whether the program has halted or not, its exchanges are those of an initial part of an execution of
`t`, as long as the answers are possible for `L`. -/
@[expose] def BegunByLetters (t : Alg (Ask I O) γ) : Prop :=
  ∀ 𝒪 T, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 0,
    (∃ u, AnswersFit L (fun _ => u) r.side.base.log) → ∃ l, (t.subst chat).Shown (askDisplay (fun _ => 32) _) l none ∧
      Machine.exchanges (l.map (·.1)) = r.side.reverse

end

variable (P : BitwiseOracleProgram) (v : ℝ) (x : α) (L : OracleClass I O)

/-- As long as the answers are possible for `L`: the program executes `t`, and each run halts in time polynomial in `v`,
the length of the input and the length `u` of the longest answer, whatever the coins are. It is told neither `v` nor
`u`. -/
structure BitwiseOracleProgram.Confers (t : Alg (Ask I O) γ) : Prop where
  executes : ByLetters P.prog x L t
  halts : ∀ u T, P.Allows v x u T → ∀ 𝒪, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P.prog [(wordsOf x).length] T
    (wordsOf x) 𝒪 0, AnswersFit L (fun _ => u) r.side.base.log → r.halted
  classical : P.prog.classical

/-- The same for a text without coins. -/
abbrev BitwiseOracleProgram.Converses (t : Alg (askSig I O) γ) : Prop := P.Confers v x L t.inr

end QL.Common
