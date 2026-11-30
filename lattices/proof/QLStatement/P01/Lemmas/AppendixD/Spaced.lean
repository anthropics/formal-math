/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Expected
public import QLStatement.P01.Classical

/-! TRUSTED. Paper 1, Lemma D.5 on the machine. Nothing is assumed. -/

public section

namespace QL

open Crypto Real

/-- The calls that have begun, each with the events that it shows; records are not seen. -/
@[expose] def Display.grouped {S : Interface} {E : Type} (D : Display S E) : Display S (List E) :=
  ⟨fun q l o => l = [] ∧ o = none ∨ ∃ es, l = [es] ∧ D.call q es o, fun _ l _ => l = []⟩

namespace ModuleLattices

open Common (askDisplay)

/-- The calls of a text with a sampling oracle, as a run shows them: messages and coins. -/
@[expose] noncomputable def spokenDisplay : Display SamplingAndCoins (Sight (oracleAndCoin (64 * 1))) :=
  (askDisplay (I := Option Bool) (O := fun _ => Option Bool) (fun _ => 32) _).withCalls fun q =>
    ((spoken q).subst Common.Letter.chat).Shown (askDisplay (fun _ => 32) _)

variable [Part3.Facts] [Part3.Apps]

/-- The exchanges `x` are those of an initial segment of an execution of Find on `Λ` with a total number `I` of calls to
the sampling oracle and of generations of random bits. -/
@[expose] def Segment (Λ : ModuleLattice) (x : Transcript (oracleAndCoin (64 * 1))) (I : ℕ) : Prop :=
  ∃ calls o, Λ.find.Shown spokenDisplay.grouped calls o ∧ calls.length = I ∧
    Machine.exchanges (calls.flatten.map (·.1)) = x.reverse

/-- LEMMA D.5, of the program `F` that executes Find in Theorem A. For every sampling oracle and at every time, whether
`F` has halted or not, its exchanges are those of a segment, and it has made at most `(I + 1) 2^(C log² 2n) (m_* β)^C`
steps if that has `I` calls and generations. Not printed: whatever the answers are, the bound also holds for the calls
and rounds of loops of the text up to `I` calls and generations. -/
@[expose] def StepsBetweenCalls (V : Prog Empty Empty) (C₀ : ℕ) (F : Prog (Adjoin (Adjoin Empty)) Empty) : Prop :=
  ∃ C : ℕ → ℕ, TheoremA V C₀ F C ∧ ∀ cs (Λ : ModuleLattice) β, bitSize Λ.data ≤ β →
    let N : ℝ := 2 ^ (C cs * log (2 * Λ.n) ^ 2) * (samplingRank (C cs) Λ.n Λ.k * β) ^ C cs
    (∀ O T, ∀ r ∈ runsWith (ar := oracleAndCoin (64 * 1)) F [(wordsOf Λ.data).length] T (wordsOf Λ.data) O 0,
      Common.Letter.AnswersFit (samplers cs) (bitSize · ^ cs) r.side.base.log →
        (∃ I, Segment Λ r.side I) ∧ ∀ I, Segment Λ r.side I → r.cost ≤ (I + 1) * N) ∧
    ∀ I : ℕ, (Λ.find.budget I).expected (fun _ => .univ) 0 ≤ .ofReal ((I + 1) * N)

end ModuleLattices

end QL
