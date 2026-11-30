/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Desk.Host
import QL.P01.Lemmas.Trusted.Descent
import QL.P01.Lemmas.Trusted.Machine.Sizes
import QL.P01.Lemmas.Trusted.Stages
import QL.Quantum.Texts.Jobs.Close
import QL.Extract.Closed
import QLStatement.Base.Tie.Guest.Desk
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 1, Part 3: Convention 17.6, Section 22, Lemma 23.3

The results that take `[Pow2Rule]` hold for every choice of the powers of two `x ≃ B` in `[B, 4B]` (Convention 17.6);
the others are for the printed rule. -/

namespace QL

open Real in
/-- Convention 17.6, second sentence: the printed rule gives a power of two in `[B, 4B]`, and every choice `x(B)` of
such powers is made by a rule of the kind for which the results on the texts hold. -/
theorem Pow2Rule.rules_named : (∀ [∀ y : ℚ, HasApp (exp y)], @Sound printed) ∧
    ∀ x : ℝ → ℝ, (∀ B, 0 < B → Near (x B) B) →
      ∃ (_ : Pow2Rule) (_ : Sound), ∀ (B : ℝ) [HasApp (log B)], 0 < B → simeq B = x B :=
  ⟨sound_printed, fun _ => exists_sound⟩

/-- Section 22: Theorem 22.4, Proposition 22.6, Proposition 22.11, Lemma 22.12, Lemma 22.13, Lemma 22.14 (22.12 to
22.15), Lemma 22.17, Lemma 22.18, Proposition 22.19. -/
theorem Descent.results_named : ∃ e, ∀ [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound], Descent.Results e := Descent.results

/-- The exponent for the lengths of correct answers of the rank-two oracle. -/
def Part3.answerConst : ℕ from Part3.exists_shortAnswers
/-- AUXILIARY: correct answers are short. -/
theorem Part3.answerConst_spec : Part3.ShortAnswers Part3.answerConst := by named

/-- The programs for the rounds of the host of Lemma 23.3, and the constants of its bounds. -/
def Common.deskReader : Tape.HostSource × (ℕ → ℕ) from Common.exists_hostsLetters

/-- The host of Lemma 23.3. -/
abbrev Common.desked := Machine.Desk.host Common.deskReader.1

/-- The host, and the length of its text. -/
theorem Common.desked_spec : Common.HostsLetters Common.desked Common.deskReader.2 ∧
    ∀ e R G B, (Common.desked e R G B).length ≤ R.length + G.length + B.length + Common.deskReader.2 e := by named

/-- Lemma 23.3, for texts and for programs of the machine; Lemma 23.6 and Remark 23.8 read the second form. -/
theorem Counting.cut_named : Counting.Composition ∧ Common.HostsLetters Common.desked Common.deskReader.2 :=
  ⟨Counting.composition, Common.desked_spec.1⟩

end QL

#named
