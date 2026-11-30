/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import PaperDetails.Common.Letters

/-! TRUSTED. Probabilistic programs with an oracle on words, whose time depends on a number that they are not told. -/

public section

namespace QL.Common

open Crypto

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] (P : BitwiseOracleProgram) (u : ℝ)
  (x : α) (w : ℕ)

/-- Given `x`, the program halts within that time, for EVERY oracle and all coins. -/
@[expose] def BitwiseOracleProgram.Halts : Prop :=
  ∀ T, P.Allows u x w T → HaltsWith (oracleAndCoin (64 * w)) P.prog [(wordsOf x).length] T (wordsOf x)

/-- It halts in time. Oracles of `L` exist; with each of them, the law `μ` of the output, which is read from `w` words
(`none`: no output), satisfies `Φ`. -/
@[expose] def BitwiseOracleProgram.Runs (L : OracleClass I O) (Φ : PMF (Option γ) → Prop) : Prop :=
  P.Halts u x w ∧ L.Total ∧ ∀ T, P.Allows u x w T → ∀ K : AnswerLaw (64 * w), Obeys K L → ∃ μ, Φ μ ∧
    ∀ y, K.law.prob (m := 64 * w) P.prog [(wordsOf x).length] T (wordsOf x) (Says ·.out y) = μ (some y)

/-- Given `x`, whatever the oracle answers, the program executes `t`; the answer to `y` is read up to the size `bd
y`. -/
@[expose] def BitwiseOracleProgram.Executes (bd : I → ℕ) (t : Alg (Ask I O) γ) : Prop :=
  BehavesOn (ar := oracleAndCoin (64 * w)) ⊤ P.prog x (t.Shown (askDisplay bd _)) [(wordsOf x).length]

end QL.Common
