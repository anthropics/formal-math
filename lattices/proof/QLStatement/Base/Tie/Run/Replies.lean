/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Letters

/-! TRUSTED. Deterministic programs with an oracle for a function, whose queries and answers travel bit by bit; the time
may depend on the answers. -/

public section

namespace QL.Common

open Crypto

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] (F : ∀ y, O y)

namespace Letter

/-- All answers in `log` are those of the oracle for `F`. -/
@[expose] def Replied (log : List (BitVec 64 × BitVec 64)) : Prop :=
  ∀ e earlier, e :: earlier <:+ log → e.2 = reply F earlier e.1

end Letter

open Letter

/-- DETERMINISTIC, with the oracle for `F` on single words. The program is given `x` and told the number of its
words. As long as the answers are those of this oracle, it executes `t`, where one query of `t` is one `exchange`. It
is classical; with this oracle it tosses no coin and halts within `T` steps with a `good` output. -/
structure AsksInBits (P : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (t : Alg (askSig I O) γ) (T : ℝ)
    (good : γ → Prop) : Prop where
  executes : ∀ m, QL.Executes (oracleAndCoin (64 * 1)) ⊤ [(wordsOf x).length] (wordsOf x) P
    (((t.subst exchange).Shown (askDisplay (fun _ => 32) _)).unless
      fun e => ¬Replied F (Transcript.base e.reverse).log) (m := m) fun r o => ∀ y ∈ o, bitSize y < m → Says r y
  halts : ∃ m, ∀ N : ℕ, T ≤ N → (AnswerLaw.law (W := 64 * 1) fun e q => .pure (reply F e.base.log q)).prob (m := m) P
    [(wordsOf x).length] N (wordsOf x) (fun r => r.side.log = [] ∧ ∃ y, good y ∧ Says r.out y) = 1

end QL.Common
