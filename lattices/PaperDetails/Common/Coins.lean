/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Problem
public import PaperDefs.Common.Programs

/-! Programs with a coin: time, memory and the probability of an output. -/

@[expose] public section

namespace QL

open Crypto

variable {α β : Type} [Enc α] [Enc β]

/-- Programs with a coin, which returns a word. -/
abbrev CoinProgram : Type 1 := Prog (Adjoin Empty) Empty

/-- Randomized programs: the bounds hold whatever the coins are. -/
abbrev RandomizedTime (P : CoinProgram) (x : α) (T : ℝ) (ok : β → Prop) (told : List ℕ := [(wordsOf x).length])
    (space : ℝ := T) : Prop :=
  TimeWithOracles Arity.empty.withCoin P x T ok told space

/-- The coin that returns the words of `c` in turn. -/
def coinTape {N : ℕ} (c : Fin N → Word) : Oracle Arity.empty.withCoin :=
  Oracle.adjoin nofun fun t _ => (freshAt c t).getD 0

/-- The probability, for uniform words from the coin, that `P` halts within `N` steps with an end in `A`; it is `0` if
`P` is not classical. -/
noncomputable def coinProb {m : ℕ} (P : CoinProgram) (told : List ℕ) (N : ℕ) (input : List Word)
    (A : RunOutcome Arity.empty.withCoin m → Prop) : ℝ :=
  (uniformLaw (Fin N → Word)).prob
    {c | P.classical ∧ ∃ r ∈ runsWith P told N input (coinTape c) m, r.halted ∧ A r}

/-- The probability that `P` halts on `x` with a `good` output. -/
noncomputable def chance (P : CoinProgram) (x : α) (good : β → Prop) (told : List ℕ := [(wordsOf x).length]) : ℝ :=
  ⨆ N, coinProb (m := N) P told N (wordsOf x) fun r => ∃ y, good y ∧ Says r.out y

end QL
