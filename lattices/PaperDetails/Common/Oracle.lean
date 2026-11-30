/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.OracleLaws

/-! Programs that discard the number they are told; deterministic programs with randomized oracles; two oracles side by
side. -/

@[expose] public section

namespace QL.Common

/-- The program does not read the number `u` that it is told: its first instruction overwrites the address register 2,
which holds `u`, by the empty register 3. The number still fixes the width of queries and answers, and so the address
at which an answer of the oracle arrives. -/
def Bounded.Untold {Ω : Type} (P : Bounded Ω) : Prop := P.prog.at? 0 = some (.atom (.acopy 2 3))

open Crypto in
/-- Told `u` and given `x`, `P` does not toss the coin, whatever the oracle answers. -/
def PolyOracleProgram.NoCoin {α : Type} [Enc α] (P : PolyOracleProgram) (u : ℕ) (x : α) : Prop :=
  ∀ κ input, Gives κ input x →
    ∀ 𝒪 : Oracle (oracleAndCoin (P.width κ u)), ∀ r ∈ runsWith P.prog [κ, u] (P.time κ u) input 𝒪 0, r.side.log = []

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] in
/-- Without coins: all instances of `B` have solutions, and for every oracle, stateless or not, that answers them by
solutions, `P` makes at most `Q` queries, all `ok`, and returns a `good` output. -/
def PolyOracleProgram.Computes (P : PolyOracleProgram) (u : ℕ) (x : α) (B : Search I O) (ok : I → Prop) (Q : ℕ∞)
    (good : γ → Prop) : Prop :=
  P.NoCoin u x ∧ P.Runs u x (B.spec 1) ok Q fun μ => μ.prob {o | ∃ y ∈ o, good y} = 1

/-- The answers of two oracles side by side. -/
def Either {I J : Type} (A : I → Type) (B : J → Type) : I ⊕ J → Type
  | .inl x => A x
  | .inr y => B y

instance {I J : Type} {A : I → Type} {B : J → Type} [∀ x, Enc (A x)] [∀ y, Enc (B y)] : ∀ z, Enc (Either A B z)
  | .inl x => inferInstanceAs (Enc (A x))
  | .inr y => inferInstanceAs (Enc (B y))

end QL.Common
