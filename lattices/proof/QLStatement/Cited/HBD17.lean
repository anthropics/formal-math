/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Groups.HBD17
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. String isomorphism [Bab16], [HBD17], as paper 1 cites it. -/

public section

namespace QL.Codes

/-- `τ` is a permutation of `I` with `c' ∘ (τ × τ) = c`. -/
@[expose] def IsStringIso {k : ℕ} (c c' : Matrix (Fin k) (Fin k) ℕ) (τ : Fin k → Fin k) : Prop :=
  τ.Bijective ∧ ∀ x y, c' (τ x) (τ y) = c x y

end QL.Codes

namespace QL.Iso

open Crypto Real

variable (P : Prog Empty Empty) (C : ℕ)

/-- [Bab16, Theorem 1.1.1], [HBD17, Theorem 1.1], as the proof of Corollary 42.6 (a) uses them (there `k = 2m`): given
two strings on `I × I`, `|I| = k`, of at most `β` bits, the deterministic program `P` finds an isomorphism under the
symmetric group of `I`, or decides that there is none, in time `2^((lg k)^C) β^C`. It executes Babai's algorithm. -/
@[expose] def SolvesStrings [Bab16.Methods] : Prop :=
  ∀ k ≥ 2, ∀ (c c' : Matrix (Fin k) (Fin k) ℕ) (β : ℕ), bitSize (c, c') ≤ β →
    let time : ℝ := 2 ^ logb 2 k ^ C * β ^ C
    RunsText P (c, c') (Bab16.Text.graphIso (A := ℕ) c c') ∧
      DeterministicTime P (c, c') time fun o : Option (Fin k → Fin k) =>
        (∀ τ ∈ o, Codes.IsStringIso c c' τ) ∧ (o = none → ∀ τ, ¬Codes.IsStringIso c c' τ)

end QL.Iso
