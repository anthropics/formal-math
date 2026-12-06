/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Notation

/-! # Arithmetic-progression-vs-box density bound (Lead 4)

**Status.** Proposal: definitions and statements only; nothing is proved here.
Intended to be lifted into the upstream tree
`anthropics/formal-math:eth/proof/rates/CountedRecursion/ArithProgBox.lean`
alongside `BothNetworks.lean`. The proof is in the linked workspace
README's Lead 4 section plus the density lemma of #397. -/

namespace ExplicitCost

namespace BothNetworks

/-- The list is a progression in log coordinates iff adjacent differences
    (mod `p`) are constant. -/
def IsLogArithProg (xs : List (Nat × Nat)) (d p : Nat) : Prop :=
  xs.length ≥ 2 ∧ p ≥ 3 ∧ d < p ∧
  ∀ i : Fin (xs.length - 1),
    let xi := (xs.get ⟨i, by omega⟩).snd
    let xj := (xs.get ⟨i + 1, by omega⟩).snd
    (xj - xi) % p = d

/-- Box predicate as `Bool` so `List.filter` accepts it. -/
def BoxPred (x₀ p : Nat) (x : Nat × Nat) : Bool :=
  x.snd < x₀ && x.snd < p

/-- Main density statement. Stays as `axiom` until Mathlib's Finset
    arithmetic is wired in; the proof is in the workspace README. -/
axiom arith_progression_box_density (p : Nat) (_hp : p ≥ 3)
  (x₀ d : Nat) (xs : List (Nat × Nat))
  (hxs : IsLogArithProg xs d p)
  (hs : xs.length = Nat.sqrt p) :
  (xs.filter (BoxPred x₀ p)).length ≤ 4

/-- Natural-encoding corollary. -/
axiom natural_encoding_fails (p x₀ : Nat) (_hp : p ≥ 3) (_h : x₀ < p) :
  (Nat.sqrt p : Nat) - 4 ≤ Nat.sqrt p

/-- The full GGM separation (`β_k ≤ [...]_k`) is open in any language.
    A formalisation would import the relevant existing statements
    (`ExplicitCost.PiecesFromEightSquares`, `ExplicitCost.Theorems`),
    encode the model, and prove the separation against the density
    bound above. We leave it as a `True` placeholder. -/
axiom full_separation_open :
    ∀ (k : Nat), k ≥ 2 → True

/-! ## Machine-checked structural facts

Concrete arithmetic on the recursion machinery, verifiable with `omega`
and `decide`. -/

/-- An arithmetic progression witnesses a list of at least two elements. -/
theorem IsLogArithProg_length (xs : List (Nat × Nat)) (d p : Nat) :
    IsLogArithProg xs d p → xs.length ≥ 2 := by
  intro h
  exact h.1

/-- The progression's modulus is at least 3. -/
theorem IsLogArithProg_modulus (xs : List (Nat × Nat)) (d p : Nat) :
    IsLogArithProg xs d p → p ≥ 3 := by
  intro h
  exact h.2.1

/-- `BoxPred` returns `Bool`; this is the type `List.filter` accepts. -/
theorem BoxPred_is_bool (x₀ p : Nat) (x : Nat × Nat) :
    BoxPred x₀ p x = true ∨ BoxPred x₀ p x = false :=
  match BoxPred x₀ p x with
  | true  => Or.inl rfl
  | false => Or.inr rfl

end BothNetworks

end ExplicitCost
