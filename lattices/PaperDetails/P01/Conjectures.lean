/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.PartFive

/-! # Paper 1, Section 31.4, details: arithmetic invariants; lower bounds for LIP that hold and that fail -/

@[expose] public section

namespace QL.P01

open Matrix

variable {r : ℕ}

/-- The arithmetic invariants of Ducas and van Woerden agree: determinant, the groups that the inner products and the
squared norms generate, and the genus. -/
def SameInvariants (S S' : Square r ℚ) : Prop :=
  let norms (S : Square r ℚ) := Set.range fun x : Fin r → ℤ => (fun i => (x i : ℚ)) ⬝ᵥ S *ᵥ fun i => (x i : ℚ)
  S.det = S'.det ∧ Submodule.span ℤ (.range S.uncurry) = .span ℤ (.range S'.uncurry) ∧
    Submodule.span ℤ (norms S) = .span ℤ (norms S') ∧ SameGenus S S'

/-- The lower bound `2^(f n)` for search LIP: for some `a`, no quantum program solves it for almost all members within
`2^(f n)` steps on all inputs of at most `n^a` words. -/
def SearchIsHard (n : ℕ → ℕ) (Q : ∀ i, Square (n i) ℚ) (f : ℕ → ℝ) : Prop := ∃ a, ∀ P, ¬Searches P n Q a f

/-- The same for distinguishing LIP. -/
def DistinguishingIsHard (n : ℕ → ℕ) (Q : ∀ i, Fin 2 → Square (n i) ℚ) (f : ℕ → ℝ) : Prop :=
  ∃ a, ∀ P, ¬Distinguishes P n Q a f

/-- The bound `2^(cn)` for search LIP fails for every sequence of lattices in `𝒞` of growing rank, by one program for
all sequences, `c` and `a`; and their gap is of the order of `n^θ`. -/
def SearchBoundFails (𝒞 : ∀ n, Square n ℚ → Prop) (θ : ℝ) : Prop :=
  (∃ P, ∀ n Q, StrictMono n → (∀ i, 𝒞 (n i) (Q i)) → ∀ c > (0 : ℝ), ∀ a, Searches P n Q a (c * ·)) ∧
    ∀ n ≥ 1, ∀ Q, 𝒞 n Q → gap Q ∈ Set.Icc ((n : ℝ) ^ θ / 6) (n ^ θ)

end QL.P01
