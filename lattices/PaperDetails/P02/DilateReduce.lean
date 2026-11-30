/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import PaperDetails.Common.Lattice
public import Mathlib.Data.Nat.Log

/-! # Paper 2: dilations (Definition 4.1) and the runs of DilateReduce (Algorithm 4.4)

Lattices of any rank are given by lists of vectors. The algorithm is a relation: of the LLL algorithm only the output
that Fact 2.1 (a) states is asked, and ties in the rounding are broken in any way. The text with recorded steps in
`QLStatement/P02/Text/One` (`cut`) runs the LLL algorithm itself; its executions are among these runs. -/

@[expose] public section

namespace QL.P02

open InnerProductSpace (gramSchmidt)
open Common Matrix

variable {n : ℕ}

/-- The number `p = ⌈log (40 n^(3/2))⌉` of Definition 4.1. -/
def roundBits (n : ℕ) : ℕ := Nat.clog 4 (1600 * n ^ 3)

section
variable {K : Type} [Field K]

/-- Definition 4.1: the dilation `Dil_a = Id + a aᵀ / ‖a‖²`. -/
def dil (a : Fin n → K) : Matrix (Fin n) (Fin n) K := 1 + (a ⬝ᵥ a)⁻¹ • vecMulVec a a

variable [LinearOrder K]

/-- The largest absolute value of the entries. -/
def supNorm (a : Fin n → K) : K := (List.ofFn fun i => |a i|).foldr max 0

end

/-- Definition 4.1: `a'` is a rounded vector of `a`, for some way to break ties. -/
def IsRounded (a : EuclideanSpace ℝ (Fin n)) (a' : RatVector n) : Prop := ∀ i, ∃ z : ℤ, a' i = z / 2 ^ roundBits n ∧
  ∀ z' : ℤ, |a i / supNorm a.ofLp * 2 ^ roundBits n - z| ≤ |a i / supNorm a.ofLp * 2 ^ roundBits n - z'|

/-- Fact 2.1 (a), the output of the LLL algorithm on `B`: a Siegel-reduced basis `B'` of the same lattice with
`‖B̃'‖ ≤ ‖B̃‖`. -/
def IsReducedBasisOf (B' B : List (RatVector n)) : Prop :=
  IsBasis (points B') (spannedLattice (points B)) ∧ Euclid.IsSiegelReduced (points B') ∧
    Euclid.maxGramSchmidtNorm (points B') ≤ Euclid.maxGramSchmidtNorm (points B)

/-- `‖b̃_r‖ ≤ t` for the last vector `b_r` of `B`, if there is one. -/
def LastNormAtMost (B : List (RatVector n)) (t : ℚ) : Prop :=
  ∀ i : Fin B.length, i + 1 = B.length → ‖gramSchmidt ℝ (points B) i‖ ≤ t

/-- An answer: a list (Spanning vectors), a vector (Nearly orthogonal vector), or anything else. -/
abbrev Answer (n : ℕ) : Type := Option (List (RatVector n) ⊕ RatVector n)

/-- Failure, or the matrix `A`, the basis `A⁻¹ B` and the list; the lattice `{0}` is returned as `A` with two empty
lists. -/
abbrev CutOut (n : ℕ) : Type := Option (RatMatrix n n × List (RatVector n) × List (RatVector n))

namespace DilateReduce

/-- A call to the subroutine: a pair and its answer. -/
abbrev Call (n : ℕ) : Type := (List (RatVector n) × ℚ) × Answer n

variable (B₀ : List (RatVector n)) (d : ℚ)

/-- The points of a run of Algorithm 4.4 on `(B₀, d)`: the calls so far, the latest first, whether `B` has been reduced
in this round, the matrix `A` and the basis `B`. A dilation has followed each of these calls. -/
inductive Reaches : List (Call n) → Bool → RatMatrix n n → List (RatVector n) → Prop
  | start : Reaches [] false 1 B₀
  | reduce {calls A B B'} : Reaches calls false A B → IsReducedBasisOf B' B → Reaches calls true A B'
  | remove {calls A B} : Reaches calls true A B → ¬LastNormAtMost B (2 * d) → Reaches calls true A B.dropLast
  | dilate {calls A B a a'} : Reaches calls true A B → B ≠ [] → LastNormAtMost B (2 * d) → a ≠ 0 →
      calls.length < 3 * n ^ 2 → IsRounded (toSpace a) a' →
      Reaches (((B, 2 * d), some (.inr a)) :: calls) false (dil a' * A) (B.map (dil a' *ᵥ ·))

/-- Step 1 has ended with `r ≥ 1`, so that the subroutine is called on `(B, 2 d)`. -/
def CallsOn (calls : List (Call n)) (A : RatMatrix n n) (B : List (RatVector n)) : Prop :=
  Reaches B₀ d calls true A B ∧ B ≠ [] ∧ LastNormAtMost B (2 * d)

/-- The ends of a run: all its calls, the latest first, and its output. -/
inductive Returns : List (Call n) → CutOut n → Prop
  | zero {calls A} : Reaches B₀ d calls true A [] → Returns calls (some (A, [], []))
  | spanning {calls A B S} : CallsOn B₀ d calls A B →
      Returns (((B, 2 * d), some (.inl S)) :: calls) (some (A, B.map (A⁻¹ *ᵥ ·), S.map (A⁻¹ *ᵥ ·)))
  | fail {calls A B o} : CallsOn B₀ d calls A B → (∀ S, o ≠ some (.inl S)) →
      (∀ a, o = some (.inr a) → a = 0 ∨ 3 * n ^ 2 ≤ calls.length) → Returns (((B, 2 * d), o) :: calls) none

end DilateReduce

end QL.P02
