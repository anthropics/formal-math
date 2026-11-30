/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import PaperDetails.P02.DilateReduce
public import PaperDetails.P02.Subroutine
public import PaperDetails.Common.Laws
public import PaperDetails.Common.OracleLaws

/-! # Paper 2: correct answers (Definition 4.3) and trials (Definitions 6.1 and 6.2)

Lattices of any rank are given by lists of vectors. Queries and answers pass bit by bit, as their lengths are not
known. -/

@[expose] public section

namespace QL.P02

open Common Crypto Real Matrix

section
variable {n : ℕ}

/-- The members of `v` are independent vectors of `L`, as many as its rank. -/
def IsFullList (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (v : List (RatVector n)) : Prop := IsFull L (points v)

/-- Definition 3.8 for lattices of any rank: the members of `v` are independent vectors of `L`, as many as its rank, and
for all `s > 0` the term `L_(s)` lies in the span of those of norm at most `γ s`. -/
def ApproximatesSmoothing (ε γ : ℝ) (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (v : List (RatVector n)) : Prop :=
  IsFullList L v ∧ ∀ s > 0, ∀ x ∈ smoothTerm ε L s, x ∈ Euclid.spanOfShort (points v) (γ * s)

/-- Definition 4.3: a Siegel-reduced basis `B` and a bound `d` for its last Gram-Schmidt norm. -/
def IsAdmissiblePair (B : List (RatVector n)) (d : ℚ) : Prop :=
  B ≠ [] ∧ LinearIndependent ℝ (points B) ∧ Euclid.IsSiegelReduced (points B) ∧ LastNormAtMost B d

/-- Definition 4.3. With `s = η_ε(ℤ) d`, a correct answer to an admissible pair is a list of lattice vectors of norm at
most `γ₀ s` with the same span, or a nonzero vector of the span nearly orthogonal to `M_(s)` (Definition 4.1). -/
def CorrectAnswer (n : ℕ) (ε γ₀ : ℝ) : Search (List (RatVector n) × ℚ) fun _ => List (RatVector n) ⊕ RatVector n where
  IsInstance := fun (B, d) => IsAdmissiblePair B d
  IsSolution := fun (B, d) a => match a with
    | .inl S => (∀ u ∈ S, toSpace u ∈ spannedLattice (points B) ∧
      ‖toSpace u‖ ≤ γ₀ * (integerSmoothing ε * d)) ∧
        Submodule.span ℝ (.range (points S)) = .span ℝ (.range (points B))
    | .inr a => a ≠ 0 ∧ toSpace a ∈ Submodule.span ℝ (.range (points B)) ∧
        ∀ y ∈ linearSpan (smoothTerm ε (spannedLattice (points B)) (integerSmoothing ε * d)),
          |inner ℝ (toSpace a) y| ≤ 1 / (8 * n) * ‖toSpace a‖ * ‖y‖

/-- The pairs `(B, s)` of Definition 6.1. -/
def IsTrialPair (b : ℚ) (B : List (RatVector n)) (s : ℚ) : Prop :=
  B ≠ [] ∧ LinearIndependent ℝ (points B) ∧ Euclid.maxGramSchmidtNorm (points B) / (2 * b) ≤ s

/-- Definition 6.1: `μ` is the law of the output `(R, u)` of a trial with rational matrices for `(B, s)`, with
`N = M_(s/P)`. With `differences`, also the condition of Definition 6.2. -/
def IsTrialLaw (ε : ℝ) (b P κ K : ℚ) (differences : Prop) (B : List (RatVector n)) (s : ℚ)
    (μ : PMF (RatMatrix n n × Option (RatVector n))) : Prop :=
  let M := spannedLattice (points B)
  let N := smoothTerm ε M (s / P)
  let mean : Matrix (Fin n) (Fin n) ℝ := .of fun i j => μ.expectation fun o => o.1 i j
  let avoids (X : Set (EuclideanSpace ℝ (Fin n))) := κ ≤ mean.trace + 10 * μ.prob {o | ∃ u ∈ o.2, toSpace u ∉ X}
  (∀ o ∈ μ.support, (∀ j, toSpace (o.1.col j) ∈ linearSpan M) ∧ (∀ i j, |o.1 i j| ≤ K) ∧
    ∀ u ∈ o.2, toSpace u ∈ M ∧ ‖toSpace u‖ ≤ b * s) ∧
  (∀ w ∈ linearSpan N, ‖toEuclideanLin meanᵀ w‖ ≤ κ * ‖w‖ / (100 * n ^ 2)) ∧
  (∀ S : Submodule ℝ (EuclideanSpace ℝ (Fin n)), (¬∀ y ∈ N, y ∈ S) → avoids S) ∧
  (differences → ∀ v ∈ M, v ≠ 0 → P * integerSmoothing ε * ‖v‖ ≤ s → ∀ X ⊆ (M : Set _), (∀ x ∈ X, x + v ∉ X) → avoids X)

end

/-- With trials for all pairs the program returns a `good` output with probability at least `1 - 2^(-n-2)`. With
arbitrary procedures whose vectors are short lattice vectors it tosses no coin, its time and the number of runs are
polynomial in `v`, and the pairs have polynomial bit length. -/
def FindsFromTrials {α γ : Type} [Enc α] [Enc γ] (Q : BitwiseOracleProgram) (c n : ℕ) (ε : ℝ) (b P κ K : ℚ)
    (differences : Prop) (v : ℕ) (x : α) (good : γ → Prop) : Prop :=
  (∀ T : List (RatVector n) × ℚ → PMF (RatMatrix n n × Option (RatVector n)),
    (∀ B s, IsTrialPair b B s → IsTrialLaw ε b P κ K differences B s (T (B, s))) →
      Q.Finds x (fun q => {(T q).map some}) (1 - 2⁻¹ ^ (n + 2)) good) ∧
  let procedures := Search.spec ⟨fun q : List (RatVector n) × ℚ => IsTrialPair b q.1 q.2,
    fun q (o : RatMatrix n n × Option (RatVector n)) => ∀ u ∈ o.2, toSpace u ∈ spannedLattice (points q.1) ∧
      ‖toSpace u‖ ≤ b * q.2⟩ 1
  Q.Finds x procedures 1 (fun _ : γ => True) ∧
    Q.RunsOver v x procedures (fun q => IsTrialPair b q.1 q.2 ∧ bitSize q ≤ 2 * (bitSize x + 1) ^ c) (v ^ c)

/-- The hypotheses of Definition 6.1 on the numbers, and `η̂ ∈ [η_ε(ℤ), 2 η_ε(ℤ)]`. -/
def TrialNumbers (n : ℕ) (ε : ℝ) (b P κ K η : ℚ) : Prop :=
  2 ≤ n ∧ 0 < ε ∧ ε ≤ 1 / 12 ∧ 0 < b ∧ 0 < P ∧ 1 ≤ b * P ∧ 0 < κ ∧ κ ≤ 1 ∧ 1 ≤ K ∧ integerSmoothing ε ≤ η ∧
    η ≤ 2 * integerSmoothing ε

end QL.P02
