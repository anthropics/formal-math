/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.RealMatrix
public import QLStatement.P02.Smoothing
public import QLStatement.P02.Text.One
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-! TRUSTED; no machine here. Paper 2, Sections 4, 6, 8 and 10: admissible pairs, correct answers, trials. -/

public section

namespace QL.P02

open InnerProductSpace (gramSchmidt)
open Euclid MeasureTheory Matrix
open scoped InnerProductSpace

variable {n : ℕ}

/-! ## Pairs and answers -/

/-- P02 Definition 4.1; P03 Definition 4.13: `a` is nearly orthogonal to `W`. -/
@[expose]
def NearOrth (a : Vec (Fin n)) (W : Submodule ℝ (Vec (Fin n))) : Prop := ∀ y ∈ W, |⟪a, y⟫_ℝ| ≤ 1 / (8 * n) * ‖a‖ * ‖y‖

/-- The matrix `X` of `x`: orthogonal, with `X^N = -1`. -/
structure IsRoot (N : ℕ) (X : QMat n) : Prop where
  pos : 1 ≤ N
  orth : Xᵀ * X = 1
  pow : X ^ N = -1

/-- An invariant subspace. -/
@[expose] def IsInv (X : QMat n) (W : Submodule ℝ (Vec (Fin n))) : Prop := W.map (lin (matR X)) = W

/-- A module lattice: `x M = M`, where `X` is the matrix of `x`. -/
@[expose]
def IsMod (X : QMat n) (M : Submodule ℤ (Vec (Fin n))) : Prop := linearImage (toEuclideanLin (X.map Rat.cast)) M = M

/-- P02 Definition 4.3; P03 Definition 4.14: admissible pairs. -/
structure Admissible (B : List (QVec n)) (d : ℚ) : Prop where
  ne : B ≠ []
  indep : Indep B
  red : IsSiegelReduced (fam B)
  last : ‖gramSchmidt ℝ (fam B) ⟨B.length - 1, Nat.sub_one_lt (List.length_pos_iff.2 ne).ne'⟩‖ ≤ d

/-- What admissible and `𝒪`-admissible pairs share; the proof of Proposition 6.5 uses the bound `le`. -/
structure Bounded (B : List (QVec n)) (d : ℚ) : Prop where
  ne : B ≠ []
  indep : Indep B
  red : IsSiegelReduced (fam B)
  le : maxGramSchmidtNorm (fam B) ≤ √2 ^ (n - 1) * d

/-- P02 Definition 10.5. -/
structure AdmissibleO (X : QMat n) (B : List (QVec n)) (t : ℚ) : Prop extends Bounded B t where
  isMod : IsMod X (latL B)

/-- P02 Definition 4.3; P03 Definition 4.14: correct answers with factor `γ₀`, of the kinds (Spanning vectors) (`inl`)
and (Nearly orthogonal vector) (`inr`). -/
@[expose] def Correct (ε γ₀ : ℝ) (B : List (QVec n)) (d : ℚ) : Answer n → Prop
  | none => False
  | some (.inl S) => (∀ u ∈ S, toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ γ₀ * (integerSmoothing ε * d)) ∧ spanL S = spanL B
  | some (.inr a) => a ≠ 0 ∧ toSpace a ∈ spanL B ∧
    NearOrth (toSpace a) (linearSpan (smoothTerm ε (latL B) (integerSmoothing ε * d)))

/-- All answers are correct with factor `γ₀`. -/
@[expose] def correctAns (ε γ₀ : ℝ) : AllowedAnswers (subSig n) := fun q a => Correct ε γ₀ q.1 q.2 a

/-! ## The points of a run of Algorithm 4.4 or 10.6 -/

/-- The basis after the removals. -/
@[expose]
noncomputable def strip (t : ℚ) (B : List (QVec n)) : List (QVec n) := (removals t B).val

/-- The basis that `fix` forms. -/
@[expose] noncomputable def Change.app (fix : Change n) (B' B : List (QVec n)) : List (QVec n) :=
  (fix B' B).val

/-- The basis after step 1. -/
@[expose] noncomputable def reduce (fix : Change n) (d : ℚ) (B : List (QVec n)) : List (QVec n) :=
  fix.app (lll B) (strip (2 * d) (lll B))

/-- The points of a run: `A` and the basis `B` before step 1, after each removal, and after step 1. -/
@[expose] def CutPoint [Ties] (D : QVec n → QMat n) (fix : Change n) (ans : AllowedAnswers (subSig n))
    (B₀ : List (QVec n)) (d : ℚ) (A : QMat n) (B : List (QVec n)) : Prop :=
  ∃ B' J, Relation.ReflTransGen (fun s s' => (cutRound D fix d s).Out ans (.inl s')) (1, B₀, 0) (A, B', J) ∧
    (B = B' ∨ (strip (2 * d) (lll B') <+: B ∧ B <+: lll B') ∨ B = reduce fix d B')

/-- The Gram-Schmidt norms of the vectors that step 1 removes from `B`. -/
@[expose] noncomputable def removed (t : ℚ) (B : List (QVec n)) : List ℝ :=
  (List.ofFn fun i => ‖gramSchmidt ℝ (fam B) i‖).drop (strip t B).length

/-- The beginning of a round of Algorithm 4.4, with the norms `g_1, …, g_l` removed from the first call to the end of
step 1 (proof of Theorem 4.5 (c)). -/
inductive CutHist [Ties] (ans : AllowedAnswers (subSig n)) (B₀ : List (QVec n)) (d : ℚ) : CutState n → List ℝ → Prop
  | start : CutHist ans B₀ d (1, B₀, 0) []
  | step {s s' g} : CutHist ans B₀ d s g → (cutRound dil unchanged d s).Out ans (.inl s') →
      CutHist ans B₀ d s' (g ++ removed (2 * d) (lll s'.2.1))

/-! ## Trials -/

/-- The vector that a trial may return. -/
@[expose] def Ret (n : ℕ) : Type := Option (QVec n)

instance : MeasurableSpace (Ret n) := ⊤

/-- The output of a trial: a matrix and, possibly, a vector. -/
abbrev TrialOut (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℝ × Ret n

/-- The event that a vector outside `𝒳` is returned. -/
@[expose] def Outside (X : Set (Vec (Fin n))) : Set (TrialOut n) := {o | ∃ u, o.2 = some u ∧ toSpace u ∉ X}

/-- The standing hypotheses of Definition 6.1 on `n`, `ε`, `b`, `P`, `κ` and `K`. -/
structure TrialParams (n : ℕ) (ε : ℝ) (b P : ℚ) (κ K : ℝ) : Prop where
  two_le : 2 ≤ n
  eps_pos : 0 < ε
  eps_le : ε ≤ 1 / 12
  b_pos : 0 < b
  P_pos : 0 < P
  one_le : 1 ≤ b * P
  kappa_pos : 0 < κ
  kappa_le : κ ≤ 1
  one_le_K : 1 ≤ K

/-- The pairs `(B, s)` of Definition 6.1. -/
structure TrialPair (b : ℚ) (B : List (QVec n)) (s : ℚ) : Prop where
  ne : B ≠ []
  indep : Indep B
  le : maxGramSchmidtNorm (fam B) / (2 * b) ≤ s

/-- The conditions of Definition 6.1 on the distribution `μ` of the output, with `c` in place of `100` in
(Orthogonality) and `κ'` in place of `κ` in (Subspace avoidance). -/
structure TrialWith (c κ' ε : ℝ) (b P : ℚ) (κ K : ℝ) (B : List (QVec n)) (s : ℚ) (μ : Measure (TrialOut n)) : Prop where
  prob : IsProbabilityMeasure μ
  cols : ∀ᵐ o ∂μ, ∀ j, WithLp.toLp 2 (o.1.col j) ∈ spanL B
  vec : ∀ᵐ o ∂μ, ∀ u, o.2 = some u → toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ b * s
  /-- P02 Definition 6.1 (Orthogonality) -/
  blind : ∀ w ∈ linearSpan (smoothTerm ε (latL B) (s / P)),
    ‖toEuclideanLin (meanMat μ (·.1))ᵀ w‖ ≤ κ * ‖w‖ / (c * n ^ 2)
  /-- P02 Definition 6.1 (Subspace avoidance) -/
  dich : ∀ S : Submodule ℝ (Vec (Fin n)), (¬∀ y ∈ smoothTerm ε (latL B) (s / P), y ∈ S) →
    κ' ≤ (meanMat μ (·.1)).trace + 10 * μ.real (Outside S)
  /-- P02 Definition 6.1 (Boundedness) -/
  mom : ∀ᵐ o ∂μ, ∀ i j, |o.1 i j| ≤ K

/-- P02 Definition 6.1: a trial for `(B, s)` with parameters `(κ, K)`. -/
abbrev IsTrial (ε : ℝ) (b P : ℚ) (κ K : ℝ) (B : List (QVec n)) (s : ℚ) (μ : Measure (TrialOut n)) : Prop :=
  TrialWith 100 κ ε b P κ K B s μ

/-- P02 Definition 6.2: a strong trial. -/
abbrev IsStrong (ε : ℝ) (b P : ℚ) (κ K : ℝ) (B : List (QVec n)) (s : ℚ) (μ : Measure (TrialOut n)) : Prop :=
  TrialWith 200 (1.1 * κ) ε b P κ K B s μ

/-- P02 Definition 6.2: the condition (Differences); `Spread ε P (1.1 * κ)` says that it is satisfied strongly. -/
@[expose] def Spread (ε : ℝ) (P : ℚ) (κ : ℝ) (B : List (QVec n)) (s : ℚ) (μ : Measure (TrialOut n)) : Prop :=
  ∀ v ∈ latL B, v ≠ 0 → P * integerSmoothing ε * ‖v‖ ≤ s → ∀ X ⊆ (latL B : Set (Vec (Fin n))), (∀ x ∈ X, x + v ∉ X) →
    κ ≤ (meanMat μ (·.1)).trace + 10 * μ.real (Outside X)

/-- The distribution of the output of a trial with rational matrices. -/
@[expose] noncomputable def realLaw (μ : PMF (QOut n)) : Measure (TrialOut n) :=
  (μ.map fun o => ((o.1.map Rat.cast, o.2) : TrialOut n)).toMeasure

/-- The two outputs have matrices at Frobenius distance at most `d` and the same vector, or no vector. -/
@[expose] def Close (d : ℝ) (o o' : TrialOut n) : Prop := frob (o.1 - o'.1) ≤ d ∧ o.2 = o'.2

/-- The form of the outputs of the arbitrary procedures of Theorem 6.6. -/
@[expose]
def trialAns (b : ℚ) : AllowedAnswers (trialSig n) :=
  fun q o => ∀ u, o.2 = some u → toSpace u ∈ latL q.1 ∧ ‖toSpace u‖ ≤ b * q.2

/-! ## Repeated runs of a trial -/

/-- The conclusions (a), (b) of Proposition 6.3 for the mean `R` of the matrices and the vectors `S`. -/
structure PhaseGood (ε : ℝ) (P : ℚ) (κ : ℝ) (B : List (QVec n)) (s : ℚ) (R : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Vec (Fin n))) : Prop where
  dir : κ / 4 ≤ R.trace → ∀ j, (∀ i, R i i ≤ R j j) → (WithLp.toLp 2 (R.col j) : Vec (Fin n)) ≠ 0 ∧
    WithLp.toLp 2 (R.col j) ∈ spanL B ∧ NearOrth (WithLp.toLp 2 (R.col j)) (linearSpan (smoothTerm ε (latL B) (s / P)))
  span : R.trace < κ / 4 → ∀ y ∈ smoothTerm ε (latL B) (s / P), y ∈ Submodule.span ℝ S

/-- The further conclusion of Lemma 8.2. -/
@[expose] def StepGood (κ : ℝ) (f : Vec (Fin n)) (R : Matrix (Fin n) (Fin n) ℝ) (S : Set (Vec (Fin n))) : Prop :=
  R.trace < κ / 4 → ∃ u ∈ S, ∃ u' ∈ S, ⟪f, u⟫_ℝ - ⟪f, u'⟫_ℝ = 1

/-- The mean of the returned matrices. -/
@[expose]
noncomputable def meanOut {J : ℕ} (ω : Fin J → TrialOut n) : Matrix (Fin n) (Fin n) ℝ := (J : ℝ)⁻¹ • ∑ j, (ω j).1

/-- The returned vectors. -/
@[expose] def setOut {J : ℕ} (ω : Fin J → TrialOut n) : Set (Vec (Fin n)) :=
  {v | ∃ j u, (ω j).2 = some u ∧ toSpace u = v}

end QL.P02
