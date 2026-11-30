/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.One
public import QLStatement.Base.Tie.Run.Trace
public import Mathlib.Probability.CDF

/-! TRUSTED. Paper 2: the algorithms that Facts 2.1, A.1 (b) and Lemma 2.2 assert; paper 3 quotes parts (a) to (c) of
the first in Fact 1.1, and the last as Lemma 1.2. Nothing is assumed. -/

public section

namespace QL.P02.End

open InnerProductSpace (gramSchmidt)
open Crypto Euclid Real ProbabilityTheory

/-- No assumption. P02 Fact 2.1 (a) to (d); P03 Fact 1.1 (a) to (c); the computations: one program for each part, in
polynomial time. A basis is the list `B` of its members, `X = latL B` and `V = spanL B`. -/
structure BasisAlgorithms (P : Fin 4 → Prog Empty Empty) (C : ℕ) : Prop where
  time : ∀ i, PolyTime (P i) C
  /-- (a): the algorithm of [LLL82] is run; of «LLL-reduced, hence Siegel-reduced» the second is stated -/
  lll : ∀ n (B : List (QVec n)), Indep B → MapsBy (P 0) C (UnaryNumber.mk n, B) (lllList B) ∧
    Maps (P 0) C (UnaryNumber.mk n, B) (lll B) ∧
    IsBasis (fam (lll B)) (latL B) ∧ IsSiegelReduced (fam (lll B)) ∧ maxGramSchmidtNorm (fam (lll B)) ≤
      maxGramSchmidtNorm (fam B)
  /-- (b) -/
  span : ∀ n (B U : List (QVec n)), Indep B → Indep U → U.length = B.length → (∀ u ∈ U, toSpace u ∈ latL B) →
    Maps (P 1) C (UnaryNumber.mk n, B, U) (basisFrom B U) ∧ IsBasis (fam (basisFrom B U)) (latL B) ∧
      ∀ i j, i.1 = j.1 → ‖gramSchmidt ℝ (fam (basisFrom B U)) i‖ ≤ ‖gramSchmidt ℝ (fam U) j‖ ∧
        ‖gramSchmidt ℝ (fam U) j‖ ≤ ‖fam U j‖
  /-- (c): `G` lists generators of `S` -/
  sub : ∃ _ : ∀ h k, (smithTask h k).Method, ∀ n (B G : List (QVec n)), Indep B →
    let Y := latL B ⊓ (spanL G).restrictScalars ℤ
    Maps (P 2) C (UnaryNumber.mk n, B, G) (adapted B G) ∧ IsBasis (fam (adapted B G)) (latL B) ∧
      IsBasis (fam ((adapted B G).take (latticeRank Y))) Y
  /-- (d): the nearest plane algorithm is run, and the `x_i` are computed; uniqueness is not stated here -/
  babai : ∀ n (B : List (QVec n)) (t : QVec n), Indep B → toSpace t ∈ spanL B → ∃ x : Fin B.length → ℚ,
    MapsBy (P 3) C (UnaryNumber.mk n, B, t) ((nearestText B t).bind fun y => .step [2, 1, 4, 1] (y, x)) ∧
    Maps (P 3) C (UnaryNumber.mk n, B, t) (nearest B t, x) ∧ toSpace (nearest B t) ∈ latL B ∧
      (∀ i, x i ∈ Set.Ico (-(1 / 2)) (1 / 2)) ∧ toSpace t = toSpace (nearest B t) + ∑ i,
        (x i : ℝ) • gramSchmidt ℝ (fam B) i

/-- Given `x i`, and `j` and `n i` in unary, `P` computes a rational number within `2^(-j)` of `y i` in polynomial time
(`QuickApp` for the program `P`). -/
@[expose] def ComputesReals (P : Prog Empty Empty) (C : ℕ) {ι α : Type} [Enc α] (y : ι → ℝ) (x : ι → α)
    (n : ι → ℕ := 0) :
    Prop :=
  ∃ _ : ∀ i, HasApp (y i), FPBy P C (fun p : ι × ℕ => (unary (n p.1), unary p.2, x p.1)) fun p => app (y p.1) p.2

/-- No assumption. P02 Fact A.1 (b), first sentence, and the two examples of arguments in the second. -/
structure RationalArguments (P : Fin 8 → Prog Empty Empty) (C : ℕ) : Prop where
  pi : ComputesReals (P 0) C (fun _ : Unit => π) id
  exp : ComputesReals (P 1) C (fun x : ℚ => exp x) id (⌈|·|⌉₊)
  cos : ComputesReals (P 2) C (fun x : ℚ => cos x) id
  log : ComputesReals (P 3) C (fun x : ℚ => log x) id
  sqrt : ComputesReals (P 4) C (fun x : ℚ => √x) id
  normal : ComputesReals (P 5) C (fun x : ℚ => cdf (gaussianReal 0 1) x) id
  piMul : ComputesReals (P 6) C (fun x : ℚ => π * x) ([·])
  rootMul : ComputesReals (P 7) C (fun x : ℚ => √(2 * π) * x) ([·])

/-- No assumption. P02 Fact A.1 (b), second sentence: `V` approximates the arguments `x i` from the rational numbers
`d i`. The program for `exp` is given any bound `n i` for `|x i|`. -/
@[expose] def RealArguments (P : Prog Empty Empty → ℕ → Fin 3 → Prog Empty Empty) (c : Prog Empty Empty → ℕ → ℕ) :
    Prop :=
  ∀ V C (ι : Type) (x : ι → ℝ) (d : ι → List ℚ) (n : ι → ℕ), ComputesReals V C x d → (∀ i, |x i| ≤ n i) →
    ComputesReals (P V C 0) (c V C) (fun i => exp (x i)) d n ∧ ComputesReals (P V C 1) (c V C) (fun i => cos (x i)) d ∧
      ComputesReals (P V C 2) (c V C) (fun i => cdf (gaussianReal 0 1) (x i)) d

/-- Bases of a rational lattice and of a primitive sublattice. -/
structure BasesOfPair : Type where
  n : ℕ
  (B B₁ : List (QVec n))
  indep : Indep B
  indep₁ : Indep B₁
  primitive : IsSaturated (latL B₁) (latL B)

/-- No assumption. P02 Lemma 2.2; P03 Lemma 1.2; last claim: `P` computes the basis `Q` and the lifts `U`. -/
@[expose] def LiftsQuotient (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ (_ : ∀ h k, (smithTask h k).Method) (Q U : ∀ x : BasesOfPair, List (QVec x.n)),
    FPByText P C (fun x : BasesOfPair => (UnaryNumber.mk x.n, x.B, x.B₁)) (fun x => quotientText x.B x.B₁)
      (fun x => (Q x, U x)) ∧
    ∀ x, IsBasis (fam (Q x)) (quotientLattice (latL x.B₁) (latL x.B)) ∧ maxGramSchmidtNorm (fam (Q x)) ≤
      maxGramSchmidtNorm (fam x.B) ∧
      List.Forall₂ (fun q u => toSpace u ∈ latL x.B ∧ (spanL x.B₁)ᗮ.starProjection (toSpace u) = toSpace q)
        (Q x) (U x)

end QL.P02.End
