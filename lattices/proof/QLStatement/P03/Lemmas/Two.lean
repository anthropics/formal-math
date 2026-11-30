/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Overlattice
public import QLStatement.P03.Data.Sizes
public import QLStatement.P03.Text.Two.Levels
public import PaperDefs.Common.Lattices

/-! TRUSTED. Paper 3, Section 15, Remark 18.7 and Appendix B.1: the statements that an object can be computed; Lemma
19.1; the hypothesis of Theorem C. Nothing is assumed. A basis is a list of vectors in `ℚ^N`, given together with `N`
in unary; `T = 2^t`. -/

public section

namespace QL.P03

open P02 Real Matrix

section
variable {n k q : ℕ}

/-- The subgroup `𝒢_i`. -/
@[expose]
def chainTerm (g : List (Fin k → ZMod q)) (i : ℕ) : AddSubgroup (Fin k → ZMod q) := .closure {x | x ∈ g.take i}

/-- `Y` is a basis with `‖Ỹ‖ ≤ T` of an overlattice of `X` for `ℤ_q^k`, and `lab` computes its map `𝖺`. -/
structure Covers (X : Submodule ℤ (Vec (Fin n))) (k q : ℕ) {k' : ℕ} (Y : List (QVec n)) (lab : QVec n → Fin k' → ZMod q)
    (T : ℚ) : Prop where
  indep : Indep Y
  gsMax_le : Euclid.maxGramSchmidtNorm (fam Y) ≤ T
  over : ∃ (O : Over X k q) (e : O.k' = k'), O.Y = latL Y ∧ ∀ z (hz : toSpace z ∈ O.Y) i,
    O.lab ⟨_, hz⟩ i = lab z (i.cast e)

end

section
variable (V : Crypto.Prog Empty Empty) (C : ℕ)

/-- P03 Lemma B.1. -/
@[expose] def SquareRoots : Prop := PolyTime V C ∧ ∀ (r : ℕ) (S : QMat r) (j : ℕ), S.PosDef → 1 ≤ j →
  MapsBy V C (S, unary j) (cholText S j) ∧ ∃ M : QMat r, Maps V C (S, unary j) M ∧
    (Mᵀ * M - (1 - 2⁻¹ ^ j : ℚ) • S).PosSemidef ∧ (S - Mᵀ * M).PosSemidef

/-- P03 Lemma 15.5; the program is given `q = 2^l`, `k` and the numbers `μ_i`. -/
@[expose] def Chains : Prop := PolyTime V C ∧ ∀ (l k : ℕ) (μ : List ℕ), 1 ≤ l → (∀ m ∈ μ, m ≤ l) → μ.sum = k * l →
  MapsBy V C (2 ^ l, k, μ) (chainText k (2 ^ l) l μ) ∧ ∃ g : List (Fin k → ZMod (2 ^ l)), Maps V C (2 ^ l, k, μ) g ∧
    g.length = μ.length ∧ (∀ i : Fin μ.length, (chainTerm g i).relIndex (chainTerm g (i + 1)) = 2 ^ μ[i]) ∧
    chainTerm g μ.length = ⊤

/-- Given `k`, `q`, `B` and `T`, the program executes `t` and returns an overlattice with a basis `B_Y`,
`‖B̃_Y‖ ≤ T`. -/
@[expose] def Overlattice {N k' q : ℕ} (k : ℕ) (B : List (QVec N)) (T : ℚ) (t : Alg noInterface (OverData N k' q)) :
    Prop :=
  let x := (k, q, unary N, B, T)
  MapsBy V C x t ∧ ∃ o : OverData N k' q, Maps V C x o ∧ Covers (latL B) k q o.1 o.lab T

/-- P03 Proposition 15.6, for `q = 2^l`. -/
@[expose] def OverForPowers : Prop := PolyTime V C ∧ ∀ (N k l : ℕ) (B : List (QVec N)) (T : ℚ), Indep B → 0 < T →
  height (fam B) (logb 2 T) ≤ l → B.length ≤ k ∨ area (fam B) (logb 2 T) + B.length ≤ k * l →
    Overlattice V C k B T (overText (min k B.length) (2 ^ l) l B T)

/-- P03 Remark 18.7, first sentence. -/
@[expose]
def OverForModuli : Prop := PolyTime V C ∧ ∀ (N k q : ℕ) (B : List (QVec N)) (T : ℚ), Indep B → B ≠ [] → 0 < T → 2 ≤ q →
  height (fam B) (logb 2 T) ≤ logb 2 (q / B.length) →
  B.length ≤ k ∨ area (fam B) (logb 2 T) ≤ k * logb 2 (q / B.length) →
    Overlattice V C k B T (modText k (min k B.length) q B T)

end

/-- P03 Remark 15.3. The oracle is an algorithm as in Definition 15.2 in the rank of `B`; it is run once. -/
@[expose]
def NotFullRank (P : Common.PolyOracleProgram) : Prop :=
  ∀ (N : ℕ) (B : List (QVec N)) (g g' T : ℚ), Indep B → 1 ≤ g → 1 ≤ g' → 0 < T →
  let x := (g, g', unary N, B, T)
  let B' i := toSpace ((cholBelow 7 (gramL B)).col i)
  P.Executes 0 x (transBd g g') (transVia 7 B T) ∧
  (∀ t, area B' t ≤ area (fam B) t ∧ height B' t ≤ height (fam B) t) ∧
  ∀ (A H : EReal) (𝒪 : Common.RandomFunction TransQ TransA),
    𝒪.Solves (.all (· = B.length) (Transfer g g' A H)) (1 / 2) →
    area (fam B) (logb 2 T) ≤ A → height (fam B) (logb 2 T) ≤ H → P.Runs 0 x 𝒪.spec ⊤ 1 fun μ =>
      1 / 2 ≤ μ.prob {o | ∃ a ∈ o, IsOut B (2 ^ (0.01 : ℝ) * g * T) (g' / T) a}

/-- The conclusion of P03 Lemma 19.1. -/
structure Generic {N k q : ℕ} (A : Matrix (Fin k) (Fin N) (ZMod q)) : Prop where
  inj : Function.Injective Aᵀ.mulVec
  short : Euclid.successiveMinimum (Common.kernelLattice A) N ≤ 20 * √N * q ^ (k / N : ℝ)

open MeasureTheory ProbabilityTheory in
/-- The hypothesis of P03 Theorem C: the matrix `A` with the rows `aᵢ` is uniform, the errors `e` are Gaussian and
independent of `A`, and `z` is conditionally independent of `e` given `A`. -/
structure Sampled {N k q : ℕ} [NeZero q] {Ω : Type} [MeasurableSpace Ω] (α : ℝ) (P : Measure Ω)
    (A : Ω → Matrix (Fin N) (Fin k) (ZMod q)) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → RatVector N) : Prop where
  measurable_matrix : Measurable A
  measurable_errors : Measurable e
  measurable_vectors : Measurable z
  uniform : P.map A = (uniformLaw _).toMeasure
  gaussian : P.map e = .pi fun _ => Common.realGaussian α
  indep : IndepFun A e P
  cond_indep : ∀ a, IndepFun z e P[|A ⁻¹' {a}]

end QL.P03
