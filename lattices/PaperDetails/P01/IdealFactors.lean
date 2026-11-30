/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.RingTheory.DedekindDomain.Different
public import PaperDefs.P01.PartTwo
public import PaperDetails.P01.GaloisFields
public import PaperDetails.Common.NumberField

/-! # Paper 1, details: approximation factors and widths on ideals, for Remark 26.4 -/

@[expose] public section

namespace QL.P01

open Crypto Euclid Filter FractionalIdeal Module ModuleLattices NumberField NumberFields Real Topology

/-- The elements `y_i` of `I` solve approximate SVP and SIVP on `I` with the factor `γ`: there are as many as the degree
of `K`, they are linearly independent, and each has norm at most `γ λ₁(I)` and at most `γ λ_n(I)`. -/
def SolvesSvpAndSivp {K : Type} [Field K] [NumberField K] {n : ℕ} (γ : ℝ) (I : FractionalIdealOf K) (y : Fin n → K) :
    Prop :=
  n = finrank ℚ K ∧ LinearIndependent ℚ y ∧
    ∀ i, y i ∈ I ∧ canonicalNorm (y i) ≤ γ * firstMinimum I ∧ canonicalNorm (y i) ≤ γ * lastMinimum I

/-- `K` is `ℚ[x]/(xⁿ + 1)` with `n` a power of two, and `ζ` is the class of `x`. -/
def IsPowerOfTwoCyclotomic (K : Type) [Field K] [NumberField K] (ζ : K) : Prop :=
  ∃ a, finrank ℚ K = 2 ^ a ∧ ζ ^ 2 ^ a = -1

section

variable (C : ℝ) (steps : (n k κ : ℕ) → ℝ) (qubits : (n κ : ℕ) → ℝ) (P : Prog Empty Empty)

/-- `P` is a Las Vegas program, within `steps` on average and on `qubits` qubits. Its outputs solve approximate SVP and
SIVP on ideals with the factor `C n Z^(1/2) rd_K` (a), hence `2 C n² rd_K` (the abstract's `n^O(1) rd_K`); the factor
is `2 C n (ln 2n)^(1/2) rd_K` if `k = 1` (b), `2 C n^(3/2) rd_K` if `K ≠ ℚ` is Galois over `ℚ` (c), and
`2 C n² (ln 2n)^(1/2)` for `ℚ[x]/(xⁿ + 1)` (d). The letters are those of Remark 26.4. -/
def ApproximatesOnIdeals : Prop := ∀ (K : Type) [Field K] [NumberField K] n k (F : GivenField K n k) (B : Square n ℚ)
  (I : FractionalIdealOf K), IsIdealBasis I (F.rows B) → ∀ κ,
    LasVegasCounted P κ (F.input B) (steps n k κ) (qubits n κ) fun Y : Square n =>
      let solves (γ : ℝ) := SolvesSvpAndSivp γ I fun i => F.combination B (Y i)
      solves (C * n * √(conjugationTerm K) * rootDiscr K) ∧ solves (2 * C * n ^ 2 * rootDiscr K) ∧
        (k = 1 → solves (2 * C * n * √(log (2 * n)) * rootDiscr K)) ∧
        (IsGalois ℚ K → n ≠ 1 → solves (2 * C * (n : ℝ) ^ (3 / 2 : ℝ) * rootDiscr K)) ∧
        ∀ ζ, IsPowerOfTwoCyclotomic K ζ → solves (2 * C * n ^ 2 * √(log (2 * n)))

end

/-- The data of an ideal of `ℚ[x]/(xⁿ + 1)` with the basis `e`, as for module lattices: the Gram matrix for `n^(-1/2)`
times the canonical norm (as `k = 1`, `traceForm 1` is the inner product of the canonical norm), and the matrix of
`ζ`. -/
noncomputable def idealData {K : Type} [Field K] [NumberField K] {n : ℕ} (ζ : K) (e : Basis (Fin n) ℚ K) :
    Square n ℚ × Square n ℚ :=
  (.of fun i j => (n : ℚ)⁻¹ * traceForm 1 (e i) (e j), Algebra.leftMulMatrix e ζ)

/-- The least width `ς_ε(n) n^(1/2) Nm(I)^(1/n)` in Theorem B (d) for an ideal of `ℚ[x]/(xⁿ + 1)`, in the canonical
norm. -/
noncomputable def leastWidth {K : Type} [Field K] [NumberField K] (I : FractionalIdealOf K) (ε : ℝ) : ℝ :=
  widthFactor ε (finrank ℚ K) * √(finrank ℚ K) * (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)

end QL.P01
