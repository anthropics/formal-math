/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Fourier
public import PaperDetails.Common.ResidueVectors
public import PaperDetails.Common.States
public import PaperDetails.Common.Lattice
public import PaperDetails.Common.Probability
public import Mathlib.Probability.Kernel.Defs
public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.FinEnum
public import PaperDetails.Common.DiscreteGaussian
public import PaperDetails.Common.GaussianMeasure

/-! Decoders and the quantum step, with exact states (paper 2, Sections 19.2 and 19.3; paper 3, Section 2). `b` is a
basis of `X`, `R = 2^l`, and the points of `𝔾 = R⁻¹ X^*` and of `X` are given by their integer coefficients in the bases
`R⁻¹ b_j^*` and `b_j`. -/

@[expose] public section

namespace QL.P02

open Euclid Ket Matrix
open scoped Kronecker

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}

/-- Integer coefficient vectors. -/
abbrev Coefficients (k : ℕ) : Type := Fin k → ℤ

/-- The cosets `𝔾 / X^*`, and the cosets `X / R X`. -/
abbrev Coset (k l : ℕ) : Type := Fin k → ZMod (2 ^ l)

/-- The representative in `[-R/2, R/2)` of a residue modulo `R`. -/
def centered (c : ZMod (2 ^ l)) : ℤ := if 2 * c.val < 2 ^ l then c.val else c.val - 2 ^ l

/-- The point of `𝔾` with the coefficients `e`. -/
noncomputable def gridPoint (b : Fin k → F) (l : ℕ) (e : Coefficients k) : F :=
  ∑ j, ((e j : ℝ) / 2 ^ l) • dualFamily b j

/-- `D_(𝔾, s)` -/
noncomputable def gridGaussian (b : Fin k → F) (l : ℕ) (s : ℝ) : PMF (Coefficients k) :=
  gaussianLaw fun e => ‖gridPoint b l e‖ ^ 2 / s ^ 2

/-- `D_(X, r)` -/
noncomputable def pointGaussian (b : Fin k → F) (r : ℝ) : PMF (Coefficients k) :=
  gaussianLaw fun y => ‖latticePoint b y‖ ^ 2 / r ^ 2

/-- The probability that a randomized algorithm, whose output on the coset `c` has the distribution `κ c`, returns `e`
on the input `e + X^*`, for `e ∼ D_(𝔾, s)`. -/
noncomputable def decodingProbability (b : Fin k → F) (l : ℕ) (s : ℝ) (κ : Coset k l → PMF (Coefficients k)) : ℝ :=
  (gridGaussian b l s).expectation fun e => (κ (residueOf (2 ^ l) e)).real e

/-- The condition (Discretization): `R ≥ 4 √n r max ‖b_j^*‖`. -/
def Fine (b : Fin k → F) (l n : ℕ) (r : ℝ) : Prop := ∀ j, 4 * √n * r * ‖dualFamily b j‖ ≤ 2 ^ l

open Classical in
/-- Born's rule: the law of what `read` reads off the outcome when all registers of `ψ` are measured; it is
used for unit vectors, whose weights add up to one. -/
noncomputable def measure {A B : Type} [Nonempty B] (ψ : A → ℂ) (read : A → B) : PMF B :=
  .weighted fun y => ∑' x, if y = read x then .ofReal (‖ψ x‖ ^ 2) else 0

/-- A decoder (Definition 19.3 of paper 2, 2.3 of paper 3).
`Z` is the output and work register, `φ` is `|0⟩|𝔞⟩`, `out z` the point of `𝔾` in the output register. More general
than printed: `U` is any unitary operator, `φ` any unit vector and `out` any map. -/
structure Decoder (k l : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] : Type where
  U : Matrix (Coset k l × Z) (Coset k l × Z) ℂ
  φ : Z → ℂ
  out : Z → Coefficients k
  unitary : IsUnitary U
  normalized : ∑ z, ‖φ z‖ ^ 2 = 1
  /-- the input register is used only as a control; (19.1) of paper 2, (2.1) of paper 3 -/
  control : ∀ c c' z, c' ≠ c → (U *ᵥ tensorOfTwo (ket c) φ) (c', z) = 0

/-- The distribution of `x₀` in step 1 of QSample. -/
noncomputable def shiftLaw (b : Fin k → F) (l : ℕ) (s r : ℝ) : PMF (Coefficients k) :=
  if √(s ^ 2 - (1 / (2 * r)) ^ 2) = 0 then .pure 0 else gridGaussian b l √(s ^ 2 - (1 / (2 * r)) ^ 2)

namespace Decoder

variable {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z)

/-- The distribution of the outcome of a measurement of the output register, for the input `c`. -/
noncomputable def law (c : Coset k l) : PMF (Coefficients k) :=
  measure (D.U *ᵥ tensorOfTwo (ket c) D.φ) fun x => D.out x.2

/-- The success probability `S` at width `s`; the failure probability is `f = 1 - S`. -/
noncomputable def success (b : Fin k → F) (s : ℝ) : ℝ := decodingProbability b l s D.law

/-- The operator `M` acts on the registers of the decoder, and not on the error register. -/
def onRegisters (M : Matrix (Coset k l × Z) (Coset k l × Z) ℂ) (Ψ : Coefficients k × Coset k l × Z → ℂ) :
    Coefficients k × Coset k l × Z → ℂ := fun x => (M *ᵥ fun y => Ψ (x.1, y)) x.2

variable (ψ : Coefficients k → ℂ) (x₀ : Coefficients k)

/-- The coset of `x₀` is added to the input. -/
def move : Coset k l × Z ≃ Coset k l × Z := (Equiv.addRight (residueOf (2 ^ l) x₀)).prodCongr (.refl Z)

/-- The operator `U_(x₀)`: it adds the coset of `x₀` to the input, applies `U` and restores the
input. Its output register holds `out z - x₀`. -/
def shiftedOperator : Matrix (Coset k l × Z) (Coset k l × Z) ℂ := D.U.submatrix (move x₀) (move x₀)

/-- The state `Ω_(x₀)` after step 2: `∑ ψ(e) |e⟩ |e + X^*⟩ |0⟩ |𝔞⟩` is prepared,
`U_(x₀)` is applied, the output register is subtracted from the error register, and `U_(x₀)⁻¹` is applied. -/
def state : Coefficients k × Coset k l × Z → ℂ :=
  let decoded := onRegisters (D.shiftedOperator x₀) fun x => ψ x.1 * tensorOfTwo (ket (residueOf (2 ^ l) x.1)) D.φ x.2
  onRegisters (D.shiftedOperator x₀)ᴴ fun x => decoded (x.1 + (D.out x.2.2 - x₀), x.2)

/-- Step 3: the Fourier transform is applied to the input register. -/
noncomputable def transformed : Coefficients k × Coset k l × Z → ℂ :=
  onRegisters (fourierMatrix (2 ^ l) (Fin k) ⊗ₖ (1 : Matrix Z Z ℂ)) (D.state ψ x₀)

/-- The vector that is read off the input register. -/
def read (x : Coefficients k × Coset k l × Z) : Coefficients k := fun j => centered (x.2.1 j)

/-- Steps 2 and 3 of QSample, with the amplitudes `ψ` in the error register. -/
noncomputable def measured : PMF (Coefficients k) := measure (D.transformed ψ x₀) read

/-- QSample (Algorithm 19.5 of paper 2, 2.5 of paper 3): the law of the coefficients of the output. -/
noncomputable def qsample (b : Fin k → F) (s r : ℝ) : PMF (Coefficients k) :=
  (shiftLaw b l s r).bind (D.measured (squareRootState (gridGaussian b l (1 / (2 * r)))))

/-- The joint law of the outputs of `N` runs of QSample, each with its own registers and copy of `𝔞`: the vectors `x₀`
are drawn, the product state is transformed, the input registers are measured. -/
noncomputable def runs (b : Fin k → F) (s : ℝ) {N : ℕ} (r : Fin N → ℝ) : PMF (Fin N → Coefficients k) :=
  (PMF.pi fun j => shiftLaw b l s (r j)).bind fun x => measure
    (fun z : Fin N → _ => ∏ j, D.transformed (squareRootState (gridGaussian b l (1 / (2 * r j)))) (x j) (z j))
      fun z j => read (z j)

end Decoder

open MeasureTheory ProbabilityTheory Real in
/-- Theorem 19.6 of paper 2, 2.6 of paper 3, for a basis `b` of a lattice `X` of rank `k ≥ 1` in `ℝ^d`,
`n ≥ max {k, 8}`, `R = 2^l ≥ 2` and `s > 0`; the lattice need not be rational.
(a) `ρ_s(X^*) ≤ 1/S` if `S > 0` is the success probability of a decoder, or of a randomized algorithm for
`e ∼ D_(𝔾, s)`, or for `e ∼ ν_s` on the span of `X`.
(b) The outputs of runs of QSample are independent, and within `√(3 f N) + N 2^(-n)` of independent samples from the
`D_(X, r_j)`. -/
def QuantumStep : Prop :=
  ∀ (d k l n : ℕ) (b : Fin k → EuclideanSpace ℝ (Fin d)) (X) (s : ℝ), IsBasis b X → 1 ≤ k → k ≤ n → 8 ≤ n → 1 ≤ l →
    0 < s → let mass := gaussianMass s (dual X : Set (EuclideanSpace ℝ (Fin d)))
    (∀ (Z : Type) [Fintype Z] [DecidableEq Z] (D : Decoder k l Z), 0 < D.success b s →
      mass ≤ 1 / D.success b s ∧
      ∀ (N : ℕ) (r : Fin N → ℝ), (∀ j, 1 / s ≤ r j ∧ Fine b l n (r j)) →
        (D.runs b s r = PMF.pi fun j => D.qsample b s (r j)) ∧
        (D.runs b s r).totalVariation (PMF.pi fun j => pointGaussian b (r j)) ≤
          √(3 * (1 - D.success b s) * N) + N * 2⁻¹ ^ n) ∧
    (∀ κ, 0 < decodingProbability b l s κ → mass ≤ 1 / decodingProbability b l s κ) ∧
    ∀ [MeasurableSpace (linearSpan X)] [BorelSpace (linearSpan X)] (κ : Kernel (linearSpan X) (linearSpan X))
      [IsMarkovKernel κ], (∀ e w : linearSpan X, w.1 ∈ dual X → κ (e + w) = κ e) →
      let S := ∫ e, (κ e).real {e} ∂gaussianMeasure (linearSpan X) s
      0 < S → mass ≤ 1 / S

end QL.P02
