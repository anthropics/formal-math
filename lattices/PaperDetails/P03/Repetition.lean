/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P03
public import PaperDetails.P03.Bounds
public import PaperDetails.P03.Rounds
public import PaperDetails.P03.Tied
public import PaperDetails.Common.Probability

/-! Paper 3, the text after Theorem A: the laws of the outputs of its algorithm, and of repetitions of it. -/

@[expose] public section

namespace QL.P03

open QL.Common Crypto Matrix MeasureTheory Real Filter

/-- An input of Theorem A but for `δ`: a basis, `τ²` and a distinguisher with `p` bits of precision. -/
structure DualInput (𝒢 : GateSet) : Type where
  (n p : ℕ)
  B : RatMatrix n n
  τ2 : ℚ
  D : QuantumCircuit 𝒢.Gate
  valid : 1 ≤ n ∧ HasIndependentColumns B ∧ 0 < τ2 ∧ IsDistinguisher D (n * p)

/-- The law of an output for each input and each `δ`. -/
abbrev DualLaws (𝒢 : GateSet) : Type := ∀ I : DualInput 𝒢, ℚ → PMF (Option (RatVector I.n))

variable {𝒢 : GateSet}

/-- The advantage of `D` in telling Gaussian noise of width `τ` modulo `L` from uniform points. -/
noncomputable def DualInput.advantage (I : DualInput 𝒢) : ℝ :=
  circuitAdvantage I.D (digits I.p) (noiseModLattice I.B I.p √I.τ2) (uniformLaw _)

/-- A quantum algorithm with these laws meets Theorem A for the constant `C`. The bounds for the calls and the time hold
for every distinguisher; the input contains `p` in unary. -/
def MeetsTheoremA (C : ℕ) (μ : DualLaws 𝒢) : Prop := ∃ (P : Prog Empty Empty) (R : PolyOracleProgram) (e : ℕ),
  ∀ (I : DualInput 𝒢) (δ : ℚ), 0 < δ → δ ≤ 1 →
    let x := ((I.B, I.τ2, δ, I.p), unary I.p)
    let short (o : Option (RatVector I.n)) := ∃ d ∈ o, ShortDual I.B (normA C I.n I.τ2 δ) d
    ReturnsInLinearTime P R (callsA C I.n δ) e ⌈1 / δ⌉₊ x I.D (μ I δ) ∧ (δ ≤ I.advantage →
      1 / 2 ≤ (μ I δ).prob {o | short o} ∧ FindsInLinearTime P e ⌈1 / δ⌉₊ x I.D short (1 / 2))

/-- The rational number `up n τ² δ` is computed in polynomial time and lies between the bound on the norm and twice
this bound. -/
def IsNormBound (C : ℕ) (up : ℕ → ℚ → ℚ → ℚ) : Prop :=
  FP (fun z : ℕ × ℚ × ℚ => (unary z.1, z.2)) (fun z => up z.1 z.2.1 z.2.2) ∧ Brackets C up

open Classical in
/-- The law of the first output, among at most `k` independent runs, that lies in `L* ∖ {0}` and has norm at most
`up n τ² δ`. -/
noncomputable def DualLaws.repeated (μ : DualLaws 𝒢) (up : ℕ → ℚ → ℚ → ℚ) (k : ℕ) : DualLaws 𝒢 := fun I δ =>
  ((μ I δ).map (·.filter fun d => ShortDual I.B (up I.n I.τ2 δ) d)).tries k

/-- The values `δ' = 2^(-j)`, `j = 0, …, J`, are tried in turn: the law of the first pair of a value `δ'` and an output
for it. -/
noncomputable def DualLaws.inTurn (μ : DualLaws 𝒢) (I : DualInput 𝒢) (J : ℕ) : PMF (Option (ℚ × RatVector I.n)) :=
  firstOutput (fun j => (μ I (2⁻¹ ^ j)).map (Option.map (2⁻¹ ^ j, ·))) (J + 1)

end QL.P03
