/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.GaloisFields
public import Mathlib.RingTheory.DedekindDomain.Different
public import QLStatement.Base.Number.RealAlgebra
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! TRUSTED; no machine here. Beyond `NumberField` and `GaloisFields` of the statement folders, and
`RealAlgebra`: outputs of the algorithms on ideals; ideals as lattices. -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal MeasureTheory
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

/-! ## Inputs and outputs of the algorithms on ideals (paper 1, Theorem 26.3, Propositions 30.5, 30.6) -/

variable {E : Type} [Field E] [NumberField E] [Algebra E K]

/-- The output in Theorem 26.3(a). -/
structure IsScaledForm (C : ℝ) (𝔪 : FractionalIdealOf K) (θ : Conjugation K → K) (a : ℚ) : Prop where
  fixed : ∀ c, c.1 (θ c) = θ c
  pos : 0 < a
  symm : ∀ x y, traceForm θ x y = traceForm θ y x
  integral : ∀ x ∈ 𝔪, ∀ y ∈ 𝔪, ∃ z : ℤ, traceForm θ x y = z
  bounds : ∀ x, a / 3 * canonicalNorm x ^ 2 ≤ traceForm θ x x ∧ traceForm θ x x ≤ a * canonicalNorm x ^ 2
  scale : a ≤ C * finrank ℚ K * conjugationTerm K * (absNorm 𝔪 : ℝ) ^ (-2 / finrank ℚ K : ℝ)

/-- The output in Theorem 26.3(b). The last field is the printed comparison of the two bounds. -/
structure IsShortSet (C : ℝ) (I : FractionalIdealOf K) (y : Fin (finrank ℚ K) → K) : Prop where
  indep : LinearIndependent ℚ y
  mem : ∀ i, y i ∈ I
  short : ∀ i, canonicalNorm (y i) ≤
    C * (finrank ℚ K : ℝ) ^ (3 / 2 : ℝ) * √(conjugationTerm K) * rootDiscr K * (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ)
  le : C * (finrank ℚ K : ℝ) ^ (3 / 2 : ℝ) * √(conjugationTerm K) * rootDiscr K *
    (absNorm I : ℝ) ^ (1 / finrank ℚ K : ℝ) ≤
    C * finrank ℚ K * √(conjugationTerm K) * rootDiscr K * firstMinimum I

/-- The family `b` in `K` is a `ℤ`-basis of the fractional ideal `I` of the subfield `E`. -/
@[expose] def IsIdealBasisIn {m : ℕ} (I : FractionalIdealOf E) (b : Fin m → K) : Prop :=
  ∃ d : Fin m → E, IsIdealBasis I d ∧ b = algebraMap E K ∘ d

variable (K) in
/-- The output in Proposition 30.5. -/
structure IsShortSetIn (C : ℝ) (I : FractionalIdealOf E) (y : Fin (finrank ℚ E) → E) : Prop where
  indep : LinearIndependent ℚ y
  mem : ∀ i, y i ∈ I
  short : ∀ i, canonicalNorm (y i) ≤ C * finrank ℚ K * √(conjugationTerm K) * rootDiscr E * firstMinimum I

/-- The condition on the width in Proposition 30.6. -/
@[expose] def WideEnough (C : ℝ) (I : FractionalIdealOf K) (ε sSq : ℚ) : Prop :=
  C * finrank ℚ K * conjugationTerm K * (finrank ℚ K + Real.log (1 / ε)) * rootDiscr K ^ 2 *
    (absNorm I : ℝ) ^ (2 / finrank ℚ K : ℝ) ≤ sSq

/-! ## The space `K_ℝ` -/

open scoped ComplexConjugate

/-- `‖x‖_∞ = max_v |x_v|`. -/
@[expose] noncomputable def RealAlgebra.sup (x : RealAlgebra K) : ℝ := ⨆ v, ‖x.at v‖

/-- The additive group of an ideal. -/
noncomputable abbrev grp (I : FractionalIdealOf K) : Submodule ℤ K := (I : Submodule (𝓞 K) K).restrictScalars ℤ

/-- The ideal as a lattice in `K_ℝ`. -/
@[expose] noncomputable def lat (I : FractionalIdealOf K) : Submodule ℤ (RealAlgebra K) :=
  (grp I).map (algebraMap K (RealAlgebra K)).toIntAlgHom.toLinearMap

end QL.NumberFields
