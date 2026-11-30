/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Modules
public import QLStatement.Base.Tasks.Linear
public import QLStatement.Base.Tie.Gauss.Sampling
public import PaperDetails.P01.Integral

/-! TRUSTED. No machine here. The sampling instance of Lemma 19.2 of paper 1. -/

public section

namespace QL

open NumberField Module Matrix

variable {E : Type} [Field E] [NumberField E] {ι κ : Type} [Fintype ι]

/-- `(4 tr ∘ φ, tr ∘ S, tr ∘ c, ε)` on the family `e` (Lemma 19.2 (a)). -/
@[expose] noncomputable def instOn {D : ℕ} (e : Fin D → ι → E) (φ S : Matrix ι ι E) (c : ι → E) (eighth : Bool) :
    SamplingInstance :=
  ⟨D, .of fun j l => (4 * trGram φ e j l).num, trGram S e, trVal c e, eighth⟩

variable [DecidableEq ι]

/-- `S⁻¹(χ - c, χ - c)` for the form `mean_v S_v` and the functionals `mean_v χ_v`, `mean_v c_v`. -/
@[expose] noncomputable def Metric.dualSq (S : Metric E ι) (c : Place E → ι → ℝ) (χ : ι → E) : ℝ :=
  mean fun v => quad (S.gram v)⁻¹ (atPlace v χ - c v)

/-- `D_{X^∨,√S,c}`. -/
@[expose] noncomputable def dualModLaw (X : Submodule (𝓞 E) (ι → E)) (S : Metric E ι) (c : Place E → ι → ℝ) :
    PMF (dualModule X) :=
  gaussianLaw fun χ : dualModule X => S.dualSq c χ

namespace HermitianLattice

variable [Enumeration ι] [QCoord E] (M : HermitianLattice E ι)

/-- The HNF basis of `𝓞^♯ Σ`. -/
@[expose] noncomputable def sharpBasis : Fin (finrank ℤ ((sharpMod M.carrierModule).restrictScalars ℤ)) → ι → E :=
  zBasis ((sharpMod M.carrierModule).restrictScalars ℤ)

/-- The sampling instance of Lemma 19.2. -/
@[expose] noncomputable def inst (φ S : Matrix ι ι E) (c : ι → E) (eighth : Bool) : SamplingInstance :=
  instOn M.sharpBasis φ S c eighth

end HermitianLattice

end QL
