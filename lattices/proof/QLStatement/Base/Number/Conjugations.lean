/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Written
public import QLStatement.Base.Number.Ideals

/-! TRUSTED; no machine here. Complex conjugations in the algorithms of Sections 29 and 30 of paper 1. -/

public section

namespace QL.NumberFields

open Module NumberField FractionalIdeal
open scoped nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {m : ℕ}

/-- Definition 29.3: the fixed field `K^c`. -/
@[expose] def Conjugation.fix (c : Conjugation K) : IntermediateField ℚ K :=
  IntermediateField.fixedField (Subgroup.zpowers c.1)

/-- Definition 29.3: `S_c`. The further items are `perm`, `fix`, `deg`, `Fixes`, `tr`, `ind`. -/
@[expose] def Conjugation.set (c : Conjugation K) : Set (K →+* ℂ) := {σ | ∀ x, σ (c.1 x) = starRingEnd ℂ (σ x)}

/-- Definition 29.3: `d_c = [K : K^c]`. -/
@[expose] noncomputable def Conjugation.deg (c : Conjugation K) : ℕ := finrank c.fix K

/-- Definition 29.3: `Tr_c = d_c⁻¹ Tr`. -/
@[expose] noncomputable def Conjugation.tr (c : Conjugation K) : RealAlgebra K →ₗ[ℝ] ℝ := (c.deg : ℝ)⁻¹ • realTrace

/-- Definition 29.6: the trace dual `Λ^∨` of a lattice in `K^c`. -/
@[expose] def Conjugation.traceDual (c : Conjugation K) (Λ : Submodule ℤ K) : Set K :=
  {θ | θ ∈ c.fix ∧ ∀ x ∈ Λ, ∃ z : ℤ, c.tr (ι₀ (θ * x)) = z}

/-- The family `e` is a basis of `K^c`. -/
structure Conjugation.IsBasis (c : Conjugation K) (e : Fin m → K) : Prop where
  indep : LinearIndependent ℚ e
  span : Submodule.span ℚ (Set.range e) = c.fix.toSubmodule

/-- `𝔳 ∩ K^c`. -/
@[expose]
noncomputable def Conjugation.cut (c : Conjugation K) (I : FractionalIdealOf K) : Submodule ℤ K :=
  grp I ⊓ c.fix.toSubmodule.restrictScalars ℤ

noncomputable scoped instance : DecidableEq (Conjugation K) := Classical.decEq _

variable [Based K]

/-- A complex conjugation is written as the list of the images of the basis. -/
noncomputable scoped instance : Enc (Conjugation K) := ⟨fun c => enc fun j => c.1 (basisQ K j)⟩

end QL.NumberFields
