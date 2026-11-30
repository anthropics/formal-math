/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Integral

/-! TRUSTED; no machine here. Paper 1, Definition 1.2, without coordinates. `V` is a vector space over `ℚ` with a form
`b`. A lattice is a finitely generated subgroup `Λ` of `V`; its quadratic space `Λ_ℚ` is its span, so that summands are
lattices in the same sense. Inner products (`IsInner`), bases, duals, integral and unimodular lattices and summands are
those of `PaperDefs/Common/Lattices`. The statements on algorithms read these notions in a basis (`P01/Data/Gram`,
`P01/Data/Integral`); the dictionary is proved in `QL/P01/Part1/Intro/Lattices`. -/

public section

namespace QL.RatLat

open Submodule

variable {V V' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V'] {ι : Type}

variable (b : RatForm V) (b' : RatForm V')

/-- The norm `‖y‖ = b(y, y)^(1/2)`. -/
@[expose] noncomputable def norm (y : V) : ℝ := √(b y y)

/-- The rank `dim Λ_ℚ`. -/
@[expose] noncomputable def rank (Λ : Submodule ℤ V) : ℕ := Module.finrank ℚ (linearSpan Λ ℚ)

/-- An isometry `Λ → Λ'`: an isomorphism of groups that preserves the inner products. -/
@[expose] def Isometry {Λ : Submodule ℤ V} {Λ' : Submodule ℤ V'} (f : Λ ≃+ Λ') : Prop := ∀ x y, b' (f x) (f y) = b x y

/-- `P` is a unimodular summand of `Λ`. -/
@[expose] def UnitSummand (P Λ : Submodule ℤ V) : Prop := b.IsSummand P Λ ∧ b.IsUnimodular P

/-- A full-rank set in `Λ`: `dim Λ_ℚ` linearly independent vectors of `Λ`. -/
@[expose] def FullRank [Fintype ι] (Λ : Submodule ℤ V) (χ : ι → V) : Prop :=
  Fintype.card ι = rank Λ ∧ LinearIndependent ℚ χ ∧ ∀ i, χ i ∈ Λ

/-- The norm of a family, the largest norm of its members (`0` for the empty family). -/
@[expose] noncomputable def setNorm (χ : ι → V) : ℝ := ⨆ i, norm b (χ i)

variable [Fintype ι]

/-- The Gram determinant, for a basis `e`. -/
@[expose] def gramDet [DecidableEq ι] (e : ι → V) : ℚ := (gramOn b e).det

/-- The vector with the rational coordinates `x`. -/
noncomputable abbrev vec (e : ι → V) : (ι → ℚ) →ₗ[ℚ] V := Fintype.linearCombination ℚ e

/-- The subgroup of `Λ` with the coordinates in `P`. -/
@[expose] noncomputable def sub (e : ι → V) (P : Submodule ℤ (ι → ℤ)) : Submodule ℤ V :=
  P.map (Fintype.linearCombination ℤ e)

/-- The standard inner product. -/
@[expose] def dot (κ : Type) [Fintype κ] : RatForm (κ → ℚ) := dotProductBilin ℚ ℚ

end QL.RatLat
