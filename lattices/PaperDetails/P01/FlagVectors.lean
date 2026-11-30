/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Hermitian
public import PaperDetails.Common.Exterior
public import PaperDetails.Common.HermitianLattices

/-! # Paper 1, Part 3: flag vectors in tensor products of exterior powers (Definition 15.10) -/

@[expose] public section

namespace QL.P01

open Matrix

/-- A set of `d i` indices for each `i`; these families index the basis of `⨂_i ∧^(d i)`. -/
abbrev TensorIndex (δ : ℕ) {ι : Type} (d : ι → ℕ) : Type := ∀ i, IndexSubset δ (d i)

section
variable {δ : ℕ} {ι : Type} [Fintype ι] (d : ι → ℕ)

/-- A multiple of `⨂_i (x_1 ∧ … ∧ x_(d i))` for a basis `(x_a)`, the columns of `x`. -/
def IsFlagVector {F : Type} [Field F] (y : TensorIndex δ d → F) : Prop :=
  ∃ (z : F) (x : Matrix (Fin δ) (Fin δ) F), IsUnit x ∧
    y = z • fun A => ∏ i, wedge (fun r => x.col (Fin.castLE (A i).le r)) (A i)

variable (δ) in
/-- The span of the flag vectors. -/
def flagSpan (F : Type) [Field F] : Submodule F (TensorIndex δ d → F) := .span F {y | IsFlagVector d y}

/-- The matrix of `⨂_i ∧^(d i) γ`. -/
def tensorPower {R : Type} [CommRing R] (γ : Matrix (Fin δ) (Fin δ) R) : Matrix (TensorIndex δ d) (TensorIndex δ d) R :=
  tensorMatrixOfFamily fun i => compound (d i) γ

end

variable {δ : ℕ} (ν : Fin δ → ℕ)

/-- A flag vector over `ℂ` of norm one for the metric that the Gram matrix `H` induces. -/
def IsUnitFlagVector (H : Matrix (Fin δ) (Fin δ) ℝ) (p : Tableau ν → ℂ) : Prop :=
  IsFlagVector (columnLength ν) p ∧ (star p ⬝ᵥ (tensorMatrix ν H).map (algebraMap ℝ ℂ) *ᵥ p).re = 1

end QL.P01
