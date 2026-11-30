/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import QL.Analysis.Haar.Lebesgue
public import PaperDefs.Common.Lattices

/-! # The measurable groups `SL_n(ℝ)` and `SL_n(ℤ)` and their quotient -/

public section

namespace QL.Haar

open MeasureTheory Matrix QuotientGroup

variable {n : ℕ}

instance : BorelSpace (SL n) := inferInstanceAs (BorelSpace {A : Matrix (Fin n) (Fin n) ℝ // A.det = 1})

instance : SecondCountableTopology (SL n) :=
  TopologicalSpace.secondCountableTopology_induced _ _ (Subtype.val : SL n → _)

instance : MeasurableMul₂ (SL n) := inferInstance

instance : MeasurableInv (SL n) := inferInstance

instance : Countable (integerSubgroup n) :=
  have : Countable (Matrix (Fin n) (Fin n) ℤ) := inferInstanceAs (Countable (Fin n → Fin n → ℤ))
  have : Countable (SpecialLinearGroup (Fin n) ℤ) :=
    inferInstanceAs (Countable {A : Matrix (Fin n) (Fin n) ℤ // A.det = 1})
  (Set.countable_range (SpecialLinearGroup.map (n := Fin n) (Int.castRingHom ℝ))).to_subtype

theorem measurable_coe : Measurable fun B : SL n => B.1 := measurable_subtype_coe

/-- The matrix `A` as an element of `SL_n(ℝ)`, if its determinant is 1. -/
@[expose] noncomputable def toSL (A : Matrix (Fin n) (Fin n) ℝ) : SL n := if h : A.det = 1 then ⟨A, h⟩ else 1

theorem coe_toSL {A : Matrix (Fin n) (Fin n) ℝ} (h : A.det = 1) : (toSL A).1 = A := congrArg _ (dite_eq_left h)

theorem measurable_toSL : Measurable (toSL : _ → SL n) := by
  unfold toSL
  exact .dite (s := {A : Matrix (Fin n) (Fin n) ℝ | A.det = 1}) measurable_id measurable_const
    (measurable_det measurable_id (measurableSet_singleton 1))

theorem measurable_mk : Measurable (mk : SL n → LatticeSpace n) := fun _ h => h

theorem measurable_iff_mk {β : Type} [MeasurableSpace β] {f : LatticeSpace n → β} :
    Measurable f ↔ Measurable fun B : SL n => f (mk B) := Iff.rfl

instance : MeasurableConstSMul (SL n) (LatticeSpace n) :=
  ⟨fun g => measurable_iff_mk.2 (measurable_mk.comp (measurable_const_mul g))⟩

theorem mem_integerSubgroup {γ : SL n} : γ ∈ integerSubgroup n ↔ ∀ i j, ∃ z : ℤ, γ i j = z := by
  refine ⟨by rintro ⟨δ, rfl⟩ i j; exact ⟨δ i j, rfl⟩, fun h => ?_⟩
  choose z hz using h
  have e : (Int.castRingHom ℝ).mapMatrix (of z) = γ.1 := by
    ext i j
    exact (hz i j).symm
  exact ⟨⟨of z, Int.cast_eq_one.1 (((Int.castRingHom ℝ).map_det _).trans (e ▸ γ.2))⟩, Subtype.ext e⟩

end QL.Haar
