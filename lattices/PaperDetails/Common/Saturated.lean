/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices

/-! # The saturation; the order of the saturated sublattices -/

@[expose] public section

namespace QL

open Submodule

/-- The saturated submodules of `Λ`. -/
@[implicit_reducible]
def Sat {E R : Type} [AddCommGroup E] [Semiring R] [Module R E] (Λ : Submodule R E) (K : Type := ℝ) [Ring K]
    [Module K E] : Type := {W // IsSaturated W Λ K}

variable {R E : Type} [Semiring R] [AddCommGroup E] [Module R E]

/-- The part of `Λ` in a subspace is saturated. -/
theorem isSaturated_inf {K : Type} [Ring K] [Module K E] [SMul R K] [IsScalarTower R K E] (Λ : Submodule R E)
    (S : Submodule K E) : IsSaturated (Λ ⊓ S.restrictScalars R) Λ K :=
  ⟨inf_le_left, fun _ hx h => ⟨hx, (span_le (p := S)).2 (fun _ hy => hy.2) h⟩⟩

/-- The saturation of `Y` in `X`: the part of `X` in the span of `Y`. -/
def satOf (X Y : Submodule R E) (K : Type := ℝ) [Ring K] [Module K E] [SMul R K] [IsScalarTower R K E] : Sat X K :=
  ⟨X ⊓ (linearSpan Y K).restrictScalars R, isSaturated_inf ..⟩

variable {K : Type} [Ring K] [Module K E] {X Y : Submodule R E}

/-- A saturated sublattice is a sublattice. -/
instance : CoeOut (Sat X K) (Submodule R E) := ⟨Subtype.val⟩

/-- The space that `W` spans. -/
def Sat.span (W : Sat X K) : Submodule K E := linearSpan W.1 K

/-- `X` is saturated in itself. -/
theorem isSaturated_self (X : Submodule R E) : IsSaturated X X K := ⟨le_rfl, fun _ h _ => h⟩

/-- `0` is saturated. -/
theorem isSaturated_bot (X : Submodule R E) : IsSaturated ⊥ X K := ⟨bot_le, fun _ _ h => by simpa [linearSpan] using h⟩

variable [SMul R K] [IsScalarTower R K E]

/-- A sublattice of `X` lies in its saturation. -/
theorem le_satOf (h : Y ≤ X) : Y ≤ (satOf X Y K).1 := fun _ hy => ⟨h hy, subset_span hy⟩

/-- The saturation of `Y` lies in every saturated sublattice that contains `Y`. -/
theorem satOf_le {W : Sat X K} (h : Y ≤ W.1) : (satOf X Y K).1 ≤ W.1 := fun x hx => W.2.mem x hx.1 (span_mono h hx.2)

/-- The meet is the intersection, the join is the saturation of the sum. -/
instance : Lattice (Sat X K) where
  __ := Subtype.partialOrder _
  inf a b := ⟨a.1 ⊓ b.1, inf_le_left.trans a.2.le, fun x hx h =>
    ⟨a.2.mem x hx (span_mono (fun _ h => h.1) h), b.2.mem x hx (span_mono (fun _ h => h.2) h)⟩⟩
  sup a b := satOf X (a.1 ⊔ b.1) K
  le_sup_left a b := le_sup_left.trans (le_satOf (sup_le a.2.le b.2.le))
  le_sup_right a b := le_sup_right.trans (le_satOf (sup_le a.2.le b.2.le))
  sup_le _ _ _ h h' := satOf_le (sup_le h h')
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ h h' := fun _ hx => ⟨h hx, h' hx⟩

/-- The least element is `0`, the greatest is `X`. -/
instance : BoundedOrder (Sat X K) where
  top := ⟨X, isSaturated_self X⟩
  bot := ⟨⊥, isSaturated_bot X⟩
  le_top a := a.2.le
  bot_le a := (bot_le : ⊥ ≤ a.1)

end QL
