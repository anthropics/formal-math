/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Basic

/-! # The format of a matrix

The indices and the number of cells have a bound of their own. It passes from an input to all matrices that are made
from it, also to those that are handed to a subroutine; so their sizes grow with their heights only. -/

public section

namespace QL

variable {Γ : Ctx} {J K α : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enumeration (K i)]
  [∀ i, Enc (K i)] [∀ i, Enc (α i)]

variable (Γ J K) in
/-- The indices that are written in a matrix, and the number of its cells, are polynomially bounded. -/
structure Format : Prop where
  frame : PBd Γ fun i =>
    leafCount (Enumeration.list : List (J i)) + Enumeration.card (J i) * leafCount (Enumeration.list : List (K i))
  cells : PBd Γ fun i => Enumeration.card (J i) * Enumeration.card (K i)

/-- The format of square matrices of rank `n`. -/
abbrev Square (Γ : Ctx) (n : Γ.ι → ℕ) : Prop := Format Γ (fun i => Fin (n i)) fun i => Fin (n i)

/-- The size of a matrix bounds its format. -/
theorem Poly.format {A : ∀ i, Matrix (J i) (K i) (α i)} (hA : Poly Γ A) : Format Γ J K where
  frame := hA.leafCount.of_le fun i => by rw [leafCount_matrix (A i)]; omega
  cells := .cells hA

namespace Format

theorem of_enum (hJ : PolyEnum Γ J) (hK : PolyEnum Γ K) : Format Γ J K :=
  ⟨hJ.leafCount.add (hJ.enumCard.bd.mul hK.leafCount), hJ.enumCard.bd.mul hK.enumCard.bd⟩

/-- From a bound `n` for the number of cells. -/
theorem of_cells {n : Γ.ι → ℕ} (hJ : PolyEnum Γ J) (hK : Small Γ K fun _ _ => True) (hn : PBd Γ n)
    (le : ∀ i, Enumeration.card (J i) * Enumeration.card (K i) ≤ n i) : Format Γ J K := by
  obtain ⟨m, hm, index_le⟩ := hK
  refine ⟨(hJ.leafCount.add ((hn.mul hm).add hJ.enumCard.bd)).of_le fun i => ?_, hn.of_le le⟩
  grw [leafCount_le_mul fun k _ => index_le i k trivial, ← le i, mul_add, mul_one, mul_assoc]
  rfl

/-- The better of two bounds. -/
theorem better (h h' : Format Γ J K) : Format Γ J K :=
  ⟨(h.frame.min h'.frame).of_le fun _ => (min_self _).ge, (h.cells.min h'.cells).of_le fun _ => (min_self _).ge⟩

local_rules [le, weaken, weakenSub] Format

/-- A square inside a rectangle has a smaller format. -/
theorem inside {r c m : Γ.ι → ℕ} (h : Format Γ (fun i => Fin (r i)) fun i => Fin (c i)) (rows : ∀ i, m i ≤ r i)
    (cols : ∀ i, m i ≤ c i) : Square Γ m := by
  refine ⟨h.frame.of_le fun i => ?_, h.cells.of_le fun i => ?_⟩ <;> simp only [Enumeration.card_fin]
  · exact Nat.add_le_add (leafCount_finRange_mono (rows i)) (Nat.mul_le_mul (rows i) (leafCount_finRange_mono (cols i)))
  · exact Nat.mul_le_mul (rows i) (cols i)

variable (h : Format Γ J K)
include h

/-- The indices of the rows, read off a matrix. -/
theorem places {A : ∀ i, Matrix (J i) (K i) (α i)} (hA : Poly Γ A) : PolyEnum Γ J :=
  hA.enum_of_matrix.resize (h.frame.of_le fun _ => Nat.le_add_right ..)

theorem small {P : ∀ i, α i → Prop} (hP : Small Γ α P) :
    Small Γ (fun i => Matrix (J i) (K i) (α i)) fun i A => ∀ j k, P i (A j k) :=
  have ⟨_, hm, le⟩ := hP
  .of_le (h.frame.add (h.cells.mul hm)) fun i _ hA =>
    (leafCount_matrix_le_of_le fun j k => le i _ (hA j k)).trans_eq (add_assoc ..).symm

end Format

/-- Format and height bound the size. -/
theorem Low.sized {R : Γ.ι → Type} [∀ i, CommRing (R i)] [∀ i, Enc (R i)] [∀ i, Height (R i)]
    {A : ∀ i, Matrix (J i) (K i) (R i)} (h : Low Γ A) (h1 : Poly Γ fun i => (1 : R i)) (format : Format Γ J K)
    (hA : Poly Γ A) : Poly Γ A :=
  have ⟨_, hm, ht⟩ := h
  hA.resize_small (format.small (.htOn h1 hm ht)) fun _ j k => ⟨j, k, rfl⟩

end QL
