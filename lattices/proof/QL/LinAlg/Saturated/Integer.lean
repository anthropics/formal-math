/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Integer.Flag
public import QL.LinAlg.Saturated.Basic
public import QLStatement.Base.Tasks.Linear
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Flat.TorsionFree

/-! # Saturated subgroups -/

public section

namespace QL

open Module Submodule

section
variable {K E : Type} [Field K] [CharZero K] [AddCommGroup E] [Module K E] {L M : Submodule ℤ E} {x : E}

/-- A subfamily of a basis generates a saturated subgroup. -/
theorem IsBasis.isSaturated_span {ι : Type} {b : ι → E} (hb : IsBasis b L K) (J : Set ι) :
    IsSaturated (span ℤ (b '' J)) L K := by
  refine ⟨span_le.2 (Set.image_subset_iff.2 fun i _ => hb.mem i), fun x hx hx' => ?_⟩
  rw [linearSpan, span_span_of_tower, Finsupp.mem_span_image_iff_linearCombination] at hx'
  obtain ⟨c, supp, comb⟩ := hx'
  obtain ⟨z, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hb.spannedLattice_eq.ge hx)
  obtain rfl : c = z.mapRange Int.cast Int.cast_zero := hb.indep (comb.trans (by
    simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, Int.cast_smul_eq_zsmul]))
  refine sum_mem fun i hi => smul_mem _ _ (subset_span ⟨i, supp ?_, rfl⟩)
  simpa using hi

theorem IsBasis.isSaturated_flag {k : ℕ} {b : Fin k → E} (hb : IsBasis b L K) (r : ℕ) : IsSaturated (flag b r) L K :=
  hb.isSaturated_span _

theorem IsBasis.isSaturated_flag_succ {k : ℕ} {b : Fin k → E} (hb : IsBasis b L K) (r : ℕ) :
    IsSaturated (flag b r) (flag b (r + 1)) K :=
  (hb.isSaturated_flag r).of_le (flag_mono b r.le_succ) (hb.isSaturated_flag _).le

theorem isSaturated_sup_line (hx : x ∉ linearSpan M K) : IsSaturated M (M ⊔ ℤ ∙ x) K := by
  refine ⟨le_sup_left, fun v hv inside => ?_⟩
  obtain ⟨y, hy, _, ⟨z, rfl⟩, rfl⟩ := by simpa only [mem_sup, mem_span_singleton] using hv
  rw [add_mem_cancel_left (subset_span hy), ← Int.cast_smul_eq_zsmul K] at inside
  obtain rfl : z = 0 := by_contra fun ne => hx ((smul_mem_iff _ (mod_cast ne)).1 inside)
  simpa using hy

end

/-! ## In a rational vector space -/

variable {V : Type} [AddCommGroup V] [Module ℚ V] {X W : Submodule ℤ V} {v : V}

/-- The rational span consists of the vectors of which a multiple lies in the group. -/
theorem mem_linearSpan_rat : v ∈ linearSpan X ℚ ↔ ∃ a : ℤ, a ≠ 0 ∧ a • v ∈ X := by
  refine ⟨fun h => ?_, fun ⟨a, ha, h⟩ =>
    mem_linearSpan_of_smul_mem (Int.cast_ne_zero.2 ha) (Int.cast_smul_eq_zsmul ℚ a v ▸ h)⟩
  obtain ⟨a, ha⟩ := multiple_mem_span_of_mem_localization_span (nonZeroDivisors ℤ) ℚ _ v h
  exact ⟨a, nonZeroDivisors.coe_ne_zero a, by simpa [Submonoid.smul_def] using ha⟩

theorem linearSpan_inf_restrictScalars (X : Submodule ℤ V) (W : Submodule ℚ V) :
    linearSpan (X ⊓ W.restrictScalars ℤ) ℚ = linearSpan X ℚ ⊓ W := by
  refine le_antisymm (span_le.2 fun x hx => ⟨subset_span hx.1, hx.2⟩) fun x hx => ?_
  obtain ⟨a, ha, h⟩ := mem_linearSpan_rat.1 hx.1
  exact mem_linearSpan_rat.2 ⟨a, ha, h, zsmul_mem hx.2 a⟩

/-- The rank of a group is the dimension of its span. -/
theorem finrank_linearSpan_rat (hX : X.FG) : finrank ℚ (linearSpan X ℚ) = finrank ℤ X :=
  have := Module.Finite.iff_fg.2 hX
  have : IsAddTorsionFree V := .of_module_rat V
  finrank_span_eq_finrank ℚ X

/-- Vectors that span the space of `X` contain as many independent ones as the rank says. -/
theorem exists_linearIndependent_of_span_eq (hX : X.FG) {s : Set V} (h : span ℚ s = linearSpan X ℚ) :
    ∃ e : Fin (finrank ℤ X) → V, (∀ i, e i ∈ s) ∧ LinearIndependent ℚ e := by
  have : Module.Finite ℚ (span ℚ s) := h ▸ Module.Finite.iff_fg.2 (hX.span ..)
  exact (h ▸ finrank_linearSpan_rat hX : finrank ℚ (span ℚ s) = _) ▸
    (exists_fun_fin_finrank_span_eq ℚ s).imp fun _ h => ⟨h.1, h.2.2⟩

end QL
