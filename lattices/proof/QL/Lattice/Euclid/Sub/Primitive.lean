/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Sub.Saturated
public import QL.Lattice.Euclid.Short.Minima

/-! # Primitive vectors -/

public section

namespace QL.Euclid

open Submodule InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L : Submodule ℤ F} {x y : F}

theorem IsPrim.mem (h : IsPrim L x) : x ∈ L := h.2.le (mem_span_singleton_self x)

theorem IsPrim.neg (h : IsPrim L y) : IsPrim L (-y) :=
  ⟨neg_ne_zero.2 h.1, by rw [← Set.neg_singleton, span_neg]; exact h.2⟩

theorem IsPrim.isUnit (h : IsPrim L y) {v : F} (hv : v ∈ L) {a : ℤ} (e : y = a • v) : IsUnit a := by
  have a_ne : (a : ℝ) ≠ 0 := mod_cast left_ne_zero_of_smul (e ▸ h.1)
  have on_line : v ∈ linearSpan (ℤ ∙ y) := by
    rw [linearSpan_span_singleton, mem_span_singleton]
    exact ⟨(a : ℝ)⁻¹, by rw [e, ← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ a_ne]⟩
  obtain ⟨z, rfl⟩ := mem_span_singleton.1 (h.2.mem v hv on_line)
  have product : ((a * z : ℤ) : ℝ) • y = (1 : ℝ) • y := by rw [Int.cast_smul_eq_zsmul, mul_smul, ← e, one_smul]
  exact .of_mul_eq_one z (mod_cast smul_left_injective ℝ h.1 product)

variable [FiniteDimensional ℝ F]

/-- A nonzero vector is a multiple of a primitive one. -/
theorem IsDiscreteLattice.exists_isPrim (h : IsDiscreteLattice L) (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ y, IsPrim L y ∧ ∃ k : ℤ, k ≠ 0 ∧ x = k • y := by
  have le : ℤ ∙ x ≤ L := (span_singleton_le_iff_mem ..).2 hx
  have sat := (satOf L (ℤ ∙ x)).2
  obtain ⟨y, y0, e⟩ := (h.mono sat.le).exists_eq_line ((h.rk_satOf le).trans (latticeRank_span_singleton h0))
  obtain ⟨k, rfl⟩ := mem_span_singleton.1 (e.le ⟨hx, subset_span (mem_span_singleton_self x)⟩)
  exact ⟨y, ⟨y0, e ▸ sat⟩, k, left_ne_zero_of_smul h0, rfl⟩

end QL.Euclid
