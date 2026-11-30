/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Ideal.Basis
public import QL.NumberField.Ideal.Codifferent
import QL.NumberField.Order.Reduced
public import QL.LinAlg.Form.Lattice

/-! # Dual ideals and dual bases for the trace form -/

public section

namespace QL.NumberFields

open NumberField Module FractionalIdeal LinearMap.BilinForm

variable {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} {n : ℕ}

local notation "d" => finrank ℚ K

theorem vee_eq_dual (I : FractionalIdealOf K) : vee I = FractionalIdeal.dual ℤ ℚ I := by
  rw [dual_eq_mul_inv, vee, mul_comm, codifferent]

theorem vee_ne_zero (hI : I ≠ 0) : vee I ≠ 0 := mul_ne_zero (inv_ne_zero hI) codifferent_ne_zero

theorem vee_vee : vee (vee I) = I := by rw [vee, vee, mul_inv, inv_inv, inv_mul_cancel_right₀ codifferent_ne_zero]

@[simp] theorem vee_one : vee (1 : FractionalIdealOf K) = codifferent K := by simp [vee]

/-- PAPER. P01 Definition 29.1, last item: `I^∨ = {x : Tr(x I) ⊆ ℤ}`. -/
theorem mem_vee {K : Type} [Field K] [NumberField K] {I : FractionalIdealOf K} (hI : I ≠ 0) {x : K} :
    x ∈ vee I ↔ ∀ y ∈ I, ∃ z : ℤ, Algebra.trace ℚ K (x * y) = z :=
  vee_eq_dual I ▸ (FractionalIdeal.mem_dual hI).trans (forall₂_congr fun _ _ => exists_congr fun _ => eq_comm)

/-! ## Dual bases -/

/-- The coordinates of `x` in the basis `b`. -/
noncomputable abbrev coordsIn (b : Fin n → K) (x : K) : Fin n → ℚ := (Algebra.traceForm ℚ K).coords b x

theorem coordsIn_apply (b : Fin n → K) (x : K) (i) : coordsIn b x i = Algebra.trace ℚ K (x * traceDualBasis b i) :=
  (coords_apply i).trans (congrArg (Algebra.trace ℚ K) (mul_comm ..))

variable {b : Fin (finrank ℚ K) → K} (hb : LinearIndependent ℚ b)

section
include hb

private theorem isUnit_gram : IsUnit (gramOn (Algebra.traceForm ℚ K) b).det := by
  simpa using! isUnit_det_traceMatrix (basisOfLinearIndependentOfCardEqFinrank' b hb (Fintype.card_fin _))

theorem trace_mul_traceDualBasis (i j) : Algebra.trace ℚ K (b i * traceDualBasis b j) = if i = j then 1 else 0 := by
  simpa [mul_comm, eq_comm] using! apply_dualFamily (isUnit_gram hb) j i

theorem coordsIn_sum (c : Fin d → ℚ) : coordsIn b (∑ i, c i • b i) = c := coords_sum (isUnit_gram hb) c

theorem sum_coordsIn (x : K) : ∑ i, coordsIn b x i • b i = x :=
  sum_coords (isUnit_gram hb) ((hb.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge trivial)

theorem linearIndependent_traceDualBasis : LinearIndependent ℚ (traceDualBasis b) :=
  linearIndependent_dualFamily (isUnit_gram hb)

theorem traceDualBasis_traceDualBasis : traceDualBasis (traceDualBasis b) = b :=
  dualFamily_dualFamily (isUnit_gram hb) (Algebra.traceForm_isSymm ℚ).eq

theorem coordsIn_traceDualBasis (x : K) (i) : coordsIn (traceDualBasis b) x i = Algebra.trace ℚ K (x * b i) := by
  rw [coordsIn_apply, traceDualBasis_traceDualBasis hb]

end

theorem IsIdealBasis.traceDual {b : Fin n → K} (h : IsIdealBasis I b) : IsIdealBasis (vee I) (traceDualBasis b) := by
  obtain rfl := h.card_eq
  have dual := isBasis_dualFamily (isUnit_gram h.indep) h.isBasis
  refine isIdealBasis_of_span (vee_ne_zero h.ne) dual.indep (dual.spannedLattice_eq.trans (Submodule.ext fun x => ?_))
  rw [mem_dualLattice, h.isBasis.linearSpan_eq, h.indep.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)]
  exact (and_iff_right trivial).trans (mem_vee h.ne).symm

end QL.NumberFields
