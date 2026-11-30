/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Order
import QL.Comb.Segments
import QL.LinAlg.Positive.Spectral

/-! # The elliptical potential argument

The trace bounds the number of updates of rank one that double the determinant. -/

public section

namespace QL

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} {a c : ℝ}

/-- The form `a I + c ∑_(l ∈ t) g_l g_lᵀ`. -/
@[expose] def regularizedGram (a c : ℝ) (g : Fin m → ι → ℝ) (t : Finset (Fin m)) : Matrix ι ι ℝ :=
  a • 1 + c • ∑ l ∈ t, vecMulVec (g l) (g l)

/-- If each update doubles the determinant, then it is at least `2^j a^d` after `j` updates. -/
theorem two_pow_mul_le_det {g : Fin m → ι → ℝ}
    (doubles : ∀ i, 2 * (regularizedGram a c g (Iio i)).det ≤ (regularizedGram a c g (Iic i)).det) (j) (hj : j ≤ m) :
    2 ^ j * a ^ Fintype.card ι ≤ (regularizedGram a c g {l | l.1 < j}).det := by
  simpa [regularizedGram] using geom_le (u := fun k => (regularizedGram a c g {l | l.1 < k}).det) zero_le_two j
    fun k hk => Fin.filter_val_lt ⟨k, hk.trans_le hj⟩ ▸ Fin.filter_val_lt_succ ⟨k, hk.trans_le hj⟩ ▸ doubles _

/-- If each of `m ≥ 1` updates more than doubles the determinant, then the last one exceeds `2^m a^d`. -/
theorem two_pow_mul_lt_det {g : Fin m → ι → ℝ} (hm : 0 < m)
    (doubles : ∀ i, 2 * (regularizedGram a c g (Iio i)).det < (regularizedGram a c g (Iic i)).det) :
    2 ^ m * a ^ Fintype.card ι < (regularizedGram a c g univ).det := by
  simpa [regularizedGram] using geom_lt (u := fun k => (regularizedGram a c g {l | l.1 < k}).det) zero_le_two hm
    fun k hk => Fin.filter_val_lt ⟨k, hk⟩ ▸ Fin.filter_val_lt_succ ⟨k, hk⟩ ▸ doubles _

/-- The inequality of the arithmetic and geometric means bounds the determinant by the trace. -/
theorem det_regularizedGram_le [Nonempty ι] (ha : 0 ≤ a) (hc : 0 ≤ c) {g : Fin m → ι → ℝ} {R : ℝ}
    (short : ∀ i, g i ⬝ᵥ g i ≤ R) :
    (regularizedGram a c g univ).det ≤ (a + c * (m * R) / Fintype.card ι) ^ Fintype.card ι := by
  have card_pos : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have psd : (regularizedGram a c g univ).PosSemidef :=
    (PosSemidef.one.smul ha).add ((posSemidef_sum_vecMulVec g _).smul hc)
  have trace_le : (regularizedGram a c g univ).trace ≤ a * Fintype.card ι + c * (m * R) := by
    simp only [regularizedGram, trace_add, trace_smul, trace_one, trace_sum, trace_vecMulVec, smul_eq_mul]
    gcongr
    simpa using sum_le_card_nsmul univ _ R fun l _ => short l
  calc _ ≤ ((regularizedGram a c g univ).trace / Fintype.card ι) ^ Fintype.card ι := psd.det_le_trace_pow
    _ ≤ ((a * Fintype.card ι + c * (m * R)) / Fintype.card ι) ^ Fintype.card ι := by
        have := psd.trace_nonneg
        gcongr
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ card_pos.ne']

end QL
