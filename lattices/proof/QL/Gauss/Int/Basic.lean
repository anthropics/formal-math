/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Form.Basic
public import QL.Gauss.Weight.Mild
import Mathlib.Algebra.Order.Star.Real

/-! # Gaussian sums over `ℤ`: the form of rank one, symmetries, Poisson summation -/

public section

namespace QL

open Real

variable {s s' : ℝ}

/-- The form `x² / s²` in rank one. -/
@[expose] noncomputable def oneForm (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := (s ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem posDef_oneForm (hs : 0 < s) : (oneForm s).PosDef := Matrix.PosDef.one.smul (by positivity)

theorem quad_oneForm (s : ℝ) (y : Fin 1 → ℝ) : quad (oneForm s) y = y 0 ^ 2 / s ^ 2 := by
  rw [oneForm, map_smul, Pi.smul_apply, smul_eq_mul]
  simp [quad_apply, dotProduct, sq, div_eq_inv_mul]

theorem oneForm_fun (s c : ℝ) : (fun z : Fin 1 → ℤ => quad (oneForm s) fun i => z i - (fun _ => c) i) =
    fun z => ((Equiv.funUnique (Fin 1) ℤ z : ℤ) - c) ^ 2 / s ^ 2 := funext fun _ => quad_oneForm _ _

theorem intMass_eq_formMass (s c : ℝ) : intMass s c = formMass (oneForm s) fun _ => c := by
  rw [formMass, oneForm_fun]
  exact (gaussianSum_equiv (Equiv.funUnique (Fin 1) ℤ) fun z : ℤ => (z - c) ^ 2 / s ^ 2).symm

theorem oneForm_inv (hs : 0 < s) : (oneForm s)⁻¹ = oneForm s⁻¹ :=
  Matrix.inv_eq_left_inv (by simp [oneForm, smul_smul, hs.ne'])

theorem gaussSummable_int (hs : 0 < s) (c : ℝ) : GaussSummable fun z : ℤ => (z - c) ^ 2 / s ^ 2 := by
  have h := gaussSummable_form (posDef_oneForm hs) fun _ => c
  rw [oneForm_fun] at h
  exact (gaussSummable_equiv (Equiv.funUnique (Fin 1) ℤ)).1 h

theorem gaussPoints_int : GaussPoints fun z : ℤ => (z : ℝ) := fun _ hs => by
  simpa [gaussianWeight, GaussSummable] using gaussSummable_int hs 0

@[sign] theorem intMass_pos (hs : 0 < s) (c : ℝ) : 0 < intMass s c := gaussianSum_pos (gaussSummable_int hs c)

theorem intMass_add_int (s c : ℝ) (z : ℤ) : intMass s (c + z) = intMass s c := by
  rw [intMass, ← gaussianSum_equiv (Equiv.addRight z)]
  simp [intMass]

theorem exp_le_intMass (hs : 0 < s) (c : ℝ) (z : ℤ) : exp (-π * ((z - c) ^ 2 / s ^ 2)) ≤ intMass s c :=
  (gaussSummable_int hs c).le_tsum z fun _ _ => (exp_pos _).le

theorem one_le_intMass (hs : 0 < s) : 1 ≤ intMass s 0 := by simpa using exp_le_intMass hs 0 0

@[gcongr] theorem intMass_mono (hs : 0 < s) (le : s ≤ s') (c : ℝ) : intMass s c ≤ intMass s' c :=
  gaussianSum_anti (gaussSummable_int (hs.trans_le le) c) fun _ => by gcongr

/-- The classes modulo `k`. -/
theorem intMass_eq_sum (hs : 0 < s) (c : ℝ) (k : ℕ) [NeZero k] :
    intMass s c = ∑ j ∈ Finset.range k, intMass (s / k) ((c - j) / k) := by
  let e : Fin k × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv k).symm
  refine (e.tsum_eq _).symm.trans ((e.summable_iff.2 (gaussSummable_int hs c)).tsum_prod.trans ?_)
  rw [tsum_fintype, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun y => ?_
  have := NeZero.ne (k : ℝ)
  simp [e, field]
  ring

/-- The even and the odd integers. -/
theorem intMass_half (hs : 0 < s) (c : ℝ) : intMass s c = intMass (s / 2) (c / 2) + intMass (s / 2) ((c - 1) / 2) := by
  simpa [Finset.sum_range_succ] using intMass_eq_sum hs c 2

/-- The nonnegative and the negative integers. -/
theorem intMass_eq_add (hs : 0 < s) (c : ℝ) : intMass s c =
    ∑' k : ℕ, exp (-π * ((k - c) ^ 2 / s ^ 2)) + ∑' k : ℕ, exp (-π * ((k + 1 + c) ^ 2 / s ^ 2)) := by
  have h := gaussSummable_int hs c
  refine (tsum_of_nat_of_neg_add_one (f := fun z : ℤ => exp (-π * ((z - c) ^ 2 / s ^ 2)))
    (h.comp_injective Nat.cast_injective)
    (h.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) fun x y h => by simpa using h)).trans ?_
  congr 1
  exact tsum_congr fun k => by push_cast; ring_nf

theorem intMass_zero_eq (hs : 0 < s) :
    intMass s 0 = 1 + 2 * ∑' n : ℕ, exp (-π * (((n : ℝ) + 1) ^ 2 / s ^ 2)) := by
  have nonneg : Summable fun k : ℕ => exp (-π * ((k - 0) ^ 2 / s ^ 2)) :=
    (gaussSummable_int hs 0).comp_injective Nat.cast_injective
  rw [intMass_eq_add hs, nonneg.tsum_eq_zero_add]
  simp [two_mul, add_assoc]

/-! ## Poisson summation -/

/-- Poisson summation on `ℤ` with a character. -/
theorem tsum_exp_mul_cexp (hs : 0 < s) (w : ℝ) :
    ∑' z : ℤ, (exp (-π * ((z - 0) ^ 2 / s ^ 2)) : ℂ) * Complex.exp (2 * π * Complex.I * (w * z)) =
      (s * intMass s⁻¹ w : ℝ) := by
  have := formMass_poisson (posDef_oneForm (inv_pos.2 hs)) fun _ => w
  rw [← intMass_eq_formMass, oneForm_inv (inv_pos.2 hs), ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq] at this
  rw [Complex.ofReal_mul, this, ← mul_assoc, ← Complex.ofReal_mul]
  simp only [quad_oneForm]
  simp [oneForm, sqrt_sq hs.le, hs.ne', dotProduct, Complex.exp_add, mul_comm]

/-- The real form; the dual mass is `intMass s⁻¹ 0`. -/
theorem poissonSum_int (hs : 0 < s) :
    PoissonSum (intMass s) s (fun k : ℤ => (k - 0) ^ 2 / s⁻¹ ^ 2) fun k c => k * c where
  pos := hs
  summable := gaussSummable_int (inv_pos.2 hs) 0
  zero := by simp
  zero_left _ := by simp
  zero_right _ := mul_zero _
  eq_cos c := (gaussSummable_int (inv_pos.2 hs) 0).eq_cos (by
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_comm _ (c : ℂ), tsum_exp_mul_cexp (inv_pos.2 hs)]
    simp [hs.ne'])

theorem intMass_le_zero (hs : 0 < s) (c : ℝ) : intMass s c ≤ intMass s 0 := (poissonSum_int hs).le_zero c

/-- `ρ_s(ℤ - c) = (1 ± ε) s` for `ε ≥ ρ_(1/s)(ℤ ∖ 0)`. -/
theorem intMass_mem_Icc (hs : 0 < s) {ε : ℝ} (h : intMass s⁻¹ 0 - 1 ≤ ε) (c : ℝ) :
    intMass s c ∈ Set.Icc ((1 - ε) * s) ((1 + ε) * s) := (poissonSum_int hs).mem_Icc h c

end QL
