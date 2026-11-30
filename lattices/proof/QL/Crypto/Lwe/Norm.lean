/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import PaperDetails.Common.Residues
public import PaperDetails.Common.ResidueVectors

/-! # Reduction modulo `q`, small residues -/

public section

namespace QL.Lwe

section
variable {ρ κ : Type}

/-- An integer matrix modulo `q`. -/
@[expose] def matrixMod (q : ℕ) (A : Matrix ρ κ ℤ) : Matrix ρ κ (ZMod q) := A.map (↑)

end

open Matrix
open scoped Kronecker

variable {q : ℕ} {ρ κ : Type}

@[simp] theorem red_apply (z : κ → ℤ) (j) : residueOf q z j = z j := rfl

theorem red_add (x y : κ → ℤ) : residueOf q (x + y) = residueOf q x + residueOf q y := by ext; simp

theorem red_sub (x y : κ → ℤ) : residueOf q (x - y) = residueOf q x - residueOf q y := by ext; simp

@[simp] theorem modq_apply (A : Matrix ρ κ ℤ) (i j) : matrixMod q A i j = A i j := rfl

/-! ## Small residues -/

@[simp] theorem absMod_zero : absoluteResidue (0 : ZMod q) = 0 := by simp [absoluteResidue]

@[simp] theorem absMod_neg (x : ZMod q) : absoluteResidue (-x) = absoluteResidue x := ZMod.natAbs_valMinAbs_neg x

theorem absMod_intCast_le (z : ℤ) : absoluteResidue (z : ZMod q) ≤ z.natAbs := by
  obtain rfl | h := eq_or_ne q 0
  · rfl
  · have := NeZero.mk h
    exact ZMod.natAbs_min_of_le_div_two q _ _ (by simp) (ZMod.natAbs_valMinAbs_le _)

theorem absMod_add_le (x y : ZMod q) : absoluteResidue (x + y) ≤ absoluteResidue x + absoluteResidue y :=
  (ZMod.natAbs_valMinAbs_add_le ..).trans (Int.natAbs_add_le ..)

theorem absMod_sub_le (x y : ZMod q) : absoluteResidue (x - y) ≤ absoluteResidue x + absoluteResidue y := by
  simpa [sub_eq_add_neg] using absMod_add_le x (-y)

end QL.Lwe
