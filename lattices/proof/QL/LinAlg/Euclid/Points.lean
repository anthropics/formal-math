/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Matrix.Cast
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.AdjoinRoot

/-! # Integer and rational vectors as points of a Euclidean space -/

public section

namespace QL

variable {ι A : Type*} [Ring A] {p : ENNReal} (f : A →+* ℝ)

@[simp] theorem castPoint_apply (v : ι → A) (i : ι) : castPoint p f v i = f (v i) := rfl

theorem castPoint_smul (c : A) (v : ι → A) : castPoint p f (c • v) = f c • castPoint p f v :=
  congrArg (WithLp.toLp p) (castVec_smul f c v)

variable {f} in
theorem castPoint_injective (hf : Function.Injective f) : Function.Injective (castPoint (ι := ι) p f) :=
  (WithLp.toLp_injective p).comp (castVec_injective hf)

/-! The two cases, with the casts written out. -/

theorem toSpace_smul (c : ℚ) (v : ι → ℚ) : toSpace (c • v) = (c : ℝ) • toSpace v := castPoint_smul ..

theorem toSpace_injective : Function.Injective (toSpace : (ι → ℚ) → _) := castPoint_injective Rat.cast_injective

@[simp] theorem toSpace_inj {v w : ι → ℚ} : toSpace v = toSpace w ↔ v = w := toSpace_injective.eq_iff

@[simp] theorem toSpace_eq_zero {v : ι → ℚ} : toSpace v = 0 ↔ v = 0 := map_eq_zero_iff _ toSpace_injective

theorem toSpace_intCast (z : ι → ℤ) : toSpace (fun i => (z i : ℚ)) = Euclid.integerPoint z := by
  ext i
  simp

theorem Euclid.integerPoint_injective : Function.Injective (integerPoint : (ι → ℤ) → _) :=
  castPoint_injective Int.cast_injective

variable [Fintype ι] (x y : ι → A)

theorem inner_castPoint : inner ℝ (castPoint 2 f x) (castPoint 2 f y) = f (x ⬝ᵥ y) :=
  (EuclideanSpace.inner_eq_dot ..).trans (castVec_dotProduct f x y)

theorem abs_le_norm_castPoint (i : ι) : |f (x i)| ≤ ‖castPoint 2 f x‖ := PiLp.norm_apply_le (castPoint 2 f x) i

theorem inner_toSpace (v w : ι → ℚ) : inner ℝ (toSpace v) (toSpace w) = (v ⬝ᵥ w : ℚ) := inner_castPoint ..

theorem Euclid.inner_integerPoint (v w : ι → ℤ) : inner ℝ (integerPoint v) (integerPoint w) = (v ⬝ᵥ w : ℤ) :=
  inner_castPoint ..

end QL
