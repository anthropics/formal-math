/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # The ring `e K` of an idempotent `e` of a commutative algebra `K` -/

public section

namespace QL

variable {K : Type} [CommRing K]

/-- The idempotents of `K`. -/
abbrev Idem (K : Type) [CommRing K] : Type := {e : K // IsIdempotentElem e}

open Classical in
/-- `x` as an idempotent, if it is one. -/
@[expose] noncomputable def Idem.of (x : K) : Idem K :=
  if h : IsIdempotentElem x then ⟨x, h⟩ else ⟨0, .zero⟩

theorem Idem.coe_of {x : K} (h : IsIdempotentElem x) : (Idem.of x).1 = x := by
  rw [Idem.of, dite_eq_left h]

/-- The ring `e K`. -/
abbrev Corner (e : Idem K) : Type := e.2.Corner

namespace Corner

variable (e : Idem K)

/-- The map `x ↦ e x` from `K` onto `e K`, as a homomorphism of rings. -/
@[expose] def projHom : K →+* Corner e where
  toFun x := ⟨e * x * e, x, rfl⟩
  map_one' := Subtype.ext (show e * 1 * e.1 = e by rw [mul_one, e.2.eq])
  map_mul' x y := Subtype.ext (show e * (x * y) * e.1 = e * x * e * (e * y * e) by
    linear_combination -x * y * (e ^ 2 + e) * e.2.eq)
  map_zero' := Subtype.ext (show e * 0 * e.1 = 0 by ring)
  map_add' x y := Subtype.ext (show e * (x + y) * e = e * x * e + e * y * e.1 by ring)

variable [Algebra ℚ K]

instance : Algebra ℚ (Corner e) := ((projHom e).comp (algebraMap ℚ K)).toAlgebra

/-- The map `x ↦ e x` from `K` onto `e K`. -/
@[expose] def proj : K →ₐ[ℚ] Corner e := ⟨projHom e, fun _ => rfl⟩

/-- The inclusion of `e K` in `K`. -/
@[expose] def incl : Corner e →ₗ[ℚ] K where
  toFun y := y.1
  map_add' _ _ := rfl
  map_smul' c := by
    rintro ⟨_, x, rfl⟩
    change e * algebraMap ℚ K c * e * (e * x * e) = c • (e * x * e)
    rw [Algebra.smul_def]
    linear_combination algebraMap ℚ K c * x * (e ^ 2 + e) * e.2.eq

variable {e}

theorem proj_surjective : Function.Surjective (proj e) := fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩

theorem incl_injective : Function.Injective (incl e) := Subtype.val_injective

@[simp] theorem incl_proj (x : K) : incl e (proj e x) = e * x :=
  show e * x * e = e * x by rw [mul_right_comm, e.2.eq]

@[simp] theorem incl_one : incl e 1 = e := rfl

theorem incl_mul (y z : Corner e) : incl e (y * z) = incl e y * incl e z := rfl

@[simp] theorem mul_incl (y : Corner e) : e * incl e y = incl e y := congrArg (incl e) (one_mul y)

@[simp] theorem proj_incl (y : Corner e) : proj e (incl e y) = y := incl_injective (by rw [incl_proj, mul_incl])

@[simp] theorem proj_self : proj e e.1 = 1 := proj_incl 1

theorem proj_eq_proj {x y : K} : proj e x = proj e y ↔ e * x = e * y := by
  rw [← incl_injective.eq_iff, incl_proj, incl_proj]

theorem proj_eq_zero {x : K} : proj e x = 0 ↔ e * x = 0 := by rw [← map_zero (proj e), proj_eq_proj, mul_zero]

/-- The element with the component `y` in `e K` and `1` in `(1 - e) K`. -/
@[expose] def extend (e : Idem K) : Corner e →* K where
  toFun y := incl e y + (1 - e)
  map_one' := by simp
  map_mul' y z := by
    rw [incl_mul]
    linear_combination mul_incl y + mul_incl z - e.2.eq

@[simp] theorem proj_extend (y : Corner e) : proj e (extend e y) = y := by simp [extend]

theorem extend_injective : Function.Injective (extend e) := Function.LeftInverse.injective proj_extend

theorem mul_extend {x : K} (orth : x * e = 0) (y : Corner e) : x * extend e y = x := by
  change x * (incl e y + (1 - e)) = x
  linear_combination (incl e y - 1) * orth - x * mul_incl y

instance [IsReduced K] : IsReduced (Corner e) := by
  refine ⟨proj_surjective.forall.2 fun x ⟨n, nil⟩ => proj_eq_zero.2 (IsNilpotent.eq_zero ⟨n + 1, ?_⟩)⟩
  rw [← map_pow, proj_eq_zero] at nil
  rw [mul_pow, e.2.pow_succ_eq, pow_succ, ← mul_assoc, nil, zero_mul]

end Corner

end QL
