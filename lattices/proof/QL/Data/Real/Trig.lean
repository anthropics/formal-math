/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Fun

/-! # Rational approximations of cosines, sines, square roots and Gaussian weights -/

public section

namespace QL

open Real

/-- `cos (2π θ)` within `2^(-k)`. -/
@[expose] noncomputable def cosQ (k : ℕ) (θ : ℚ) : ℚ := app (cos (2 * π * θ)) k

/-- `sin (2π θ)` within `2^(-k)`. -/
@[expose] noncomputable def sinQ (k : ℕ) (θ : ℚ) : ℚ := app (sin (2 * π * θ)) k

/-- `√q` within `2^(-k)`. -/
@[expose] noncomputable def sqrtQ (k : ℕ) (q : ℚ) : ℚ := app √q k

/-- `exp (-π x)` within `2^(-k)`. -/
@[expose] noncomputable def gaussQ (k : ℕ) (x : ℚ) : ℚ := app (exp (-π * x)) k

theorem abs_cosQ_sub_le (k : ℕ) (θ : ℚ) : |cosQ k θ - cos (2 * π * θ)| ≤ 2⁻¹ ^ k := app_spec ..
theorem abs_sinQ_sub_le (k : ℕ) (θ : ℚ) : |sinQ k θ - sin (2 * π * θ)| ≤ 2⁻¹ ^ k := app_spec ..
theorem abs_sqrtQ_sub_le (k : ℕ) (q : ℚ) : |sqrtQ k q - √q| ≤ 2⁻¹ ^ k := app_spec ..
theorem abs_gaussQ_sub_le (k : ℕ) (x : ℚ) : |gaussQ k x - exp (-π * x)| ≤ 2⁻¹ ^ k := app_spec ..

namespace Poly

variable {Γ : Ctx} {k : Γ.ι → ℕ} {x : Γ.ι → ℚ}

private theorem two_pi_mul (hx : Poly Γ x) : PolyA Γ fun i => QL.app (2 * π * x i) :=
  have h := (PolyA.ofNat (Γ := Γ) 2).mul_pi
  h.mul_of (.ratCast hx) (h.expAbove_of_le <| .of_abs_le 3 fun _ => by
    rw [abs_of_pos two_pi_pos]; linarith [pi_le_four]) (PolyA.ratCast hx).expAbove

@[poly] theorem cosQ (hk : PolyU Γ k) (hx : Poly Γ x) : Poly Γ fun i => cosQ (k i) (x i) :=
  (two_pi_mul hx).cos.at hk
@[poly] theorem sinQ (hk : PolyU Γ k) (hx : Poly Γ x) : Poly Γ fun i => sinQ (k i) (x i) :=
  (two_pi_mul hx).sin.at hk
@[poly] theorem sqrtQ (hk : PolyU Γ k) (hx : Poly Γ x) : Poly Γ fun i => sqrtQ (k i) (x i) :=
  (PolyA.sqrtRat hx).at hk
@[poly] theorem gaussQ (hk : PolyU Γ k) (hx : Poly Γ x) (h : ∀ i, 0 ≤ x i) : Poly Γ fun i => gaussQ (k i) (x i) :=
  ((PolyA.pi.neg.mul_of (.ratCast hx) (PolyA.pi.neg.expAbove_of_le <| .of_abs_le 2 fun _ => by
    rw [abs_neg, abs_of_pos pi_pos]; linarith [pi_le_four]) (PolyA.ratCast hx).expAbove).exp_of_nonpos fun i =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 pi_pos.le) (mod_cast h i)).at hk

end Poly

end QL
