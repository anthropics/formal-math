/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Modules
public import QL.Algebra.Negacyclic.Conjugate

/-! # `R` and `R^ι` in Euclidean space

The embedding by coefficients; multiplication by `ζ` as an isometry. -/

public section

namespace QL

open Negacyclic

variable {ι : Type} {n : ℕ} [NeZero n]

theorem zetaIso_apply (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    zetaIso n x j = if j = 0 then -x (j - 1) else x (j - 1) := rfl

private theorem zetaIso_pow (l : ℕ) (a : Negacyclic ℝ n) :
    (zetaIso n ^ l) (.toLp 2 a.coefficients) = .toLp 2 (zeta ℝ n ^ l * a).coefficients := by
  induction l with
  | zero => simp
  | succ l ih =>
    ext j
    rw [pow_succ', pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, mul_assoc]
    exact (coefficients_zeta_mul ..).symm

/-- `ζⁱ · 1` is the `i`-th unit vector. -/
theorem zetaIso_pow_single (i : Fin n) :
    (zetaIso n ^ (i : ℕ)) (EuclideanSpace.single 0 1) = EuclideanSpace.single i 1 := by
  simpa [coefficients_one, coefficients_zeta_pow] using zetaIso_pow i (1 : Negacyclic ℝ n)

/-- `ζⁿ = -1`. -/
theorem zetaIso_pow_card (x : EuclideanSpace ℝ (Fin n)) : (zetaIso n ^ n) x = -x := by
  simpa [zeta_pow_card] using zetaIso_pow n (ofCoefficients x.ofLp)

@[simp] theorem embed_apply (x : Negacyclic ℤ n) (j : Fin n) : embed x j = (x.coefficients j : ℝ) := rfl
@[simp] theorem embedVec_apply (w : ι → ℝ) (z : ι → Negacyclic ℤ n) (p : ι × Fin n) :
    embedVec w z p = w p.1 * ((z p.1).coefficients p.2 : ℝ) := rfl

theorem embed_injective : Function.Injective (embed : Negacyclic ℤ n → _) := fun _ _ h =>
  Negacyclic.ext fun j => Int.cast_injective (α := ℝ) (congrArg (· j) h)

theorem embedVec_injective {w : ι → ℝ} (hw : ∀ i, w i ≠ 0) :
    Function.Injective (embedVec w : (ι → Negacyclic ℤ n) → _) :=
  fun x y h => funext fun i => Negacyclic.ext fun j => by exact_mod_cast mul_left_cancel₀ (hw i) (congrArg (· (i, j)) h)

theorem embed_zeta_pow (j : Fin n) : embed (zeta ℤ n ^ (j : ℕ)) = EuclideanSpace.single j 1 := by
  ext i
  simp [coefficients_zeta_pow, Pi.single_apply]

/-- The shift is multiplication by `ζ`. -/
theorem embed_zeta_mul (x : Negacyclic ℤ n) : embed (zeta ℤ n * x) = zetaIso n (embed x) := by
  ext j
  simp [coefficients_zeta_mul, zetaIso_apply]

theorem norm_embed_sq (x : Negacyclic ℤ n) : ‖embed x‖ ^ 2 = (QL.normSq x.coefficients : ℤ) := by
  simp [EuclideanSpace.real_norm_sq_eq]

/-- The inner product of the vectors of coefficients of `x` and `y` is the constant coefficient of `x ȳ`. -/
theorem inner_embed (x y : Negacyclic ℤ n) : inner ℝ (embed x) (embed y) = ((x * conjugate y).coefficients 0 : ℝ) := by
  simp [coefficients_mul_conjugate_zero, PiLp.inner_apply, mul_comm]

variable [Fintype ι]

theorem zetaVec_apply (x : EuclideanSpace ℝ (ι × Fin n)) (p : ι × Fin n) :
    zetaVec ι n x p = if p.2 = 0 then -x (p.1, p.2 - 1) else x (p.1, p.2 - 1) := rfl

theorem zetaVec_pow_card (x : EuclideanSpace ℝ (ι × Fin n)) : (zetaVec ι n ^ n) x = -x := by
  have h (l : ℕ) (i : ι) (j : Fin n) :
      (zetaVec ι n ^ l) x (i, j) = (zetaIso n ^ l) (WithLp.toLp 2 fun t => x (i, t)) j := by
    induction l generalizing j with
    | zero => rfl
    | succ l ih =>
      simp only [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, zetaVec_apply, zetaIso_apply, ih]
  ext ⟨i, j⟩
  rw [h, zetaIso_pow_card]
  rfl

theorem embedVec_zeta_smul (w : ι → ℝ) (z : ι → Negacyclic ℤ n) :
    embedVec w (zeta ℤ n • z) = zetaVec ι n (embedVec w z) := by
  ext ⟨i, j⟩
  simp [coefficients_zeta_mul, zetaVec_apply]

theorem norm_embedVec_sq (w : ι → ℝ) (z : ι → Negacyclic ℤ n) :
    ‖embedVec w z‖ ^ 2 = ∑ i, w i ^ 2 * ‖embed (z i)‖ ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum, mul_pow]

end QL
