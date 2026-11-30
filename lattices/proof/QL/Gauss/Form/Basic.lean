/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Form
public import QL.Gauss.Sum.Poisson
public import QL.Gauss.Sum.Sandwich
public import QL.Gauss.Weight.Basic
public import QL.LinAlg.Form.Definite
import QL.Gauss.Form.Poisson
import QL.LinAlg.Positive.Factor

/-! # Gaussian masses for a positive definite form given by its Gram matrix (P01 Convention 9.4, A.2, 19.1)

`L = ι → ℤ`, `L_ℝ = ι → ℝ`, and `L^∨ = ι → ℤ` in the dual basis, on which the form dual to `S` has the matrix `S⁻¹`. -/

namespace QL

open scoped Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S T : Matrix ι ι ℝ}

public theorem gaussSummable_form (hS : S.PosDef) (c : ι → ℝ) :
    GaussSummable fun z : ι → ℤ => quad S fun i => z i - c i := by
  simpa only [sub_eq_add_neg] using summable_exp_quad hS fun i => -c i

@[sign]
public theorem formMass_pos (hS : S.PosDef) (c : ι → ℝ) : 0 < formMass S c := gaussianSum_pos (gaussSummable_form hS c)

public theorem formLaw_real (hS : S.PosDef) (c : ι → ℝ) (z : ι → ℤ) :
    (formLaw S c).real z = Real.exp (-π * quad S fun i => z i - c i) / formMass S c :=
  gaussianLaw_real (gaussSummable_form hS c) z

omit [DecidableEq ι] in
public theorem formMass_zero (S : Matrix ι ι ℝ) :
    formMass S 0 = gaussianSum fun z : ι → ℤ => quad S fun i => (z i : ℝ) := by
  simp [formMass]

public theorem gaussSummable_form_zero (hS : S.PosDef) : GaussSummable fun z : ι → ℤ => quad S fun i => (z i : ℝ) := by
  simpa using gaussSummable_form hS 0

/-- The mass of the nonzero points, `ρ_S(L ∖ 0)`. -/
public theorem formMass_zero_sub_one (hS : S.PosDef) :
    formMass S 0 - 1 = gaussianSum fun z : {z : ι → ℤ // z ≠ 0} => quad S fun i => (z.1 i : ℝ) :=
  formMass_zero S ▸ gaussianSum_sub_one (gaussSummable_form_zero hS) (by simp [quad_apply])

public theorem one_le_formMass (hS : S.PosDef) : 1 ≤ formMass S 0 :=
  formMass_zero S ▸ one_le_gaussianSum (gaussSummable_form_zero hS) (o := 0) (by simp [quad_apply])

omit [DecidableEq ι] in
public theorem formMass_neg (S : Matrix ι ι ℝ) (c : ι → ℝ) : formMass S (-c) = formMass S c := by
  rw [formMass, formMass, ← gaussianSum_equiv (Equiv.neg _)]
  refine congrArg _ (funext fun z => ?_)
  rw [show (fun i => (((Equiv.neg _) z : ι → ℤ) i : ℝ) - (-c) i) = (-1 : ℝ) • fun i => z i - c i by
    ext i; simp; ring, quad_smul_vec]
  ring

/-- P01 Lemma A.2 (a), (Poisson). The matrix `S` is `s⁻²` times the Gram matrix of a basis of `L`, so `(det S)^(-1/2)`
is `s^m / det(L)`. -/
public theorem formMass_poisson (hS : S.PosDef) (c : ι → ℝ) :
    (formMass S c : ℂ) = ((√S.det)⁻¹ : ℝ) * ∑' w : ι → ℤ,
      Complex.exp (-π * quad S⁻¹ (fun i => (w i : ℝ)) + 2 * π * Complex.I * ((fun i => (w i : ℝ)) ⬝ᵥ c : ℝ)) := by
  rw [← formMass_neg, formMass, gaussianSum, Complex.ofReal_tsum]
  simpa using poisson hS c

/-- PAPER. P01 (19.1): `ρ_{S⁻¹}(L^∨ - c) = (det S)^(1/2) ∑ₓ exp(-π S(x, x) + 2πi c(x))`. -/
public theorem formMass_inv_poisson (hS : S.PosDef) (c : ι → ℝ) :
    (formMass S⁻¹ c : ℂ) = (√S.det : ℝ) * ∑' x : ι → ℤ,
      Complex.exp (-π * quad S (fun i => (x i : ℝ)) + 2 * π * Complex.I * (c ⬝ᵥ (fun i => (x i : ℝ)) : ℝ)) := by
  rw [formMass_poisson hS.inv, Matrix.nonsing_inv_nonsing_inv _ hS.isUnit_det, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', Real.sqrt_inv, inv_inv]
  simp only [dotProduct_comm c]

/-- The real form of (Poisson); the dual mass is `formMass S⁻¹ 0`. -/
public theorem poissonSum_form (hS : S.PosDef) : PoissonSum (formMass S) (√S.det)⁻¹
    (fun w : ι → ℤ => quad S⁻¹ fun i => w i - (0 : ι → ℝ) i) fun w c => (fun i => (w i : ℝ)) ⬝ᵥ c where
  pos := inv_pos.2 hS.sqrt_det_pos
  summable := gaussSummable_form hS.inv 0
  zero := by simp [quad_apply]
  zero_left _ := by simp [dotProduct]
  zero_right _ := dotProduct_zero _
  eq_cos c := (gaussSummable_form hS.inv 0).eq_cos (by simpa [Complex.exp_add] using formMass_poisson hS c)

/-- (Poisson) without a shift. -/
public theorem formMass_zero_eq_inv (hS : S.PosDef) : formMass S 0 = (√S.det)⁻¹ * formMass S⁻¹ 0 :=
  (poissonSum_form hS).eq_dual

/-- P01 Lemma A.2 (a): `ρ(L + c) ≤ ρ(L)`. -/
public theorem formMass_le_zero (hS : S.PosDef) (c : ι → ℝ) : formMass S c ≤ formMass S 0 :=
  (poissonSum_form hS).le_zero c

/-- P01 Lemma A.2 (a): `ρ_s(L) ≥ s^m / det(L)`. -/
public theorem inv_sqrt_det_le_formMass (hS : S.PosDef) : (√S.det)⁻¹ ≤ formMass S 0 := (poissonSum_form hS).le_mass

/-- P01 Lemma A.2 (a): `(1 - δ)/(1 + δ) ρ(L) ≤ ρ(L + c)`. -/
public theorem mul_formMass_zero_le (hS : S.PosDef) {δ : ℝ} (h : formMass S⁻¹ 0 - 1 ≤ δ) (c : ι → ℝ) :
    (1 - δ) / (1 + δ) * formMass S 0 ≤ formMass S c := by
  rw [div_mul_eq_mul_div, div_le_iff₀' (by linarith [one_le_formMass hS.inv])]
  exact ((poissonSum_form hS).nearConst h).cross (fun c => (formMass_pos hS c).le) 0 c

/-- A larger form has smaller masses. -/
public theorem formMass_anti (hS : S.PosDef) (h : ∀ x, quad S x ≤ quad T x) (c : ι → ℝ) :
    formMass T c ≤ formMass S c :=
  gaussianSum_anti (gaussSummable_form hS c) fun _ => h _

/-- A smaller form gains at most the quotient of the determinants of the lattice (the display in the proof of A.2
(b)). -/
public theorem formMass_le_of_le (hS : S.PosDef) (hT : T.PosDef) (h : ∀ x, quad T x ≤ quad S x) (c : ι → ℝ) :
    formMass T c ≤ √(S.det / T.det) * formMass S 0 := by
  calc formMass T c ≤ (√T.det)⁻¹ * formMass T⁻¹ 0 := (formMass_le_zero hT c).trans_eq (formMass_zero_eq_inv hT)
    _ ≤ (√T.det)⁻¹ * formMass S⁻¹ 0 := mul_le_mul_of_nonneg_left
        (formMass_anti hS.inv (quad_inv_anti hS hT h) 0) (inv_pos.2 hT.sqrt_det_pos).le
    _ = √(S.det / T.det) * formMass S 0 := by
      rw [formMass_zero_eq_inv hS, Real.sqrt_div hS.det_pos.le]
      field_simp

open Real in
public theorem gaussScales_form (hS : S.PosDef) :
    GaussScales (fun z : ι → ℤ => quad S fun i => z i) (Fintype.card ι) := by
  have scaled {s : ℝ} (hs : 0 < s) := hS.smul (show 0 < (s ^ 2)⁻¹ by positivity)
  have nonneg := hS.posSemidef.quad_nonneg
  refine ⟨fun _ => nonneg _, fun hs => ?_, fun {s a} hs ha => ?_⟩
  · simpa only [map_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using gaussSummable_form_zero (scaled hs)
  have mass := formMass_le_of_le (scaled hs) (scaled (show 0 < a * s by positivity))
    (fun x => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; gcongr; exact le_mul_of_one_le_left hs.le ha) 0
  rw [Matrix.det_smul, Matrix.det_smul, mul_div_mul_right _ _ hS.det_pos.ne', ← div_pow, inv_div_inv, ← div_pow,
    mul_div_cancel_right₀ _ hs.ne', pow_right_comm, sqrt_sq (by positivity)] at mass
  simpa only [formMass_zero, map_smul, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using mass

end QL
