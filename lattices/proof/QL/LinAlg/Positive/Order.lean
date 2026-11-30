/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Schwarz
public import Mathlib.Analysis.Matrix.Order
import QL.LinAlg.Matrix.Inverse

/-! # The Loewner order

`A ≤ B` means that `B - A` is positive semidefinite. -/

public section

namespace Matrix

open QL
open scoped MatrixOrder Kronecker

attribute [sign] PosDef.det_pos

variable {ι κ : Type*}

section
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {A A' : Matrix ι ι 𝕜} {D D' : Matrix κ κ 𝕜}

theorem PosDef.of_le (hA : A.PosDef) (h : A ≤ A') : A'.PosDef := by simpa using hA.add_posSemidef (le_iff.1 h)

theorem PosSemidef.of_le (hA : A.PosSemidef) (h : A ≤ A') : A'.PosSemidef := by simpa using hA.add (le_iff.1 h)

@[gcongr] theorem submatrix_mono (h : A ≤ A') (e : κ → ι) : A.submatrix e e ≤ A'.submatrix e e :=
  (le_iff.1 h).submatrix e

theorem submatrix_le_iff (σ : κ ≃ ι) : A.submatrix σ σ ≤ A'.submatrix σ σ ↔ A ≤ A' :=
  posSemidef_submatrix_equiv (M := A' - A) σ

theorem kronecker_mono [Finite ι] [Finite κ] (hA : A.PosSemidef) (hD : D.PosSemidef) (h : A ≤ A') (h' : D ≤ D') :
    A ⊗ₖ D ≤ A' ⊗ₖ D' := by
  have split : A' ⊗ₖ D' - A ⊗ₖ D = (A' - A) ⊗ₖ D' + A ⊗ₖ (D' - D) := by
    ext
    simp
    ring
  exact le_iff.2 (split ▸ ((le_iff.1 h).kronecker (hD.of_le h')).add (hA.kronecker h'))

end

/-! ## Real matrices -/

variable {A A' B : Matrix ι ι ℝ} {D D' : Matrix κ κ ℝ} {c : ℝ}

theorem diag_mono (h : A ≤ A') (i : ι) : A i i ≤ A' i i := sub_nonneg.1 (le_iff.1 h).diag_nonneg

variable [Fintype ι]

@[gcongr] theorem _root_.QL.quad_mono (h : A ≤ A') (x : ι → ℝ) : quad A x ≤ quad A' x := by
  simpa using (le_iff.1 h).quad_nonneg x

theorem _root_.QL.le_of_quad (hA : A.IsSymm) (hA' : A'.IsSymm) (h : ∀ x, quad A x ≤ quad A' x) : A ≤ A' :=
  posSemidef_iff_quad.2 ⟨hA'.sub hA, by simpa⟩

theorem _root_.QL.le_iff_quad (hA : A.IsSymm) (hA' : A'.IsSymm) : A ≤ A' ↔ ∀ x, quad A x ≤ quad A' x :=
  ⟨quad_mono, le_of_quad hA hA'⟩

section
variable [Fintype κ]

theorem conj_mono (h : A ≤ A') (E : Matrix κ ι ℝ) : E * A * Eᵀ ≤ E * A' * Eᵀ := by
  simpa [le_iff, Matrix.mul_sub, Matrix.sub_mul] using (le_iff.1 h).conj E

theorem fromBlocks_mono (h : A ≤ A') (h' : D ≤ D') : fromBlocks A 0 0 D ≤ fromBlocks A' 0 0 D' := by
  rw [le_iff]
  convert (le_iff.1 h).fromBlocks (le_iff.1 h') using 1
  ext (_ | _) (_ | _) <;> simp

end

/-! ## The inverse -/

variable [DecidableEq ι]

theorem inv_anti (hA : A.PosDef) (h : A ≤ A') : A'⁻¹ ≤ A⁻¹ :=
  le_of_quad (hA.of_le h).inv.isSymm hA.inv.isSymm (quad_inv_anti (hA.of_le h) hA (quad_mono h))

/-- P01, proof of Proposition 30.6, Step 3: the squared norms of a linear form for two inner products with
`|H - P| ≤ κ P` differ by at most `2κ` times the one for `P`. -/
theorem _root_.QL.abs_quad_inv_sub_le {P H : Matrix ι ι ℝ} (hP : P.PosDef) {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1 / 4)
    (lo : (1 - κ) • P ≤ H) (hi : H ≤ (1 + κ) • P) (x) : |quad H⁻¹ x - quad P⁻¹ x| ≤ 2 * κ * quad P⁻¹ x := by
  have hx := hP.inv.quad_nonneg x
  have small : ((1 - κ) • P).PosDef := hP.smul (by linarith)
  have inv_lo := quad_mono (inv_anti (small.of_le lo) hi) x
  have inv_hi := quad_mono (inv_anti small lo) x
  rw [inv_smul_of_ne (by linarith), map_smul, Pi.smul_apply, smul_eq_mul] at inv_lo inv_hi
  have lower : 1 - 2 * κ ≤ (1 + κ)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith)]
    nlinarith
  have upper : (1 - κ)⁻¹ ≤ 1 + 2 * κ := (inv_le_iff_one_le_mul₀ (by linarith)).2 (by nlinarith)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- `‖A v‖² ≤ ‖A‖ b(v, v)` in coordinates, for `0 ≤ B ≤ c A`. -/
theorem _root_.QL.quad_inv_mulVec_le (hA : A.PosDef) (hB : B.PosSemidef) (h : B ≤ c • A) (v : ι → ℝ) :
    quad A⁻¹ (B *ᵥ v) ≤ c * quad B v := by
  have form_le (x) : quad B x ≤ c * quad A x := by simpa using quad_mono h x
  have hv := hB.quad_nonneg v
  have bound_nonneg : 0 ≤ c * quad B v := by
    by_cases h0 : 0 ≤ c
    · positivity
    have zero : quad B v = 0 := le_antisymm (by nlinarith [form_le v, hA.quad_nonneg v]) hv
    simp [zero]
  refine quad_inv_le_of_forall hA bound_nonneg fun x => ?_
  calc (B *ᵥ v ⬝ᵥ x) ^ 2 ≤ quad B x * quad B v := dotProduct_comm x _ ▸ bilin_sq_le hB x v
    _ ≤ c * quad A x * quad B v := mul_le_mul_of_nonneg_right (form_le x) hv
    _ = _ := mul_right_comm ..

/-- `A² ≤ A` for `0 ≤ A ≤ 1`. -/
theorem PosSemidef.mulVec_sq_le (h : A.PosSemidef) (h' : A ≤ 1) (v : ι → ℝ) : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ quad A v := by
  simpa [quad_one] using quad_inv_mulVec_le (A := 1) (c := 1) .one h (by simpa) v

end Matrix
