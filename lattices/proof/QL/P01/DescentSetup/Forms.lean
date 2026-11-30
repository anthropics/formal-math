/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Descent
import QL.P01.Form.Integral
import QL.LinAlg.Positive.Complex
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Positive.RankOne

/-! # Forms and functionals in Section 22

The vector `u`, the forms `Φ`, `Φ_ς` and the functionals `ξ°` of Definition 22.7; the diagonalization `B = ∑ h_l u_l²`
in Step 1 of the proof of Lemma 22.18. -/

public section

namespace QL

open Matrix
open scoped MatrixOrder

/-- A subspace of dimension one is spanned by a nonzero vector. -/
theorem exists_eq_span_singleton {F V : Type} [Field F] [AddCommGroup V] [Module F V] {S : Submodule F V}
    (h : Module.finrank F S = 1) : ∃ y ≠ 0, S = .span F {y} := by
  obtain ⟨y, hy, h0⟩ := S.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at h)
  exact ⟨y, h0, eq_span_singleton_of_mem_of_finrank_eq_one h hy h0⟩

namespace Descent

/-! ## A form and a functional

The vector `axis P χ` is `P`-orthogonal to the kernel of `χ`, and `stretch P χ σ` agrees with `P` on that kernel and has
the value `σ` at the axis. -/

section Axis

variable {ι : Type}

theorem isSymm_sqf {F : Type} [Field F] (y : ι → F) : (sqf y).IsSymm := .ext fun i j => mul_comm (y j) (y i)

theorem map_sqf {F : Type} [Field F] (v : Place F) (y : ι → F) : (sqf y).map v = sqf (atPlace v y) := by
  ext; simp [vecMulVec_apply]

variable [Fintype ι]

theorem bil_sqf {F : Type} [Field F] (y x x' : ι → F) : x ⬝ᵥ sqf y *ᵥ x' = (y ⬝ᵥ x) * (y ⬝ᵥ x') := by
  rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
  simp

theorem posSemidef_sqf (y : ι → ℝ) : (sqf y).PosSemidef := by simpa using posSemidef_vecMulVec_self_star y

variable [DecidableEq ι]

section Field

variable {F F' : Type} [Field F] [Field F'] (f : F →+* F') (P : Matrix ι ι F) (χ ξ : ι → F)

theorem comp_axis : f ∘ axis P χ = axis (P.map f) (f ∘ χ) := by
  funext i
  simp [axis, Matrix.inv_map_ringHom, dotProduct, mulVec]

theorem map_axisVal : f (axisVal P χ) = axisVal (P.map f) (f ∘ χ) := by
  simp [axisVal, ← comp_axis, dotProduct, mulVec]

theorem map_stretch (σ : F) : (stretch P χ σ).map f = stretch (P.map f) (f ∘ χ) (f σ) := by
  ext i j
  simp [stretch, ← map_axisVal, vecMulVec_apply]

theorem comp_circ : f ∘ circ P χ ξ = circ (P.map f) (f ∘ χ) (f ∘ ξ) := by
  funext i
  simp [circ, ← comp_axis, dotProduct]

end Field

variable {P : Matrix ι ι ℝ} {χ : ι → ℝ}

theorem dual_pos (hP : P.PosDef) (hχ : χ ≠ 0) : 0 < χ ⬝ᵥ P⁻¹ *ᵥ χ := by
  simpa using hP.inv.dotProduct_mulVec_pos hχ

theorem dot_axis (hP : P.PosDef) (hχ : χ ≠ 0) : χ ⬝ᵥ axis P χ = 1 := by
  rw [axis, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (dual_pos hP hχ).ne']

theorem mulVec_axis (hP : P.PosDef) : P *ᵥ axis P χ = (χ ⬝ᵥ P⁻¹ *ᵥ χ)⁻¹ • χ := by
  rw [axis, mulVec_smul, mulVec_inv_cancel _ hP.isUnit_det]

theorem axisVal_eq (hP : P.PosDef) (hχ : χ ≠ 0) : axisVal P χ = (χ ⬝ᵥ P⁻¹ *ᵥ χ)⁻¹ := by
  rw [axisVal, mulVec_axis hP, dotProduct_smul, dotProduct_comm (axis P χ), dot_axis hP hχ, smul_eq_mul, mul_one]

@[sign] theorem axisVal_pos (hP : P.PosDef) (hχ : χ ≠ 0) : 0 < axisVal P χ :=
  axisVal_eq hP hχ ▸ inv_pos.2 (dual_pos hP hχ)

/-- `P(x, u) = P(u, u) χ(x)`; in particular `u` is orthogonal to the kernel of `χ`. -/
theorem dot_mulVec_axis (hP : P.PosDef) (hχ : χ ≠ 0) (x : ι → ℝ) :
    x ⬝ᵥ P *ᵥ axis P χ = axisVal P χ * (χ ⬝ᵥ x) := by
  rw [mulVec_axis hP, axisVal_eq hP hχ, dotProduct_smul, dotProduct_comm x, smul_eq_mul]

theorem quad_sub_axis (hP : P.PosDef) (hχ : χ ≠ 0) (x : ι → ℝ) :
    (x - (χ ⬝ᵥ x) • axis P χ) ⬝ᵥ P *ᵥ (x - (χ ⬝ᵥ x) • axis P χ) = x ⬝ᵥ P *ᵥ x - axisVal P χ * (χ ⬝ᵥ x) ^ 2 := by
  have right := dot_mulVec_axis hP hχ x
  have left : axis P χ ⬝ᵥ P *ᵥ x = _ := (hP.isSymm.bilin_comm ..).trans right
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    left, right, show axis P χ ⬝ᵥ P *ᵥ axis P χ = axisVal P χ from rfl]
  ring

/-- `P(u, u) χ(x)² ≤ P(x, x)`; so `P(u, u)` is the least value of `P` on the vectors with `χ(x) = 1`. -/
theorem axisVal_mul_le (hP : P.PosDef) (hχ : χ ≠ 0) (x : ι → ℝ) :
    axisVal P χ * (χ ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ P *ᵥ x := by
  have := hP.posSemidef.dotProduct_mulVec_nonneg (x - (χ ⬝ᵥ x) • axis P χ)
  rwa [star_trivial, quad_sub_axis hP hχ, sub_nonneg] at this

theorem circ_dot (ξ x : ι → ℝ) : circ P χ ξ ⬝ᵥ x = ξ ⬝ᵥ (x - (χ ⬝ᵥ x) • axis P χ) := by
  simp [circ, mul_comm]

theorem circ_add_smul (hP : P.PosDef) (hχ : χ ≠ 0) (ξ : ι → ℝ) (y : ℝ) : circ P χ (ξ + y • χ) = circ P χ ξ := by
  simp [circ, dot_axis hP hχ, add_smul]

theorem bil_stretch (σ : ℝ) (x y : ι → ℝ) :
    x ⬝ᵥ stretch P χ σ *ᵥ y = x ⬝ᵥ P *ᵥ y + (σ - axisVal P χ) * ((χ ⬝ᵥ x) * (χ ⬝ᵥ y)) := by
  rw [stretch, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, bil_sqf, smul_eq_mul]

theorem stretch_posDef (hP : P.PosDef) (hχ : χ ≠ 0) {σ : ℝ} (hσ : 0 < σ) : (stretch P χ σ).PosDef := by
  refine .of_dotProduct_mulVec_pos (hP.1.add ((posSemidef_sqf χ).1.smul (IsSelfAdjoint.all _))) fun x hx => ?_
  rw [star_trivial, bil_stretch]
  have h := axisVal_mul_le hP hχ x
  rcases eq_or_ne (χ ⬝ᵥ x) 0 with h0 | h0
  · simpa [h0] using hP.dotProduct_mulVec_pos hx
  · nlinarith [mul_pos hσ (mul_self_pos.2 h0)]

theorem le_stretch {σ : ℝ} (hσ : axisVal P χ ≤ σ) : P ≤ stretch P χ σ :=
  le_add_of_nonneg_right ((posSemidef_sqf χ).smul (sub_nonneg.2 hσ)).nonneg

/-- The value of `stretch P χ σ` at `x° = x - χ(x) u` is `P(x°, x°) = P(x, x) - P(u, u) χ(x)²`. -/
theorem quad_proj (hP : P.PosDef) (hχ : χ ≠ 0) (σ : ℝ) (x : ι → ℝ) :
    (x - (χ ⬝ᵥ x) • axis P χ) ⬝ᵥ stretch P χ σ *ᵥ (x - (χ ⬝ᵥ x) • axis P χ) =
      x ⬝ᵥ P *ᵥ x - axisVal P χ * (χ ⬝ᵥ x) ^ 2 := by
  rw [bil_stretch, quad_sub_axis hP hχ]
  simp [dot_axis hP hχ]

theorem stretch_mulVec_axis (hP : P.PosDef) (hχ : χ ≠ 0) (σ : ℝ) : stretch P χ σ *ᵥ axis P χ = σ • χ := by
  rw [stretch, add_mulVec, mulVec_axis hP, ← axisVal_eq hP hχ, smul_mulVec, vecMulVec_mulVec, dot_axis hP hχ]
  simp [sub_smul]

theorem circ_dot_axis (hP : P.PosDef) (hχ : χ ≠ 0) (ξ : ι → ℝ) : circ P χ ξ ⬝ᵥ axis P χ = 0 := by
  simp [circ, dot_axis hP hχ]

/-- `χ` and `ξ°` are orthogonal for the dual form. -/
theorem dot_inv_mulVec_circ (hP : P.PosDef) (hχ : χ ≠ 0) (ξ : ι → ℝ) : χ ⬝ᵥ P⁻¹ *ᵥ circ P χ ξ = 0 := by
  have := circ_dot_axis hP hχ ξ
  rw [axis, dotProduct_smul, smul_eq_mul, mul_eq_zero] at this
  exact (hP.inv.isSymm.bilin_comm ..).trans (this.resolve_left (inv_pos.2 (dual_pos hP hχ)).ne')

theorem stretch_inv_mulVec (hP : P.PosDef) (hχ : χ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (ξ : ι → ℝ) :
    (stretch P χ σ)⁻¹ *ᵥ ξ = ((ξ ⬝ᵥ axis P χ) / σ) • axis P χ + P⁻¹ *ᵥ circ P χ ξ := by
  have e : stretch P χ σ *ᵥ (((ξ ⬝ᵥ axis P χ) / σ) • axis P χ + P⁻¹ *ᵥ circ P χ ξ) = ξ := by
    rw [mulVec_add, mulVec_smul, stretch_mulVec_axis hP hχ, smul_smul, div_mul_cancel₀ _ hσ.ne', stretch, add_mulVec,
      smul_mulVec, vecMulVec_mulVec, dot_inv_mulVec_circ hP hχ, mulVec_inv_cancel _ hP.isUnit_det]
    simp [circ]
  conv_lhs => rw [← e, inv_mulVec_cancel _ (stretch_posDef hP hχ hσ).isUnit_det]

/-- The dual form: `Φ_σ⁻¹(ξ, ξ) = ξ(u)²/σ + P⁻¹(ξ°, ξ°)`. -/
theorem quad_stretch_inv (hP : P.PosDef) (hχ : χ ≠ 0) {σ : ℝ} (hσ : 0 < σ) (ξ : ι → ℝ) :
    ξ ⬝ᵥ (stretch P χ σ)⁻¹ *ᵥ ξ = (ξ ⬝ᵥ axis P χ) ^ 2 / σ + circ P χ ξ ⬝ᵥ P⁻¹ *ᵥ circ P χ ξ := by
  rw [stretch_inv_mulVec hP hχ hσ, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have e : circ P χ ξ ⬝ᵥ P⁻¹ *ᵥ circ P χ ξ = ξ ⬝ᵥ P⁻¹ *ᵥ circ P χ ξ := by
    nth_rw 1 [circ]
    rw [sub_dotProduct, smul_dotProduct, dot_inv_mulVec_circ hP hχ, smul_zero, sub_zero]
  rw [e]
  ring

theorem trace_stretch_inv_sq (hP : P.PosDef) (hχ : χ ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    ((stretch P χ σ)⁻¹ * sqf χ).trace = σ⁻¹ := by
  have := quad_stretch_inv hP hχ hσ χ
  rw [dot_axis hP hχ, show circ P χ χ = 0 by simp [circ, dot_axis hP hχ]] at this
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm, this]
  simp

/-- `Tr(Φ_σ⁻¹ H) ≤ Tr(P⁻¹ K) + c/σ` if `H ≤ K + c χ²` and `Φ_σ ≥ P`. -/
theorem trace_stretch_inv_mul_le (hP : P.PosDef) (hχ : χ ≠ 0) {σ c : ℝ} (σ_pos : 0 < σ) (le : P ≤ stretch P χ σ)
    {H K : Matrix ι ι ℝ} (hK : K.PosSemidef) (hH : H ≤ K + c • sqf χ) :
    ((stretch P χ σ)⁻¹ * H).trace ≤ (P⁻¹ * K).trace + c / σ :=
  calc ((stretch P χ σ)⁻¹ * H).trace ≤ ((stretch P χ σ)⁻¹ * (K + c • sqf χ)).trace :=
        Matrix.trace_inv_mul_mono (stretch_posDef hP hχ σ_pos) hH
    _ = ((stretch P χ σ)⁻¹ * K).trace + c / σ := by
        rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_stretch_inv_sq hP hχ σ_pos, smul_eq_mul,
          div_eq_mul_inv]
    _ ≤ (P⁻¹ * K).trace + c / σ := add_le_add_left (Matrix.trace_inv_mul_anti hP hK le) _

theorem det_stretch (hP : P.PosDef) (hχ : χ ≠ 0) (σ : ℝ) :
    (stretch P χ σ).det = P.det * (σ / axisVal P χ) := by
  have dual : quad P⁻¹ χ = (axisVal P χ)⁻¹ := by rw [axisVal_eq hP hχ, inv_inv, quad_apply]
  rw [stretch, det_add_smul_vecMulVec hP.isUnit_det, dual]
  field

end Axis

/-! ## Diagonalization of a positive semidefinite form by symmetric elimination -/

variable {ι F : Type} [Field F] [Fintype ι] {B : Matrix ι ι F} {v : F →+* ℝ} {l : List ι}

theorem row_eq_zero (h : (B.map v).PosSemidef) {a : ι} (h0 : B a a = 0) : B a = 0 := by
  classical
  have column : B.map v *ᵥ Pi.single a 1 = 0 := h.dotProduct_mulVec_zero_iff.1 (by simp [h0])
  funext b
  have := congrFun column b
  rw [mulVec_single_one, col_apply, ← show (B.map v)ᵀ = B.map v from h.1] at this
  simpa using this

theorem posSemidef_elim (h : (B.map v).PosSemidef) (a : ι) : ((elim B a).map v).PosSemidef := by
  classical
  have e : (elim B a).map v = B.map v - (v (B a a))⁻¹ • sqf (B.map v a) := by
    ext i j
    simp [elim, vecMulVec_apply]
  rw [e]
  refine .of_dotProduct_mulVec_nonneg (h.1.sub ((posSemidef_sqf _).1.smul (IsSelfAdjoint.all _))) fun x => ?_
  have schwarz : (B.map v a ⬝ᵥ x) ^ 2 ≤ v (B a a) * (x ⬝ᵥ B.map v *ᵥ x) := by
    simpa [bilin_apply, quad_apply] using! bilin_sq_le h (Pi.single a 1) x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, bil_sqf, smul_eq_mul, sub_nonneg, ← sq]
  exact inv_mul_le_of_le_mul₀ h.diag_nonneg (Matrix.PosSemidef.quad_nonneg h x) schwarz

theorem posSemidef_elimStage (h : (B.map v).PosSemidef) (l : List ι) (j : ℕ) :
    ((elimStage l B j).map v).PosSemidef := by
  rw [elimStage]
  induction l.take j generalizing B with
  | nil => exact h
  | cons a l ih => exact ih (posSemidef_elim h a)

theorem diagCoef_pos (h : (B.map v).PosSemidef) (j : Fin l.length) : 0 < v (diagCoef l B j) := by
  rw [diagCoef]
  split_ifs with h0
  · simp
  · rw [map_inv₀, inv_pos]
    exact lt_of_le_of_ne (by simpa [diagFun] using (posSemidef_elimStage h l j).diag_nonneg (i := l[j]))
      ((map_ne_zero v).2 h0).symm

private theorem sum_diag_aux (h : (B.map v).PosSemidef) (hl : ∀ a, a ∉ l → B a = 0) :
    ∑ j, diagCoef l B j • sqf (diagFun l B j) = B := by
  induction l generalizing B with
  | nil => ext a b; simp [show B a = 0 from hl a (by simp)]
  | cons a l ih =>
    have hs (i j) : B i j = B j i := v.injective (by simpa using congrFun (congrFun h.1 j) i)
    have rest := ih (posSemidef_elim h a) fun b hb => by
      funext c
      rcases eq_or_ne b a with rfl | hba
      · rcases eq_or_ne (B b b) 0 with h0 | h0
        · simp [elim, row_eq_zero h h0]
        · simp [elim, vecMulVec_apply, h0]
      · have := hl b (by simp [hb, hba])
        simp [elim, vecMulVec_apply, hs a b, this]
    have first : diagCoef (a :: l) B 0 • sqf (diagFun (a :: l) B 0) = (B a a)⁻¹ • sqf (B a) := by
      rcases eq_or_ne (B a a) 0 with h0 | h0
      · simp [diagFun, elimStage, row_eq_zero h h0]
      · simp [diagCoef, diagFun, elimStage, h0]
    refine (Fin.sum_univ_succ _).trans ?_
    rw [first]
    exact (congrArg _ rest).trans (by simp [elim])

/-- `B = ∑ h_l u_l²`. -/
theorem sum_diag (h : (B.map v).PosSemidef) (hl : ∀ a, a ∈ l) : ∑ j, diagCoef l B j • sqf (diagFun l B j) = B :=
  sum_diag_aux h fun a ha => absurd (hl a) ha

end Descent

end QL
