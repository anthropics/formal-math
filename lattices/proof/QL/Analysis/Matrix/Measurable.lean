/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable
public import QLStatement.Base.Math.RealMatrix
public import Mathlib.Analysis.Matrix.Order

/-! # Measurability of the operations on real matrices -/

public section

namespace Matrix

open scoped MatrixOrder Norms.L2Operator

variable {α ι κ ρ ι' κ' : Type*} [MeasurableSpace α]

instance {m n : Type*} [Countable m] [Countable n] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) := inferInstanceAs (MeasurableSingletonClass (m → n → α))

instance : MeasurableAdd₂ (Matrix ι κ ℝ) := inferInstanceAs (MeasurableAdd₂ (ι → κ → ℝ))

instance : MeasurableSub₂ (Matrix ι κ ℝ) := inferInstanceAs (MeasurableSub₂ (ι → κ → ℝ))

instance : MeasurableSMul₂ ℝ (Matrix ι κ ℝ) :=
  ⟨.of_eval_matrix _ fun _ _ => measurable_fst.mul measurable_snd.eval_matrix⟩

@[fun_prop] theorem _root_.Measurable.matrix_mul [Fintype κ] {f : α → Matrix ι κ ℝ} {g : α → Matrix κ ρ ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun a => f a * g a :=
  .of_eval_matrix _ fun i j => by simp only [mul_apply]; fun_prop

@[fun_prop] theorem measurable_transpose {f : α → Matrix ι κ ℝ} (hf : Measurable f) : Measurable fun a => (f a)ᵀ :=
  .of_eval_matrix _ fun _ _ => hf.eval_matrix

@[fun_prop] theorem measurable_submatrix {f : α → Matrix ι κ ℝ} (hf : Measurable f) (e : ι' → ι) (e' : κ' → κ) :
    Measurable fun a => (f a).submatrix e e' := .of_eval_matrix _ fun _ _ => hf.eval_matrix

@[fun_prop] theorem measurable_mulVec [Fintype κ] {f : α → Matrix ι κ ℝ} {v : α → κ → ℝ} (hf : Measurable f)
    (hv : Measurable v) : Measurable fun a => f a *ᵥ v a :=
  .of_eval fun i => by simp only [mulVec, dotProduct]; fun_prop

@[fun_prop] theorem measurable_fromBlocks {f₁ : α → Matrix ι κ ℝ} {f₂ : α → Matrix ι κ' ℝ} {f₃ : α → Matrix ι' κ ℝ}
    {f₄ : α → Matrix ι' κ' ℝ} (h₁ : Measurable f₁) (h₂ : Measurable f₂) (h₃ : Measurable f₃) (h₄ : Measurable f₄) :
    Measurable fun a => fromBlocks (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  .of_eval_matrix _ fun i j => by rcases i with i | i <;> rcases j with j | j <;> simp <;> fun_prop

@[fun_prop] theorem measurable_fromCols {f₁ : α → Matrix ι κ ℝ} {f₂ : α → Matrix ι κ' ℝ} (h₁ : Measurable f₁)
    (h₂ : Measurable f₂) : Measurable fun a => fromCols (f₁ a) (f₂ a) :=
  .of_eval_matrix _ fun i j => by rcases j with j | j <;> simp <;> fun_prop

@[fun_prop] theorem measurable_fromRows {f₁ : α → Matrix ι κ ℝ} {f₂ : α → Matrix ι' κ ℝ} (h₁ : Measurable f₁)
    (h₂ : Measurable f₂) : Measurable fun a => fromRows (f₁ a) (f₂ a) :=
  .of_eval_matrix _ fun i j => by rcases i with i | i <;> simp <;> fun_prop

section
variable {f : α → Matrix (ι ⊕ κ) (ι' ⊕ κ') ℝ} (hf : Measurable f)
include hf

@[fun_prop] theorem measurable_toBlocks₁₁ : Measurable fun a => (f a).toBlocks₁₁ := measurable_submatrix hf _ _
@[fun_prop] theorem measurable_toBlocks₁₂ : Measurable fun a => (f a).toBlocks₁₂ := measurable_submatrix hf _ _
@[fun_prop] theorem measurable_toBlocks₂₁ : Measurable fun a => (f a).toBlocks₂₁ := measurable_submatrix hf _ _
@[fun_prop] theorem measurable_toBlocks₂₂ : Measurable fun a => (f a).toBlocks₂₂ := measurable_submatrix hf _ _

end

variable [Fintype ι] [Fintype κ]

@[fun_prop] theorem measurable_frob {f : α → Matrix ι κ ℝ} (hf : Measurable f) : Measurable fun a => frob (f a) :=
  QL.continuous_matVec.norm.measurable.comp hf

@[fun_prop] theorem measurable_l2_opNorm [DecidableEq κ] {f : α → Matrix ι κ ℝ} (hf : Measurable f) :
    Measurable fun a => ‖f a‖ := continuous_norm.measurable.comp hf

variable {f g : α → Matrix ι ι ℝ}

@[fun_prop] theorem measurable_det [DecidableEq ι] (hf : Measurable f) : Measurable fun a => (f a).det :=
  (continuous_id.matrix_det (A := id)).measurable.comp hf

@[fun_prop] theorem _root_.Measurable.matrix_inv [DecidableEq ι] (hf : Measurable f) : Measurable fun a => (f a)⁻¹ := by
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (measurable_det hf).inv.smul ((continuous_id.matrix_adjugate (A := id)).measurable.comp hf)

@[fun_prop] theorem _root_.Measurable.matrix_sqrt [DecidableEq ι] (hf : Measurable f) :
    Measurable fun a => CFC.sqrt (f a) :=
  CFC.measurable_sqrt.comp hf

theorem measurableSet_posSemidef (hf : Measurable f) : MeasurableSet {a | (f a).PosSemidef} :=
  hf posSemidef_is_closed.measurableSet

theorem measurableSet_loewner (hf : Measurable f) (hg : Measurable g) : MeasurableSet {a | f a ≤ g a} :=
  measurableSet_posSemidef (f := fun a => g a - f a) (by fun_prop)

theorem measurableSet_posDef (hf : Measurable f) : MeasurableSet {a | (f a).PosDef} := by
  classical
  have split : {a | (f a).PosDef} = {a | (f a).PosSemidef} ∩ {a | (f a).det = 0}ᶜ :=
    Set.ext fun a => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [split]
  exact (measurableSet_posSemidef hf).inter (measurableSet_eq_fun (by fun_prop) measurable_const).compl

end Matrix
