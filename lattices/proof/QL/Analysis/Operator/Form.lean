/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Operator
import QL.LinAlg.Form.Values
public import QL.Tactic.Small

/-! # The forms of an operator; symmetric operators -/

public section

namespace QL.Operator

open Set Filter Topology InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B Y : Op V} {c : ℝ}

theorem qf_eq (A : Op V) (x : V) : qf A x = ⟪x, A x⟫_ℝ := rfl

theorem isSymm_form : (form A).IsSymm ↔ A.IsSymmetric :=
  ⟨fun h x y => (real_inner_comm ..).trans (h.eq y x), fun h => ⟨fun x y => (real_inner_comm ..).trans (h y x)⟩⟩

/-- `form · x y` as a continuous linear functional (for integrals, sums, limits and derivatives of operators). -/
@[expose] noncomputable def formL (x y : V) : Op V →L[ℝ] ℝ := innerSL ℝ x ∘L ContinuousLinearMap.apply ℝ V y

@[simp] theorem formL_apply (x y : V) (A : Op V) : formL x y A = ⟪x, A y⟫_ℝ := rfl

/-! ## Quadratic forms -/

@[simp] theorem qf_add (A B : Op V) (x : V) : qf (A + B) x = qf A x + qf B x := map_add (formL x x) ..

@[simp] theorem qf_sub (A B : Op V) (x : V) : qf (A - B) x = qf A x - qf B x := map_sub (formL x x) ..

@[simp] theorem qf_smul (c : ℝ) (A : Op V) (x : V) : qf (c • A) x = c * qf A x := map_smul (formL x x) ..

@[simp] theorem qf_zero (x : V) : qf 0 x = 0 := map_zero (formL x x)

@[simp] theorem qf_one (x : V) : qf 1 x = ‖x‖ ^ 2 := by simp [qf_eq]

@[simp] theorem qf_zero_right (A : Op V) : qf A 0 = 0 := map_zero _

@[simp] theorem qf_neg_right (A : Op V) (x : V) : qf A (-x) = qf A x := (form A).self_neg x

theorem qf_smul_right (A : Op V) (c : ℝ) (x : V) : qf A (c • x) = c ^ 2 * qf A x := (form A).self_smul x c

@[simp] theorem qf_rankOne (w x : V) : qf (rankOne ℝ w w) x = ⟪w, x⟫_ℝ ^ 2 := by
  simp [qf_eq, inner_smul_right, real_inner_comm, sq]

theorem qf_add_right (hA : A.IsSymmetric) (x y : V) : qf A (x + y) = qf A x + 2 * ⟪x, A y⟫_ℝ + qf A y :=
  LinearMap.BilinForm.self_add ((isSymm_form.2 hA).eq y x)

theorem abs_qf_le (A : Op V) (x : V) : |qf A x| ≤ ‖A‖ * ‖x‖ ^ 2 :=
  calc |qf A x| ≤ ‖x‖ * ‖A x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := by gcongr; exact A.le_opNorm x
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

@[fun_prop] theorem continuous_qf {α : Type*} [TopologicalSpace α] {f : α → Op V} {g : α → V} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun a => qf (f a) (g a) :=
  hg.inner (hf.clm_apply hg)

theorem ext_qf (hA : A.IsSymmetric) (hB : B.IsSymmetric) (h : ∀ x, qf A x = qf B x) : A = B := by
  have form_zero (x) : ⟪(A - B) x, x⟫_ℝ = 0 := by rw [real_inner_comm, ← qf_eq, qf_sub, h, sub_self]
  exact ContinuousLinearMap.coe_injective (sub_eq_zero.1 ((hA.sub hB).inner_map_self_eq_zero.1 form_zero))

/-! ## Symmetric operators -/

theorem smul_symm (hA : A.IsSymmetric) (c : ℝ) : (c • A).IsSymmetric := hA.smul (conj_trivial c)

theorem smul_one_symm (c : ℝ) : (c • (1 : Op V)).IsSymmetric := smul_symm .id c

theorem isClosed_symm : IsClosed {A : Op V | A.IsSymmetric} := by
  simp only [LinearMap.IsSymmetric, ContinuousLinearMap.coe_coe, ofPred_forall]
  exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)

/-! ## Trace and conjugation -/

variable [FiniteDimensional ℝ V] {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

theorem tr_eq (A : Op V) : tr A = LinearMap.trace ℝ V A := rfl

theorem conj_apply (P : V' →L[ℝ] V) (A : Op V) : conj P A = P.adjoint ∘L A ∘L P := rfl

theorem conj_adjoint (P : V →L[ℝ] V') (A : Op V) : conj P.adjoint A = P ∘L A ∘L P.adjoint := by
  rw [conj_apply, ContinuousLinearMap.adjoint_adjoint]

theorem conj_of_symm (hY : Y.IsSymmetric) (A : Op V) : conj Y A = Y * A * Y := by
  rw [conj_apply, hY.clm_adjoint_eq]
  rfl

theorem conj_comp {V'' : Type} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
    (P : V' →L[ℝ] V) (Q : V'' →L[ℝ] V') (A : Op V) : conj (P ∘L Q) A = conj Q (conj P A) := by
  simp only [conj_apply, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

@[simp] theorem conj_one (A : Op V) : conj (1 : Op V) A = A := conj_of_symm .id A

theorem form_conj (P : V' →L[ℝ] V) (A : Op V) (x y : V') : form (conj P A) x y = form A (P x) (P y) :=
  P.adjoint_inner_right ..

@[simp] theorem qf_conj (P : V' →L[ℝ] V) (A : Op V) (x : V') : qf (conj P A) x = qf A (P x) := form_conj ..

theorem conj_symm (P : V' →L[ℝ] V) (hA : A.IsSymmetric) : (conj P A).IsSymmetric :=
  isSymm_form.1 ⟨fun x y => by simpa only [form_conj] using (isSymm_form.2 hA).eq (P x) (P y)⟩

end QL.Operator
