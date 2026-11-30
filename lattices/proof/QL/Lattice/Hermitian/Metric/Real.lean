/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Metric.Basic
public import QLStatement.Base.Number.Products
import QL.LinAlg.Positive.Factor
import QL.NumberField.Place.Mean

/-! # Metrics at real places; metrics that are defined over the field (P01 Definition 15.4) -/

public section

namespace QL

open NumberField Matrix
open scoped Kronecker

variable {E : Type} [Field E] {ι κ : Type}

theorem TotPos.isSymm [NumberField E] [IsTotallyReal E] {G : Matrix ι ι E} (h : TotPos G) : G.IsSymm :=
  IsSymm.ext fun i j => (Classical.arbitrary (Place E)).injective ((h _).isSymm.apply i j)

theorem TotPos.isUnit_det [Fintype ι] [NumberField E] [IsTotallyReal E] [DecidableEq ι] {G : Matrix ι ι E}
    (h : TotPos G) : IsUnit G.det := by
  have := (h (Classical.arbitrary _)).det_pos.ne'
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero] at this
  exact this.isUnit

namespace Metric

theorem Over.totPos {h : Metric E ι} {G : Matrix ι ι E} (hG : h.Over G) : TotPos G := fun v => hG v ▸ h.posDef v

variable [Fintype ι] [Fintype κ] (h : Metric E ι) (v : Place E)

theorem gram_pullBack_real (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) :
    (h.pullBack A hA).gram v = (A.map v)ᵀ * h.gram v * A.map v := rfl

theorem bilinearAt_comm (x y : ι → E) : h.bilinearAt v x y = h.bilinearAt v y x := h.star_form v ..

theorem bilinearAt_real (x y : ι → E) : h.bilinearAt v x y = atPlace v x ⬝ᵥ h.gram v *ᵥ atPlace v y :=
  h.bilinearAt_comm v x y

theorem form_real (x y : ι → ℝ) : h.form v x y = x ⬝ᵥ h.gram v *ᵥ y := (h.star_form v y x).symm

theorem squaredNormOver_real (x : ι → ℝ) : h.squaredNormOver v x = x ⬝ᵥ h.gram v *ᵥ x := rfl

theorem squaredNormAt_eq_bilinearAt (x : ι → E) : h.squaredNormAt v x = h.bilinearAt v x x := rfl

theorem gramDeterminant_real [DecidableEq κ] (e : κ → ι → E) : h.gramDeterminant v e = (h.gramOf v e).det := rfl

theorem squaredNormAt_real (x : ι → E) : h.squaredNormAt v x = atPlace v x ⬝ᵥ h.gram v *ᵥ atPlace v x := rfl

theorem normOver_real (x : ι → ℝ) : h.normOver v x = √(x ⬝ᵥ h.gram v *ᵥ x) := rfl

theorem gram_dualMetric_real [DecidableEq ι] : h.dualMetric.gram v = (h.gram v)⁻¹ := (h.posDef v).inv.isHermitian.eq

variable {h} {G : Matrix ι ι E} (hG : h.Over G)
include hG

theorem Over.pullBack (A : Matrix ι κ E) (hA : Function.Injective A.mulVec) : (h.pullBack A hA).Over (Aᵀ * G * A) :=
  fun v => by simp only [gram_pullBack_real, hG v, Matrix.map_mul, transpose_map]

theorem Over.bilinearAt_eq (x y : ι → E) : h.bilinearAt v x y = v (x ⬝ᵥ G *ᵥ y) :=
  by rw [bilinearAt_real, hG v, map_form]

theorem Over.squaredNormAt_eq (x : ι → E) : h.squaredNormAt v x = v (x ⬝ᵥ G *ᵥ x) := hG.bilinearAt_eq v x x

theorem Over.kron {h' : Metric E κ} {G' : Matrix κ κ E} (hG' : h'.Over G') : (h.kron h').Over (G ⊗ₖ G') :=
  fun v => by ext; simp [Metric.kron, hG v, hG' v]

variable [DecidableEq ι] [DecidableEq κ]

theorem Over.dualMetric : h.dualMetric.Over G⁻¹ := fun v => by rw [gram_dualMetric_real, hG v, Matrix.inv_map_ringHom]

theorem Over.pushForward (B : Matrix κ ι E) (hB : Function.Surjective B.mulVec) :
    (h.pushForward B hB).Over (B * G⁻¹ * Bᵀ)⁻¹ := (hG.dualMetric.pullBack Bᵀ _).dualMetric

end Metric

end QL
