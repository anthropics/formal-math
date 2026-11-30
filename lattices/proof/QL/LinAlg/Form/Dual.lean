/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Proj
import QL.LinAlg.Matrix.Inverse

/-! # Dual families and coordinates, for a family whose Gram matrix is invertible -/

public section

namespace LinearMap.BilinForm

open QL Matrix Submodule

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  {B : LinearMap.BilinForm K V} {e : ι → V} {x : V}

theorem dualFamily_eq_comb (B : LinearMap.BilinForm K V) (e : ι → V) : B.dualFamily e = (gramOn B e)⁻¹.comb e := rfl

theorem dualFamily_mem (B : LinearMap.BilinForm K V) (e : ι → V) (l) : B.dualFamily e l ∈ span K (Set.range e) :=
  comb_mem_span _ e l

theorem coords_apply (l) : B.coords e x l = B (B.dualFamily e l) x := by
  simp [coords, dualFamily, mulVec, dotProduct]

theorem dualFamily_bilin {κ : Type*} [Fintype κ] (G : Matrix κ κ K) (v : ι → κ → K) :
    G.bilin.dualFamily v = ((gramQ G (of v))⁻¹ * of v).row := comb_row _ (of v)

theorem coords_bilin {κ : Type*} [Fintype κ] (G : Matrix κ κ K) (v : ι → κ → K) (x) :
    G.bilin.coords v x = ((gramQ G (of v))⁻¹ * of v * G) *ᵥ x := by
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← dualCoords_bilin]
  rfl

/-- A family that has a dual family is independent. -/
theorem linearIndependent_of_dual {w : ι → V} (h : ∀ i j, B (e i) (w j) = if i = j then 1 else 0) :
    LinearIndependent K e :=
  Fintype.linearIndependent_iff.2 fun c hc j => by simpa [h] using congrArg (B · (w j)) hc

/-- The expansion along a family that has a dual family. -/
theorem eq_sum_of_dual {w : ι → V} (h : ∀ i j, B (e i) (w j) = if i = j then 1 else 0)
    (hx : x ∈ span K (Set.range e)) : x = ∑ j, B x (w j) • e j := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
  simp [h]

variable (unit : IsUnit (gramOn B e).det)
include unit

theorem coords_sum (c : ι → K) : B.coords e (∑ i, c i • e i) = c := by
  rw [coords, ← gramOn_mulVec, inv_mulVec_cancel _ unit]

theorem sum_coords (hx : x ∈ span K (Set.range e)) : ∑ i, B.coords e x i • e i = x := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun K).1 hx
  rw [coords_sum unit]

/-- `x` and the vector with its coordinates have the same products with the family. -/
theorem dualCoords_sum_coords (x : V) : dualCoords B e (∑ i, B.coords e x i • e i) = dualCoords B e x := by
  rw [← gramOn_mulVec, coords, mulVec_inv_cancel _ unit]

theorem isResidual_sub_sum_coords (x : V) : IsResidual B (span K (Set.range e)) x (x - ∑ i, B.coords e x i • e i) :=
  .of_span (sub_sub_cancel x _ ▸ sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
    (Set.forall_mem_range.2 fun j =>
      (map_sub ..).trans (sub_eq_zero.2 (congrFun (dualCoords_sum_coords unit x) j).symm))

omit unit in
/-- The coordinates give the projection. -/
theorem _root_.QL.IsAnisotropic.sum_coords [FiniteDimensional K V] (hB : IsAnisotropic B)
    (he : LinearIndependent K e) (x : V) : ∑ i, B.coords e x i • e i = B.proj (span K (Set.range e)) x :=
  sub_right_injective ((isResidual_sub_sum_coords (hB.isUnit_gramOn he) x).unique hB
    (hB.isResidual_sub_proj _ x))

theorem apply_dualFamily (l i) : B (B.dualFamily e l) (e i) = if l = i then 1 else 0 := by
  rw [← one_apply, ← nonsing_inv_mul _ unit]
  simp [dualFamily, mul_apply]

theorem linearIndependent_dualFamily : LinearIndependent K (B.dualFamily e) :=
  linearIndependent_of_dual (apply_dualFamily unit)

theorem span_dualFamily : span K (Set.range (B.dualFamily e)) = span K (Set.range e) :=
  span_comb_of_isUnit (isUnit_nonsing_inv_det _ unit) e

/-- A vector of the span has the coordinates `B x (e j)` in the dual family. -/
theorem sum_smul_dualFamily (hx : x ∈ span K (Set.range e)) : ∑ j, B x (e j) • B.dualFamily e j = x :=
  (eq_sum_of_dual (apply_dualFamily unit) ((span_dualFamily unit).ge hx)).symm

omit unit in
/-- A map that preserves the forms maps dual families to dual families. -/
theorem _root_.QL.IsFormMap.map_dualFamily {K' V' : Type*} [Field K'] [AddCommGroup V'] [Module K' V'] {σ : K →+* K'}
    {B' : LinearMap.BilinForm K' V'} {φ : V →ₛₗ[σ] V'} (form : IsFormMap B B' φ) (l) :
    φ (B.dualFamily e l) = B'.dualFamily (fun i => φ (e i)) l := by
  simp only [dualFamily, form.gramOn_eq, inv_map_ringHom, map_sum, map_smulₛₗ, map_apply]

variable (symm : ∀ x y, B x y = B y x)
include symm

theorem gramOn_dualFamily : gramOn B (B.dualFamily e) = (gramOn B e)⁻¹ := by
  ext j l
  rw [gramOn_apply, symm, ← coords_apply, dualFamily, coords_sum unit]

theorem dualFamily_dualFamily : B.dualFamily (B.dualFamily e) = e := by
  rw [dualFamily_eq_comb, gramOn_dualFamily unit symm, dualFamily_eq_comb,
    inv_comb_comb (isUnit_nonsing_inv_det _ unit)]

end LinearMap.BilinForm
