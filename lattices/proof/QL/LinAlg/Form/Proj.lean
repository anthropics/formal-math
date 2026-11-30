/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Residual

/-! # The orthogonal projection for an anisotropic form -/

public section

namespace QL

open Submodule
open LinearMap (BilinForm)
open LinearMap.BilinForm (proj)

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {B : BilinForm K V}
  {B' : BilinForm K V'} {φ : V →ₗ[K] V'} {X : Submodule K V} {u w x z : V}

theorem proj_mem (B : BilinForm K V) (X : Submodule K V) (w : V) : B.proj X w ∈ X := by
  unfold proj
  split
  exacts [projection_apply_mem .., X.zero_mem]

variable [FiniteDimensional K V]

namespace IsAnisotropic

variable (hB : IsAnisotropic B)
include hB

theorem isCompl (X : Submodule K V) : IsCompl X (B.orthogonal X) :=
  (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint fun x y h => (hB.symm y x).trans h).2
    (disjoint_def.2 fun x hx hx' => hB.eq_zero _ (hx' x hx))

theorem sub_proj_mem (w : V) : w - B.proj X w ∈ B.orthogonal X := by
  have h := hB.isCompl X
  rw [proj, dite_eq_left h, projection_eq_self_sub_projection h.symm, sub_sub_cancel]
  exact projection_apply_mem h.symm w

theorem isResidual_sub_proj (X : Submodule K V) (w : V) : IsResidual B X w (w - B.proj X w) :=
  ⟨by simpa using proj_mem .., hB.sub_proj_mem w⟩

theorem form_proj (hx : x ∈ X) (w : V) : B (B.proj X w) x = B w x := by
  have orth : B x (w - B.proj X w) = 0 := hB.sub_proj_mem w x hx
  rw [hB.symm _ x, hB.symm _ x, eq_comm, ← sub_eq_zero, ← map_sub, orth]

/-- The projection is the only vector of `X` with the inner products of `w`. -/
theorem proj_eq_iff : B.proj X w = z ↔ z ∈ X ∧ ∀ x ∈ X, B z x = B w x := by
  refine ⟨fun e => e ▸ ⟨proj_mem .., fun x hx => hB.form_proj hx w⟩, fun ⟨hz, h⟩ => sub_right_injective (b := w) ?_⟩
  exact (hB.isResidual_sub_proj X w).unique hB
    ⟨by simpa, fun x hx => by rw [map_sub, hB.symm x, hB.symm x, h x hx, sub_self]⟩

theorem proj_of_mem (hw : w ∈ X) : B.proj X w = w := hB.proj_eq_iff.2 ⟨hw, fun _ _ => rfl⟩

theorem isProj_proj (X : Submodule K V) : LinearMap.IsProj X (B.proj X) := ⟨proj_mem B X, fun _ => hB.proj_of_mem⟩

theorem proj_symm (u w : V) : B (B.proj X u) w = B u (B.proj X w) := by
  rw [hB.symm, ← hB.form_proj (proj_mem B X u), hB.symm, hB.form_proj (proj_mem ..)]

theorem proj_orthogonal (w : V) : B.proj (B.orthogonal X) w = w - B.proj X w :=
  hB.proj_eq_iff.2 ⟨hB.sub_proj_mem w, fun x hx => by
    rw [LinearMap.BilinForm.sub_left, show B (B.proj X w) x = 0 from hx _ (proj_mem ..), sub_zero]⟩

end IsAnisotropic

/-- A map that preserves the forms, also into a space over a larger field, maps projections to projections. -/
theorem IsFormMap.map_proj_span {K' V' : Type*} [Field K'] [AddCommGroup V'] [Module K' V'] {σ : K →+* K'}
    {B' : BilinForm K' V'} {φ : V →ₛₗ[σ] V'} [FiniteDimensional K' V'] (form : IsFormMap B B' φ)
    (hB : IsAnisotropic B) (hB' : IsAnisotropic B') (s : Set V) (w : V) :
    B'.proj (span K' (φ '' s)) (φ w) = φ (B.proj (span K s) w) :=
  sub_right_injective (b := φ w) <| ((hB'.isResidual_sub_proj ..).unique hB'
    ((hB.isResidual_sub_proj ..).map fun x y zero => by rw [form, zero, map_zero])).trans (map_sub ..)

end QL
