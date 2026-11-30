/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Saturated
public import Mathlib.LinearAlgebra.Quotient.Basic
import QL.LinAlg.Span.Image

/-! # Saturated submodules and the saturation, for any ring `R` and scalars `K` -/

public section

namespace QL

open Submodule

variable {R K E : Type} [Semiring R] [Ring K] [AddCommGroup E] [Module R E] [Module K E] {L M N : Submodule R E} {x : E}

theorem IsSaturated.trans (h : IsSaturated N M K) (h' : IsSaturated M L K) : IsSaturated N L K :=
  ⟨h.le.trans h'.le, fun x hx hs => h.mem x (h'.mem x hx (span_mono h.le hs)) hs⟩

theorem IsSaturated.inf_left (h : IsSaturated M L K) (le : N ≤ L) : IsSaturated (N ⊓ M) N K :=
  ⟨inf_le_left, fun x hx hx' => ⟨hx, h.mem x (le hx) (span_mono inf_le_right hx')⟩⟩

theorem IsSaturated.of_le (h : IsSaturated N L K) (h₁ : N ≤ M) (h₂ : M ≤ L) : IsSaturated N M K :=
  ⟨h₁, fun x hx => h.mem x (h₂ hx)⟩

/-- The image of a projection of `L` is saturated. -/
theorem isSaturated_of_proj {p : E →ₗ[K] E} (le : M ≤ L) (maps : ∀ x ∈ L, p x ∈ M) (fixes : ∀ x ∈ M, p x = x) :
    IsSaturated M L K :=
  ⟨le, fun x hx mem => (show p x = x from LinearMap.eqOn_span (g := .id) fixes mem) ▸ maps x hx⟩

namespace Sat

@[ext] theorem ext {a b : Sat L K} (h : a.1 = b.1) : a = b := Subtype.ext h

theorem span_le (a : Sat L K) : a.span ≤ linearSpan L K := span_mono a.2.le

variable [SMul R K] [IsScalarTower R K E] {a b : Sat L K}

theorem le_iff : a ≤ b ↔ a.1 ≤ b.1 := Iff.rfl

theorem lt_iff : a < b ↔ a.1 < b.1 := Iff.rfl

@[simp] theorem coe_top : (⊤ : Sat L K).1 = L := rfl
@[simp] theorem coe_bot : (⊥ : Sat L K).1 = ⊥ := rfl
@[simp] theorem coe_inf (a b : Sat L K) : (a ⊓ b).1 = a.1 ⊓ b.1 := rfl

theorem sup_eq (a b : Sat L K) : a ⊔ b = satOf L (a.1 ⊔ b.1) K := rfl

protected theorem eq_bot_iff : a = ⊥ ↔ a.1 = ⊥ := Subtype.ext_iff

protected theorem eq_top_iff : a = ⊤ ↔ a.1 = L := Subtype.ext_iff

theorem isSaturated_of_le (hab : a ≤ b) : IsSaturated a.1 b.1 K := a.2.of_le hab b.2.le

theorem span_le_span : a.span ≤ b.span ↔ a ≤ b :=
  ⟨fun h x hx => b.2.mem x (a.2.le hx) (h (subset_span hx)), fun h => span_mono h⟩

theorem eq_of_span_eq (h : a.span = b.span) : a = b := le_antisymm (span_le_span.1 h.le) (span_le_span.1 h.ge)

end Sat

variable [SMul R K] [IsScalarTower R K E]

theorem mem_satOf : x ∈ (satOf L M K).1 ↔ x ∈ L ∧ x ∈ linearSpan M K := Iff.rfl

theorem linearSpan_satOf (h : M ≤ L) : linearSpan (satOf L M K).1 K = linearSpan M K :=
  le_antisymm (span_le.2 fun _ hy => hy.2) (span_mono (le_satOf h))

theorem IsSaturated.satOf_eq (h : IsSaturated M L K) : (satOf L M K).1 = M :=
  le_antisymm (satOf_le (W := ⟨M, h⟩) le_rfl) (le_satOf h.le)

theorem Sat.satOf_coe (a : Sat L K) : satOf L a.1 K = a := Sat.ext a.2.satOf_eq

/-- The saturated submodules are the parts in subspaces. -/
theorem isSaturated_iff_exists : IsSaturated M L K ↔ ∃ S : Submodule K E, M = L ⊓ S.restrictScalars R :=
  ⟨fun h => ⟨_, h.satOf_eq.symm⟩, fun ⟨S, h⟩ => h ▸ isSaturated_inf L S⟩

theorem IsSaturated.isTorsionFree_quotient {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [FaithfulSMul R K] [Module R E] [Module K E] [IsScalarTower R K E] {L M : Submodule R E} (h : IsSaturated M L K) :
    Module.IsTorsionFree R (L ⧸ M.submoduleOf L) := by
  refine .of_smul_eq_zero fun c q zero => or_iff_not_imp_left.2 fun ne => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at zero
  exact (Submodule.Quotient.mk_eq_zero _).2 (h.mem x x.2 (mem_linearSpan_of_smul_mem
    ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective R K)).2 ne) (algebraMap_smul K c (x : E) ▸ zero)))

end QL
