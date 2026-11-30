/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Saturated.Basic
public import QL.LinAlg.Span.Image

/-! # Saturated submodules of a submodule, of an image and of a quotient -/

public section

namespace QL

open Submodule

variable {R K E F : Type} [Semiring R] [Ring K] [AddCommGroup E] [AddCommGroup F] [Module R E] [Module R F]
  [Module K E] [Module K F] [LinearMap.CompatibleSMul E F R K] {L M : Submodule R E} {V : Submodule R F}
  {f : E →ₗ[K] F}

/-- What `f` maps into the span of the image of `M` lies in `M`, if the part of the kernel that matters does. -/
theorem IsSaturated.mem_of_map_mem (h : IsSaturated M L K)
    (ker : linearSpan L K ⊓ LinearMap.ker f ≤ linearSpan M K) {x : E} (hx : x ∈ L)
    (mem : f x ∈ linearSpan (linearImage f M) K) : x ∈ M := by
  obtain ⟨y, hy, e⟩ := (linearSpan_linearImage f M).le mem
  have diff : x - y ∈ linearSpan M K :=
    ker ⟨sub_mem (subset_span hx) (span_mono h.le hy), by simp [e]⟩
  exact h.mem x hx (sub_add_cancel x y ▸ add_mem diff hy)

/-- Under the same condition, `M` is the preimage of its image. -/
theorem IsSaturated.inf_comap_linearImage [SMul R K] [IsScalarTower R K E] (h : IsSaturated M L K)
    (ker : linearSpan L K ⊓ LinearMap.ker f ≤ linearSpan M K) :
    L ⊓ (linearImage f M).comap (f.restrictScalars R) = M :=
  le_antisymm (fun _ hx => h.mem_of_map_mem ker hx.1 (subset_span hx.2)) fun x hx => ⟨h.le hx, x, hx, rfl⟩

theorem IsSaturated.linearImage_of_le (h : IsSaturated M L K)
    (ker : linearSpan L K ⊓ LinearMap.ker f ≤ linearSpan M K) :
    IsSaturated (linearImage f M) (linearImage f L) K :=
  ⟨map_mono h.le, by rintro _ ⟨x, hx, rfl⟩ mem; exact ⟨x, h.mem_of_map_mem ker hx mem, rfl⟩⟩

theorem IsSaturated.linearImage_of_disjoint (h : IsSaturated M L K)
    (inj : Disjoint (linearSpan L K) (LinearMap.ker f)) : IsSaturated (linearImage f M) (linearImage f L) K :=
  h.linearImage_of_le (inj.le_bot.trans bot_le)

protected theorem IsSaturated.linearImage (h : IsSaturated M L K) (inj : Function.Injective f) :
    IsSaturated (linearImage f M) (linearImage f L) K :=
  h.linearImage_of_disjoint (LinearMap.ker_eq_bot.2 inj ▸ disjoint_bot_right)

/-- The preimage of a saturated submodule of the image is saturated. -/
theorem IsSaturated.inf_comap (h : IsSaturated V (linearImage f L) K) :
    IsSaturated (L ⊓ V.comap (f.restrictScalars R)) L K :=
  ⟨inf_le_left, fun x hx mem =>
    ⟨hx, h.mem _ ⟨x, hx, rfl⟩ (linearImage_inf_comap h.le ▸ (linearSpan_linearImage _ _).ge ⟨x, mem, rfl⟩)⟩⟩

namespace Sat

variable [SMul R K] [IsScalarTower R K E] [IsScalarTower R K F] {a b : Sat L K}

/-- The saturated submodules of `b` are those of `L` below `b`. -/
@[expose] def embSub (b : Sat L K) : Sat b.1 K ↪o Sat L K :=
  .ofMapLEIff (fun y => ⟨y.1, y.2.trans b.2⟩) fun _ _ => Iff.rfl

theorem range_embSub (b : Sat L K) : Set.range (embSub b) = Set.Icc ⊥ b :=
  Set.ext fun w => ⟨by rintro ⟨y, rfl⟩; exact ⟨bot_le, y.2.le⟩, fun hw => ⟨⟨w.1, isSaturated_of_le hw.2⟩, rfl⟩⟩

/-- The preimages in `b` of the saturated submodules of the image of `b`. -/
@[expose] def embComap (f : E →ₗ[K] F) (b : Sat L K) : Sat (linearImage f b.1) K ↪o Sat L K :=
  .ofMapLEIff (fun y => ⟨_, y.2.inf_comap.trans b.2⟩) fun y z =>
    ⟨fun h => (linearImage_inf_comap y.2.le).ge.trans ((map_mono h).trans (linearImage_inf_comap z.2.le).le),
      fun h => inf_le_inf_left _ (comap_mono h)⟩

theorem linearImage_embComap (y) : linearImage f (embComap f b y).1 = y.1 := linearImage_inf_comap y.2.le

/-- The saturated submodules of `b / a` are the `Y / a` with `a ≤ Y ≤ b`. -/
theorem range_embComap (hab : a ≤ b) (ker : b.span ⊓ LinearMap.ker f = a.span) :
    Set.range (embComap f b) = Set.Icc a b := by
  refine Set.ext fun Y => ⟨?_, fun ⟨low, high⟩ => ?_⟩
  · rintro ⟨y, rfl⟩
    exact ⟨fun x hx => ⟨hab hx, Set.mem_of_eq_of_mem (x := f x) (ker.ge (subset_span hx)).2 y.1.zero_mem⟩,
      fun _ hx => hx.1⟩
  · have small := ker.le.trans (span_le_span.2 low)
    exact ⟨⟨_, (isSaturated_of_le high).linearImage_of_le small⟩,
      ext ((isSaturated_of_le high).inf_comap_linearImage small)⟩

/-- A map that is injective on the span of `L` keeps the saturated submodules. -/
@[expose] def mapIso (f : E →ₗ[K] F) (inj : Disjoint (linearSpan L K) (LinearMap.ker f)) :
    Sat L K ≃o Sat (linearImage f L) K :=
  have back (W : Sat L K) := W.2.inf_comap_linearImage (inj.le_bot.trans bot_le)
  { toFun W := ⟨_, W.2.linearImage_of_disjoint inj⟩
    invFun V := embComap f ⊤ V
    left_inv W := ext (back W)
    right_inv V := ext (linearImage_embComap (b := ⊤) V)
    map_rel_iff' {W W'} :=
      ⟨fun h => (back W).ge.trans ((inf_le_inf_left _ (comap_mono h)).trans (back W').le), fun h => map_mono h⟩ }

end Sat

end QL
