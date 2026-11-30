/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Sub.Quot

/-! # Extensions of lattices

A lattice `M ⊔ G N` with the primitive sublattice `M` and a given quotient (`Lifts`); the lattice `L' ⊕_C L''` in a
product of two spaces (`extension`), of which the embedding lattices of Kannan are instances. -/

public section

namespace QL.Euclid

open Submodule WithLp
open scoped InnerProductSpace

variable {F V : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {M : Submodule ℤ F} {N : Submodule ℤ V} {G j : V →ₗ[ℝ] F}

/-! ## Lifts of a quotient -/

/-- `j` embeds the span of `N` orthogonally to `M`, and `G` is `j` modulo the span of `M`. -/
structure Lifts (M : Submodule ℤ F) (N : Submodule ℤ V) (G j : V →ₗ[ℝ] F) : Prop where
  inj : Disjoint (linearSpan N) (LinearMap.ker j)
  orth : ∀ y ∈ linearSpan N, j y ∈ (linearSpan M)ᗮ
  sub : ∀ y ∈ linearSpan N, G y - j y ∈ linearSpan M

namespace Lifts

variable (h : Lifts M N G j)
include h

theorem linearSpan_eq : linearSpan (M ⊔ linearImage G N) = linearSpan M ⊔ (linearSpan N).map j := by
  rw [linearSpan_sup, linearSpan_linearImage]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;> rintro _ ⟨y, hy, rfl⟩
  · simpa using add_mem_sup (h.sub y hy) (mem_map_of_mem (f := j) hy)
  · simpa using add_mem_sup (neg_mem (h.sub y hy)) (mem_map_of_mem (f := G) hy)

variable [FiniteDimensional ℝ F]

/-- The orthogonal projection along `M` maps `x + G y` to `j y`. -/
theorem projAlong_add {x : F} {y : V} (hx : x ∈ linearSpan M) (hy : y ∈ linearSpan N) :
    projAlong M (x + G y) = j y := by
  rw [show x + G y = x + (G y - j y) + j y by
    abel, map_add, projAlong_eq_zero_iff.2 (add_mem hx (h.sub y hy)), zero_add]
  exact starProjection_eq_self_iff.2 (h.orth y hy)

private theorem eq_zero {y : V} (hy : y ∈ linearSpan N) (mem : G y ∈ linearSpan M) : y = 0 :=
  disjoint_def.1 h.inj y hy (by simpa using (h.projAlong_add (neg_mem mem) hy).symm)

theorem isSat : IsSaturated M (M ⊔ linearImage G N) := by
  refine ⟨le_sup_left, fun z hz mem => ?_⟩
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_sup.1 hz
  simpa [h.eq_zero (subset_span hy) ((add_mem_cancel_left (subset_span hx)).1 mem)] using hx

theorem along_eq : quotientLattice M (M ⊔ linearImage G N) = linearImage j N := by
  refine le_antisymm ?_ fun _ ⟨y, hy, e⟩ => mem_along.2 ⟨0 + G y, add_mem_sup (zero_mem _) ⟨y, hy, rfl⟩,
    (h.projAlong_add (zero_mem _) (subset_span hy)).trans e⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_sup.1 hz
  exact ⟨y, hy, (h.projAlong_add (subset_span hx) (subset_span hy)).symm⟩

theorem isLat [FiniteDimensional ℝ V] (hM : IsDiscreteLattice M) (hN : IsDiscreteLattice N) :
    IsDiscreteLattice (M ⊔ linearImage G N) := by
  refine hM.sup (hN.isLat_linearImage (disjoint_def.2 fun y hy zero => h.eq_zero hy (zero.symm ▸ zero_mem _))) ?_
  rw [linearSpan_linearImage, disjoint_def]
  rintro _ mem ⟨y, hy, rfl⟩
  rw [h.eq_zero hy mem, map_zero]

end Lifts

/-! ## The lattice `L' ⊕_C L''` -/

variable {V' V'' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [NormedAddCommGroup V'']
  [InnerProductSpace ℝ V''] {L' : Submodule ℤ V'} {L'' : Submodule ℤ V''} {C : V'' →ₗ[ℝ] V'} {x : WithLp 2 (V' × V'')}

variable (V'') in
/-- The map `x' ↦ (x', 0)`. -/
@[expose] noncomputable def prodInl : V' →ₗ[ℝ] WithLp 2 (V' × V'') :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inl ℝ V' V''

variable (V') in
/-- The map `x'' ↦ (0, x'')`. -/
@[expose] noncomputable def prodInr : V'' →ₗ[ℝ] WithLp 2 (V' × V'') :=
  (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap ∘ₗ LinearMap.inr ℝ V' V''

@[simp] theorem prodInl_apply (a : V') : prodInl V'' a = toLp 2 (a, 0) := rfl

@[simp] theorem prodInr_apply (b : V'') : prodInr V' b = toLp 2 (0, b) := rfl

/-- `L' ⊕_C L''`, which consists of the vectors `(x' - C x'', x'')`. -/
@[expose] noncomputable def extension (L' : Submodule ℤ V') (L'' : Submodule ℤ V'') (C : V'' →ₗ[ℝ] V') :
    Submodule ℤ (WithLp 2 (V' × V'')) := linearImage (prodInl V'') L' ⊔ linearImage (prodInr V' - prodInl V'' ∘ₗ C) L''

theorem mem_extension : x ∈ extension L' L'' C ↔ x.fst + C x.snd ∈ L' ∧ x.snd ∈ L'' := by
  refine mem_sup.trans ⟨?_, fun h => ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    simpa using And.intro ha hb
  · exact ofLp_injective 2 (Prod.ext (by simp) (by simp))

theorem lifts_extension (hC : ∀ y ∈ L'', C y ∈ linearSpan L') :
    Lifts (linearImage (prodInl V'') L') L'' (prodInr V' - prodInl V'' ∘ₗ C) (prodInr V') := by
  refine ⟨disjoint_ker_of_norm_eq fun y _ => by simp, fun y _ => ?_, fun y hy => ?_⟩ <;> rw [linearSpan_linearImage]
  · rintro _ ⟨a, -, rfl⟩
    simp
  · exact ⟨-C y, neg_mem (span_le (p := (linearSpan L').comap C) |>.2 hC hy), by simp [← toLp_neg]⟩

theorem mem_linearSpan_extension (hC : ∀ y ∈ L'', C y ∈ linearSpan L') :
    x ∈ linearSpan (extension L' L'' C) ↔ x.fst ∈ linearSpan L' ∧ x.snd ∈ linearSpan L'' := by
  rw [extension, (lifts_extension hC).linearSpan_eq, linearSpan_linearImage, mem_sup]
  refine ⟨?_, fun h => ⟨_, ⟨_, h.1, rfl⟩, _, ⟨_, h.2, rfl⟩, by simp [← toLp_add]; rfl⟩⟩
  rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  simpa using And.intro ha hb

variable [FiniteDimensional ℝ V'] [FiniteDimensional ℝ V''] (h' : IsDiscreteLattice L') (h'' : IsDiscreteLattice L'')
  (hC : ∀ y ∈ L'', C y ∈ linearSpan L')
include h' h'' hC

theorem isLat_extension : IsDiscreteLattice (extension L' L'' C) :=
  (lifts_extension hC).isLat (h'.isLat_linearImage (disjoint_ker_of_norm_eq fun _ _ => by simp)) h''

/-- Ranks add and determinants multiply. -/
theorem rk_covol_extension :
    latticeRank (extension L' L'' C) = latticeRank L' + latticeRank L'' ∧ covolume (extension L' L'' C) =
      covolume L' * covolume L'' := by
  have lifts := lifts_extension hC
  have lat := isLat_extension h' h'' hC
  have left := h'.isometric_linearImage (f := prodInl V'') fun _ _ => by simp
  have right := h''.isometric_linearImage (f := prodInr V') fun _ _ => by simp
  rw [extension, ← lifts.isSat.rk_along_add lat, lifts.isSat.covol_eq_mul lat, lifts.along_eq, left.rk_eq, right.rk_eq,
    left.covol_eq, right.covol_eq]
  exact ⟨add_comm .., rfl⟩

end QL.Euclid
