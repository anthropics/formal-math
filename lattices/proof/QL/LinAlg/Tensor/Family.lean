/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Tensor
public import QL.LinAlg.Tensor.MultiSpan
import QL.LinAlg.Span.Basic

/-! # Tensor products of finite families of vectors, matrices and modules -/

public section

namespace QL

open Matrix

variable {R R' S : Type*} [CommRing R] [CommRing R'] [CommRing S] [Algebra S R] {J : Type*} [Fintype J]
  {σ τ : J → Type*} {X : ∀ j, Submodule S (σ j → R)} {x : ∀ j, σ j → R} {N : Submodule S ((∀ j, σ j) → R)}

theorem tensorOfFamily_ne_zero [IsDomain R] (h : ∀ j, x j ≠ 0) : tensorOfFamily x ≠ 0 := by
  choose A hA using fun i => Function.ne_iff.1 (h i)
  exact Function.ne_iff.2 ⟨A, Finset.prod_ne_zero_iff.2 fun i _ => hA i⟩

theorem comp_tensorOfFamily {F : Type*} [FunLike F R R'] [MonoidHomClass F R R'] (f : F) (x : ∀ j, σ j → R) :
    f ∘ tensorOfFamily x = tensorOfFamily fun j => f ∘ x j := funext fun _ => map_prod f ..

theorem tensorOfFamily_single [DecidableEq J] [∀ j, DecidableEq (σ j)] (a : ∀ j, σ j) :
    tensorOfFamily (σ := σ) (fun j => Pi.single (a j) (1 : R)) = Pi.single a 1 := by
  ext b
  simp [tensorOfFamily_apply, Pi.single_apply, Finset.prod_ite_zero, funext_iff]

theorem tensorMatrixOfFamily_conjTranspose [StarRing R] (A : ∀ j, Matrix (τ j) (σ j) R) :
    (tensorMatrixOfFamily A)ᴴ = tensorMatrixOfFamily fun j => (A j)ᴴ :=
  Matrix.ext fun _ _ => star_prod ..

theorem tensorMatrixOfFamily_one [∀ j, DecidableEq (σ j)] :
    (tensorMatrixOfFamily fun j => (1 : Matrix (σ j) (σ j) R)) = 1 :=
  (tensorMatrixOfFamily_diagonal fun _ _ => 1).trans (congrArg _ (funext fun _ => Finset.prod_const_one))

/-- A module that contains the tensors of generators contains all tensors. -/
theorem tensorOfFamily_mem_of_span {s : ∀ j, Set (σ j → R)}
    (h : ∀ y : ∀ j, σ j → R, (∀ j, y j ∈ s j) → tensorOfFamily y ∈ N)
    (hx : ∀ j, x j ∈ Submodule.span S (s j)) : tensorOfFamily x ∈ N :=
  (tensorOfFamily.restrictScalars S).map_mem_of_span h hx

theorem tensorSpanOfFamily_span (s : ∀ j, Set (σ j → R)) :
    (tensorSpanOfFamily fun j => .span S (s j)) = multiSpan S tensorOfFamily s :=
  multiSpan_span (tensorOfFamily.restrictScalars S) s

theorem span_tensorSpanOfFamily (S' : Type*) [CommRing S'] [Algebra S S'] [Algebra S' R] [IsScalarTower S S' R]
    (X : ∀ j, Submodule S (σ j → R)) :
    Submodule.span S' (tensorSpanOfFamily X : Set ((∀ j, σ j) → R)) =
      tensorSpanOfFamily fun j => .span S' (X j : Set (σ j → R)) :=
  (span_multiSpan S').trans (tensorSpanOfFamily_span _).symm

theorem fg_tensorSpanOfFamily (h : ∀ j, (X j).FG) : (tensorSpanOfFamily X).FG :=
  fg_multiSpan (tensorOfFamily.restrictScalars S) h

theorem mem_tensorSpanOfFamily_unique [Unique J] {y : (∀ j, σ j) → R} :
    y ∈ tensorSpanOfFamily X ↔ y ∘ (Equiv.piUnique σ).symm ∈ X default := by
  rw [tensorSpanOfFamily, multiSpan, Submodule.mem_span_iff_comp (Equiv.piUnique σ).symm, ← (X default).span_eq]
  congr! 2
  have e (x : ∀ j, σ j → R) : tensorOfFamily x ∘ (Equiv.piUnique σ).symm = x default :=
    funext fun _ => by simp [tensorOfFamily_apply]
  refine Set.ext fun x => ⟨?_, fun h => ⟨_, ⟨uniqueElim x, Unique.forall_iff.2 h, rfl⟩, e _⟩⟩
  rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact Set.mem_of_eq_of_mem (e z) (hz _)

/-- The first factor split off. -/
theorem mem_tensorSpanOfFamily_succ {n : ℕ} {σ : Fin (n + 1) → Type*} {X : ∀ j, Submodule S (σ j → R)}
    {y : (∀ j, σ j) → R} :
    y ∈ tensorSpanOfFamily X ↔
      y ∘ Fin.consEquiv σ ∈ tensorSpan (X 0) (tensorSpanOfFamily fun j : Fin n => X j.succ) := by
  rw [tensorSpanOfFamily, multiSpan, Submodule.mem_span_iff_comp (Fin.consEquiv σ), tensorSpan, tensorBy]
  congr! 1
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, hx 0, _, mem_multiSpan fun i => hx i.succ, funext fun _ => Fin.prod_univ_succ _⟩
  · rintro _ ⟨x, hx, w, hw, rfl⟩
    refine apply_mem_of_mem_multiSpan ((tensorOfTwo x).restrictScalars S) (fun z hz => Submodule.subset_span ?_) hw
    exact ⟨_, ⟨Fin.cons x z, Fin.cases hx hz, rfl⟩, funext fun _ => Fin.prod_univ_succ _⟩

/-- The factors in another order. -/
theorem mem_tensorSpanOfFamily_congr {I : Type*} [Fintype I] (e : I ≃ J) {y : (∀ j, σ j) → R} :
    y ∈ tensorSpanOfFamily X ↔ y ∘ e.piCongrLeft σ ∈ tensorSpanOfFamily fun i => X (e i) := by
  have h (x : ∀ j, σ j → R) : tensorOfFamily x ∘ e.piCongrLeft σ = tensorOfFamily fun i => x (e i) :=
    funext fun _ => (e.prod_comp _).symm.trans (by simp [tensorOfFamily_apply])
  rw [tensorSpanOfFamily, multiSpan, Submodule.mem_span_iff_comp (e.piCongrLeft σ), tensorSpanOfFamily, multiSpan]
  congr! 2
  refine Set.ext fun _ => ⟨fun ⟨_, ⟨x, hx, rfl⟩, h'⟩ => ⟨_, fun i => hx (e i), h'.symm.trans (h x)⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  obtain ⟨z, rfl⟩ := (e.piCongrLeft fun j => σ j → R).symm.surjective z
  exact ⟨_, ⟨z, e.surjective.forall.2 hz, rfl⟩, h z⟩

variable [DecidableEq J] [∀ j, Fintype (σ j)]

theorem tensorMatrixOfFamily_mulVec_tensorOfFamily (A : ∀ j, Matrix (τ j) (σ j) R) (x : ∀ j, σ j → R) :
    tensorMatrixOfFamily A *ᵥ tensorOfFamily x = tensorOfFamily fun j => A j *ᵥ x j :=
  funext fun a => tensorOfFamily_dotProduct (fun j => A j (a j)) x

theorem tensorMatrixOfFamily_mulVec_mem {Y : ∀ j, Submodule S (τ j → R)} {A : ∀ j, Matrix (τ j) (σ j) R}
    (h : ∀ j, ∀ x ∈ X j, A j *ᵥ x ∈ Y j) {z : (∀ j, σ j) → R} (hz : z ∈ tensorSpanOfFamily X) :
    tensorMatrixOfFamily A *ᵥ z ∈ tensorSpanOfFamily Y :=
  apply_mem_of_mem_multiSpan ((tensorMatrixOfFamily A).mulVecLin.restrictScalars S) (fun x hx =>
    Set.mem_of_eq_of_mem (tensorMatrixOfFamily_mulVec_tensorOfFamily A x)
      (mem_multiSpan fun j => h j _ (hx j))) hz

theorem tensorMatrixOfFamily_mulVec_eq_self {P : ∀ j, Matrix (σ j) (σ j) R} (h : ∀ j, ∀ x ∈ X j, P j *ᵥ x = x)
    {z : (∀ j, σ j) → R} (hz : z ∈ tensorSpanOfFamily X) : tensorMatrixOfFamily P *ᵥ z = z :=
  (multiSpan_le (P := (LinearMap.eqLocus (tensorMatrixOfFamily P).mulVecLin .id).restrictScalars S)).2 (fun x hx =>
    (tensorMatrixOfFamily_mulVec_tensorOfFamily P x).trans (congrArg tensorOfFamily (funext fun j => h j _ (hx j)))) hz

variable (R σ) in
/-- The tensor product of square matrices keeps products and the unit. -/
@[expose] def tensorMatrixHom [∀ j, DecidableEq (σ j)] :
    (∀ j, Matrix (σ j) (σ j) R) →* Matrix (∀ j, σ j) (∀ j, σ j) R :=
  ⟨⟨tensorMatrixOfFamily, tensorMatrixOfFamily_one⟩, fun A B => (tensorMatrixOfFamily_mul A B).symm⟩

theorem tensorSpanOfFamily_top : (tensorSpanOfFamily fun j => (⊤ : Submodule R (σ j → R))) = ⊤ := by
  classical
  exact multiSpan_eq_top fun a => ⟨_, tensorOfFamily_single a⟩

end QL
