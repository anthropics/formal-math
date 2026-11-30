/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import QL.Tactic.Small

/-! # The images of non-isomorphic irreducible representations are independent -/

public section

namespace QL

open Representation

variable {k G P : Type*} [Field k] [Monoid G] [AddCommGroup P] [Module k P]
  {ι : Type*} {X : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module k (X i)]

/-- The product of a family of representations. -/
private def piRep (ρ : ∀ i, Representation k G (X i)) : Representation k G (∀ i, X i) where
  toFun γ := LinearMap.piMap fun i => ρ i γ
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- The last step of the proof of P01 Lemma 21.6 (b): the sum of nonzero equivariant maps from irreducible, pairwise
non-isomorphic representations is injective on `⨁ X i`. The maps may be semilinear (there: conjugate linear). The kernel
of the sum on `⨁_(j ∈ s) X j` projects injectively to each `X j` by induction, hence isomorphically. -/
theorem eq_zero_of_sum_eq_zero {σ : k →+* k} (ρ : ∀ i, Representation k G (X i)) (τ : Representation k G P)
    (hirr : ∀ i, (ρ i).IsIrreducible) (hne : Pairwise fun i j => IsEmpty ((ρ i).Equiv (ρ j)))
    (f : ∀ i, X i →ₛₗ[σ] P) (hf : ∀ i γ x, f i (ρ i γ x) = τ γ (f i x)) (h0 : ∀ i, f i ≠ 0) (s : Finset ι)
    (x : ∀ i, X i) (h : ∑ i ∈ s, f i (x i) = 0) : ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing x with | _ s ih =>
  intro i hi
  by_contra hx
  let kernel : Subrepresentation (piRep ρ) :=
    { toSubmodule :=
        { carrier := {y | (∀ j ∉ s, y j = 0) ∧ ∑ j ∈ s, f j (y j) = 0}
          add_mem' := fun hy hz => ⟨fun j hj => by simp [hy.1 j hj, hz.1 j hj], by
            simp [Finset.sum_add_distrib, hy.2, hz.2]⟩
          zero_mem' := by simp
          smul_mem' := fun c y hy => ⟨fun j hj => by simp [hy.1 j hj], by
            simp [map_smulₛₗ, ← Finset.smul_sum, hy.2]⟩ }
      apply_mem_toSubmodule := fun γ y hy => ⟨fun j hj => by simp [piRep, hy.1 j hj], by
        simp [piRep, hf, ← map_sum, hy.2]⟩ }
  let y : kernel.toSubmodule := ⟨fun j => if j ∈ s then x j else 0, fun j hj => ite_eq_right hj,
    (Finset.sum_congr rfl fun j hj => by simp only [hj, ite_true]).trans h⟩
  have hy : y ≠ 0 := fun e => hx (by simpa [y, hi] using congrArg (fun z : kernel.toSubmodule => z.1 i) e)
  let proj (j) : IntertwiningMap kernel.toRepresentation (ρ j) :=
    ⟨LinearMap.proj j ∘ₗ kernel.toSubmodule.subtype, fun _ => rfl⟩
  have proj_bijective (j) (hj : j ∈ s) : Function.Bijective (proj j) := by
    have := hirr j
    have injective : Function.Injective (proj j) :=
      (injective_iff_map_eq_zero _).2 fun z hz => Subtype.ext <| funext fun a => by
      have hz : z.1 j = 0 := hz
      by_cases ha : a ∈ s.erase j
      · refine ih _ (Finset.erase_ssubset hj) z.1 ?_ a ha
        rw [Finset.sum_erase _ (by rw [hz, map_zero])]
        exact z.2.2
      · by_cases e : a = j
        · exact e ▸ hz
        · exact z.2.1 a fun h => ha (Finset.mem_erase.2 ⟨e, h⟩)
    exact ⟨injective, (IsIrreducible.surjective_or_eq_zero (proj j)).resolve_right fun e =>
      hy (injective (by simp [e]))⟩
  by_cases hs : ∀ j ∈ s, j = i
  · refine h0 i (LinearMap.ext fun v => ?_)
    obtain ⟨z, rfl⟩ := (proj_bijective i hi).2 v
    exact (Finset.sum_eq_single_of_mem i hi fun j hj e => (e (hs j hj)).elim).symm.trans z.2.2
  · obtain ⟨j, hj, e⟩ : ∃ j ∈ s, j ≠ i := by simpa using hs
    exact (hne e).false
      (((proj j).ofBijective (proj_bijective j hj)).symm.trans ((proj i).ofBijective (proj_bijective i hi)))

end QL
