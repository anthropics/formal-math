/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Uniform.Set

/-! # Uniform laws on finite groups

The uniform law on a finite subgroup is the law that is invariant under its translations; so a homomorphism maps it
to the uniform law on the image. -/

public section

open Function

namespace PMF

/-! ## Finite subgroups -/

section
variable {G G' ι σ τ : Type*} [AddGroup G] [AddGroup G'] [SetLike σ G] [AddSubgroupClass σ G] {A : σ}

theorem mem_of_mem_support_uniformOnSet {a : G} (h : a ∈ (uniformOnSet A).support)
    (fin : (A : Set G).Finite := by exact Set.toFinite _) : a ∈ A := by
  rw [uniformOnSet, dite_eq_left ⟨fin, 0, zero_mem A⟩] at h
  simpa using h

/-- A uniform element of a finite group is invariant under translations. -/
theorem map_add_uniformOnSet {n : G} (hn : n ∈ A) (fin : (A : Set G).Finite := by exact Set.toFinite _) :
    (uniformOnSet A).map (n + ·) = uniformOnSet A :=
  map_uniformOnSet_of_finite (S := A) fin ⟨0, zero_mem A⟩ ⟨fun _ => add_mem hn, (add_right_injective n).injOn,
    fun a ha => ⟨-n + a, add_mem (neg_mem hn) ha, add_neg_cancel_left ..⟩⟩

@[inherit_doc map_add_uniformOnSet]
theorem map_add_right_uniformOnSet {n : G} (hn : n ∈ A) (fin : (A : Set G).Finite := by exact Set.toFinite _) :
    (uniformOnSet A).map (· + n) = uniformOnSet A :=
  map_uniformOnSet_of_finite (S := A) fin ⟨0, zero_mem A⟩ ⟨fun _ ha => add_mem ha hn, (add_left_injective n).injOn,
    fun a ha => ⟨a + -n, add_mem ha (neg_mem hn), neg_add_cancel_right ..⟩⟩

/-- The sum of a uniform element of `A` and an independent element of `A` is uniform. -/
theorem bind_map_add_uniformOnSet {μ : PMF ι} {f : ι → G} (h : ∀ a ∈ μ.support, f a ∈ A)
    (fin : (A : Set G).Finite := by exact Set.toFinite _) :
    (μ.bind fun a => (uniformOnSet A).map (f a + ·)) = uniformOnSet A := by
  rw [bind_congr_support fun a ha => map_add_uniformOnSet (h a ha) fin, bind_const]

/-- A law on a finite group that is invariant under its translations is uniform. -/
theorem eq_uniformOnSet_of_invariant {μ : PMF G} (mem : ∀ a ∈ μ.support, a ∈ A) (invariant : ∀ b ∈ A, μ.map (b + ·) = μ)
    (fin : (A : Set G).Finite := by exact Set.toFinite _) : μ = uniformOnSet A :=
  calc μ = (uniformOnSet A).bind fun b => μ.map (b + ·) := by
        rw [bind_congr_support fun b hb => invariant b (mem_of_mem_support_uniformOnSet hb fin), bind_const]
    _ = μ.bind fun a => (uniformOnSet A).map (· + a) := bind_map_comm ..
    _ = _ := by rw [bind_congr_support fun a ha => map_add_right_uniformOnSet (mem a ha) fin, bind_const]

/-- The image of a uniform element of a finite group under a homomorphism is uniform. -/
theorem map_hom_uniformOnSet [SetLike τ G'] [AddSubgroupClass τ G'] {B : τ} {F : Type*} [FunLike F G G']
    [AddMonoidHomClass F G G'] {φ : F} (h : φ '' A = B) (fin : (A : Set G).Finite := by exact Set.toFinite _) :
    (uniformOnSet A).map φ = uniformOnSet B := by
  refine eq_uniformOnSet_of_invariant (fun b hb => ?_) (fun b hb => ?_) (h ▸ fin.image φ)
  · obtain ⟨a, ha, rfl⟩ := (mem_support_map_iff ..).1 hb
    exact h.le ⟨a, mem_of_mem_support_uniformOnSet ha fin, rfl⟩
  · obtain ⟨n, hn, rfl⟩ := h.ge hb
    conv_rhs => rw [← map_add_uniformOnSet hn fin]
    simp only [map_comp, Function.comp_def, map_add]

end

/-! ## The whole group -/

variable {α β γ : Type*} [AddGroup α] [Fintype α] [AddGroup β] [AddGroup γ] [Fintype γ] (f : α →+ β)

theorem map_add_left_uniform (a : α) : (uniformOfFintype α).map (a + ·) = uniformOfFintype α :=
  map_uniform_equiv (.addLeft a)

theorem map_add_right_uniform (a : α) : (uniformOfFintype α).map (· + a) = uniformOfFintype α :=
  map_uniform_equiv (.addRight a)

theorem eq_uniform_of_map_add {μ : PMF α} (h : ∀ u, μ.map (u + ·) = μ) : μ = uniformOfFintype α :=
  (eq_uniformOnSet_of_invariant (A := (⊤ : AddSubgroup α)) (by simp) fun u _ => h u).trans
    (uniformOnSet_of_forall (by simp))

theorem map_uniform_eq_uniformOnSet_range : (uniformOfFintype α).map f = uniformOnSet f.range := by
  rw [← uniformOnSet_of_forall (S := (⊤ : AddSubgroup α)) (by simp)]
  exact map_hom_uniformOnSet (by simp)

/-- A surjective homomorphism of finite groups maps the uniform law to the uniform law. -/
theorem map_uniform_of_surjective [Fintype β] (hf : Surjective f) : (uniformOfFintype α).map f = uniformOfFintype β :=
  (map_uniform_eq_uniformOnSet_range f).trans (uniformOnSet_of_forall hf)

theorem map_uniform_hom {H : AddSubgroup β} [Fintype H] (range : f.range = H) :
    (uniformOfFintype α).map f = (uniformOfFintype H).map (↑) := by
  rw [map_uniform_eq_uniformOnSet_range, range, uniformOnSet_eq_map]

theorem map_uniform_hom_congr {g : γ →+ β} (range : f.range = g.range) :
    (uniformOfFintype α).map f = (uniformOfFintype γ).map g := by
  rw [map_uniform_eq_uniformOnSet_range, map_uniform_eq_uniformOnSet_range, range]

theorem pr_uniform_hom (S : Set β) :
    (uniformOfFintype α).prob {a | f a ∈ S} = Nat.card {y : f.range | y.1 ∈ S} / Nat.card f.range :=
  have := @Fintype.ofFinite f.range (Set.finite_range f)
  ((pr_map ..).symm.trans (congrArg (·.prob S) (map_uniform_hom f rfl))).trans
    ((pr_map ..).trans (pr_uniform_natCard _))

open Classical in
theorem pr_uniform_hom_eq (b : β) :
    (uniformOfFintype α).prob {a | f a = b} = if b ∈ f.range then (Nat.card f.range : ℝ)⁻¹ else 0 := by
  refine (pr_uniform_hom f {b}).trans ?_
  split_ifs with mem
  · rw [show {y : f.range | y.1 ∈ ({b} : Set β)} = {⟨b, mem⟩} from Set.ext fun _ => by simp [Subtype.ext_iff]]
    simp
  · rw [show {y : f.range | y.1 ∈ ({b} : Set β)} = ∅ from Set.eq_empty_of_forall_notMem fun y e => mem (e ▸ y.2)]
    simp

end PMF
