/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Group.Sims

/-! # Methods for the tasks of [FHL80], and what they compute

`S` is a list of generators in a group `G`, and `⟨S⟩` permutes the list `Ω` of points faithfully (`Acts`). Stabilizers,
lifts and subgroups of small index are read off the output of the algorithm of Schreier and Sims, as in
[HBD17, Exercise 2.1]. -/

public noncomputable section

namespace QL.PermGroup

open Subgroup List Sims
open scoped commutatorElement

section Chain

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y]

/-- The sets of representatives for the chain of the stabilizers of the points `x`. -/
@[expose] def chain (x : List X) (S : List G) : List (List G) := table (stabilizers x) x.length S

/-- At most `|Ω|²` generators of `⟨S⟩`. -/
@[expose] def strongGens (Ω : List X) (S : List G) : List G := (chain Ω S).flatten

/-- At most `|Ω|²` generators of the pointwise stabilizer of the points `B` of any set on which `G` acts. -/
@[expose] def stab (Ω : List X) (S : List G) (B : List Y) : List G := ((chain (union B Ω) S).drop B.length).flatten

/-- An element of `⟨S⟩` that maps `x` to `y` for all pairs `(x, y)` of `f`, if there is one. -/
@[expose] def lift [DecidableEq Y] (Ω : List X) (S : List G) (f : List (Y × Y)) : Option G :=
  compose (chain (union (f.map Prod.fst) Ω) S) f

/-- [HBD17, Exercise 2.1 (b)]: representatives of the cosets of `⟨S⟩ ∩ H` in `⟨S⟩`, and at most `|Ω|²` generators of
`⟨S⟩ ∩ H`. -/
@[expose] def describe (Ω : List X) (H : Subgroup G) (S : List G) : List G × List G :=
  let C := table (prepend H (stabilizers Ω)) (Ω.length + 1) S
  (C.headD [], C.tail.flatten)

variable {K H : Subgroup G} {Ω : List X} {B : List Y} {S : List G} {a g : G}

theorem length_union : (union B Ω).length = B.length + Ω.length := by simp [union]

/-- An orbit in the disjoint union lies in one of the two sets. -/
theorem encard_orbit_union_le {M : ℕ∞} (left : ∀ y ∈ B, (MulAction.orbit K y).encard ≤ M)
    (right : ∀ x ∈ Ω, (MulAction.orbit K x).encard ≤ M) : ∀ z ∈ union B Ω, (MulAction.orbit K z).encard ≤ M := by
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun y hy => ?_, List.forall_mem_map.2 fun x hx => ?_⟩
  · exact (congrArg _ (Set.range_comp Sum.inl fun g : K => g • y)).trans_le
      ((Set.encard_image_le ..).trans (left y hy))
  · exact (congrArg _ (Set.range_comp Sum.inr fun g : K => g • x)).trans_le
      ((Set.encard_image_le ..).trans (right x hx))

theorem Acts.faithful_union (h : Acts K Ω) (hg : g ∈ K) (fixes : ∀ z ∈ PermGroup.union B Ω, g • z = z) : g = 1 :=
  h.faithful g hg fun x hx => Sum.inr_injective (fixes (.inr x) (by simp [PermGroup.union, hx]))

theorem Acts.room_le (h : Acts K Ω) : room Ω.length (stabilizers Ω) K ≤ Ω.length ^ 2 :=
  (Sims.room_le fun _ => encard_orbit_le h.maps).trans_eq (sq _).symm

private theorem Acts.length_flatten_le {C : List (List G)} (h : Acts K Ω) (complete : Complete C (stabilizers Ω) K)
    (length : C.length = Ω.length) : C.flatten.length ≤ Ω.length ^ 2 :=
  have := h.finite
  complete.sound.length_le.trans (length ▸ h.room_le)

section
variable (hΩ : Acts (gen S) Ω)
include hΩ

private theorem complete_chain : Complete (chain Ω S) (stabilizers Ω) (gen S) ∧ (chain Ω S).length = Ω.length :=
  have := hΩ.finite
  ⟨complete_table (term_eq_bot hΩ.faithful), length_table (term_eq_bot hΩ.faithful)⟩

private theorem complete_union : Complete (chain (union B Ω) S) (stabilizers (union B Ω)) (gen S) ∧
    (chain (union B Ω) S).length = B.length + Ω.length :=
  have := hΩ.finite
  have ends := term_eq_bot fun _ => hΩ.faithful_union (B := B)
  ⟨complete_table ends, (length_table ends).trans length_union⟩

theorem gen_strongGens : gen (strongGens Ω S) = gen S := (complete_chain hΩ).1.gen_eq

theorem length_strongGens_le : (strongGens Ω S).length ≤ Ω.length ^ 2 :=
  hΩ.length_flatten_le (complete_chain hΩ).1 (complete_chain hΩ).2

private theorem complete_drop : Complete ((chain (union B Ω) S).drop B.length) (stabilizers Ω)
    (term B.length (stabilizers (union B Ω)) (gen S)) := by
  have later : (fun j => stabilizers (union B Ω) (j + B.length) : ℕ → Subgroup G) = stabilizers Ω := by
    rw [stabilizers_drop, union, List.drop_left' (by simp)]
    funext j
    rcases e : Ω[j]? with _ | a <;> ext g <;> simp [stabilizers, e, Sum.smul_inr]
  exact later ▸ (complete_union hΩ).1.drop ((Nat.le_add_right ..).trans_eq (complete_union hΩ).2.symm)

/-- Generators of the pointwise stabilizer. -/
theorem mem_gen_stab : g ∈ gen (stab Ω S B) ↔ g ∈ gen S ∧ ∀ y ∈ B, g • y = y := by
  rw [stab, (complete_drop hΩ).gen_eq, mem_term (by simp [union]), union, List.take_left' (by simp)]
  simp [Sum.smul_inl]

theorem length_stab_le : (stab Ω S B).length ≤ Ω.length ^ 2 :=
  (hΩ.mono term_le).length_flatten_le (complete_drop hΩ) (by simp [(complete_union hΩ).2])

theorem lift_spec [DecidableEq Y] {f : List (Y × Y)} : (∀ g ∈ lift Ω S f, g ∈ gen S ∧ ∀ z ∈ f, g • z.1 = z.2) ∧
    ((∃ g ∈ gen S, ∀ z ∈ f, g • z.1 = z.2) → (lift Ω S f).isSome) :=
  (complete_union hΩ).1.compose (by simp [(complete_union hΩ).2]) fun i hi => by
    ext g
    simp [stabilizers, union, List.getElem?_append_left, hi, Sum.smul_inl]

private theorem exists_levels : ∃ c C, describe Ω H S = (c, C.flatten) ∧ C.length = Ω.length ∧
    Complete (c :: C) (prepend H (stabilizers Ω)) (gen S) := by
  have := hΩ.finite
  have ends : term (Ω.length + 1) (prepend H (stabilizers Ω)) (gen S) = ⊥ := term_eq_bot (hΩ.mono inf_le_left).faithful
  have length := length_table ends
  have complete := complete_table ends
  rw [describe]
  generalize table _ _ S = C at *
  obtain _ | ⟨c, C⟩ := C
  · cases length
  · exact ⟨c, C, rfl, Nat.succ_injective length, complete⟩

theorem gen_describe : gen (describe Ω H S).2 = gen S ⊓ H :=
  have ⟨_, _, e, _, h⟩ := exists_levels (H := H) hΩ; e ▸ h.tail.gen_eq

theorem length_describe_le : (describe Ω H S).2.length ≤ Ω.length ^ 2 :=
  have ⟨_, _, e, length, h⟩ := exists_levels (H := H) hΩ; e ▸ (hΩ.mono inf_le_left).length_flatten_le h.tail length

theorem mem_of_mem_describe (hg : g ∈ (describe Ω H S).1) : g ∈ gen S :=
  have ⟨_, _, e, _, h⟩ := exists_levels (H := H) hΩ; h.mem_head g (by simpa [e] using hg)

theorem exists_mem_describe (hg : g ∈ gen S) : ∃ σ ∈ (describe Ω H S).1, σ⁻¹ * g ∈ gen (describe Ω H S).2 := by
  obtain ⟨_, _, e, _, h⟩ := exists_levels (H := H) hΩ
  obtain ⟨σ, hσ, mem⟩ := h.exists_mem hg
  rw [gen_describe hΩ, e]
  exact ⟨σ, hσ, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (h.mem_head σ hσ)) hg, mem⟩⟩

theorem length_reps : (describe Ω H S).1.length = H.relIndex (gen S) :=
  have ⟨_, _, e, _, h⟩ := exists_levels (H := H) hΩ; e ▸ h.length_head

end

end Chain

end QL.PermGroup
