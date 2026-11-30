/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Grow
public import QLStatement.Base.Tasks.PermGroup
import Mathlib.Algebra.Pointwise.Stabilizer

/-! # Groups given by generators; bounds for indices and orbits -/

public section

namespace QL.PermGroup

open Subgroup

variable {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y] {K K' L : Subgroup G} {Ω : List X} {S T : List G}
  {N : ℕ} {a g : G}

theorem mem_gen (h : g ∈ S) : g ∈ gen S := subset_closure h
theorem gen_le : gen S ≤ K ↔ ∀ g ∈ S, g ∈ K := closure_le K
theorem gen_mono (h : S ⊆ T) : gen S ≤ gen T := closure_mono h
@[simp] theorem gen_nil : gen ([] : List G) = ⊥ := by simp [gen]
theorem gen_append : gen (S ++ T) = gen S ⊔ gen T := by simp [gen, ← Subgroup.closure_union, Set.ofPred_or]

theorem gen_map {P : Type} [Group P] (φ : G →* P) (S : List G) : gen (S.map φ) = (gen S).map φ :=
  ((φ.map_closure _).trans (congrArg Subgroup.closure (Set.ext fun _ => List.mem_map.symm))).symm

theorem gen_swaps [Finite X] [DecidableEq X] {l : List (X × X)} (all : ∀ p, p ∈ l) :
    gen (l.map fun p => Equiv.swap p.1 p.2) = ⊤ :=
  top_unique <| Equiv.Perm.closure_isSwap.ge.trans <|
    closure_mono fun _ ⟨u, v, _, e⟩ => List.mem_map.2 ⟨_, all (u, v), e.symm⟩

theorem Acts.mono (h : Acts K Ω) (h' : K' ≤ K) : Acts K' Ω := ⟨fun g hg => h.1 g (h' hg), fun g hg => h.2 g (h' hg)⟩

open scoped Pointwise in
/-- A finite set that the generators map into itself is invariant. -/
theorem maps_of_gens {C : Set X} (hC : C.Finite) (h : ∀ g ∈ S, ∀ x ∈ C, g • x ∈ C) (hg : g ∈ gen S) :
    ∀ x ∈ C, g • x ∈ C := fun _ hx =>
  have : gen S ≤ MulAction.stabilizer G C := gen_le.2 fun s hs =>
    (MulAction.mem_stabilizer_set_iff_smul_set_subset hC).2 (Set.smul_set_subset_iff.2 (h s hs))
  (this hg).le (Set.smul_mem_smul_set hx)

theorem Acts.finite (hΩ : Acts K Ω) : Finite K :=
  have := (List.finite_toSet Ω).to_subtype
  .of_injective (fun (g : K) (x : {x | x ∈ Ω}) => (⟨g.1 • x.1, hΩ.1 g g.2 x x.2⟩ : {x | x ∈ Ω})) fun g h e =>
    Subtype.ext (inv_mul_eq_one.1 (hΩ.2 _ (g⁻¹ * h).2 fun x hx => by
      simpa [mul_smul, inv_smul_eq_iff] using congr(($e ⟨x, hx⟩).1).symm))

/-- The index of `L ∩ K` in `K` is finite and at most `N`. -/
@[expose] def IndexLe (L K : Subgroup G) (N : ℕ) : Prop := L.relIndex K ≠ 0 ∧ L.relIndex K ≤ N

theorem relIndex_stabilizer (y : Y) : (MulAction.stabilizer G y).relIndex K = (MulAction.orbit K y).ncard :=
  MulAction.index_stabilizer K y

theorem indexLe_stabilizer {y : Y} : IndexLe (MulAction.stabilizer G y) K N ↔ (MulAction.orbit K y).encard ≤ N := by
  rw [IndexLe, relIndex_stabilizer, Set.encard_le_coe_iff_finite_ncard_le]
  refine and_congr_left fun _ => ⟨Set.finite_of_ncard_ne_zero, fun h => ?_⟩
  exact (Set.ncard_eq_zero h).not.2 (MulAction.nonempty_orbit y).ne_empty

theorem relIndex_stabilizer_le {y : Y} (short : (MulAction.orbit K y).encard ≤ N) :
    (MulAction.stabilizer G y).relIndex K ≤ N := (indexLe_stabilizer.2 short).2

private theorem encard_list_le {l : List Y} : {x | x ∈ l}.encard ≤ l.length := by
  classical rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast l.toFinset_card_le

/-- The orbit lies in a list that the group maps into itself. -/
theorem encard_orbit_le {y : Y} {l : List Y} (h : ∀ g ∈ K, ∀ y ∈ l, g • y ∈ l) (hy : y ∈ l) :
    (MulAction.orbit K y).encard ≤ l.length := by
  exact (Set.encard_le_encard (t := {x | x ∈ l}) (by rintro _ ⟨g, rfl⟩; exact h g g.2 y hy)).trans encard_list_le

end QL.PermGroup
