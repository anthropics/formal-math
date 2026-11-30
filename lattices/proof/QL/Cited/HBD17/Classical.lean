/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Design
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import QL.Cited.HBD17.Basic

/-! # Classical coherent configurations (Exercises 2.15 to 2.18 and 5.4 of [HBD17]) -/

public noncomputable section

namespace QL.Bab16

open Finset
open scoped Pointwise

variable {U : Type} {V : Finset U} {c : U → U → ℕ}

theorem IsCC.right (h : IsCC V c) {u v u' v' : U} (hu : u ∈ V) (hv : v ∈ V) (hu' : u' ∈ V) (hv' : v' ∈ V)
    (e : c u v = c u' v') : c v v = c v' v' := by
  exact h.left v hv u hu v' hv' u' hu' (h.swap u hu v hv u' hu' v' hv' e)

/-- The color of a pair knows whether the pair is in the relation `R`: the relation is a union of colors. -/
@[expose] def Knows (V : Finset U) (c : U → U → ℕ) (R : U → U → Prop) : Prop :=
  ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, c u v = c u' v' → R u v → R u' v'

variable {R S : U → U → Prop}

theorem Knows.color (P : ℕ → Prop) : Knows V c fun u v => P (c u v) := fun _ _ _ _ _ _ _ _ e h => show P _ from e ▸ h

theorem Knows.and (hR : Knows V c R) (hS : Knows V c S) : Knows V c fun u v => R u v ∧ S u v :=
  fun u hu v hv u' hu' v' hv' e h => ⟨hR u hu v hv u' hu' v' hv' e h.1, hS u hu v hv u' hu' v' hv' e h.2⟩

theorem Knows.or (hR : Knows V c R) (hS : Knows V c S) : Knows V c fun u v => R u v ∨ S u v :=
  fun u hu v hv u' hu' v' hv' e h => h.imp (hR u hu v hv u' hu' v' hv' e) (hS u hu v hv u' hu' v' hv' e)

theorem Knows.swap (h : IsCC V c) (hR : Knows V c R) : Knows V c fun u v => R v u :=
  fun u hu v hv u' hu' v' hv' e => hR v hv u hu v' hv' u' hu' (h.swap u hu v hv u' hu' v' hv' e)

theorem IsCC.knows_colorClass (h : IsCC V c) (w : U) : Knows V c fun u _ => u ∈ Bab16.colorClass V c w :=
  fun u hu v hv u' hu' v' hv' e m =>
    mem_filter.2 ⟨hu', (h.left u hu v hv u' hu' v' hv' e).symm.trans (mem_filter.1 m).2⟩

theorem IsCC.card_knows (h : IsCC V c) (hR : Knows V c R) (hS : Knows V c S) [DecidableRel R] [DecidableRel S]
    {u v u' v' : U} (hu : u ∈ V) (hv : v ∈ V) (hu' : u' ∈ V) (hv' : v' ∈ V) (e : c u v = c u' v') :
    #(V.filter fun z => R u z ∧ S z v) = #(V.filter fun z => R u' z ∧ S z v') := by
  have key {R : U → U → Prop} (hR : Knows V c R) {a b : U} (ha : a ∈ V) (hb : b ∈ V) :
      R a b ↔ ∃ x ∈ V, ∃ y ∈ V, c x y = c a b ∧ R x y :=
    ⟨fun r => ⟨a, ha, b, hb, rfl, r⟩, fun ⟨x, hx, y, hy, e, r⟩ => hR x hx y hy a ha b hb e r⟩
  rw [filter_congr fun z hz => and_congr (key hR hu hz) (key hS hz hv),
    filter_congr fun z hz => and_congr (key hR hu' hz) (key hS hz hv')]
  exact h.card_colors hu hv hu' hv' e
    fun p => (∃ x ∈ V, ∃ y ∈ V, c x y = p.1 ∧ R x y) ∧ ∃ x ∈ V, ∃ y ∈ V, c x y = p.2 ∧ S x y

/-- Exercise 2.16 (a) for two steps. -/
theorem Knows.comp (h : IsCC V c) (hR : Knows V c R) (hS : Knows V c S) :
    Knows V c fun u v => ∃ z ∈ V, R u z ∧ S z v := by
  classical
  intro u hu v hv u' hu' v' hv' e ⟨z, hz, hz'⟩
  obtain ⟨z', hz'⟩ := card_pos.1 (h.card_knows hR hS hu hv hu' hv' e ▸ card_pos.2 ⟨z, mem_filter.2 ⟨hz, hz'⟩⟩)
  exact ⟨z', mem_filter.1 hz'⟩

/-- Exercise 2.16 (a), by induction on the length of the walk: the color of `(u, v)` knows whether a walk leads from `u`
to `v`. -/
theorem Knows.walk (h : IsCC V c) (hR : Knows V c R) (sub : ∀ a b, R a b → a ∈ V) :
    Knows V c (Relation.ReflTransGen R) := by
  intro u hu v hv u' hu' v' hv' e l
  induction l generalizing v' with
  | refl => rw [h.diag u' hu' v' hv' u hu e.symm]
  | @tail w v _ r ih =>
    obtain ⟨w', hw', e₁, e₂⟩ := Knows.comp h (.color (· = c u w)) (.color (· = c w v)) u hu v hv u' hu' v' hv' e
      ⟨w, sub _ _ r, rfl, rfl⟩
    exact (ih (sub _ _ r) w' hw' e₁.symm).tail (hR w (sub _ _ r) v hv w' hw' v' hv' e₂.symm r)

theorem IsCC.card_out_knows (h : IsCC V c) (hR : Knows V c R) [DecidableRel R] {u u' : U} (hu : u ∈ V) (hu' : u' ∈ V)
    (e : c u u = c u' u') : #(V.filter (R u)) = #(V.filter (R u')) := by
  simpa using h.card_knows hR (.color fun _ => True) hu hu hu' hu' e

theorem IsCC.card_in_knows (h : IsCC V c) (hR : Knows V c R) [DecidableRel R] {u u' : U} (hu : u ∈ V) (hu' : u' ∈ V)
    (e : c u u = c u' u') : #(V.filter (R · u)) = #(V.filter (R · u')) :=
  h.card_out_knows (hR.swap h) hu hu' e

/-- The component of `y` in the graph of the color `r`. -/
@[expose] def partOf (C : Finset U) (c : U → U → ℕ) (r : ℕ) (y : U) : Finset U :=
  compOf C (fun u v => c u v = r ∨ c v u = r) y

/-- The color of `(u, v)` knows whether `v` lies in the component of `u` inside a union `C` of color classes. -/
theorem IsCC.knows_partOf (h : IsCC V c) {C : Finset U} (sub : C ⊆ V) (hC : Knows V c fun u _ => u ∈ C) (r : ℕ) :
    Knows V c fun u v => v ∈ partOf C c r u := by
  simp only [partOf, mem_compOf]
  exact (hC.swap h).and (.walk h (hC.and ((hC.swap h).and ((Knows.color (· = r)).or ((Knows.color (· = r)).swap h))))
    fun _ _ o => sub o.1)

theorem mem_parts {C P : Finset U} {r : ℕ} : P ∈ parts C c r ↔ ∃ y ∈ C, partOf C c r y = P := mem_comps

theorem eq_partOf_of_mem {C P : Finset U} {r : ℕ} {y : U} (hP : P ∈ parts C c r) (hy : y ∈ P) : P = partOf C c r y :=
  eq_compOf_of_mem (fun _ _ _ _ => Or.symm) hP hy

theorem disjoint_parts {C P P' : Finset U} {r : ℕ} (hP : P ∈ parts C c r) (hP' : P' ∈ parts C c r) (ne : P ≠ P') :
    Disjoint P P' := disjoint_comps (fun _ _ _ _ => Or.symm) hP hP' ne

private theorem filter_mem_partOf [DecidableEq U] {C : Finset U} (sub : C ⊆ V) (r : ℕ) (y : U) :
    V.filter (· ∈ partOf C c r y) = partOf C c r y :=
  filter_mem_eq_inter.trans (inter_eq_right.2 (compOf_subset.trans sub))

/-- Exercise 2.17 (a): the out-degree depends on the color of the vertex only. -/
theorem IsCC.card_out (h : IsCC V c) {u u' : U} (hu : u ∈ V) (hu' : u' ∈ V) (e : c u u = c u' u') (r : ℕ) :
    #(V.filter fun z => c u z = r) = #(V.filter fun z => c u' z = r) :=
  h.card_out_knows (.color (· = r)) hu hu' e

theorem IsCC.card_in (h : IsCC V c) {u u' : U} (hu : u ∈ V) (hu' : u' ∈ V) (e : c u u = c u' u') (r : ℕ) :
    #(V.filter fun z => c z u = r) = #(V.filter fun z => c z u' = r) :=
  h.card_in_knows (.color (· = r)) hu hu' e

/-- In a homogeneous configuration the graph of a color is biregular, with one degree (Exercise B.5 (a), Section
2.6). -/
theorem IsCC.card_out_eq_card_in (h : IsCC V c) (hom : ∀ u ∈ V, ∀ v ∈ V, c u u = c v v) {u v : U} (hu : u ∈ V)
    (hv : v ∈ V) (r : ℕ) : #(V.filter fun z => c u z = r) = #(V.filter fun z => c z v = r) := by
  exact Nat.eq_of_mul_eq_mul_left (card_pos.2 ⟨u, hu⟩) (card_mul_eq_card_mul (fun a b => c a b = r)
    (fun a ha => h.card_out ha hu (hom a ha u hu) r) fun b hb => h.card_in hb hv (hom b hb v hv) r)

/-- If `B` is a clique and `V` is not, some color, black, does not occur in `B`. -/
private theorem IsCC.exists_black (h : IsCC V c) (not : ¬Clique V c) {B : Finset U} (hB : B ⊆ V) (hC : Clique B c) :
    ∃ u ∈ V, ∃ v ∈ V, ∀ a ∈ B, ∀ b ∈ B, c a b ≠ c u v := by
  by_contra! all
  refine not fun u hu v hv u' hu' v' hv' ne ne' => ?_
  obtain ⟨a, ha, b, hb, e⟩ := all u hu v hv
  obtain ⟨a', ha', b', hb', e'⟩ := all u' hu' v' hv'
  rw [← e, ← e']
  exact hC a ha b hb a' ha' b' hb' (by rintro rfl; exact ne (h.diag u hu v hv a (hB ha) e.symm))
    (by rintro rfl; exact ne' (h.diag u' hu' v' hv' a' (hB ha') e'.symm))

/-- Exercise 2.15, for a homogeneous configuration. -/
theorem IsCC.not_clique (h : IsCC V c) (hom : ∀ u ∈ V, ∀ v ∈ V, c u u = c v v) (not : ¬Clique V c) {B : Finset U}
    (hB : B ⊆ V) (big : #V < 2 * #B) : ¬Clique B c := by
  classical
  intro hC
  obtain ⟨u, hu, v, hv, black⟩ := h.exists_black not hB hC
  have pos : 0 < #(V.filter fun z => c u z = c u v) := card_pos.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
  have black_edges_leave :
      #B * #(V.filter fun z => c u z = c u v) ≤ #(V \ B) * #(V.filter fun z => c u z = c u v) := by
    refine card_mul_le_card_mul (fun a b => c a b = c u v) (fun a ha => ?_) fun b hb => ?_
    · rw [h.card_out hu (hB ha) (hom u hu a (hB ha))]
      refine card_le_card fun z hz => ?_
      obtain ⟨hz, e⟩ := mem_filter.1 hz
      exact (mem_bipartiteAbove _).2 ⟨mem_sdiff.2 ⟨hz, fun m => black a ha z m e⟩, e⟩
    · rw [h.card_out_eq_card_in hom hu (mem_sdiff.1 hb).1]
      exact card_le_card (filter_subset_filter _ hB)
  have := Nat.le_of_mul_le_mul_right black_edges_leave pos
  have := card_sdiff_add_card_eq_card hB
  omega

/-- Exercise 2.16 (b). -/
theorem IsCC.card_parts (h : IsCC V c) (hom : ∀ u ∈ V, ∀ v ∈ V, c u u = c v v) (r : ℕ) :
    ∀ P ∈ parts V c r, ∀ P' ∈ parts V c r, #P = #P' := by
  classical
  intro P hP P' hP'
  obtain ⟨u, hu, rfl⟩ := mem_parts.1 hP
  obtain ⟨u', hu', rfl⟩ := mem_parts.1 hP'
  rw [← filter_mem_partOf Subset.rfl, ← filter_mem_partOf Subset.rfl r u']
  exact h.card_out_knows (h.knows_partOf Subset.rfl (fun _ _ _ _ _ m _ _ _ _ => m) r) hu hu' (hom u hu u' hu')

theorem IsCC.two_le_card_parts (h : IsCC V c) (hom : ∀ u ∈ V, ∀ v ∈ V, c u u = c v v) {u v : U} (hu : u ∈ V)
    (hv : v ∈ V) (ne : u ≠ v) : ∀ P ∈ parts V c (c u v), 2 ≤ #P := by
  intro P hP
  rw [h.card_parts hom _ P hP _ (compOf_mem_comps hu)]
  exact one_lt_card.2 ⟨u, mem_compOf_self hu, v, mem_compOf.2 ⟨hv, .single ⟨hu, hv, .inl rfl⟩⟩, ne⟩

/-- Exercise 2.18: the graph between the class of `x` and the components of the color `red` in the class of `y` is
semiregular. -/
theorem IsCC.semiregular_parts (h : IsCC V c) (x y : U) (red green : ℕ) :
    (∀ u ∈ Bab16.colorClass V c x, ∀ u' ∈ Bab16.colorClass V c x,
      #((parts (Bab16.colorClass V c y) c red).filter fun P => ∃ z ∈ P, c u z = green) =
        #((parts (Bab16.colorClass V c y) c red).filter fun P => ∃ z ∈ P, c u' z = green)) ∧
    ∀ P ∈ parts (Bab16.colorClass V c y) c red, ∀ P' ∈ parts (Bab16.colorClass V c y) c red,
      #((Bab16.colorClass V c x).filter fun u => ∃ z ∈ P, c u z = green) =
        #((Bab16.colorClass V c x).filter fun u => ∃ z ∈ P', c u z = green) := by
  classical
  have sub (w : U) : Bab16.colorClass V c w ⊆ V := filter_subset _ _
  have part := (h.knows_partOf (sub y) (h.knows_colorClass y) red).swap h
  have col : Knows V c fun u v => c u v = green := .color (· = green)
  have inV {w z : U} (hz : z ∈ partOf (Bab16.colorClass V c y) c red w) : z ∈ V := sub y (compOf_subset hz)
  refine ⟨fun u hu u' hu' => ?_, fun P hP P' hP' => ?_⟩
  · by_cases ex : ∃ u₀ ∈ V, ∃ w₀ ∈ Bab16.colorClass V c y, c u₀ w₀ = green
    swap
    · push Not at ex
      have none (u) (hu : u ∈ V) :
          (parts (Bab16.colorClass V c y) c red).filter (fun P => ∃ z ∈ P, c u z = green) = ∅ :=
        filter_eq_empty_iff.2 fun P hP ⟨z, hz, e⟩ => ex u hu z (subset_of_mem_comps hP hz) e
      rw [none u (sub x hu), none u' (sub x hu')]
    obtain ⟨u₀, hu₀, w₀, hw₀, e₀⟩ := ex
    set edgesPerPart := #(V.filter fun z => c u₀ z = green ∧ z ∈ partOf (Bab16.colorClass V c y) c red w₀)
    have pos : 0 < edgesPerPart := card_pos.2 ⟨w₀, mem_filter.2 ⟨sub y hw₀, e₀, mem_compOf_self hw₀⟩⟩
    have deg (u) (hu : u ∈ V) : #(V.filter fun z => c u z = green ∧ z ∈ Bab16.colorClass V c y) =
        #((parts (Bab16.colorClass V c y) c red).filter fun P => ∃ z ∈ P, c u z = green) * edgesPerPart := by
      have : V.filter (fun z => c u z = green ∧ z ∈ Bab16.colorClass V c y) =
          ((parts (Bab16.colorClass V c y) c red).filter fun P => ∃ z ∈ P, c u z = green).biUnion
            fun P => V.filter fun z => c u z = green ∧ z ∈ P := by
        ext z
        simp only [mem_filter (s := V), mem_biUnion, mem_filter (s := parts _ _ _)]
        exact ⟨fun ⟨hz, e, m⟩ => have ⟨P, hP, o⟩ := exists_mem_comps m; ⟨P, ⟨hP, z, o, e⟩, hz, e, o⟩,
          fun ⟨P, ⟨hP, _⟩, hz, e, o⟩ => ⟨hz, e, subset_of_mem_comps hP o⟩⟩
      rw [this, card_biUnion, sum_const_nat]
      · intro P hP
        obtain ⟨hP, w, hw, e⟩ := mem_filter.1 hP
        rw [eq_partOf_of_mem hP hw]
        exact h.card_knows col part hu (sub y (subset_of_mem_comps hP hw)) hu₀ (sub y hw₀) (e.trans e₀.symm)
      · intro P hP P' hP' ne
        exact disjoint_left.2 fun z hz hz' => disjoint_left.1
          (disjoint_parts (mem_filter.1 hP).1 (mem_filter.1 hP').1 ne) (mem_filter.1 hz).2.2 (mem_filter.1 hz').2.2
    refine Nat.eq_of_mul_eq_mul_right pos ?_
    rw [← deg u (sub x hu), ← deg u' (sub x hu')]
    exact h.card_out_knows (col.and ((h.knows_colorClass y).swap h)) (sub x hu) (sub x hu') (colorClass_hom u hu u' hu')
  · obtain ⟨w, hw, rfl⟩ := mem_parts.1 hP
    obtain ⟨w', hw', rfl⟩ := mem_parts.1 hP'
    have e (w : U) :
        (Bab16.colorClass V c x).filter (fun u => ∃ z ∈ partOf (Bab16.colorClass V c y) c red w, c u z = green) =
        V.filter fun u => u ∈ Bab16.colorClass V c x ∧
          ∃ z ∈ V, c u z = green ∧ z ∈ partOf (Bab16.colorClass V c y) c red w := by
      ext u
      simp only [mem_filter (s := V), mem_filter (s := Bab16.colorClass V c x)]
      exact ⟨fun ⟨hu, z, hz, e⟩ => ⟨sub x hu, hu, z, inV hz, e, hz⟩, fun ⟨_, hu, z, _, e, hz⟩ => ⟨hu, z, hz, e⟩⟩
    rw [e, e]
    exact h.card_in_knows ((h.knows_colorClass x).and (.comp h col part)) (sub y hw) (sub y hw')
      (colorClass_hom w hw w' hw')

/-- Exercise 5.4: a twin class of a nontrivial semiregular bipartite graph has at most half of the vertices. -/
theorem two_mul_card_twins_le {W : Type} [DecidableEq W] {V₁ : Finset U} {V₂ : Finset W} {r : U → W → Prop}
    [DecidableRel r] (reg₁ : ∀ u ∈ V₁, ∀ u' ∈ V₁, #(V₂.filter (r u)) = #(V₂.filter (r u')))
    (reg₂ : ∀ w ∈ V₂, ∀ w' ∈ V₂, #(V₁.filter (r · w)) = #(V₁.filter (r · w')))
    (ne : ∃ u ∈ V₁, ∃ w ∈ V₂, r u w) (ne' : ∃ u ∈ V₁, ∃ w ∈ V₂, ¬r u w) {v : U} (hv : v ∈ V₁) :
    2 * #(V₁.filter fun u => V₂.filter (r u) = V₂.filter (r v)) ≤ #V₁ := by
  obtain ⟨u, hu, w, hw, e⟩ := ne
  obtain ⟨u', hu', w', hw', e'⟩ := ne'
  obtain ⟨a, edge⟩ := card_pos.1 (reg₁ u hu v hv ▸ card_pos.2 ⟨w, mem_filter.2 ⟨hw, e⟩⟩)
  obtain ⟨b, hb, nonedge⟩ : ∃ b ∈ V₂, ¬r v b := by
    by_contra! all
    exact e' (card_filter_eq_iff.1 ((reg₁ u' hu' v hv).trans (card_filter_eq_iff.2 all)) w' hw')
  have le_degree : #(V₁.filter fun u => V₂.filter (r u) = V₂.filter (r v)) ≤ #(V₁.filter (r · a)) :=
    card_le_card (monotone_filter_right _ fun z _ hz => (mem_filter.1 (hz ▸ edge : a ∈ V₂.filter (r z))).2)
  have le_degree_compl : #(V₁.filter fun u => V₂.filter (r u) = V₂.filter (r v)) ≤ #(V₁.filter (¬r · b)) :=
    card_le_card (monotone_filter_right _ fun z _ hz o =>
      nonedge (mem_filter.1 (hz ▸ mem_filter.2 ⟨hb, o⟩ : b ∈ V₂.filter (r v))).2)
  have := reg₂ a (mem_filter.1 edge).1 b hb
  have := card_filter_add_card_filter_not (s := V₁) (r · b)
  omega

section
variable {C : Finset U} {key : U → ℕ} {m : ℕ} {u v : U}

theorem sup_id_mem {s : Finset ℕ} (h : s.Nonempty) : s.sup id ∈ s :=
  have ⟨_, mem, same⟩ := exists_mem_eq_sup s h id; same ▸ mem

/-- An edge of the reddest color whose graph is not connected. -/
theorem exists_reddest (h : (disconnected C c).Nonempty) :
    ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ c u v = (disconnected C c).sup id ∧ 2 ≤ #(parts C c (c u v)) := by
  obtain ⟨color, two⟩ := mem_filter.1 (sup_id_mem h)
  obtain ⟨⟨u, v⟩, edge, same⟩ := mem_image.1 color
  obtain ⟨hu, hv, ne⟩ := mem_offDiag.1 edge
  exact ⟨u, hu, v, hv, ne, same, same ▸ two⟩

theorem card_parts_lt_two (h : ¬(disconnected C c).Nonempty) (hu : u ∈ C) (hv : v ∈ C) (ne : u ≠ v) :
    #(parts C c (c u v)) < 2 :=
  not_le.1 fun two => h ⟨c u v, mem_filter.2 ⟨mem_image.2 ⟨(u, v), mem_offDiag.2 ⟨hu, hv, ne⟩, rfl⟩, two⟩⟩

theorem bigClass_subset : bigClass m V key ⊆ V := filter_subset ..

theorem bigClass_eq (le : #V ≤ m) (hv : v ∈ bigClass m V key) : bigClass m V key = V.filter fun w => key w = key v := by
  classical
  obtain ⟨hv, big⟩ := mem_filter.1 hv
  refine filter_large_eq (cl := fun v => V.filter fun w => key w = key v) (P := fun n => 2 * m < 3 * n)
    (fun _ => filter_subset ..) (fun u hu => mem_filter.2 ⟨hu, rfl⟩) (fun u _ w hw => ?_) (by omega) hv big
  rw [(mem_filter.1 hw).2]

/-- The dominant class of the vertices, if there is one, is a color class. -/
theorem exists_colorClass (le : #V ≤ m) (h : bigClass m V (fun v => c v v) ≠ ∅) :
    ∃ v ∈ V, bigClass m V (fun v => c v v) = colorClass V c v ∧ 2 * m < 3 * #(colorClass V c v) :=
  have ⟨v, hv⟩ := nonempty_of_ne_empty h
  ⟨v, bigClass_subset hv, bigClass_eq le hv, (mem_filter.1 hv).2⟩

variable {H : Type} [Group H] [MulAction H U] [DecidableEq U] (g : H)

@[canonical] theorem bigClass_smul : bigClass m (g • V) key = g • bigClass m V fun v => key (g • v) := by
  canonicity [bigClass]

@[canonical] theorem parts_smul (r : ℕ) : parts (g • C) c r = g • parts C (fun u v => c (g • u) (g • v)) r :=
  comps_image fun _ _ _ _ => .rfl

end

/-! ## Time -/

derive_poly parts bigClass
derive_poly disconnected pairColors violets blues Clique given [DecidableEq U]

derive_poly slice

end QL.Bab16
