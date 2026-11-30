/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Course.Walk
public import QL.Run.Texts.Repeat
public import QL.Run.Texts.Ask
import QL.Cited.HBD17.Classical
import QL.Cited.HBD17.Shapes
public import QL.Cited.HBD17.Design
public import QL.Cited.HBD17.Basic

/-! # Coherent Split-or-Johnson (Proposition 5.8 of [HBD17]) -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise

variable {Ω : Type} [DecidableEq Ω]

/-! `imprimitive` and `coherentSplit` are defined here: what the texts of these names return. -/

derive_text Text.imprimitive Text.coherentSplit (def value : Alg.Always)

section
variable {Γ V C C₁ C₂ : Finset (Finset Ω)} {c c' : Finset Ω → Finset Ω → ℕ} {N N' m m' : ℕ}

/-! ## The outcomes -/

/-- Good structures and valid graphs. -/
structure Fine (Γ : Finset (Finset Ω)) (s : Finset (Shape Ω ⊕ Graph Ω)) : Prop where
  good : ∀ Z, .inl Z ∈ s → Z.Good Γ
  valid : ∀ Y, .inr Y ∈ s → Y.Valid Γ

/-- At most `N` good structures and valid graphs with `|V₂| ≤ 2m/3`. -/
structure Shrunk (Γ : Finset (Finset Ω)) (N m : ℕ) (s : Finset (Shape Ω ⊕ Graph Ω)) : Prop extends Fine Γ s where
  card_le : #s ≤ N
  shrinks : ∀ Y, .inr Y ∈ s → 3 * #Y.V₂ ≤ 2 * m

namespace Shrunk

variable {α : Type} {s : Finset α}

theorem mono {t : Finset (Shape Ω ⊕ Graph Ω)} (h : Shrunk Γ N m t) (hN : N ≤ N') (hm : m ≤ m') : Shrunk Γ N' m' t :=
  ⟨h.toFine, h.card_le.trans hN, fun Y hY => (h.shrinks Y hY).trans (by omega)⟩

theorem empty : Shrunk Γ N m ∅ := ⟨⟨by simp, by simp⟩, Nat.zero_le _, by simp⟩

theorem biUnion {f : α → Finset (Shape Ω ⊕ Graph Ω)} (h : ∀ a ∈ s, Shrunk Γ N m (f a)) :
    Shrunk Γ (#s * N) m (s.biUnion f) := by
  refine ⟨⟨?_, ?_⟩, card_biUnion_le_card_mul _ _ _ fun a ha => (h a ha).card_le, ?_⟩ <;> simp only [mem_biUnion] <;>
    rintro _ ⟨a, ha, mem⟩
  exacts [(h a ha).good _ mem, (h a ha).valid _ mem, (h a ha).shrinks _ mem]

theorem of_shapes {𝒳 : Finset (Shape Ω)} (good : ∀ Z ∈ 𝒳, Z.Good Γ) (card : #𝒳 ≤ N) : Shrunk Γ N m (𝒳.disjSum ∅) :=
  ⟨⟨by simpa using good, by simp⟩, by simpa using card, by simp⟩

theorem colorOpt (hV : V ⊆ Γ) (key : Finset Ω → ℕ) : Shrunk Γ 1 m ((colorOpt Γ V key).disjSum ∅) :=
  of_shapes (fun _ => good_colorOpt hV) card_opt_le

theorem partsOpt (hΓ : Tiles Γ) (P : Finset (Finset (Finset Ω))) : Shrunk Γ 1 m ((partsOpt Γ P).disjSum ∅) :=
  of_shapes (fun _ => good_partsOpt hΓ) card_opt_le

theorem graphOpts (X : α → Graph Ω) : Shrunk Γ #s m (disjSum ∅ (s.biUnion fun a => graphOpt Γ m (X a))) := by
  refine ⟨⟨by simp, ?_⟩, ?_, ?_⟩
  · simp +contextual [graphOpt]
  · simpa using card_biUnion_le_card_mul s (fun a => graphOpt Γ m (X a)) 1 fun _ _ => card_opt_le
  · simp +contextual [graphOpt]

theorem graphOpt (X : Graph Ω) : Shrunk Γ 1 m (disjSum ∅ (graphOpt Γ m X)) := by
  simpa using graphOpts (s := {()}) fun _ => X

end Shrunk

theorem shrunk_coherentSplit (hΓ : Tiles Γ) (hC : C₁ ⊆ Γ) : Shrunk Γ (#C₂ + 1) #C₂ (coherentSplit Γ C₁ C₂ c) := by
  unfold coherentSplit imprimitive
  split_ifs
  · exact (Shrunk.partsOpt hΓ _).mono (by omega) le_rfl
  · refine .of_shapes (fun Z hZ => (mem_biUnion.1 hZ).elim fun _ color => good_colorOpt hC color.2) ?_
    exact (card_biUnion_le_card_mul _ _ 1 fun _ _ => card_opt_le).trans (by omega)
  · exact (Shrunk.graphOpts _).mono (card_comps_le.trans (Nat.le_succ _)) le_rfl
  · exact (Shrunk.graphOpt _).mono (by omega) le_rfl
  · exact (Shrunk.graphOpts _).mono (by omega) le_rfl

@[canonical] theorem coherentSplit_smul (g : Perm Ω) :
    coherentSplit (g • Γ) (g • C₁) (g • C₂) c = g • coherentSplit Γ C₁ C₂ fun u v => c (g • u) (g • v) := by
  canonicity [coherentSplit, imprimitive, blockGraphs, contracted, blueGraphs, disconnected, pairColors, blues, violets]

theorem colorOpt_nonempty {key : Finset Ω → ℕ} (hV : V ⊆ Γ) (large : #Γ ≤ 3 * #V) (none : bigClass #Γ V key = ∅) :
    (colorOpt Γ V key).Nonempty :=
  opt_nonempty.2 ⟨three_mul_card_sdiff_le hV large, fun _ hv => not_lt.1 (filter_eq_empty_iff.1 none hv)⟩

/-- The components of the reddest color whose graph is not connected partition `C` (the remark before Theorem 5.3). -/
theorem partsOpt_nonempty (hC : C ⊆ Γ) (hc : IsCC C c) (hom : ∀ u ∈ C, ∀ v ∈ C, c u u = c v v) (large : #Γ ≤ 3 * #C)
    (h : (disconnected C c).Nonempty) : (partsOpt Γ (parts C c ((disconnected C c).sup id))).Nonempty := by
  obtain ⟨u, hu, v, hv, ne, reddest, two⟩ := exists_reddest h
  refine reddest ▸ opt_nonempty.2 ⟨fun _ hp => (subset_of_mem_comps hp).trans hC, fun _ hp _ hq => disjoint_parts hp hq,
    hc.card_parts hom _, hc.two_le_card_parts hom hu hv ne, two, ?_⟩
  rw [parts, biUnion_comps, card_sdiff_of_subset hC]
  omega

end

/-! ## One of the choices succeeds -/

variable {Γ : Finset (Finset Ω)} {c : Finset Ω → Finset Ω → ℕ}

section
variable {X : Graph Ω} {W₁ W₂ : Finset (Finset Ω)} {r : Finset Ω → Finset Ω → Prop} [DecidableRel r]

theorem Graph.neighbors_of {u : Finset Ω} (hu : u ∈ W₁) : (Graph.of W₁ W₂ r).neighbors u = W₂.filter (r u) := by
  ext; simp +contextual [Graph.neighbors, Graph.of, hu]

theorem Graph.twinClass_of {v : Finset Ω} (hv : v ∈ W₁) :
    (Graph.of W₁ W₂ r).twinClass v = W₁.filter fun u => W₂.filter (r u) = W₂.filter (r v) :=
  filter_congr fun _ hu => by rw [Graph.neighbors_of (W₁ := W₁) hu, Graph.neighbors_of hv]

/-- A graph on parts of the two sides of a valid graph. -/
theorem Graph.Valid.of_subset (hX : X.Valid Γ) (h₁ : W₁ ⊆ X.V₁) (h₂ : W₂ ⊆ X.V₂) (large : #Γ ≤ 3 * #W₁)
    (twins : ∀ v ∈ W₁, 3 * #((Graph.of W₁ W₂ r).twinClass v) ≤ 2 * #Γ) : (Graph.of W₁ W₂ r).Valid Γ where
  sub := h₁.trans hX.sub
  large := large
  small := le_trans (Nat.mul_le_mul_left 3 (card_le_card h₂)) hX.small
  tiles := hX.tiles.mono h₂
  union B hB := hX.union B (h₂ hB)
  outside B hB v hv := hX.outside B (h₂ hB) v (h₁ hv)
  edges := filter_subset _ _
  twins := twins

end

/-- Every vertex with the color of `v` is the end of an edge with the color of `(u, v)`. -/
private theorem IsCC.exists_in {U : Type} {V : Finset U} {c : U → U → ℕ} (h : IsCC V c) {u v w : U} (hu : u ∈ V)
    (hv : v ∈ V) (hw : w ∈ V) (e : c w w = c v v) : ∃ z ∈ V, c z w = c u v := by
  rw [← filter_nonempty_iff, ← card_pos, h.card_in hw hv e]
  exact card_pos.2 ⟨u, mem_filter.2 ⟨hu, rfl⟩⟩

section
variable {X : Graph Ω} {x y : Finset Ω}

local notation "V₁₂" => Graph.V₁ X ∪ Graph.V₂ X
local notation "C₁" => colorClass (Graph.V₁ X) c x
local notation "C₂" => colorClass (Graph.V₂ X) c y
local notation "violet" => c x y
local notation "L_violet " w:max => Finset.filter (fun u => c u w = c x y) (Graph.V₁ X)

variable (Γ c X x y) in
/-- The setting of Proposition 5.8 once the color of `(x, y)`, violet, is known to have a large degree. -/
structure Violet : Prop where
  tiles : Tiles Γ
  valid : X.Valid Γ
  cc : IsCC V₁₂ c
  sep : ∀ u ∈ X.V₁, ∀ v ∈ X.V₂, c u u ≠ c v v
  hx : x ∈ X.V₁
  hy : y ∈ X.V₂
  big : 2 * #Γ < 3 * #C₁
  degree : 2 * #Γ < 3 * #(L_violet y)
  green : ∃ u ∈ C₁, ∃ v ∈ C₂, c u v ≠ violet

namespace Violet
variable {u v w y₁ y₂ y' : Finset Ω} {p : Finset Ω → Prop} [DecidablePred p] (h : Violet Γ c X x y)
include h

private theorem filter_left (hp : ∀ u ∈ V₁₂, p u → c u u = c x x) : (V₁₂).filter p = X.V₁.filter p := by
  rw [filter_union, filter_false_of_mem (s := X.V₂), union_empty]
  exact fun v hv pv => h.sep x h.hx v hv (hp v (mem_union_right _ hv) pv).symm

private theorem filter_right (hp : ∀ v ∈ V₁₂, p v → c v v = c y y) : (V₁₂).filter p = X.V₂.filter p := by
  rw [filter_union, filter_false_of_mem (s := X.V₁), empty_union]
  exact fun u hu pu => h.sep u hu y h.hy (hp u (mem_union_left _ hu) pu)

/-- Violet edges lead from the color class of `x` to that of `y`. -/
private theorem ends (hu : u ∈ V₁₂) (hw : w ∈ V₁₂) (e : c u w = violet) : c u u = c x x ∧ c w w = c y y :=
  ⟨h.cc.left u hu w hw x (mem_union_left _ h.hx) y (mem_union_right _ h.hy) e,
    h.cc.right hu hw (mem_union_left _ h.hx) (mem_union_right _ h.hy) e⟩

private theorem isCC_right : IsCC C₂ c := by
  simpa only [colorClass, h.filter_right fun _ _ => id] using h.cc.colorClass y

/-- The number of common violet neighbors depends on the color of the pair only. -/
private theorem card_common {v' w' : Finset Ω} (hw : w ∈ X.V₂) (hv : v ∈ X.V₂) (hw' : w' ∈ X.V₂) (hv' : v' ∈ X.V₂)
    (e : c w v = c w' v') :
    #((L_violet v).filter (c · w = violet)) = #((L_violet v').filter (c · w' = violet)) := by
  have whole {w v : Finset Ω} (hv : v ∈ X.V₂) :
      (L_violet v).filter (c · w = violet) = (V₁₂).filter fun u => c u w = violet ∧ c u v = violet := by
    rw [filter_comm, filter_filter, h.filter_left fun u hu e => (h.ends hu (mem_union_right _ hv) e.2).1]
  rw [whole hv, whole hv']
  exact h.cc.card_knows ((Knows.color (· = violet)).swap h.cc) (.color (· = violet)) (mem_union_right _ hw)
    (mem_union_right _ hv) (mem_union_right _ hw') (mem_union_right _ hv') e

/-- The degree `d_violet` does not depend on the vertex. -/
private theorem card_eq (hw : w ∈ C₂) : #(L_violet w) = #(L_violet y) := by
  obtain ⟨hw, color⟩ := mem_colorClass.1 hw
  simpa only [filter_filter, and_self] using h.card_common hw hw h.hy h.hy color

/-- A large part of `Γ` meets `L_violet(w)`. -/
private theorem exists_violet {T : Finset (Finset Ω)} (hw : w ∈ C₂) (sub : T ⊆ X.V₁) (large : 2 * #Γ < 3 * #T) :
    ∃ u ∈ T, c u w = violet := by
  have degree : 2 * #Γ < 3 * #(L_violet w) := h.card_eq hw ▸ h.degree
  obtain ⟨u, hu⟩ := inter_nonempty_of_card_lt_card_add_card (t := T) (u := L_violet w) (sub.trans h.valid.sub)
    ((filter_subset ..).trans h.valid.sub) (by omega)
  exact ⟨u, (mem_inter.1 hu).1, (mem_filter.1 (mem_inter.1 hu).2).2⟩

/-- The contracted graph of Exercise 2.18, between `C₁` and the red components of `C₂`. -/
private theorem valid_contracted {red green : ℕ} (twins : ∀ v ∈ C₁, 3 * #((C₁).filter fun u =>
      ((parts C₂ c red).filter fun B => ∃ z ∈ B, c u z = green) =
        (parts C₂ c red).filter fun B => ∃ z ∈ B, c v z = green) ≤ 2 * #Γ) :
    (contracted C₁ C₂ c (parts C₂ c red) green).Valid Γ := by
  have sub₁ : C₁ ⊆ Γ := colorClass_subset.trans h.valid.sub
  have sub₂ (B) (hB : B ∈ parts C₂ c red) : B ⊆ X.V₂ := (subset_of_mem_comps hB).trans colorClass_subset
  have members {B} (hB : B ∈ parts C₂ c red) : B.sup id ⊆ (Γ.filter fun a => ∃ z ∈ B, a ⊆ z).sup id :=
    Finset.sup_le fun z hz => (h.valid.union z (sub₂ B hB hz)).le.trans
      (sup_mono (monotone_filter_right _ fun a _ inside => ⟨z, hz, inside⟩))
  have edge {B} (hB : B ∈ parts C₂ c red) (u) :
      (∃ z ∈ B, c u z = green) ↔ ∃ z ∈ C₂, z ⊆ B.sup id ∧ c u z = green :=
    ⟨fun ⟨z, hz, e⟩ => ⟨z, subset_of_mem_comps hB hz, le_sup (f := id) hz, e⟩, fun ⟨z, hz, inside, e⟩ =>
      ⟨z, (h.valid.tiles.subset_sup_iff (sub₂ B hB) (colorClass_subset hz)).1 inside, e⟩⟩
  refine ⟨sub₁, ?_, ?_, ?_, forall_mem_image.2 fun B hB => ?_, forall_mem_image.2 fun B hB v hv inside => ?_,
    filter_subset .., fun v hv => ?_⟩
  · exact show #Γ ≤ 3 * #C₁ by have := h.big; omega
  · grw [← h.valid.small, ← card_le_card (colorClass_subset (c := c) (w := y))]
    exact Nat.mul_le_mul_left 3 (card_image_le.trans card_comps_le)
  · exact h.valid.tiles.image_sup sub₂ (fun _ => nonempty_of_mem_comps) (fun _ hB _ => disjoint_parts hB)
      (h.isCC_right.card_parts colorClass_hom red)
  · refine subset_antisymm ((members hB).trans (sup_mono ?_)) (Finset.sup_le fun a ha => (mem_filter.1 ha).2)
    exact monotone_filter_right _ fun a _ ⟨z, hz, inside⟩ => inside.trans (le_sup (f := id) hz)
  · obtain ⟨-, z, hz, inside⟩ :=
      mem_filter.1 ((h.tiles.subset_sup_iff (filter_subset ..) (sub₁ hv)).1 (inside.trans (members hB)))
    exact h.valid.outside z (sub₂ B hB hz) v (colorClass_subset hv) inside
  · grw [contracted, Graph.twinClass_of (W₁ := C₁) hv, ← twins v hv]
    gcongr with u hu
    refine fun same => filter_congr fun B hB => ?_
    simpa only [edge hB, mem_filter, mem_image_of_mem _ hB, true_and] using Finset.ext_iff.1 same (B.sup id)

/-- The case of an imprimitive `X[C₂]`. -/
private theorem imprimitive_nonempty (h₁ : y₁ ∈ C₂) (h₂ : y₂ ∈ C₂) (ne : y₁ ≠ y₂) (two : 2 ≤ #(parts C₂ c (c y₁ y₂))) :
    (imprimitive Γ C₁ C₂ c (c y₁ y₂) violet).Nonempty := by
  unfold imprimitive
  split_ifs with found
  · exact found
  set P := parts C₂ c (c y₁ y₂) with hP
  have big := h.big
  have le₁ : #C₁ ≤ #Γ := card_le_card (colorClass_subset.trans h.valid.sub)
  have count {B} (hB : B ∈ P) : #P * #B = #C₂ :=
    calc #P * #B = ∑ B' ∈ P, #B' :=
          (sum_const_nat fun B' hB' => h.isCC_right.card_parts colorClass_hom _ B' hB' B hB).symm
      _ = #C₂ := sum_card_comps fun _ _ _ _ => Or.symm
  have twins B (hB : B ∈ P) : ∃ v ∈ C₁,
      2 * #Γ < 3 * #((C₁).filter fun u => B.filter (c u · = violet) = B.filter (c v · = violet)) := by
    by_contra! few
    refine found (biUnion_nonempty.2 ⟨B, hB, opt_nonempty.2 ⟨?_, ?_⟩⟩)
    · exact h.valid.of_subset colorClass_subset ((subset_of_mem_comps hB).trans colorClass_subset) (by omega)
        fun v hv => by simpa only [Graph.twinClass_of hv] using few v hv
    · have half : 2 * #B ≤ #C₂ := (Nat.mul_le_mul_right _ two).trans_eq (count hB)
      exact show 3 * #B ≤ _ by omega
  have others : ((pairColors C₁ C₂ c).erase violet).Nonempty :=
    have ⟨u, hu, v, hv, green⟩ := h.green
    ⟨c u v, mem_erase.2 ⟨green, mem_image.2 ⟨(u, v), mk_mem_product hu hv, rfl⟩⟩⟩
  obtain ⟨green, color⟩ := mem_erase.1 (sup_id_mem others)
  obtain ⟨⟨u, v⟩, pair, same⟩ := mem_image.1 color
  obtain ⟨hu, hv⟩ := mem_product.1 pair
  rw [← same] at green ⊢
  dsimp only at hu hv green ⊢
  have hB : partOf C₂ c (c y₁ y₂) v ∈ P := compOf_mem_comps hv
  have nonempty : ∃ t ∈ C₁, ∃ B ∈ P, ∃ z ∈ B, c t z = c u v := ⟨u, hu, _, hB, v, mem_compOf_self hv, rfl⟩
  have incomplete : ∃ t ∈ C₁, ∃ B ∈ P, ¬∃ z ∈ B, c t z = c u v := by
    obtain ⟨t, ht, many⟩ := twins _ hB
    refine ⟨t, ht, _, hB, fun ⟨z, hz, edge⟩ => green ?_⟩
    obtain ⟨t', twin, edge'⟩ := h.exists_violet (compOf_subset hz) ((filter_subset ..).trans colorClass_subset) many
    rw [← edge]
    exact (mem_filter.1 ((mem_filter.1 twin).2.le (mem_filter.2 ⟨hz, edge'⟩))).2
  have semiregular := h.cc.semiregular_parts x y (c y₁ y₂) (c u v)
  rw [show colorClass V₁₂ c x = C₁ from h.filter_left fun _ _ => id,
    show colorClass V₁₂ c y = C₂ from h.filter_right fun _ _ => id] at semiregular
  refine opt_nonempty.2 ⟨h.valid_contracted fun t ht => ?_, ?_⟩
  · have half := two_mul_card_twins_le semiregular.1 semiregular.2 nonempty incomplete ht
    omega
  · have half : #P * 2 ≤ #C₂ :=
      (Nat.mul_le_mul_left _ (h.isCC_right.two_le_card_parts colorClass_hom h₁ h₂ ne _ hB)).trans_eq (count hB)
    have image_le : #(P.image (·.sup id)) ≤ #P := card_image_le
    exact show 3 * #(P.image (·.sup id)) ≤ _ by omega

/-- Blue is the color of an edge `(y', y)` of `C₂`, and its degree is small. -/
private theorem exists_blue (not : ¬Clique C₂ c) :
    ∃ y' ∈ C₂, y' ≠ y ∧ c y' y = (blues C₂ c).sup id ∧ 2 * #((C₂).filter (c · y = c y' y)) ≤ #C₂ := by
  have hy : y ∈ C₂ := mem_colorClass.2 ⟨h.hy, rfl⟩
  have mem_blues {u v} (hu : u ∈ C₂) (hv : v ∈ C₂) (ne : u ≠ v) (small : 2 * #((C₂).filter (c · y = c u v)) ≤ #C₂) :
      c u v ∈ blues C₂ c :=
    mem_filter.2 ⟨mem_image.2 ⟨(u, v), mem_offDiag.2 ⟨hu, hv, ne⟩, rfl⟩,
      fun z hz => by rwa [h.isCC_right.card_in hz hy (colorClass_hom z hz y hy)]⟩
  have some_blue : (blues C₂ c).Nonempty := by
    simp only [Clique, not_forall] at not
    obtain ⟨u, hu, v, hv, u', hu', v', hv', ne, ne', colors⟩ := not
    have degrees : #((C₂).filter (c · y = c u v)) + #((C₂).filter (c · y = c u' v')) ≤ #C₂ :=
      card_filter_add_le fun _ _ e e' => colors (e.symm.trans e')
    by_cases small : 2 * #((C₂).filter (c · y = c u v)) ≤ #C₂
    exacts [⟨_, mem_blues hu hv ne small⟩, ⟨_, mem_blues hu' hv' ne' (by omega)⟩]
  obtain ⟨color, small⟩ := mem_filter.1 (sup_id_mem some_blue)
  obtain ⟨⟨u, v⟩, edge, bluest⟩ := mem_image.1 color
  obtain ⟨hu, hv, ne⟩ := mem_offDiag.1 edge
  obtain ⟨z, hz, blue⟩ := h.isCC_right.exists_in hu hv hy (colorClass_hom y hy v hv)
  refine ⟨z, hz, fun eq => ne (h.isCC_right.diag u hu v hv y hy (by rw [← blue, eq])), blue.trans bluest, ?_⟩
  exact (blue.trans bluest).symm ▸ small y hy

/-- If `L_violet(y) ⊆ L_violet(y')`, the ends of all blue edges are twins, and so are all vertices of `C₂`. -/
private theorem exists_not_violet (hy' : y' ∈ C₂) (connected : #(parts C₂ c (c y' y)) ≤ 1) :
    ∃ u ∈ L_violet y, c u y' ≠ violet := by
  by_contra! all
  have blue_twins {w v} (hw : w ∈ C₂) (hv : v ∈ C₂) (blue : c w v = c y' y) : L_violet v = L_violet w := by
    have common := h.card_common (colorClass_subset hw) (colorClass_subset hv) (colorClass_subset hy') h.hy blue
    rw [filter_true_of_mem all, ← h.card_eq hv, card_filter_eq_iff] at common
    refine eq_of_subset_of_card_le (fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).1, common u hu⟩) ?_
    rw [h.card_eq hw, h.card_eq hv]
  have twins {v} (hv : v ∈ C₂) : L_violet v = L_violet y := by
    have linked : v ∈ partOf C₂ c (c y' y) y :=
      (card_le_one.1 connected _ (compOf_mem_comps hv) _ (compOf_mem_comps (mem_colorClass.2 ⟨h.hy, rfl⟩))).le
        (mem_compOf_self hv)
    refine closureIn_induction (P := fun v => L_violet v = L_violet y) (by simp) (fun a ha b hb blue twin => ?_) linked
    rw [← twin]
    exact blue.elim (blue_twins ha hb) fun blue => (blue_twins hb ha blue).symm
  obtain ⟨u, hu, v, hv, green⟩ := h.green
  obtain ⟨hu, color⟩ := mem_colorClass.1 hu
  obtain ⟨w, hw, edge⟩ : ∃ w ∈ V₁₂, c u w = violet := by
    rw [← filter_nonempty_iff, ← card_pos, h.cc.card_out (mem_union_left _ hu) (mem_union_left _ h.hx) color]
    exact card_pos.2 ⟨y, mem_filter.2 ⟨mem_union_right _ h.hy, rfl⟩⟩
  have hw : w ∈ C₂ :=
    (h.filter_right fun _ _ => id).le (mem_filter.2 ⟨hw, (h.ends (mem_union_left _ hu) hw edge).2⟩)
  have neighbor : u ∈ L_violet w := mem_filter.2 ⟨hu, edge⟩
  rw [twins hw, ← twins hv] at neighbor
  exact green (mem_filter.1 neighbor).2

/-- The case of a primitive `X[C₂]`. -/
private theorem blueGraphs_nonempty (not : ¬Clique C₂ c) (primitive : ¬(disconnected C₂ c).Nonempty) :
    (blueGraphs Γ C₁ C₂ c violet ((blues C₂ c).sup id)).Nonempty := by
  obtain ⟨y', hy', ne, bluest, small⟩ := h.exists_blue not
  have hy : y ∈ C₂ := mem_colorClass.2 ⟨h.hy, rfl⟩
  have sources₁ : (C₁).filter (c · y = violet) = L_violet y := by
    rw [colorClass, filter_filter]
    exact filter_congr fun u hu =>
      and_iff_right_of_imp fun e => (h.ends (mem_union_left _ hu) (mem_union_right _ h.hy) e).1
  have sources₂ : (C₂).filter (c · y = c y' y) = X.V₂.filter (c · y = c y' y) := by
    rw [colorClass, filter_filter]
    refine filter_congr fun v hv => and_iff_right_of_imp fun e => .trans ?_ (mem_colorClass.1 hy').2
    exact h.cc.left v (mem_union_right _ hv) y (mem_union_right _ h.hy) y' (mem_union_right _ (colorClass_subset hy')) y
      (mem_union_right _ h.hy) e
  refine biUnion_nonempty.2 ⟨y, hy, ?_⟩
  rw [← bluest, sources₁, sources₂]
  rw [sources₂] at small
  set L_blue := X.V₂.filter (c · y = c y' y) with blue
  have blue_y' : y' ∈ L_blue := mem_filter.2 ⟨colorClass_subset hy', rfl⟩
  have degree := h.degree
  have le : #(L_violet y) ≤ #Γ := card_le_card ((filter_subset ..).trans h.valid.sub)
  have paths {u} (hu : u ∈ V₁₂) :
      L_blue.filter (c u · = violet) = (V₁₂).filter fun v => c u v = violet ∧ c v y = c y' y := by
    rw [filter_comm, filter_filter, h.filter_right fun v hv e => (h.ends hu hv e.1).2]
  have regular₁ : ∀ u ∈ L_violet y, ∀ u' ∈ L_violet y,
      #(L_blue.filter (c u · = violet)) = #(L_blue.filter (c u' · = violet)) := by
    simp only [mem_filter, and_imp]
    intro u hu edge u' hu' edge'
    rw [paths (mem_union_left _ hu), paths (mem_union_left _ hu')]
    exact h.cc.count u (mem_union_left _ hu) y (mem_union_right _ h.hy) u' (mem_union_left _ hu') y
      (mem_union_right _ h.hy) (edge.trans edge'.symm) _ _
  have regular₂ : ∀ w ∈ L_blue, ∀ w' ∈ L_blue,
      #((L_violet y).filter (c · w = violet)) = #((L_violet y).filter (c · w' = violet)) := by
    simp only [blue, mem_filter, and_imp]
    exact fun w hw edge w' hw' edge' => h.card_common hw h.hy hw' h.hy (edge.trans edge'.symm)
  obtain ⟨u, hu, edge⟩ := h.exists_violet hy' (filter_subset ..) degree
  obtain ⟨u', hu', no_edge⟩ := h.exists_not_violet hy' (Nat.le_of_lt_succ (card_parts_lt_two primitive hy' hy ne))
  have valid : (Graph.of (L_violet y) L_blue (c · · = violet)).Valid Γ := by
    refine h.valid.of_subset (filter_subset ..) (filter_subset ..) (by omega) fun v hv => ?_
    have half := two_mul_card_twins_le regular₁ regular₂ ⟨u, hu, y', blue_y', edge⟩ ⟨u', hu', y', blue_y', no_edge⟩ hv
    rw [Graph.twinClass_of hv]
    omega
  exact opt_nonempty.2 ⟨valid, show 3 * #L_blue ≤ _ by omega⟩

end Violet

/-- [HBD17, Proposition 5.8], for the classes `C₁` of `x` and `C₂` of `y`, with the bounds `2|Γ|/3` and `2|C₂|/3` in
place of `|C₁|/2` and `|C₂|/2`. -/
theorem coherentSplit_nonempty (hΓ : Tiles Γ) (hX : X.Valid Γ) (hc : IsCC V₁₂ c)
    (sep : ∀ u ∈ X.V₁, ∀ v ∈ X.V₂, c u u ≠ c v v) (hx : x ∈ X.V₁) (hy : y ∈ X.V₂) (big : 2 * #Γ < 3 * #C₁)
    (colors : 1 < #(pairColors C₁ C₂ c)) (not : ¬Clique C₂ c) : (coherentSplit Γ C₁ C₂ c).Nonempty := by
  have sub : C₁ ⊆ Γ := colorClass_subset.trans hX.sub
  by_cases imprimitive₁ : (disconnected C₁ c).Nonempty
  · have whole : colorClass V₁₂ c x = C₁ := by
      rw [colorClass, filter_union, filter_false_of_mem (s := X.V₂) fun v hv e => sep x hx v hv e.symm, union_empty]
      rfl
    rw [coherentSplit, ite_eq_left imprimitive₁]
    exact disjSum_nonempty.2 (.inl (partsOpt_nonempty sub (whole ▸ hc.colorClass x) colorClass_hom (by omega)
      imprimitive₁))
  rw [coherentSplit, ite_eq_right imprimitive₁]
  by_cases none : violets #Γ C₁ C₂ c = ∅
  · have hy : y ∈ C₂ := mem_colorClass.2 ⟨hy, rfl⟩
    have no_class : bigClass #Γ C₁ (c · y) = ∅ :=
      image_eq_empty.1 (subset_empty.1 ((subset_biUnion_of_mem _ hy).trans_eq none))
    rw [ite_eq_left none]
    exact disjSum_nonempty.2 (.inl (biUnion_nonempty.2 ⟨y, hy, colorOpt_nonempty sub (by omega) no_class⟩))
  obtain ⟨w, hw, color⟩ := mem_biUnion.1 (sup_id_mem (nonempty_of_ne_empty none))
  obtain ⟨u, hu, same : c u w = (violets #Γ C₁ C₂ c).sup id⟩ := mem_image.1 color
  obtain ⟨hu, degree⟩ := mem_filter.1 hu
  have class_u : C₁ = colorClass X.V₁ c u := by simp only [colorClass, (mem_colorClass.1 hu).2]
  have class_w : C₂ = colorClass X.V₂ c w := by simp only [colorClass, (mem_colorClass.1 hw).2]
  rw [ite_eq_right none, ← same]
  rw [class_u] at big colors degree ⊢
  rw [class_w] at colors not ⊢
  have setting : Violet Γ c X u w := by
    refine ⟨hΓ, hX, hc, sep, colorClass_subset hu, colorClass_subset hw, big, degree.trans_le ?_, ?_⟩
    · exact Nat.mul_le_mul_left 3 (card_le_card (filter_subset_filter _ colorClass_subset))
    · obtain ⟨_, color, green⟩ := exists_mem_ne colors (c u w)
      obtain ⟨p, pair, rfl⟩ := mem_image.1 color
      exact ⟨p.1, (mem_product.1 pair).1, p.2, (mem_product.1 pair).2, green⟩
  split_ifs with imprimitive₂
  · obtain ⟨y₁, h₁, y₂, h₂, ne, reddest, two⟩ := exists_reddest imprimitive₂
    exact reddest ▸ disjSum_nonempty.2 (.inr (setting.imprimitive_nonempty h₁ h₂ ne two))
  · exact disjSum_nonempty.2 (.inr (setting.blueGraphs_nonempty not imprimitive₂))

end

/-! ## Time -/

variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)]
  {Γ C₁ C₂ : ∀ i, Finset (Finset (Ω i))} {c : ∀ i, Finset (Ω i) → Finset (Ω i) → ℕ} {S : Θ.ι → Interface}
  [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop} {w : ∀ i, (S i).Query → ℕ}
  {n : Θ.ι → ℕ}

private derive_poly blockGraphs blueGraphs

variable (hΓ : Poly Θ Γ) (h₁ : Poly Θ C₁) (h₂ : Poly Θ C₂)
  (hc : Poly (Θ.all fun i => Finset (Ω i) × Finset (Ω i)) fun p => c p.1 p.2.1.1 p.2.1.2)
include hΓ h₁ h₂ hc

omit hΓ in
@[poly] private theorem poly_contracted {P : ∀ i, Finset (Finset (Finset (Ω i)))} {green : Θ.ι → ℕ} (hP : Poly Θ P)
    (hg : Poly Θ green) : Poly Θ fun i => contracted (C₁ i) (C₂ i) (c i) (P i) (green i) := by
  poly [contracted]
  exact .eq (hc.feed₂ (f := c) Ctx.Le.refl.ext.ext (by poly) .var fun _ => trivial) (by poly)

private theorem course_imprimitive {red violet : Θ.ι → ℕ} (hr : Poly Θ red) (hv : Poly Θ violet) :
    Course Θ ans ok w (fun i => Text.imprimitive (Γ i) (C₁ i) (C₂ i) (c i) (red i) (violet i))
      (fun i => imprimitive (Γ i) (C₁ i) (C₂ i) (c i) (red i) (violet i)) n := by
  refine .step_share (by poly) ?_
  keep blocks
  refine .step_share (by poly) ?_
  keep graphs
  refine .ite graphs.finset_nonempty (.pure graphs.weakenSub) ?_
  enter none
  refine .step_share (by poly) ?_
  keep green
  exact .step (by poly)

theorem course_coherentSplit : Course Θ ans ok w (fun i => Text.coherentSplit (Γ i) (C₁ i) (C₂ i) (c i))
    (fun i => coherentSplit (Γ i) (C₁ i) (C₂ i) (c i)) n := by
  refine .step_share (by poly) ?_
  keep colors₁
  refine .ite colors₁.finset_nonempty (.step (by poly)) ?_
  enter primitive₁
  refine .step_share (by poly) ?_
  keep colors₂
  refine .step_share (by poly) ?_
  keep large
  refine .ite large.finset_eq_empty (.step (by poly)) (.ite colors₂.weakenSub.finset_nonempty ?_ ?_)
  · enter some_violet, imprimitive₂
    exact .map (fun _ => disjSum ∅) (course_imprimitive hΓ h₁ h₂ hc (by poly) (by poly)) fun graphs => by poly
  · enter some_violet, primitive₂
    refine .step_share (by poly) ?_
    keep blue
    exact .step (by poly)

end QL.Bab16
