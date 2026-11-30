/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Split.Coherent
import Mathlib.Combinatorics.Colex
import QL.Cited.HBD17.Classical
import QL.Cited.HBD17.Shapes

/-! # Bipartite Split-or-Johnson (Proposition 5.7 of [HBD17])

`l` is a number with `|Γ| < 2 ^ l`. One round gives good structures on `Γ` or valid graphs with a smaller `V₂`, and it
multiplies the number of outcomes only when `V₂` shrinks by a constant factor. So `|Γ| + 1` rounds leave
quasi-polynomially many structures and no graph. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv
open scoped Pointwise

variable {Ω : Type} [DecidableEq Ω]

/-! ## The procedure -/

/-- The coherent configuration on `V₁ ∪ V₂` that comes from the edges and from the coloring `c` of `V₂ × V₂`. -/
@[expose] def Graph.joint (X : Graph Ω) (c : Finset Ω → Finset Ω → ℕ) : Finset Ω → Finset Ω → ℕ :=
  refinement₂ (X.V₁ ∪ X.V₂) (X.paint c)

/-- The cases for the coherent configuration `c` on `V₁ ∪ V₂`. -/
@[expose] def jointCases (Γ : Finset (Finset Ω)) (X : Graph Ω) (c : Finset Ω → Finset Ω → ℕ) :
    Finset (Shape Ω ⊕ Graph Ω) :=
  let C₂ := bigClass #X.V₂ X.V₂ fun v => c v v
  let C₁ := bigClass #Γ X.V₁ fun v => c v v
  if C₂ = ∅ then disjSum ∅ (descent Γ X fun v => c v v)
  else if C₁ = ∅ then (colorOpt Γ X.V₁ fun v => c v v).disjSum ∅
  else if #(pairColors C₁ C₂ c) ≤ 1 then disjSum ∅ (graphOpt Γ #X.V₂ (X.on (X.V₂ \ C₂)))
  else coherentSplit Γ C₁ C₂ c

/-- The second case of the Design Lemma. -/
@[expose] def afterDesign (Γ : Finset (Finset Ω)) (X : Graph Ω) (c : Finset Ω → Finset Ω → ℕ) :
    Finset (Shape Ω ⊕ Graph Ω) := jointCases Γ X (X.joint c)

/-- The two cases of the Design Lemma for the skeleton `c`, in which `room` says whether two places are left. -/
@[expose] def designCases (Γ : Finset (Finset Ω)) (X : Graph Ω) (c : Finset Ω → Finset Ω → ℕ) (room : Prop)
    [Decidable room] : Finset (Shape Ω ⊕ Graph Ω) :=
  if bigClass #X.V₂ X.V₂ (fun v => c v v) = ∅ then disjSum ∅ (descent Γ X fun v => c v v)
  else if room ∧ ¬Clique (bigClass #X.V₂ X.V₂ fun v => c v v) c then afterDesign Γ X c else ∅

/-- Weisfeiler-Leman, the Design Lemma and what follows, for all tuples. -/
@[expose] def costly (Γ : Finset (Finset Ω)) (X : Graph Ω) (d : ℕ) : Finset (Shape Ω ⊕ Graph Ω) :=
  (tuples X.V₂ d ×ˢ range d).biUnion fun p =>
    designCases Γ X (slice (refinement X.V₂ (X.count d)) p.1 p.2) (p.2 + 1 < d)

/-- The case of a hypergraph that is not complete. -/
@[expose] def incomplete (Γ : Finset (Finset Ω)) (X : Graph Ω) (d : ℕ) : Finset (Shape Ω ⊕ Graph Ω) :=
  if (bigTwin X.V₂ (X.count d)).Nonempty then {.inr (X.half Γ (bigTwin X.V₂ (X.count d)))} else costly Γ X d

/-- One round. -/
@[expose] def round (l : ℕ) (Γ : Finset (Finset Ω)) (X : Graph Ω) : Finset (Shape Ω ⊕ Graph Ω) :=
  if #X.V₂ ≤ 10 * l then (fixAll Γ X).disjSum ∅
  else if (twinShapes Γ X).Nonempty then (twinShapes Γ X).disjSum ∅
  else if (johnsonOpt Γ (X.core Γ)).Nonempty then (johnsonOpt Γ (X.core Γ)).disjSum ∅
  else incomplete Γ (X.core Γ) (min (X.core Γ).deg l)

/-- One round on every graph of the set `s`; the structures are kept. -/
@[expose] def roundEach (l : ℕ) (Γ : Finset (Finset Ω)) (s : Finset (Shape Ω ⊕ Graph Ω)) : Finset (Shape Ω ⊕ Graph Ω) :=
  s.biUnion (Sum.elim (fun Z => {.inl Z}) (round l Γ))

/-- All rounds, from a set of structures and graphs. -/
@[expose] def rounds (l : ℕ) (Γ : Finset (Finset Ω)) (s : Finset (Shape Ω ⊕ Graph Ω)) : Finset (Shape Ω) :=
  ((roundEach l Γ)^[#Γ + 1] s).toLeft

/-! ## One round succeeds -/

private theorem two_pow_mul_choose_le {u v : ℕ} (h : 2 * u ≤ v) (d : ℕ) : 2 ^ d * u.choose d ≤ v.choose d := by
  have falling : 2 ^ d * u.descFactorial d ≤ v.descFactorial d := by
    induction d with
    | zero => simp
    | succ d ih =>
      calc 2 ^ (d + 1) * u.descFactorial (d + 1) = 2 * (u - d) * (2 ^ d * u.descFactorial d) := by
            rw [Nat.descFactorial_succ]
            ring
        _ ≤ (v - d) * v.descFactorial d := Nat.mul_le_mul (by omega) ih
        _ = v.descFactorial (d + 1) := (Nat.descFactorial_succ ..).symm
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_left_comm] at falling
  exact Nat.le_of_mul_le_mul_left falling d.factorial_pos

/-- Without a dominant color, the chosen union of color classes has between one and two thirds of the points. -/
private theorem card_balanced {U : Type} {V : Finset U} {col : U → ℕ} (ne : V.Nonempty) (none : bigClass #V V col = ∅) :
    #V < 3 * #(balanced V col) ∧ 3 * #(balanced V col) ≤ 2 * #V := by
  classical
  unfold balanced
  dsimp only
  split_ifs with large
  · obtain ⟨w, hw, reddest⟩ := exists_mem_eq_sup _ large col
    obtain ⟨hw, third⟩ := mem_filter.1 hw
    exact reddest ▸ ⟨third, not_lt.1 (filter_eq_empty_iff.1 none hw)⟩
  set reached := V.filter fun w => #V < 3 * #(V.filter fun v => col w ≤ col v)
  have some_reached : reached.Nonempty := by
    obtain ⟨w, hw, first⟩ := exists_min_image V col ne
    have pos := ne.card_pos
    exact ⟨w, mem_filter.2 ⟨hw, by rw [filter_true_of_mem first]; omega⟩⟩
  obtain ⟨w, hw, last⟩ := exists_mem_eq_sup _ some_reached col
  obtain ⟨hw, third⟩ := mem_filter.1 hw
  have before : 3 * #(V.filter fun v => col w < col v) ≤ #V := by
    rcases (V.filter fun v => col w < col v).eq_empty_or_nonempty with empty | ne
    · simp [empty]
    obtain ⟨u, hu, first⟩ := exists_min_image _ col ne
    obtain ⟨hu, lt⟩ := mem_filter.1 hu
    have sub : V.filter (fun v => col w < col v) ⊆ V.filter fun v => col u ≤ col v :=
      fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, first v hv⟩
    have not_reached : ¬#V < 3 * #(V.filter fun v => col u ≤ col v) :=
      fun h => (last ▸ le_sup (f := col) (mem_filter.2 ⟨hu, h⟩ : u ∈ reached)).not_gt lt
    grw [sub]
    omega
  have split : #(V.filter fun v => col w ≤ col v) ≤
      #(V.filter fun v => col w < col v) + #(V.filter fun v => col v = col w) := by
    simp only [le_iff_lt_or_eq (a := col w), eq_comm (a := col w), filter_or, card_union_le]
  have small : ¬#V < 3 * #(V.filter fun v => col v = col w) := fun h => large ⟨w, mem_filter.2 ⟨hw, h⟩⟩
  rw [last]
  omega

variable {Γ S : Finset (Finset Ω)} {X Y : Graph Ω} {l : ℕ} {u v w : Finset Ω} {s : Finset (Shape Ω ⊕ Graph Ω)}

namespace Graph

private theorem mem_neighbors : w ∈ X.neighbors v ↔ w ∈ X.V₂ ∧ (v, w) ∈ X.A := mem_filter

private theorem neighbors_subset : X.neighbors v ⊆ X.V₂ := filter_subset ..

private theorem mem_twinClass : w ∈ X.twinClass v ↔ w ∈ X.V₁ ∧ X.neighbors w = X.neighbors v := mem_filter

private theorem self_mem_twinClass (hv : v ∈ X.V₁) : v ∈ X.twinClass v := mem_twinClass.2 ⟨hv, rfl⟩

private theorem key_eq_iff :
    X.key w = X.key v ↔ #(X.twinClass w) = #(X.twinClass v) ∧ #(X.neighbors w) = #(X.neighbors v) :=
  Nat.pair_eq_pair

private theorem Valid.rest_le (hX : X.Valid Γ) : 3 * #(Γ \ X.V₁) ≤ 2 * #Γ := three_mul_card_sdiff_le hX.sub hX.large

end Graph

/-- Exercise 5.5, with the bound `2|Γ|/3` for the twin classes. -/
private theorem valid_on_or (hX : X.Valid Γ) (hΓ : 3 ≤ #Γ) (hS : S ⊆ X.V₂)
    (inj : ∀ v ∈ X.V₁, ∀ w ∈ X.V₁, X.neighbors v = X.neighbors w → v = w) :
    (X.on S).Valid Γ ∨ (X.on (X.V₂ \ S)).Valid Γ := by
  by_contra! ⟨bad_in, bad_out⟩
  obtain ⟨u, -, big_in⟩ : ∃ u ∈ X.V₁, 2 * #Γ < 3 * #((X.on S).twinClass u) := by
    simpa using! mt (hX.of_subset Subset.rfl hS hX.large) bad_in
  obtain ⟨v, -, big_out⟩ : ∃ v ∈ X.V₁, 2 * #Γ < 3 * #((X.on (X.V₂ \ S)).twinClass v) := by
    simpa using! mt (hX.of_subset Subset.rfl sdiff_subset hX.large) bad_out
  have inter : #((X.on S).twinClass u ∩ (X.on (X.V₂ \ S)).twinClass v) ≤ 1 := by
    simp only [card_le_one, mem_inter, Graph.mem_twinClass]
    rintro a ⟨⟨ha : a ∈ X.V₁, a_in⟩, -, a_out⟩ b ⟨⟨hb : b ∈ X.V₁, b_in⟩, -, b_out⟩
    have inside : (X.on S).neighbors a = (X.on S).neighbors b := a_in.trans b_in.symm
    have outside : (X.on (X.V₂ \ S)).neighbors a = (X.on (X.V₂ \ S)).neighbors b := a_out.trans b_out.symm
    rw [Graph.on, Graph.neighbors_of ha, Graph.neighbors_of hb, filter_inj'] at inside outside
    refine inj a ha b hb (filter_congr fun z hz => ?_)
    by_cases mem : z ∈ S
    exacts [inside mem, outside (mem_sdiff.2 ⟨hz, mem⟩)]
  have union : #((X.on S).twinClass u ∪ (X.on (X.V₂ \ S)).twinClass v) ≤ #Γ :=
    card_le_card ((union_subset (filter_subset ..) (filter_subset ..)).trans hX.sub)
  have total := card_union_add_card_inter ((X.on S).twinClass u) ((X.on (X.V₂ \ S)).twinClass v)
  omega

/-! ## The elimination of twins: the set `V₁'` -/

/-- The vertex `v` has no twin, and the vertices without twins of the same degree are dominant. -/
private structure Dominant (Γ : Finset (Finset Ω)) (X : Graph Ω) (v : Finset Ω) : Prop where
  valid : X.Valid Γ
  mem : v ∈ X.V₁
  free : #(X.twinClass v) = 1
  big : 2 * #Γ < 3 * #(X.V₁.filter fun w => X.key w = X.key v)

/-- If the twin classes give nothing, the vertices without twins of one degree are dominant. -/
private theorem exists_dominant (hX : X.Valid Γ) (h : ¬(twinShapes Γ X).Nonempty) : ∃ v, Dominant Γ X v := by
  simp only [twinShapes, union_nonempty, not_or, colorOpt, opt_nonempty, biUnion_nonempty, partsOpt, not_and,
    not_exists, not_forall, not_le] at h
  obtain ⟨no_coloring, no_partition⟩ := h
  obtain ⟨v, hv, big⟩ := no_coloring hX.rest_le
  refine ⟨v, hX, hv, by_contra fun ne => no_partition v hv ?_, big⟩
  have pos : 0 < #(X.twinClass v) := card_pos.2 ⟨v, Graph.self_mem_twinClass hv⟩
  have twins := hX.twins v hv
  refine partsOK_image (n := #(X.twinClass v)) ((filter_subset ..).trans hX.sub) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => (filter_subset ..).trans hX.sub
  · exact fun w hw => Graph.self_mem_twinClass (mem_filter.1 hw).1
  · exact fun _ _ _ hw => by simp only [Graph.twinClass, (Graph.mem_twinClass.1 hw).2]
  · exact fun w hw => (Graph.key_eq_iff.1 (mem_filter.1 hw).2).1
  all_goals omega

/-- The hypergraph `ℋ` of the neighborhoods: uniform, of degree at most `|V₂|/2`, without identical edges. -/
structure Uniform (Γ : Finset (Finset Ω)) (Y : Graph Ω) : Prop where
  valid : Y.Valid Γ
  big : 2 * #Γ < 3 * #Y.V₁
  inj : ∀ v ∈ Y.V₁, ∀ w ∈ Y.V₁, Y.neighbors v = Y.neighbors w → v = w
  deg : ∀ v ∈ Y.V₁, #(Y.neighbors v) = Y.deg
  half : 2 * Y.deg ≤ #Y.V₂

/-- `V₁'` is the class of `v`. -/
private theorem Dominant.core_V₁ (h : Dominant Γ X v) : (X.core Γ).V₁ = X.V₁.filter fun w => X.key w = X.key v := by
  refine filter_congr fun w (_ : w ∈ X.V₁) => ⟨fun ⟨_, big⟩ => by_contra fun ne => ?_, fun same => ⟨?_, ?_⟩⟩
  · have disjoint : #(X.V₁.filter fun z => X.key z = X.key w) + #(X.V₁.filter fun z => X.key z = X.key v) ≤ #X.V₁ :=
      card_filter_add_le fun z _ to_w to_v => ne (to_w.symm.trans to_v)
    have le := card_le_card h.valid.sub
    have big_v := h.big
    omega
  · exact (Graph.key_eq_iff.1 same).1.trans h.free
  · exact same ▸ h.big

/-- `A` is replaced by its complement if the degree exceeds `|V₂|/2`. -/
private theorem Dominant.uniform (h : Dominant Γ X v) (two : 2 ≤ #Γ) : Uniform Γ (X.core Γ) := by
  have big : 2 * #Γ < 3 * #(X.core Γ).V₁ := h.core_V₁ ▸ h.big
  have mem_core {w} : w ∈ (X.core Γ).V₁ ↔
      w ∈ X.V₁ ∧ #(X.twinClass w) = 1 ∧ #(X.neighbors w) = #(X.neighbors v) := by
    rw [h.core_V₁, mem_filter, Graph.key_eq_iff, h.free]
  have neighbors {w} (hw : w ∈ (X.core Γ).V₁) : (X.core Γ).neighbors w =
      if 2 * #(X.neighbors v) ≤ #X.V₂ then X.neighbors w else X.V₂ \ X.neighbors w := by
    obtain ⟨-, -, degree⟩ := mem_core.1 hw
    refine (Graph.neighbors_of hw).trans ?_
    split
    all_goals
      ext
      simp only [mem_filter, mem_sdiff, Graph.mem_neighbors, *]
      tauto
  have inj a (ha : a ∈ (X.core Γ).V₁) b (hb : b ∈ (X.core Γ).V₁)
      (same : (X.core Γ).neighbors a = (X.core Γ).neighbors b) : a = b := by
    obtain ⟨mem_b, free_b, -⟩ := mem_core.1 hb
    refine card_le_one.1 free_b.le _ (Graph.mem_twinClass.2 ⟨(mem_core.1 ha).1, ?_⟩) _ (Graph.self_mem_twinClass mem_b)
    rw [neighbors ha, neighbors hb] at same
    split at same
    · exact same
    · exact (sdiff_right_inj Graph.neighbors_subset Graph.neighbors_subset).1 same
  have degree w (hw : w ∈ (X.core Γ).V₁) :
      #((X.core Γ).neighbors w) = min #(X.neighbors v) (#X.V₂ - #(X.neighbors v)) := by
    obtain ⟨-, -, same⟩ := mem_core.1 hw
    rw [neighbors hw]
    split
    · omega
    · rw [card_sdiff_of_subset Graph.neighbors_subset]
      omega
  have deg : (X.core Γ).deg = min #(X.neighbors v) (#X.V₂ - #(X.neighbors v)) := by
    have mem : v ∈ (X.core Γ).V₁ := mem_core.2 ⟨h.mem, h.free, rfl⟩
    refine le_antisymm (Finset.sup_le fun w hw => (degree w hw).le) ?_
    exact (degree v mem).ge.trans (le_sup (f := fun w => #((X.core Γ).neighbors w)) mem)
  have twins w (hw : w ∈ (X.core Γ).V₁) : 3 * #((X.core Γ).twinClass w) ≤ 2 * #Γ := by
    have free : #((X.core Γ).twinClass w) ≤ #{w} := card_le_card fun z hz =>
      mem_singleton.2 (inj z (Graph.mem_twinClass.1 hz).1 w hw (Graph.mem_twinClass.1 hz).2)
    rw [card_singleton] at free
    omega
  have large : #Γ ≤ 3 * #(X.core Γ).V₁ := by omega
  refine ⟨h.valid.of_subset (filter_subset ..) Subset.rfl large twins, big, inj,
    fun w hw => (degree w hw).trans deg.symm, ?_⟩
  change _ ≤ #X.V₂
  rw [deg]
  omega

/-- If all points of `V₂` are fixed, the color classes lie in twin classes. -/
private theorem fixAll_nonempty (hX : X.Valid Γ) : (fixAll Γ X).Nonempty := by
  obtain ⟨t, -, onto⟩ := exists_enum (s := X.V₂) rfl
  have ht : t ∈ tuples X.V₂ #X.V₂ := mem_tuples.2 fun i => onto.le (mem_image_of_mem t (mem_univ i))
  refine biUnion_nonempty.2 ⟨t, ht, opt_nonempty.2 ⟨hX.rest_le, fun u hu => le_trans ?_ (hX.twins u hu)⟩⟩
  refine Nat.mul_le_mul_left 3 (card_le_card fun w hw => ?_)
  obtain ⟨hw, same⟩ := mem_filter.1 hw
  refine Graph.mem_twinClass.2 ⟨hw, filter_congr fun y hy => ?_⟩
  obtain ⟨i, -, rfl⟩ := mem_image.1 (onto.ge hy)
  have sums : ∑ j ∈ (univ.filter fun j => (w, t j) ∈ X.A).map Fin.valEmbedding, 2 ^ j =
      ∑ j ∈ (univ.filter fun j => (u, t j) ∈ X.A).map Fin.valEmbedding, 2 ^ j := by
    simpa only [sum_map, sum_filter, Fin.valEmbedding_apply] using same
  simpa using Finset.ext_iff.1 (map_injective _ (geomSum_injective le_rfl sums)) i

/-- If all points of `V₂` are twins for the coloring (7), every `d`-subset of `V₂` lies in an edge of the hypergraph. -/
private theorem exists_subset_neighbors {d : ℕ} (all : bigTwin X.V₂ (X.count d) = X.V₂) (hv : v ∈ X.V₁)
    (hd : d ≤ #(X.neighbors v)) {B : Finset (Finset Ω)} (hB : B ∈ X.V₂.powersetCard d) :
    ∃ w ∈ X.V₁, B ⊆ X.neighbors w := by
  obtain ⟨B₀, in_edge, card₀⟩ := exists_subset_card_eq hd
  obtain ⟨sub, card⟩ := mem_powersetCard.1 hB
  obtain ⟨s, inj_s, rfl⟩ := exists_enum card₀
  obtain ⟨t, inj_t, rfl⟩ := exists_enum card
  have edge (i : Fin d) : s i ∈ X.V₂ ∧ (v, s i) ∈ X.A :=
    Graph.mem_neighbors.1 (in_edge (mem_image_of_mem s (mem_univ i)))
  have mem (i : Fin d) : t i ∈ X.V₂ := sub (mem_image_of_mem t (mem_univ i))
  obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair (fun i => (⟨s i, (edge i).1⟩ : X.V₂)) (fun i => ⟨t i, mem i⟩)
    (fun _ _ e => inj_s (congrArg Subtype.val e)) fun _ _ e => inj_t (congrArg Subtype.val e)
  have carried : Perm.ofSubtype σ ∘ s = t :=
    funext fun i => (Perm.ofSubtype_apply_of_mem σ (edge i).1).trans (congrArg Subtype.val (hσ i))
  have same : X.count d t = X.count d s := by
    refine carried ▸ eq_of_twins Subset.rfl (fun a ha b hb => twin_of_mem_bigTwin (all.ge ha) (all.ge hb)) _
      (fun u moved => ?_) (mem_tuples.2 fun i => (edge i).1)
    exact by_contra fun out => moved (Perm.ofSubtype_apply_of_not_mem σ out)
  rw [Graph.count, Graph.count, ite_eq_left inj_t, ite_eq_left inj_s, Nat.add_right_cancel_iff] at same
  have pos : 0 < #(X.V₁.filter fun w => ∀ i, (w, s i) ∈ X.A) := card_pos.2 ⟨v, mem_filter.2 ⟨hv, fun i => (edge i).2⟩⟩
  obtain ⟨w, hw⟩ := card_pos.1 (same ▸ pos)
  obtain ⟨hw, edges⟩ := mem_filter.1 hw
  exact ⟨w, hw, image_subset_iff.2 fun i _ => Graph.mem_neighbors.2 ⟨mem i, edges i⟩⟩

/-- If all points of `V₂` are twins, the `d`-subsets of the edges are all `d`-subsets. -/
private theorem Uniform.choose_le (h : Uniform Γ Y) {d : ℕ} (hd : d ≤ Y.deg) (all : bigTwin Y.V₂ (Y.count d) = Y.V₂) :
    (#Y.V₂).choose d ≤ #Y.V₁ * Y.deg.choose d := by
  obtain ⟨v, hv⟩ : Y.V₁.Nonempty := card_pos.1 (Nat.pos_of_mul_pos_left (h.big.trans_le' (Nat.zero_le _)))
  have cover : Y.V₂.powersetCard d ⊆ Y.V₁.biUnion fun w => (Y.neighbors w).powersetCard d := fun B hB => by
    obtain ⟨w, hw, sub⟩ := exists_subset_neighbors all hv (hd.trans_eq (h.deg v hv).symm) hB
    exact mem_biUnion.2 ⟨w, hw, mem_powersetCard.2 ⟨sub, (mem_powersetCard.1 hB).2⟩⟩
  calc (#Y.V₂).choose d = #(Y.V₂.powersetCard d) := (card_powersetCard ..).symm
    _ ≤ #(Y.V₁.biUnion fun w => (Y.neighbors w).powersetCard d) := card_le_card cover
    _ ≤ #Y.V₁ * Y.deg.choose d := card_biUnion_le_card_mul _ _ _ fun w hw => by rw [card_powersetCard, h.deg w hw]

/-- What is known of the graph on `V₁'` when the twin classes give nothing. -/
structure IsCore (l : ℕ) (Γ : Finset (Finset Ω)) (Y : Graph Ω) : Prop extends Uniform Γ Y where
  large : 10 * l < #Y.V₂
  two_le : 2 ≤ min Y.deg l
  ne : bigTwin Y.V₂ (Y.count (min Y.deg l)) ≠ Y.V₂

/-- If the points of `V₂` were all twins, the hypergraph would be complete (a Johnson scheme), or it would have
`2 ^ l` edges; this count stands in the place of Proposition 2.20. -/
private theorem isCore (hl : #Γ < 2 ^ l) (hX : X.Valid Γ) (large : ¬#X.V₂ ≤ 10 * l)
    (no_partition : ¬(twinShapes Γ X).Nonempty) (no_scheme : ¬(johnsonOpt Γ (X.core Γ)).Nonempty) :
    IsCore l Γ (X.core Γ) := by
  obtain ⟨v, dominant⟩ := exists_dominant hX no_partition
  have small := hX.small
  have uniform : Uniform Γ (X.core Γ) := dominant.uniform (by omega)
  have card_le : #(X.core Γ).V₁ ≤ (#X.V₂).choose (X.core Γ).deg := by
    rw [← card_powersetCard]
    refine card_le_card_of_injOn (X.core Γ).neighbors (fun w hw => ?_) uniform.inj
    exact mem_coe.2 (mem_powersetCard.2 ⟨Graph.neighbors_subset, uniform.deg w hw⟩)
  have two_le_deg : 2 ≤ (X.core Γ).deg := by
    have big := uniform.big
    by_contra! lt
    obtain deg | deg : (X.core Γ).deg = 0 ∨ (X.core Γ).deg = 1 := by omega
    all_goals
      simp only [deg, Nat.choose_zero_right, Nat.choose_one_right] at card_le
      omega
  have two_le : 2 ≤ l := by
    by_contra! lt
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    all_goals omega
  refine ⟨uniform, not_le.1 large, le_min two_le_deg two_le, fun all => ?_⟩
  rcases le_total (X.core Γ).deg l with deg_le | le_deg
  · rw [min_eq_left deg_le] at all
    have few : 10 * (X.core Γ).deg ≤ #X.V₂ := by omega
    have complete := card_le.antisymm (by simpa using! uniform.choose_le le_rfl all)
    exact no_scheme (opt_nonempty.2 ⟨uniform.valid, two_le_deg, few, uniform.inj, complete, uniform.deg⟩)
  · rw [min_eq_right le_deg] at all
    have many : 2 ^ l ≤ #(X.core Γ).V₁ := Nat.le_of_mul_le_mul_right
      ((two_pow_mul_choose_le uniform.half l).trans (uniform.choose_le le_deg all)) (Nat.choose_pos le_deg)
    exact hl.not_ge (many.trans (card_le_card uniform.valid.sub))

/-! ## After the Design Lemma -/

section
variable {c : Finset Ω → Finset Ω → ℕ} {u' v' x y : Finset Ω}

/-- On `V₂` the joint configuration refines `c`. -/
private theorem joint_refines (hu : u ∈ X.V₂) (hv : v ∈ X.V₂) (hu' : u' ∈ X.V₂) (hv' : v' ∈ X.V₂)
    (same : X.joint c u v = X.joint c u' v') : c u v = c u' v' := by
  simpa [Graph.paint, hu, hv, hu', hv'] using refinement₂_refines (mem_union_right _ hu) (mem_union_right _ hv)
    (mem_union_right _ hu') (mem_union_right _ hv') same

private theorem colorClass_joint_subset (hy : y ∈ X.V₂) : colorClass X.V₂ (X.joint c) y ⊆ colorClass X.V₂ c y :=
  monotone_filter_right _ fun _ hv => joint_refines hv hv hy hy

private theorem Graph.Valid.notMem_V₂ (hX : X.Valid Γ) (hu : u ∈ X.V₁) : u ∉ X.V₂ :=
  fun hu' => hX.outside u hu' u hu Subset.rfl

/-- The dominant class `C₂` of the joint configuration lies in `C` and is no clique (Exercise 2.15). -/
private theorem not_clique_joint (hc : IsCC X.V₂ c) (big : 2 * #X.V₂ < 3 * #(colorClass X.V₂ c w))
    (not : ¬Clique (colorClass X.V₂ c w) c) (hy : y ∈ X.V₂) (big₂ : 2 * #X.V₂ < 3 * #(colorClass X.V₂ (X.joint c) y)) :
    ¬Clique (colorClass X.V₂ (X.joint c) y) (X.joint c) := by
  have sub : colorClass X.V₂ (X.joint c) y ⊆ colorClass X.V₂ c y := colorClass_joint_subset hy
  have le := card_le_card sub
  have le_all : #(colorClass X.V₂ c y) ≤ #X.V₂ := card_le_card colorClass_subset
  have same : colorClass X.V₂ c w = colorClass X.V₂ c y := colorClass_eq (by omega)
  intro clique
  refine (hc.colorClass y).not_clique colorClass_hom (same ▸ not) sub (by omega) ?_
  intro u hu v hv u' hu' v' hv' ne ne'
  exact joint_refines (colorClass_subset hu) (colorClass_subset hv) (colorClass_subset hu') (colorClass_subset hv')
    (clique u hu v hv u' hu' v' hv' ne ne')

namespace IsCore

variable (h : IsCore l Γ X)
include h

private theorem lt_card : 20 < #X.V₂ := by
  have large := h.large
  have two_le := h.two_le
  omega

private theorem valid_on_or (hS : S ⊆ X.V₂) : (X.on S).Valid Γ ∨ (X.on (X.V₂ \ S)).Valid Γ := by
  have small := h.valid.small
  have lt := h.lt_card
  exact Bab16.valid_on_or h.valid (by omega) hS h.inj

/-- Without a dominant color in `V₂`: descent to a union of color classes or to its complement. -/
private theorem descent_nonempty {col : Finset Ω → ℕ} (none : bigClass #X.V₂ X.V₂ col = ∅) :
    (descent Γ X col).Nonempty := by
  obtain ⟨lower, upper⟩ := card_balanced (card_pos.1 (h.lt_card.trans_le' (Nat.zero_le _))) none
  have sub : balanced X.V₂ col ⊆ X.V₂ := by
    unfold balanced
    dsimp only
    split_ifs <;> exact filter_subset ..
  unfold descent Graph.half
  split_ifs with valid
  · exact opt_nonempty.2 ⟨valid, upper⟩
  · exact opt_nonempty.2 ⟨(h.valid_on_or sub).resolve_left valid, three_mul_card_sdiff_le sub lower.le⟩

/-- All edges in `C₁ × C₂` have one color: descent to `V₂ \ C₂`. -/
private theorem rest_nonempty (hx : x ∈ X.V₁)
    (big₁ : 2 * #Γ < 3 * #(colorClass X.V₁ (X.joint c) x)) (big₂ : 2 * #X.V₂ < 3 * #(colorClass X.V₂ (X.joint c) y))
    (mono : #(pairColors (colorClass X.V₁ (X.joint c) x) (colorClass X.V₂ (X.joint c) y) (X.joint c)) ≤ 1) :
    (graphOpt Γ #X.V₂ (X.on (X.V₂ \ colorClass X.V₂ (X.joint c) y))).Nonempty := by
  have edge {u v : Finset Ω} (hu : u ∈ X.V₁) (hv : v ∈ X.V₂) (same : X.joint c u v = X.joint c x v) :
      (u, v) ∈ X.A ↔ (x, v) ∈ X.A := by
    have colors := refinement₂_refines (mem_union_left _ hu) (mem_union_right _ hv) (mem_union_left _ hx)
      (mem_union_right _ hv) same
    simp only [Graph.paint, h.valid.notMem_V₂ hu, h.valid.notMem_V₂ hx, false_and, ite_false] at colors
    grind
  have twins : colorClass X.V₁ (X.joint c) x ⊆ (X.on (colorClass X.V₂ (X.joint c) y)).twinClass x := fun u hu => by
    rw [Graph.on, Graph.twinClass_of hx]
    refine mem_filter.2 ⟨colorClass_subset hu, filter_congr fun v hv => ?_⟩
    refine edge (colorClass_subset hu) (colorClass_subset hv) ?_
    exact card_le_one.1 mono _ (mem_image.2 ⟨(u, v), mk_mem_product hu hv, rfl⟩) _
      (mem_image.2 ⟨(x, v), mk_mem_product (mem_filter.2 ⟨hx, rfl⟩) hv, rfl⟩)
  have many_twins : ¬(X.on (colorClass X.V₂ (X.joint c) y)).Valid Γ := fun valid =>
    big₁.not_ge ((Nat.mul_le_mul_left 3 (card_le_card twins)).trans (valid.twins x hx))
  exact opt_nonempty.2 ⟨(h.valid_on_or colorClass_subset).resolve_left many_twins,
    three_mul_card_sdiff_le colorClass_subset (by omega)⟩

/-- The reduction to Proposition 5.8, for a configuration `c` on `V₂` whose dominant class is no clique. -/
private theorem afterDesign_nonempty (hΓ : Tiles Γ) (hc : IsCC X.V₂ c) (big : 2 * #X.V₂ < 3 * #(colorClass X.V₂ c w))
    (not : ¬Clique (colorClass X.V₂ c w) c) : (afterDesign Γ X c).Nonempty := by
  unfold afterDesign jointCases
  dsimp only
  split_ifs with none₂ none₁ mono
  · exact disjSum_nonempty.2 (.inr (h.descent_nonempty none₂))
  · exact disjSum_nonempty.2 (.inl (colorOpt_nonempty h.valid.sub h.valid.large none₁))
  all_goals
    obtain ⟨y, hy, class₂, big₂⟩ := exists_colorClass le_rfl none₂
    obtain ⟨x, hx, class₁, big₁⟩ := exists_colorClass (card_le_card h.valid.sub) none₁
    rw [class₁, class₂] at mono
  · exact class₂ ▸ disjSum_nonempty.2 (.inr (h.rest_nonempty hx big₁ big₂ mono))
  rw [class₁, class₂]
  refine coherentSplit_nonempty hΓ h.valid isCC_refinement₂ (fun u hu v hv same => ?_) hx hy big₁ (not_le.1 mono)
    (not_clique_joint hc big not hy big₂)
  have colors := refinement₂_refines (mem_union_left _ hu) (mem_union_left _ hu) (mem_union_right _ hv)
    (mem_union_right _ hv) same
  simp only [Graph.paint, h.valid.notMem_V₂ hu, hv, false_and, ite_false] at colors
  grind

end IsCore

end

private theorem costly_nonempty (hΓ : Tiles Γ) (h : IsCore l Γ X) (twins : bigTwin X.V₂ (X.count (min X.deg l)) = ∅) :
    (costly Γ X (min X.deg l)).Nonempty := by
  have four : 4 ≤ #X.V₂ := le_trans (by norm_num) h.lt_card.le
  obtain ⟨a, ha, j, hj, cases⟩ := design coherent_refinement four h.two_le (bigTwin_refinement twins)
  refine biUnion_nonempty.2 ⟨(a, j), mem_product.2 ⟨ha, mem_range.2 hj⟩, ?_⟩
  rcases cases with no_dominant | ⟨lt, w, hw, big, not⟩
  · have none : bigClass #X.V₂ X.V₂ _ = ∅ := filter_eq_empty_iff.2 fun v hv => (no_dominant v hv).not_gt
    rw [designCases, ite_eq_left none]
    exact disjSum_nonempty.2 (.inr (h.descent_nonempty none))
  · have mem : w ∈ bigClass #X.V₂ X.V₂ _ := mem_filter.2 ⟨hw, big⟩
    rw [designCases, ite_eq_right (ne_empty_of_mem mem), ite_eq_left ⟨lt, bigClass_eq le_rfl mem ▸ not⟩]
    exact h.afterDesign_nonempty hΓ (coherent_refinement.isCC_slice ha lt) big not

private theorem round_nonempty (hΓ : Tiles Γ) (hl : #Γ < 2 ^ l) (hX : X.Valid Γ) : (round l Γ X).Nonempty := by
  unfold round incomplete
  split_ifs with small partition scheme twins
  · exact disjSum_nonempty.2 (.inl (fixAll_nonempty hX))
  · exact disjSum_nonempty.2 (.inl partition)
  · exact disjSum_nonempty.2 (.inl scheme)
  · exact singleton_nonempty _
  · exact costly_nonempty hΓ (isCore hl hX small partition scheme) (not_nonempty_iff_eq_empty.1 twins)

/-! ## What one round achieves -/

/-- The outcomes `s` of a round on a graph with `|V₂| = m`: they are fine, the graphs have a smaller `V₂`, and the round
is free of cost or `V₂` shrinks by a constant factor. -/
private structure Progress (Γ : Finset (Finset Ω)) (bound m : ℕ) (s : Finset (Shape Ω ⊕ Graph Ω)) : Prop
    extends Fine Γ s where
  smaller : ∀ Y, .inr Y ∈ s → #Y.V₂ < m
  free_or_shrinks : #s ≤ 1 ∨ #s ≤ bound ∧ ∀ Y, .inr Y ∈ s → 3 * #Y.V₂ ≤ 2 * m

/-- A bound for the number of outcomes of a round, `|Γ| = M`. -/
private def roundBound (M l : ℕ) : ℕ := (M + l + 2) ^ (10 * l)

private theorem Progress.of_shapes {bound m : ℕ} {𝒳 : Finset (Shape Ω)} (good : ∀ Z ∈ 𝒳, Z.Good Γ) (card : #𝒳 ≤ bound) :
    Progress Γ bound m (𝒳.disjSum ∅) where
  good := by simpa using good
  valid := by simp
  smaller := by simp
  free_or_shrinks := .inr (by simpa using card)

private theorem Progress.of_graph {bound m : ℕ} (valid : Y.Valid Γ) (smaller : #Y.V₂ < m) :
    Progress Γ bound m {.inr Y} where
  good := by simp
  valid := by simpa using valid
  smaller := by simpa using smaller
  free_or_shrinks := .inl (by simp)

private theorem card_twinShapes_le (hl : #Γ < 2 ^ l) (hX : X.Valid Γ) (large : ¬#X.V₂ ≤ 10 * l) :
    #(twinShapes Γ X) ≤ roundBound #Γ l := by
  have sub := card_le_card hX.sub
  have pos : l ≠ 0 := by
    rintro rfl
    have small := hX.small
    omega
  calc #(twinShapes Γ X) ≤ 1 + #X.V₁ * 1 := by
        unfold twinShapes colorOpt partsOpt
        grw [card_union_le, card_opt_le, card_biUnion_le_card_mul _ _ 1 fun _ _ => card_opt_le]
    _ ≤ #Γ + l + 2 := by omega
    _ ≤ roundBound #Γ l := Nat.le_self_pow (by omega) _

private theorem shrunk_designCases (hΓ : Tiles Γ) (hX : X.Valid Γ) (c : Finset Ω → Finset Ω → ℕ) (room : Prop)
    [Decidable room] : Shrunk Γ (#X.V₂ + 1) #X.V₂ (designCases Γ X c room) := by
  unfold designCases afterDesign jointCases descent
  dsimp only
  split_ifs
  · exact (Shrunk.graphOpt _).mono (by omega) le_rfl
  · exact (Shrunk.graphOpt _).mono (by omega) le_rfl
  · exact (Shrunk.colorOpt hX.sub _).mono (by omega) le_rfl
  · exact (Shrunk.graphOpt _).mono (by omega) le_rfl
  · exact (shrunk_coherentSplit hΓ (bigClass_subset.trans hX.sub)).mono
      (Nat.succ_le_succ (card_le_card bigClass_subset)) (card_le_card bigClass_subset)
  · exact .empty

private theorem IsCore.progress_costly (hΓ : Tiles Γ) (core : IsCore l Γ X) :
    Progress Γ (roundBound #Γ l) #X.V₂ (costly Γ X (min X.deg l)) := by
  have shrunk : Shrunk Γ (#(tuples X.V₂ (min X.deg l) ×ˢ range (min X.deg l)) * (#X.V₂ + 1)) #X.V₂
      (costly Γ X (min X.deg l)) := .biUnion fun _ _ => shrunk_designCases hΓ core.valid _ _
  have small := core.valid.small
  have large := core.large
  have two_le := core.two_le
  refine ⟨shrunk.toFine, fun Y hY => ?_, .inr ⟨?_, shrunk.shrinks⟩⟩
  · have shrinks := shrunk.shrinks Y hY
    omega
  · set M := #Γ + l + 2
    set d := min X.deg l
    calc #(costly Γ X d) ≤ #(tuples X.V₂ d ×ˢ range d) * (#X.V₂ + 1) := shrunk.card_le
      _ = #X.V₂ ^ d * d * (#X.V₂ + 1) := by rw [card_product, card_tuples, card_range]
      _ ≤ M ^ d * M * M := by gcongr <;> omega
      _ = M ^ (d + 2) := by ring
      _ ≤ roundBound #Γ l := Nat.pow_le_pow_right (by omega) (by omega)

private theorem IsCore.progress_incomplete (core : IsCore l Γ X) (hΓ : Tiles Γ) :
    Progress Γ (roundBound #Γ l) #X.V₂ (incomplete Γ X (min X.deg l)) := by
  have sub : bigTwin X.V₂ (X.count (min X.deg l)) ⊆ X.V₂ := filter_subset ..
  unfold incomplete Graph.half
  split_ifs with twins valid
  · exact .of_graph valid (card_lt_card (sub.ssubset_of_ne core.ne))
  · exact .of_graph ((core.valid_on_or sub).resolve_left valid) (card_lt_card (sdiff_ssubset sub twins))
  · exact core.progress_costly hΓ

private theorem progress_round (hΓ : Tiles Γ) (hl : #Γ < 2 ^ l) (hX : X.Valid Γ) :
    Progress Γ (roundBound #Γ l) #X.V₂ (round l Γ X) := by
  unfold round
  split_ifs with small partition scheme
  · refine .of_shapes (fun Z hZ => (mem_biUnion.1 hZ).elim fun _ color => good_colorOpt hX.sub color.2) ?_
    have le := hX.small
    calc #(fixAll Γ X) ≤ #(tuples X.V₂ #X.V₂) * 1 := card_biUnion_le_card_mul _ _ _ fun _ _ => card_opt_le
      _ = #X.V₂ ^ #X.V₂ := by rw [card_tuples, mul_one]
      _ ≤ (#Γ + l + 2) ^ #X.V₂ := Nat.pow_le_pow_left (by omega) _
      _ ≤ roundBound #Γ l := Nat.pow_le_pow_right (by omega) small
  · refine .of_shapes ?_ (card_twinShapes_le hl hX small)
    simp only [twinShapes, mem_union, mem_biUnion]
    rintro Z (color | ⟨_, -, parts⟩)
    exacts [good_colorOpt hX.sub color, good_partsOpt hΓ parts]
  · exact .of_shapes (fun _ => good_johnsonOpt hΓ) (card_opt_le.trans (Nat.pow_pos (by omega)))
  · exact ((isCore hl hX small partition scheme).progress_incomplete hΓ :)

/-! ## All rounds -/

private theorem sum_biUnion_le {α β : Type} [DecidableEq β] {s : Finset α} {t : α → Finset β} {f : β → ℕ} :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have overlap := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

/-- The potential: a bound for the number of structures that come from a structure or a graph. -/
private def potential (bound : ℕ) : Shape Ω ⊕ Graph Ω → ℕ :=
  Sum.elim (fun _ => 1) fun Y => bound ^ (descents #Y.V₂ + 1)

private theorem sum_potential_le {Ω : Type} {s : Finset (Shape Ω ⊕ Graph Ω)} {bound e : ℕ} (pos : 0 < bound)
    (h : ∀ Y, .inr Y ∈ s → descents #Y.V₂ < e) :
    ∑ x ∈ s, potential bound x ≤ #s * bound ^ e := by
  refine sum_le_card_nsmul _ _ _ ?_
  rintro (Z | Y) hx
  exacts [Nat.pow_pos pos, Nat.pow_le_pow_right pos (h Y hx)]

/-- The outcomes of a round have together at most the potential of the graph. -/
private theorem Progress.sum_potential_le {bound : ℕ} (pos : 0 < bound) (h : Progress Γ bound #X.V₂ s) :
    ∑ x ∈ s, potential bound x ≤ potential bound (.inr X) := by
  obtain free | ⟨card, shrinks⟩ := h.free_or_shrinks
  · calc ∑ x ∈ s, potential bound x ≤ #s * bound ^ (descents #X.V₂ + 1) :=
          Bab16.sum_potential_le pos fun Y hY => Nat.lt_succ_of_le (descents_mono (h.smaller Y hY).le)
      _ ≤ bound ^ (descents #X.V₂ + 1) := by grw [free, one_mul]
  · calc ∑ x ∈ s, potential bound x ≤ #s * bound ^ descents #X.V₂ :=
          Bab16.sum_potential_le pos fun Y hY => descents_lt (shrinks Y hY) (Nat.zero_lt_of_lt (h.smaller Y hY))
      _ ≤ bound ^ (descents #X.V₂ + 1) := by grw [card, pow_succ']

private theorem inl_mem_roundEach {Z : Shape Ω} :
    .inl Z ∈ roundEach l Γ s ↔ .inl Z ∈ s ∨ ∃ X, .inr X ∈ s ∧ .inl Z ∈ round l Γ X := by
  simp [roundEach]

private theorem inr_mem_roundEach : .inr Y ∈ roundEach l Γ s ↔ ∃ X, .inr X ∈ s ∧ .inr Y ∈ round l Γ X := by
  simp [roundEach]

/-- The largest `|V₂| + 1` among the graphs of `s`. -/
private def largest {Ω : Type} (s : Finset (Shape Ω ⊕ Graph Ω)) : ℕ := s.toRight.sup fun Y => #Y.V₂ + 1

/-- The set `t` that `n` rounds make of `s`. -/
private structure After (l : ℕ) (Γ : Finset (Finset Ω)) (s : Finset (Shape Ω ⊕ Graph Ω)) (n : ℕ)
    (t : Finset (Shape Ω ⊕ Graph Ω)) : Prop extends Fine Γ t where
  nonempty : s.Nonempty → t.Nonempty
  shrunk : ∀ Y, .inr Y ∈ t → #Y.V₂ + n ≤ #Γ
  sum_le : ∑ x ∈ t, potential (roundBound #Γ l) x ≤ ∑ x ∈ s, potential (roundBound #Γ l) x

private theorem roundEach_of_no_graph (h : s.toRight = ∅) : roundEach l Γ s = s := by
  have no_graph (Y : Graph Ω) : .inr Y ∉ s := fun hY => notMem_empty Y (h ▸ mem_toRight.2 hY)
  ext (Z | Y)
  · simp [inl_mem_roundEach, no_graph]
  · simp [inr_mem_roundEach, no_graph]

private theorem rounds_of_no_graph (h : s.toRight = ∅) : rounds l Γ s = s.toLeft := by
  rw [rounds, Function.iterate_fixed (roundEach_of_no_graph h)]

section
variable (hΓ : Tiles Γ) (hl : #Γ < 2 ^ l)
include hΓ hl

private theorem After.roundEach {n : ℕ} {t : Finset (Shape Ω ⊕ Graph Ω)} (h : After l Γ s n t) :
    After l Γ s (n + 1) (roundEach l Γ t) := by
  have progress X (hX : .inr X ∈ t) : Progress Γ (roundBound #Γ l) #X.V₂ (round l Γ X) :=
    progress_round hΓ hl (h.valid X hX)
  refine ⟨⟨fun Z hZ => ?_, fun Y hY => ?_⟩, fun ne => ?_, fun Y hY => ?_, ?_⟩
  · obtain old | ⟨X, hX, new⟩ := inl_mem_roundEach.1 hZ
    exacts [h.good Z old, (progress X hX).good Z new]
  · obtain ⟨X, hX, new⟩ := inr_mem_roundEach.1 hY
    exact (progress X hX).valid Y new
  · obtain ⟨Z | X, mem⟩ := h.nonempty ne
    · exact ⟨_, inl_mem_roundEach.2 (.inl mem)⟩
    · exact biUnion_nonempty.2 ⟨_, mem, round_nonempty hΓ hl (h.valid X mem)⟩
  · obtain ⟨X, hX, new⟩ := inr_mem_roundEach.1 hY
    have smaller := (progress X hX).smaller Y new
    have shrunk := h.shrunk X hX
    omega
  · refine (sum_biUnion_le.trans (sum_le_sum ?_)).trans h.sum_le
    rintro (Z | X) mem
    · simp
    · exact (progress X mem).sum_potential_le (Nat.pow_pos (by omega))

variable (hs : Fine Γ s)
include hs

private theorem after_iterate (n : ℕ) : After l Γ s n ((roundEach l Γ)^[n] s) := by
  induction n with
  | zero =>
    refine ⟨hs, id, fun Y hY => ?_, le_rfl⟩
    have small := (hs.valid Y hY).small
    omega
  | succ n ih => exact Function.iterate_succ_apply' .. ▸ ih.roundEach hΓ hl

private theorem card_iterate_le (n : ℕ) : #((roundEach l Γ)^[n] s) ≤ #s * (#Γ + l + 2) ^ (10 * l * (2 * l + 1)) := by
  have pos : 0 < roundBound #Γ l := Nat.pow_pos (by omega)
  have few (Y : Graph Ω) (hY : .inr Y ∈ s) : descents #Y.V₂ < 2 * l + 1 := by
    have small := (hs.valid Y hY).small
    exact Nat.lt_succ_of_le (descents_le (by omega))
  calc #((roundEach l Γ)^[n] s) ≤ ∑ x ∈ (roundEach l Γ)^[n] s, potential (roundBound #Γ l) x := by
        rw [card_eq_sum_ones]
        refine sum_le_sum ?_
        rintro (Z | Y) -
        exacts [le_rfl, Nat.pow_pos pos]
    _ ≤ ∑ x ∈ s, potential (roundBound #Γ l) x := (after_iterate hΓ hl hs n).sum_le
    _ ≤ #s * roundBound #Γ l ^ (2 * l + 1) := sum_potential_le pos few
    _ = #s * (#Γ + l + 2) ^ (10 * l * (2 * l + 1)) := by rw [roundBound, ← pow_mul]

/-- `V₂` loses a member in every round, so that only structures are left. -/
theorem rounds_nonempty (ne : s.Nonempty) : (rounds l Γ s).Nonempty := by
  have after := after_iterate hΓ hl hs (#Γ + 1)
  obtain ⟨Z | Y, mem⟩ := after.nonempty ne
  · exact ⟨Z, mem_toLeft.2 mem⟩
  · exact absurd (after.shrunk Y mem) (by omega)

/-- After `|Γ| + 1` rounds one more round changes nothing. -/
private theorem rounds_roundEach : rounds l Γ (roundEach l Γ s) = rounds l Γ s := by
  have no_graph : ((roundEach l Γ)^[#Γ + 1] s).toRight = ∅ := eq_empty_of_forall_notMem fun Y hY =>
    absurd ((after_iterate hΓ hl hs _).shrunk Y (mem_toRight.1 hY)) (by omega)
  rw [rounds, ← Function.iterate_succ_apply, Function.iterate_succ_apply', roundEach_of_no_graph no_graph, rounds]

omit hΓ hl in
private theorem largest_le : largest s ≤ #Γ + 1 := Finset.sup_le fun Y hY => by
  have small := (hs.valid Y (mem_toRight.1 hY)).small
  omega

private theorem largest_roundEach_lt (left : s.toRight ≠ ∅) : largest (roundEach l Γ s) < largest s := by
  have lt {X : Graph Ω} (hX : X ∈ s.toRight) : #X.V₂ < largest s := le_sup (f := fun Y : Graph Ω => #Y.V₂ + 1) hX
  obtain ⟨X, hX⟩ := nonempty_iff_ne_empty.2 left
  refine (Finset.sup_lt_iff (Nat.zero_lt_of_lt (lt hX))).2 fun Y hY => ?_
  obtain ⟨X, hX, new⟩ := inr_mem_roundEach.1 (mem_toRight.1 hY)
  exact Nat.lt_of_le_of_lt ((progress_round hΓ hl (hs.valid X hX)).smaller Y new) (lt (mem_toRight.2 hX))

theorem good_rounds {Z : Shape Ω} (h : Z ∈ rounds l Γ s) : Z.Good Γ :=
  (after_iterate hΓ hl hs _).good Z (mem_toLeft.1 h)

theorem card_rounds_le : #(rounds l Γ s) ≤ #s * (#Γ + l + 2) ^ (10 * l * (2 * l + 1)) :=
  card_toLeft_le.trans (card_iterate_le hΓ hl hs _)

end

/-! ## Canonicity -/

variable (g : Perm Ω)

@[canonical] private theorem on_smul {S : Finset (Finset Ω)} : (g • X).on (g • S) = g • X.on S := by
  canonicity [Graph.on]

@[canonical] private theorem half_smul {S : Finset (Finset Ω)} :
    (g • X).half (g • Γ) (g • S) = g • X.half Γ S := by
  classical canonicity [Graph.half]

@[canonical] private theorem descent_smul {col : Finset Ω → ℕ} :
    descent (g • Γ) (g • X) col = g • descent Γ X fun v => col (g • v) := by canonicity [descent, balanced]

private theorem jointCases_smul {c c' : Finset Ω → Finset Ω → ℕ} (h : ∀ u v, c' (g • u) (g • v) = c u v) :
    jointCases (g • Γ) (g • X) ((g • X).joint c') = g • jointCases Γ X (X.joint c) := by
  have joint u v : (g • X).joint c' (g • u) (g • v) = X.joint c u v := by
    simp only [Graph.joint, canonical]
    exact refinement₂_smul g (fun u _ v _ => by canonicity [Graph.paint, h]) u v
  canonicity [jointCases, pairColors, joint]

@[canonical] private theorem incomplete_smul (d : ℕ) : incomplete (g • Γ) (g • X) d = g • incomplete Γ X d := by
  have count (t : Fin d → Finset Ω) : (g • X).count d (g • t) = X.count d t := by
    canonicity [Graph.count, show (g • t).Injective ↔ t.Injective from (MulAction.injective g).of_comp_iff t]
  have slices := slice_smul g (refinement_smul (V := X.V₂) g fun t _ => count t)
  have joint a j := jointCases_smul (Γ := Γ) (X := X) g (slices a j)
  canonicity [incomplete, costly, product_biUnion, designCases, afterDesign, Clique, bigTwin_smul g fun t _ => count t,
    slices, joint, ← Sum.smul_inr (α := Shape Ω), ← smul_finset_singleton]

private theorem round_smul : round l (g • Γ) (g • X) = g • round l Γ X := by
  have core : (g • X).core (g • Γ) = g • X.core Γ := by canonicity [Graph.core, Graph.key]
  have fixed : fixAll (g • Γ) (g • X) = g • fixAll Γ X := by
    rw [fixAll, Graph.smul_V₂, card_smul_finset]
    canonicity [fixAll]
  canonicity [round, core, fixed, twinShapes, Graph.key]

theorem rounds_smul : rounds l (g • Γ) (g • s) = g • rounds l Γ s := by
  have each (t : Finset (Shape Ω ⊕ Graph Ω)) : roundEach l (g • Γ) (g • t) = g • roundEach l Γ t := by
    refine biUnion_smul g ?_
    rintro (Z | Y) -
    exacts [by simp, round_smul g]
  have iterate (n : ℕ) : (roundEach l (g • Γ))^[n] (g • s) = g • (roundEach l Γ)^[n] s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, each]
  rw [rounds, rounds, card_smul_finset, iterate]
  ext Z
  simp [← inv_smul_mem_iff]

/-! ## Time -/

variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)] {l d : Θ.ι → ℕ}
  {Γ : ∀ i, Finset (Finset (Ω i))} {X : ∀ i, Graph (Ω i)} {S : Θ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ok : ∀ i, (S i).Query → Prop} {w : ∀ i, (S i).Query → ℕ} {n : Θ.ι → ℕ}

private derive_poly Nat.pair Graph.key Graph.core twinShapes Graph.on Graph.half Graph.paint balanced descent
private derive_poly Graph.count given unary d
private derive_poly fixAll given bd ((#X.V₂ + #X.V₂ + 1) ^ #X.V₂)

private theorem course_afterDesign {c : ∀ i, Finset (Ω i) → Finset (Ω i) → ℕ} (hΓ : Poly Θ Γ) (hX : Poly Θ X)
    (hc : Poly (Θ.all fun i => Finset (Ω i) × Finset (Ω i)) fun p => c p.1 p.2.1.1 p.2.1.2) :
    Course Θ ans ok w (fun i => Text.afterDesign (Γ i) (X i) (c i)) (fun i => afterDesign (Γ i) (X i) (c i)) n := by
  have hV₁ : Poly Θ fun i => (X i).V₁ := by poly
  have hV₂ : Poly Θ fun i => (X i).V₂ := by poly
  refine .first (course_refinement (k := fun _ => 2) (by poly) (.un_const 2) (by poly) (by poly)) ?_
  keep joint
  refine .congr (b := fun i => jointCases (Γ i) (X i) fun u v => (Table.of ((X i).V₁ ∪ (X i).V₂)
    (refinement ((X i).V₁ ∪ (X i).V₂) fun t : Fin 2 → _ => (X i).paint (c i) (t 0) (t 1))).color ![u, v]) ?_
    fun i => by rw [color_refinement]; rfl
  refine .step_share (bigClass.poly (by poly) hV₂ (Table.color.poly joint.weaken (by poly))) ?_
  keep class₂
  refine .ite class₂.finset_eq_empty (.step (by poly)) ?_
  enter dominant₂
  refine .step_share (bigClass.poly (by poly) hV₁ (Table.color.poly joint.weaken (by poly))) ?_
  keep class₁
  refine .ite class₁.finset_eq_empty (.step (by poly)) (.test (by poly) (.step (by poly)) ?_)
  enter dominant₁, colored
  exact course_coherentSplit hΓ class₁ class₂ (Table.color.poly joint.weaken (by poly))

private theorem course_incomplete (hd : PolyU Θ d) (hΓ : Poly Θ Γ) (hX : Poly Θ X)
    (hb : PBd Θ fun i => (#(X i).V₂ + d i + 1) ^ d i) :
    Course Θ ans ok w (fun i => Text.incomplete (Γ i) (X i) (d i)) (fun i => incomplete (Γ i) (X i) (d i)) n := by
  have hV₂ : Poly Θ fun i => (X i).V₂ := by poly
  refine .step_share (poly_table hV₂ hd hb (Graph.count.poly hX.weaken .var hd.weaken)) ?_
  keep coloring
  refine .step_share (poly_bigTwin hV₂ hd hb (Table.color.poly coloring.weaken .var)) ?_
  keep twins
  refine .congr (.ite (test := fun _ => inferInstance) twins.finset_nonempty (b' := fun i => costly (Γ i) (X i) (d i))
    (b := fun i => {.inr ((X i).half (Γ i) (bigTwin (X i).V₂ (Table.of (X i).V₂ ((X i).count (d i))).color))}) ?_ ?_)
    fun i => by rw [bigTwin_congr fun _ => color_of, incomplete]
  · enter some_twins
    exact .step (Poly.inr (Graph.half.poly hΓ hX twins)).finset_singleton
  enter no_twins
  refine .first (course_refinement hV₂ hd hb (Table.color.poly coloring.weaken .var)) ?_
  keep coherent
  refine .biUnion ((poly_tuples hV₂ hd hb).finset_product (.finset_range hd)) ?_
  enter p hp chosen
  refine .step_share hp ?_
  keep hp
  refine .congr (b := fun i => designCases (Γ i) (X i) (slice (Table.of (X i).V₂ (refinement (X i).V₂
    (Table.of (X i).V₂ ((X i).count (d i))).color)).color (p i).1 (p i).2) ((p i).2 + 1 < d i)) ?_
    fun i => by rw [color_refinement, refinement_congr fun _ => color_of]
  refine .step_share (by poly) ?_
  keep dominant
  refine .ite dominant.finset_eq_empty (.step (by poly)) (.test (by poly) ?_ (.pure .finset_empty))
  enter some_dominant, second
  exact course_afterDesign hΓ hX (Table.color.poly coherent.weaken (by poly [pad]))

/-- The number of the orders in which the points of a small `V₂` are fixed. -/
private theorem orders_le {m M l : ℕ} (le : m ≤ M) (small : m ≤ 10 * l) :
    (m + m + 1) ^ m ≤ ((M + l + 2) ^ l) ^ 20 :=
  calc (m + m + 1) ^ m ≤ (2 * (M + l + 2)) ^ (10 * l) := by gcongr <;> omega
    _ ≤ ((M + l + 2) * (M + l + 2)) ^ (10 * l) := by gcongr; omega
    _ = ((M + l + 2) ^ l) ^ 20 := by rw [← pow_two, ← pow_mul, ← pow_mul]; ring_nf

private theorem course_round (hl : PolyU Θ l) (hΓ : Poly Θ Γ) (hX : Poly Θ X)
    (hb : PBd Θ fun i => (#(Γ i) + l i + 2) ^ l i) (valid : ∀ i, (X i).Valid (Γ i)) :
    Course Θ ans ok w (fun i => Text.round (l i) (Γ i) (X i)) (fun i => round (l i) (Γ i) (X i)) n := by
  have le i : #(X i).V₂ ≤ #(Γ i) := by
    have small := (valid i).small
    omega
  refine .step_share hX ?_
  keep hX
  refine .ite (by poly) ?_ ?_
  · enter small
    have fixed := fixAll.poly hΓ hX ((hb.pow 20).of_le fun i => orders_le (le i) (small i))
    exact .step (fixed.finset_disjSum .finset_empty)
  enter large
  refine .step_share (twinShapes.poly hΓ hX) ?_
  keep partitions
  refine .ite partitions.finset_nonempty (.pure (partitions.weakenSub.finset_disjSum .finset_empty)) ?_
  enter no_partition
  refine .step_share (Graph.core.poly hΓ hX) ?_
  keep core
  refine .step_share (johnsonOpt.poly hΓ core) ?_
  keep scheme
  refine .ite scheme.finset_nonempty (.pure (scheme.weakenSub.finset_disjSum .finset_empty)) ?_
  enter no_scheme
  refine course_incomplete (by poly) hΓ core (hb.of_le fun i => ?_)
  have same : #((X i).core (Γ i)).V₂ ≤ #(Γ i) := le i
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (min_le_right ..))

theorem course_rounds {s : ∀ i, Finset (Shape (Ω i) ⊕ Graph (Ω i))} (hl : PolyU Θ l) (hΓ : Poly Θ Γ) (hs : Poly Θ s)
    (hb : PBd Θ fun i => (#(Γ i) + l i + 2) ^ l i ^ 2) (tiles : ∀ i, Tiles (Γ i)) (lt : ∀ i, #(Γ i) < 2 ^ l i)
    (fine : ∀ i, Fine (Γ i) (s i)) :
    Course Θ ans ok w (fun i => Text.rounds (l i) (Γ i) (s i)) (fun i => rounds (l i) (Γ i) (s i)) n := by
  have one_round : PBd Θ fun i => (#(Γ i) + l i + 2) ^ l i :=
    hb.of_le fun i => Nat.pow_le_pow_right (by omega) (Nat.le_self_pow two_ne_zero _)
  have all_rounds : PBd Θ fun i => #(s i) * (#(Γ i) + l i + 2) ^ (10 * l i * (2 * l i + 1)) := by
    refine (PBd.card hs).mul ((hb.pow 30).of_le fun i => ?_)
    have le_sq : l i ≤ l i ^ 2 := Nat.le_self_pow two_ne_zero _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by linarith)
  have fine_reached i t : (∃ j, t = (roundEach (l i) (Γ i))^[j] (s i)) → Fine (Γ i) t :=
    fun ⟨j, e⟩ => e ▸ (after_iterate (tiles i) (lt i) (fine i) j).toFine
  refine .loop (v := fun i t => if t.toRight = ∅ then .inr t.toLeft else .inl (roundEach (l i) (Γ i) t))
    (fun i => rounds (l i) (Γ i)) (fun i t => ∃ j, t = (roundEach (l i) (Γ i))^[j] (s i)) (fun _ => largest) hs
    ((((small_good hΓ).sum (small_valid hΓ)).finset all_rounds).mono ?_)
    (((PBd.card hΓ).add (.const 1)).of_le fun i => largest_le (fine i)) (fun _ => ⟨0, rfl⟩) ?_ ?_ ?_
  · rintro i _ ⟨j, rfl⟩
    refine ⟨card_iterate_le (tiles i) (lt i) (fine i) j, ?_⟩
    rintro (Z | Y) mem
    exacts [(fine_reached i _ ⟨j, rfl⟩).good Z mem, (fine_reached i _ ⟨j, rfl⟩).valid Y mem]
  · rintro i _ t' ⟨j, rfl⟩ next
    split_ifs at next with left
    obtain rfl := Sum.inl.inj next
    exact ⟨⟨j + 1, (Function.iterate_succ_apply' ..).symm⟩,
      largest_roundEach_lt (tiles i) (lt i) (fine_reached i _ ⟨j, rfl⟩) left⟩
  · intro i t ht
    split_ifs with left
    exacts [rounds_of_no_graph left, (rounds_roundEach (tiles i) (lt i) (fine_reached i t ht)).symm]
  enter t ht reached
  have members := ht.finset_elems
  have shapes : Poly Θ fun i => (t i).toLeft := by
    refine Poly.finset_of_list (members.list_filterMap (f := fun _ => Sum.getLeft?) ?_) ?_
    · poly [Sum.getLeft?]
    · simp
  have graphs : Poly Θ fun i => (t i).toRight := by
    refine Poly.finset_of_list (members.list_filterMap (f := fun _ => Sum.getRight?) ?_) ?_
    · poly [Sum.getRight?]
    · simp
  refine .ite (graphs.eq .finset_empty) (.pure (.inr shapes.weakenSub)) ?_
  enter left
  refine .map (fun _ => Sum.inl) (b := fun i => roundEach (l i) (Γ i) (t i)) (.biUnion ht ?_) .inl
  enter x hx mem
  refine .sum_elim hx ?_ ?_
  · enter Z hZ shape
    exact .congr (.pure (Poly.inl hZ).finset_singleton) fun i => by rw [shape i, Sum.elim_inl]
  · enter Y hY graph
    have valid i : (Y i).Valid (Γ i) := (fine_reached i _ (reached i)).valid _ (graph i ▸ mem i)
    exact .congr (course_round hl hΓ hY one_round valid) fun i => by rw [graph i, Sum.elim_inr]

end QL.Bab16
