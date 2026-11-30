/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import QLStatement.Cited.Text.Groups.HBD17Split

/-! # Structures on `Γ` (Section 5.3 of [HBD17])

Colorings, colored partitions and Johnson schemes as structures on `Γ`. Each constructor returns the structure if its
conditions hold, and nothing otherwise. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv
open scoped Pointwise

/-! ## The induced coloring of the `d`-subsets has no dominant color (Section 5.3.1) -/

/-- At most two thirds of the pairs of `W` have the colors `ν`. -/
private theorem three_mul_card_pairs_le {U C : Type} [DecidableEq U] [DecidableEq C] {col : U → C} {W : Finset U}
    {n : ℕ} (hW : 4 ≤ #W) (hn : 4 * n ≤ 3 * #W) (classes : ∀ c, #{w ∈ W | col w = c} ≤ n) (ν : Multiset C) :
    3 * #{e ∈ W.powersetCard 2 | e.val.map col = ν} ≤ 2 * (#W).choose 2 := by
  have double (k : ℕ) : 2 * k.choose 2 = k * (k - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' k.even_mul_pred_self.two_dvd]
  obtain other | two := ne_or_eq ν.card 2
  · rw [filter_false_of_mem fun e he colors => other ?_]
    · exact Nat.zero_le _
    · simpa [← colors] using (mem_powersetCard.1 he).2
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 two
  obtain rfl | ne := eq_or_ne a b
  · have inside : {e ∈ W.powersetCard 2 | e.val.map col = {a, a}} ⊆ {w ∈ W | col w = a}.powersetCard 2 := by
      simp only [subset_iff, mem_filter, mem_powersetCard]
      refine fun e ⟨⟨sub, card⟩, colors⟩ => ⟨fun x hx => ⟨sub hx, ?_⟩, card⟩
      simpa [colors] using Multiset.mem_map_of_mem col (show x ∈ e.val from hx)
    have few : n * (n - 1) * 16 ≤ #W * (#W - 1) * 9 := by
      linarith [Nat.mul_le_mul hn (show 4 * (n - 1) ≤ 3 * (#W - 1) by omega)]
    grw [card_le_card inside, card_powersetCard, classes a]
    linarith [double n, double #W, Nat.zero_le (#W * (#W - 1))]
  · have across : {e ∈ W.powersetCard 2 | e.val.map col = {a, b}} ⊆
        ({w ∈ W | col w = a} ×ˢ {w ∈ W | col w = b}).image fun p => {p.1, p.2} := fun e he => by
      obtain ⟨⟨sub, card⟩, colors⟩ := (mem_filter.1 he).imp_left mem_powersetCard.1
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 (show a ∈ e.val.map col by simp [colors])
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 (show b ∈ e.val.map col by simp [colors])
      refine mem_image.2 ⟨(x, y), by simp [sub hx, sub hy], eq_of_subset_of_card_le ?_ ?_⟩
      · exact insert_subset hx (singleton_subset_iff.2 hy)
      · rw [card, card_pair (ne_of_apply_ne col ne)]
    have apart : #{w ∈ W | col w = a} + #{w ∈ W | col w = b} ≤ #W :=
      card_filter_add_le fun _ _ ha hb => ne (ha.symm.trans hb)
    grw [card_le_card across, card_image_le, card_product, double]
    generalize #{w ∈ W | col w = a} = p, #{w ∈ W | col w = b} = q at *
    have mean : 4 * p * q ≤ #W ^ 2 := (four_mul_le_sq_add p q).trans (Nat.pow_le_pow_left apart 2)
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hW
    rw [hm] at mean ⊢
    change _ ≤ (m + 4) * (m + 3)
    nlinarith

/-- If no color class of `V` has more than `2|V|/3` points, at most two thirds of the `d`-subsets have the colors `μ`
(Section 5.3.1): count the pairs of such a subset and `d - 2` of its points. -/
private theorem three_mul_card_colors_le {U C : Type} [DecidableEq U] [DecidableEq C] {col : U → C} {V : Finset U}
    {d : ℕ} (hd : 2 ≤ d) (hV : 10 * d ≤ #V) (classes : ∀ c, 3 * #{w ∈ V | col w = c} ≤ 2 * #V) (μ : Multiset C) :
    3 * #{B ∈ V.powersetCard d | B.val.map col = μ} ≤ 2 * (#V).choose d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  set F := {B ∈ V.powersetCard (k + 2) | B.val.map col = μ}
  have subsets (B) (hB : B ∈ F) : (k + 2).choose k ≤ #((V.powersetCard k).bipartiteAbove (· ⊇ ·) B) := by
    obtain ⟨sub, card⟩ := mem_powersetCard.1 (mem_filter.1 hB).1
    rw [← card, ← card_powersetCard]
    exact card_le_card fun D hD => (mem_bipartiteAbove _).2 ⟨powersetCard_mono sub hD, (mem_powersetCard.1 hD).1⟩
  have supersets (D) (hD : D ∈ V.powersetCard k) : #(F.bipartiteBelow (· ⊇ ·) D) ≤ 2 * (#V - k).choose 2 / 3 := by
    obtain ⟨sub, card⟩ := mem_powersetCard.1 hD
    have rest : #(V \ D) = #V - k := by rw [card_sdiff_of_subset sub, card]
    have to_pairs : #(F.bipartiteBelow (· ⊇ ·) D) ≤
        #{e ∈ (V \ D).powersetCard 2 | e.val.map col = μ - D.val.map col} := by
      refine card_le_card_of_injOn (· \ D) (fun B hB => ?_) fun B hB B' hB' same => ?_
      · obtain ⟨hB, DB⟩ := (mem_bipartiteBelow _).1 hB
        obtain ⟨⟨BV, size⟩, rfl⟩ := (mem_filter.1 hB).imp_left mem_powersetCard.1
        refine mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset_sdiff BV Subset.rfl, ?_⟩, ?_⟩
        · rw [card_sdiff_of_subset DB, size, card, Nat.add_sub_cancel_left]
        · rw [eq_tsub_iff_add_eq_of_le (Multiset.map_le_map (val_le_iff.2 DB)), ← Multiset.map_add, sdiff_val,
            tsub_add_cancel_of_le (val_le_iff.2 DB)]
      · exact (sdiff_left_inj ((mem_bipartiteBelow _).1 hB).2 ((mem_bipartiteBelow _).1 hB').2).1 same
    have small (c) : #{w ∈ V \ D | col w = c} ≤ 2 * #V / 3 := by
      grw [card_le_card (filter_subset_filter _ sdiff_subset), Nat.le_div_iff_mul_le three_pos, mul_comm, classes c]
    grw [to_pairs, Nat.le_div_iff_mul_le three_pos, mul_comm, ← rest]
    exact three_mul_card_pairs_le (by omega) (by omega) small _
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos (k.le_add_right 2))
  calc 3 * #F * (k + 2).choose k ≤ #(V.powersetCard k) * (3 * (2 * (#V - k).choose 2 / 3)) := by
        linarith [card_mul_le_card_mul _ subsets supersets]
    _ ≤ (#V).choose k * (2 * (#V - k).choose 2) := by grw [card_powersetCard, Nat.mul_div_le]
    _ = 2 * (#V).choose (k + 2) * (k + 2).choose k := by
        rw [mul_assoc, Nat.choose_mul (k.le_add_right 2), Nat.add_sub_cancel_left, mul_left_comm]

/-! ## The constructors -/

variable {Ω : Type} [DecidableEq Ω]
  {Γ V top : Finset (Finset Ω)} {lab : Finset Ω → ℕ × Finset (Finset Ω)} {key : Finset Ω → ℕ}
  {P : Finset (Finset (Finset Ω))} {X : Graph Ω} {Z : Shape Ω} {a : Finset Ω} {b : ℕ}

/-! ## The structures are good -/

section
variable {K : Subgroup (Perm Ω)} (hK : ∀ g ∈ K, g • Shape.of Γ top lab = .of Γ top lab) (ha : a ∈ Γ)
include hK ha

/-- An automorphism of a labeled family keeps the colors and moves the subsets. -/
private theorem label_smul {g : Perm Ω} (hg : g ∈ K) : lab (g • a) = ((lab a).1, g • (lab a).2) := by
  have moved : (g • a, (lab a).1, g • (lab a).2) ∈ (Shape.of Γ top lab).cells := by
    rw [← hK g hg, Shape.smul_def]
    exact mem_image.2 ⟨(a, lab a), mem_image_of_mem _ ha, rfl⟩
  obtain ⟨b, -, same⟩ := mem_image.1 moved
  obtain ⟨rfl, label⟩ := Prod.ext_iff.1 same
  exact label

/-- An orbit lies in a color class. -/
private theorem orbitIn_subset_of_color {S : Finset (Finset Ω)} (h : ∀ b ∈ Γ, (lab b).1 = (lab a).1 → b ∈ S) :
    orbitIn K Γ a ⊆ S := fun b hb => by
  obtain ⟨hb, g, hg, rfl⟩ := mem_orbitIn.1 hb
  exact h _ hb (by rw [label_smul hK ha hg])

end

theorem good_colorOpt (hV : V ⊆ Γ) (h : Z ∈ colorOpt Γ V key) : Z.Good Γ := by
  obtain ⟨rfl, rest, classes⟩ := mem_opt.1 h
  refine {
    labels := ⟨_, rfl, fun a _ => ?_, fun _ _ => Subset.rfl, nofun, fun c A hA A' hA' _ => ?_⟩
    apart := ⟨nofun, nofun⟩
    small := Nat.zero_le _
    ne_one := Nat.zero_ne_one
    ctrl K hK _ a ha := ?_ }
  · have rank_le : #{w ∈ V | key w < key a} ≤ #Γ := card_le_card ((filter_subset ..).trans hV)
    dsimp only
    split <;> omega
  · rw [subset_empty.1 hA, subset_empty.1 hA']
  by_cases haV : a ∈ V
  · grw [orbitIn_subset_of_color hK ha (S := {w ∈ V | key w = key a}) fun b _ color => ?_, classes a haV]
    simp only [haV, ↓reduceIte] at color
    split at color
    next hbV =>
      refine mem_filter.2 ⟨hbV, eq_of_le_of_not_lt (not_lt.1 fun lt => ?_) fun lt => ?_⟩
      · exact (card_filter_key_lt haV lt).ne' (Nat.add_right_cancel color)
      · exact (card_filter_key_lt hbV lt).ne (Nat.add_right_cancel color)
    next => omega
  · grw [orbitIn_subset_of_color hK ha (S := Γ \ V) fun b hb color => ?_, rest]
    exact mem_sdiff.2 ⟨hb, fun hbV => by simp [haV, hbV] at color⟩

/-- The labels by a graph in which `V₂` consists of unions of members of `Γ` outside `V₁`, and sets of one size are
neighborhoods equally often. -/
private theorem Graph.labels_label (hΓ : Tiles Γ) (tiles : Tiles X.V₂)
    (union : ∀ B ∈ X.V₂, B = (Γ.filter (· ⊆ B)).sup id) (outside : ∀ B ∈ X.V₂, ∀ v ∈ X.V₁, ¬v ⊆ B)
    (sym : ∀ A ⊆ X.V₂, ∀ A' ⊆ X.V₂, #A = #A' →
      #{a ∈ Γ | a ∈ X.V₁ ∧ X.neighbors a = A} = #{a ∈ Γ | a ∈ X.V₁ ∧ X.neighbors a = A'}) :
    (Shape.of Γ X.V₂ X.label).Labels Γ X.label := by
  have inside {a B} (ha : a ∈ Γ) (hB : B ∈ X.V₂) (sub : a ⊆ B) : X.label a = (2, {B}) := by
    rw [label, ite_eq_right fun h => outside B hB a h sub, ite_eq_left ⟨B, hB, sub⟩,
      tiles.filter_subset_eq (hΓ.nonempty a ha) hB sub]
  have label_iff {c A a} (hA : A.Nonempty) (ha : a ∈ Γ) : X.label a = (c, A) ↔
      c = 1 ∧ a ∈ X.V₁ ∧ X.neighbors a = A ∨ c = 2 ∧ ∃ B ∈ X.V₂, a ⊆ B ∧ A = {B} := by
    refine ⟨fun h => ?_, ?_⟩
    · rw [label] at h
      split_ifs at h with first second
      · exact .inl ⟨(Prod.mk.inj h).1.symm, first, (Prod.mk.inj h).2⟩
      · obtain ⟨B, hB, sub⟩ := second
        rw [tiles.filter_subset_eq (hΓ.nonempty a ha) hB sub] at h
        exact .inr ⟨(Prod.mk.inj h).1.symm, B, hB, sub, (Prod.mk.inj h).2.symm⟩
      · exact absurd (Prod.mk.inj h).2.symm hA.ne_empty
    · rintro (⟨rfl, first, rfl⟩ | ⟨rfl, B, hB, sub, rfl⟩)
      exacts [ite_eq_left first, inside ha hB sub]
  have members {B} (hB : B ∈ X.V₂) : {a ∈ Γ | X.label a = (2, {B})} = Γ.filter (· ⊆ B) :=
    filter_congr fun a ha => by simp [label_iff (singleton_nonempty B) ha, hB]
  refine ⟨rfl, fun a _ => ?_, fun a _ => ?_, fun B hB => members hB ▸ union B hB, fun c A hA A' hA' card => ?_⟩
  · rw [label]
    split_ifs <;> simp
  · rw [label]
    split_ifs <;> simp [neighbors, Shape.of]
  obtain rfl | ne := A.eq_empty_or_nonempty
  · rw [card_eq_zero.1 card.symm]
  have ne' : A'.Nonempty := card_pos.1 (card ▸ ne.card_pos)
  by_cases member : c = 2 ∧ #A = 1
  · obtain ⟨rfl, one⟩ := member
    obtain ⟨B, rfl⟩ := card_eq_one.1 one
    obtain ⟨B', rfl⟩ := card_eq_one.1 (card ▸ one)
    have hB : B ∈ X.V₂ := singleton_subset_iff.1 hA
    have hB' : B' ∈ X.V₂ := singleton_subset_iff.1 hA'
    rw [members hB, members hB']
    obtain rfl | ⟨a, ha⟩ := Γ.eq_empty_or_nonempty
    · rfl
    refine Nat.eq_of_mul_eq_mul_right (hΓ.nonempty a ha).card_pos ?_
    rw [← hΓ.card_sup (filter_subset ..) ha, ← hΓ.card_sup (filter_subset ..) ha, ← union B hB, ← union B' hB']
    exact tiles.card_eq B hB B' hB'
  have vertices {A₀} (ne₀ : A₀.Nonempty) (size : #A₀ = #A) :
      {a ∈ Γ | X.label a = (c, A₀)} = {a ∈ Γ | c = 1 ∧ a ∈ X.V₁ ∧ X.neighbors a = A₀} :=
    filter_congr fun a ha => (label_iff ne₀ ha).trans
      (or_iff_left fun ⟨two, B, _, _, single⟩ => member ⟨two, by simp [← size, single]⟩)
  rw [vertices ne rfl, vertices ne' card.symm]
  by_cases one : c = 1
  · simpa only [one, true_and] using sym A hA A' hA' card
  · simp [one]

theorem good_partsOpt (hΓ : Tiles Γ) (h : Z ∈ partsOpt Γ P) : Z.Good Γ := by
  obtain ⟨rfl, ok⟩ := mem_opt.1 h
  set top := P.image (·.sup id)
  have part {p} (hp : p ∈ P) : Γ.filter (· ⊆ p.sup id) = p := by
    rw [filter_congr fun a => hΓ.subset_sup_iff (ok.sub p hp), filter_mem_eq_inter, inter_eq_right.2 (ok.sub p hp)]
  have tiles : Tiles top :=
    hΓ.image_sup ok.sub (fun p hp => card_pos.1 (two_pos.trans_le (ok.two_le p hp))) ok.disjoint ok.card_eq
  have card : #top = #P := card_image_of_injOn fun p hp q hq same => by rw [← part hp, ← part hq, same]
  have size {p} (hp : p ∈ P) : #top * #p ≤ #Γ := by
    rw [card, ← sum_const_nat fun q hq => ok.card_eq q hq p hp, ← card_biUnion (t := fun q => q) ok.disjoint]
    exact card_le_card (biUnion_subset.2 ok.sub)
  have covered_iff {a} (ha : a ∈ Γ) : a ∈ P.biUnion id ↔ ∃ B ∈ top, a ⊆ B := by
    rw [exists_mem_image, mem_biUnion]
    exact exists_congr fun p => and_congr_right fun hp => (hΓ.subset_sup_iff (ok.sub p hp) ha).symm
  have as_graph : Shape.of Γ top (fun a => if a ∈ P.biUnion id then (2, top.filter (a ⊆ ·)) else (0, ∅)) =
      .of Γ top (Graph.label ⟨∅, top, ∅⟩) :=
    Shape.ext rfl (image_congr fun a ha => by simp only [Graph.label, covered_iff ha, notMem_empty, ↓reduceIte])
  have two : 2 ≤ #top := card ▸ ok.two_le_card
  refine {
    labels := as_graph ▸ ⟨_, Graph.labels_label (X := ⟨∅, top, ∅⟩) hΓ tiles ?_ nofun (by simp)⟩
    apart := tiles.toApart
    small := ?_
    ne_one := (one_lt_two.trans_le two).ne'
    ctrl K hK short a ha := ?_ }
  · exact forall_mem_image.2 fun p hp => by rw [part hp]
  · obtain ⟨p, hp⟩ := card_pos.1 (two_pos.trans_le ok.two_le_card)
    change 3 * #top ≤ _
    nlinarith [size hp, ok.two_le p hp]
  by_cases covered : a ∈ P.biUnion id
  · obtain ⟨p, hp, mem⟩ := mem_biUnion.1 covered
    have cover : orbitIn K Γ a ⊆ (orbitIn K top (p.sup id)).biUnion fun B => Γ.filter (· ⊆ B) := fun b hb => by
      obtain ⟨hb, g, hg, rfl⟩ := mem_orbitIn.1 hb
      have fixed : g • top = top := congrArg Shape.top (hK g hg)
      refine mem_biUnion.2 ⟨g • p.sup id, mem_orbitIn.2 ⟨?_, g, hg, rfl⟩, mem_filter.2 ⟨hb, ?_⟩⟩
      · exact fixed ▸ smul_mem_smul_finset (mem_image_of_mem _ hp)
      · exact smul_finset_subset_smul_finset (le_sup (f := id) mem)
    have members (B) (hB : B ∈ orbitIn K top (p.sup id)) : #(Γ.filter (· ⊆ B)) ≤ #p := by
      obtain ⟨q, hq, rfl⟩ := mem_image.1 (orbitIn_subset hB)
      rw [part hq, ok.card_eq q hq p hp]
    calc 3 * #(orbitIn K Γ a) ≤ 3 * #(orbitIn K top (p.sup id)) * #p := by
          grw [cover, card_biUnion_le_card_mul _ _ _ members, mul_assoc]
      _ ≤ 2 * #top * #p := Nat.mul_le_mul_right _ (short _ (mem_image_of_mem _ hp))
      _ ≤ 2 * #Γ := by grw [mul_assoc, size hp]
  · grw [orbitIn_subset_of_color hK ha (S := Γ \ P.biUnion id) fun b hb color => ?_, ok.rest]
    exact mem_sdiff.2 ⟨hb, fun covered' => by simp only [covered, covered', ↓reduceIte, reduceCtorEq] at color⟩

theorem good_johnsonOpt (hΓ : Tiles Γ) (h : Z ∈ johnsonOpt Γ X) : Z.Good Γ := by
  obtain ⟨rfl, ok⟩ := mem_opt.1 h
  have valid : X.Valid Γ := ok.valid
  have maps : Set.MapsTo X.neighbors X.V₁ (X.V₂.powersetCard X.deg) := fun v hv =>
    mem_powersetCard.2 ⟨filter_subset .., ok.deg v hv⟩
  have surj : Set.SurjOn X.neighbors X.V₁ (X.V₂.powersetCard X.deg) :=
    surjOn_of_injOn_of_card_le _ maps ok.inj (by rw [card_powersetCard, ok.all])
  have count {A} (hA : A ⊆ X.V₂) : #{a ∈ Γ | a ∈ X.V₁ ∧ X.neighbors a = A} = if #A = X.deg then 1 else 0 := by
    split_ifs with size
    · obtain ⟨v, hv, rfl⟩ := surj (mem_powersetCard.2 ⟨hA, size⟩)
      refine card_eq_one.2 ⟨v, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨valid.sub hv, hv, rfl⟩, fun w hw => ?_⟩⟩
      obtain ⟨-, hw, same⟩ := mem_filter.1 hw
      exact ok.inj w hw v hv same
    · exact card_eq_zero.2 (filter_false_of_mem fun a _ ⟨ha, same⟩ => size (same ▸ ok.deg a ha))
  have first {b} (hb : b ∈ Γ) : (X.label b).1 = 1 ↔ b ∈ X.V₁ := by
    rw [Graph.label]
    split_ifs <;> simp [*]
  refine {
    labels := ⟨_, Graph.labels_label hΓ valid.tiles valid.union valid.outside fun A hA A' hA' card => ?_⟩
    apart := valid.tiles.toApart
    small := valid.small
    ne_one := fun one : #X.V₂ = 1 => by linarith [ok.two_le, ok.le]
    ctrl K hK short a ha := ?_ }
  · rw [count hA, count hA', card]
  by_cases vertex : a ∈ X.V₁
  · have classes (O) : 3 * #{w ∈ X.V₂ | orbitIn K X.V₂ w = O} ≤ 2 * #X.V₂ := by
      obtain empty | ⟨v, hv⟩ := {w ∈ X.V₂ | orbitIn K X.V₂ w = O}.eq_empty_or_nonempty
      · simp [empty]
      obtain ⟨mem, rfl⟩ := mem_filter.1 hv
      refine le_trans (Nat.mul_le_mul_left 3 (card_le_card fun w hw => ?_)) (short v mem)
      exact (mem_filter.1 hw).2 ▸ self_mem_orbitIn (mem_filter.1 hw).1
    have vertices : orbitIn K Γ a ⊆ X.V₁ :=
      orbitIn_subset_of_color hK ha fun b hb color => (first hb).1 (color.trans ((first ha).2 vertex))
    have same_orbits (b) (hb : b ∈ orbitIn K Γ a) : X.neighbors b ∈ (X.V₂.powersetCard X.deg).filter fun B =>
        B.val.map (orbitIn K X.V₂) = (X.neighbors a).val.map (orbitIn K X.V₂) := by
      refine mem_filter.2 ⟨maps (vertices hb), ?_⟩
      obtain ⟨-, g, hg, rfl⟩ := mem_orbitIn.1 hb
      have moved : X.neighbors (g • a) = g • X.neighbors a := by
        simpa [Graph.label, vertex, vertices hb] using label_smul hK ha hg
      rw [moved, smul_finset_def, image_val_of_injOn (MulAction.injective g).injOn, Multiset.map_map]
      exact Multiset.map_congr rfl fun v _ => orbitIn_eq (mem_orbitIn.2 ⟨mem_singleton_self _, g, hg, rfl⟩)
    grw [card_le_card_of_injOn _ same_orbits fun b hb b' hb' => ok.inj b (vertices hb) b' (vertices hb'),
      three_mul_card_colors_le ok.two_le ok.le classes, ← ok.all, valid.sub]
  · grw [orbitIn_subset_of_color hK ha (S := Γ \ X.V₁) fun b hb color => ?_,
      three_mul_card_sdiff_le valid.sub valid.large]
    exact mem_sdiff.2 ⟨hb, fun vertex' => vertex ((first ha).1 (color ▸ (first hb).2 vertex'))⟩

/-- The partition of `C ⊆ Γ` into classes `cl a` of one size `n ≥ 2`, if `C` is large and the classes are not. -/
theorem partsOK_image {C : Finset (Finset Ω)} {cl : Finset Ω → Finset (Finset Ω)} {n : ℕ} (hC : C ⊆ Γ)
    (sub : ∀ a ∈ C, cl a ⊆ Γ) (self : ∀ a ∈ C, a ∈ cl a) (eq : ∀ a ∈ C, ∀ b ∈ cl a, cl b = cl a)
    (size : ∀ a ∈ C, #(cl a) = n) (two : 2 ≤ n) (small : n < #C) (large : #Γ ≤ 3 * #C) : PartsOK Γ (C.image cl) := by
  have cover : C ⊆ (C.image cl).biUnion id := fun a ha => mem_biUnion.2 ⟨_, mem_image_of_mem _ ha, self a ha⟩
  have count : #C ≤ #(C.image cl) * n :=
    (card_le_card cover).trans (card_biUnion_le_card_mul _ _ n (forall_mem_image.2 fun a ha => (size a ha).le))
  refine ⟨forall_mem_image.2 sub, ?_, ?_, forall_mem_image.2 fun a ha => size a ha ▸ two, by nlinarith, ?_⟩
  · simp only [forall_mem_image]
    exact fun a ha b hb ne => disjoint_left.2 fun z hza hzb => ne ((eq a ha z hza).symm.trans (eq b hb z hzb))
  · simp only [forall_mem_image]
    exact fun a ha b hb => (size a ha).trans (size b hb).symm
  · grw [← cover, three_mul_card_sdiff_le hC large]

/-! ## All constructions are canonical -/

variable (g : Perm Ω)

@[canonical] theorem Graph.smul_V₁ : (g • X).V₁ = g • X.V₁ := rfl

@[canonical] theorem Graph.smul_V₂ : (g • X).V₂ = g • X.V₂ := rfl

@[canonical] theorem Graph.smul_A : (g • X).A = g • X.A := rfl

@[canonical] theorem Graph.neighbors_smul (v : Finset Ω) : (g • X).neighbors (g • v) = g • X.neighbors v := by
  canonicity [neighbors]

@[canonical] theorem Graph.twinClass_smul (v : Finset Ω) : (g • X).twinClass (g • v) = g • X.twinClass v := by
  canonicity [twinClass]

@[canonical] theorem Graph.deg_smul : (g • X).deg = X.deg := by canonicity [deg]

@[canonical] theorem Graph.of_smul {V₁ V₂ : Finset (Finset Ω)} {r : Finset Ω → Finset Ω → Prop} [DecidableRel r] :
    Graph.of (g • V₁) (g • V₂) r = g • Graph.of V₁ V₂ fun u v => r (g • u) (g • v) := by canonicity [of]

@[canonical] theorem Graph.valid_smul : (g • X).Valid (g • Γ) ↔ X.Valid Γ := by
  canonicity [valid_iff, tiles_iff, apart_iff]

@[canonical] theorem colorOpt_smul : colorOpt (g • Γ) (g • V) key = g • colorOpt Γ V fun v => key (g • v) :=
  opt_smul g (by canonicity []) (Shape.smul_of (top := ∅) g fun a _ => by canonicity [smul_finset_empty])

@[canonical] theorem partsOpt_smul : partsOpt (g • Γ) (g • P) = g • partsOpt Γ P := by
  simp only [partsOpt, canonical]
  exact opt_smul g (by canonicity [partsOK_iff]) (Shape.smul_of g fun a _ => by simp only [canonical]; split <;> rfl)

@[canonical] theorem johnsonOpt_smul : johnsonOpt (g • Γ) (g • X) = g • johnsonOpt Γ X :=
  opt_smul g (by canonicity [johnsonOK_iff])
    (Shape.smul_of g fun a _ => by simp only [Graph.label, canonical]; split_ifs <;> rfl)

@[canonical] theorem graphOpt_smul : graphOpt (g • Γ) b (g • X) = g • graphOpt Γ b X :=
  opt_smul g (by canonicity []) rfl

/-! ## Time -/

variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)]
  {Γ : ∀ i, Finset (Finset (Ω i))} {X : ∀ i, Graph (Ω i)}

derive_poly Graph.neighbors Graph.twinClass Graph.of

@[poly] theorem poly_deg (hX : Poly Θ X) : PolyU Θ fun i => (X i).deg :=
  .of_le (by poly [Graph.deg]) (by poly : PolyU Θ fun i => #(X i).V₂) fun _ =>
    Finset.sup_le fun _ _ => card_le_card (filter_subset ..)

@[poly] theorem poly_valid (hΓ : Poly Θ Γ) (hX : Poly Θ X) : Poly Θ fun i => (X i).Valid (Γ i) := by
  poly [Graph.valid_iff, tiles_iff, apart_iff]

derive_poly colorOpt [opt, Shape.of]
derive_poly partsOpt [opt, Shape.of, partsOK_iff]
derive_poly johnsonOpt [opt, Shape.of, johnsonOK_iff, Graph.label]
derive_poly graphOpt [opt]

/-- Good structures on `Γ` are small. -/
theorem small_good (hΓ : Poly Θ Γ) : Small Θ (fun i => Shape (Ω i)) fun i Z => Z.Good (Γ i) := by
  have small : Small Θ (fun i => Shape (Ω i)) fun i Z => #Z.top ≤ #(Γ i) ∧ (∀ B ∈ Z.top, B ⊆ (Γ i).sup id) ∧
      #Z.cells ≤ #(Γ i) ∧ ∀ q ∈ Z.cells, q.1 ∈ Γ i ∧ q.2.1 ≤ #(Γ i) + 3 ∧ q.2.2 ⊆ Z.top := by size
  refine small.mono fun i Z hZ => ?_
  obtain ⟨lab, hl⟩ := hZ.labels
  have cells : Z.cells = (Γ i).image fun a => (a, lab a) := congrArg Shape.cells hl.eq
  exact ⟨by have := hZ.small; omega, fun B hB => hl.union B hB ▸ sup_mono (filter_subset ..), cells ▸ card_image_le,
    cells ▸ forall_mem_image.2 fun a ha => ⟨ha, hl.le a ha, hl.sub a ha⟩⟩

/-- Valid graphs are small. -/
theorem small_valid (hΓ : Poly Θ Γ) : Small Θ (fun i => Graph (Ω i)) fun i Y => Y.Valid (Γ i) := by
  have small : Small Θ (fun i => Graph (Ω i)) fun i Y => Y.V₁ ⊆ Γ i ∧ #Y.V₂ ≤ #(Γ i) ∧
      (∀ B ∈ Y.V₂, B ⊆ (Γ i).sup id) ∧ Y.A ⊆ Y.V₁ ×ˢ Y.V₂ := by size
  exact small.mono fun i Y hY =>
    ⟨hY.sub, by have := hY.small; omega, fun B hB => hY.union B hB ▸ sup_mono (filter_subset ..), hY.edges⟩

end QL.Bab16
