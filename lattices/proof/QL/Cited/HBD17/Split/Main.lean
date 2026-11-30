/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Split.Bipartite
import QL.Cited.HBD17.Groups
import QL.Cited.HBD17.Tools
import QL.Cited.HBD17.Classical
import QL.Cited.HBD17.Shapes

/-! # Split-or-Johnson (Theorem 5.3 of [HBD17]) and the descent from a relational structure (Section 5) -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup
open scoped Pointwise

/-! ## Split-or-Johnson, up to the call of Proposition 5.7 -/

section
variable {U : Type} {C : Finset U} {c : U → U → ℕ} {x y z v : U}

private theorem mem_edgeClass {w : U} : w ∈ edgeClass C c x v ↔ w ∈ C ∧ c x w = c x v := mem_filter

variable (hc : IsCC C c) (hom : ∀ u ∈ C, ∀ v ∈ C, c u u = c v v)
include hc hom

/-- Exercise B.7 for the dominant color aqua, the color of `(x, v)`: if the graph of every edge color is connected, some
`y` is joined to `x` and to some `z ∈ C_aqua` by other colors. -/
private theorem IsCC.exists_beige_cyan (not : ¬Clique C c)
    (connected : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → #(parts C c (c u v)) < 2) (hx : x ∈ C) (hv : v ∈ C)
    (big : 2 * #C < 3 * #(edgeClass C c x v)) : ∃ z ∈ C, ∃ y ∈ C, c x z = c x v ∧ c x y ≠ c x v ∧ c z y ≠ c x v := by
  classical
  obtain ⟨a, ha, b, hb, ne, other⟩ : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ c a b ≠ c x v := by
    by_contra! all
    exact not fun u hu v hv u' hu' v' hv' ne ne' => (all u hu v hv ne).trans (all u' hu' v' hv' ne').symm
  have two_le : 1 < #C := one_lt_card.2 ⟨a, ha, b, hb, ne⟩
  have not_loop : c x x ≠ c x v := fun loop => by
    have single : #(edgeClass C c x v) ≤ #{x} := card_le_card fun w hw => by
      obtain ⟨hw, aqua⟩ := mem_edgeClass.1 hw
      exact mem_singleton.2 (hc.diag x hx w hw x hx (aqua.trans loop.symm)).symm
    rw [card_singleton] at single
    omega
  have not_oriented : ∀ y ∈ C, ∀ z ∈ C, c z y = c x v → c y z = c x v := by
    obtain ⟨w, hw, out, back⟩ : ∃ w ∈ C, c x w = c x v ∧ c w x = c x v := by
      by_contra! oriented
      have disjoint := card_filter_add_le oriented
      rw [← hc.card_out_eq_card_in hom hx hx] at disjoint
      unfold edgeClass at big
      omega
    exact fun y hy z hz color => (hc.swap z hz y hy x hx w hw (color.trans out.symm)).trans back
  have linked : v ∈ partOf C c (c a b) x := by
    have one_part : partOf C c (c a b) x = partOf C c (c a b) v :=
      card_le_one.1 (Nat.lt_succ_iff.1 (connected a ha b hb ne)) _ (compOf_mem_comps hx) _ (compOf_mem_comps hv)
    exact one_part ▸ mem_compOf_self hv
  by_contra! none
  refine closureIn_induction (P := fun w => c x w ≠ c x v) (by simpa using not_loop) ?_ linked rfl
  rintro y hy z hz (edge | edge) beige aqua
  · exact other (edge ▸ not_oriented y hy z hz (none z hz y hy aqua beige))
  · exact other (edge ▸ none z hz y hy aqua beige)

/-- The cyan graph between `C_aqua` and `C_beige` is semiregular, not empty and not complete; so its twin classes are
small. -/
private theorem IsCC.two_mul_card_twins_cyan_le [DecidableEq U] (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (big : #C < 2 * #(edgeClass C c x z)) (cyan : c z y ≠ c x z) (hv : v ∈ edgeClass C c x z) :
    2 * #((edgeClass C c x z).filter fun u =>
      (edgeClass C c x y).filter (c u · = c z y) = (edgeClass C c x y).filter (c v · = c z y)) ≤
      #(edgeClass C c x z) := by
  have beige_neighbors u (hu : u ∈ C) :
      (edgeClass C c x y).filter (c u · = c z y) = C.filter fun w => c x w = c x y ∧ c w u = c y z := by
    rw [edgeClass, filter_filter]
    exact filter_congr fun w hw => and_congr_right fun _ => ⟨hc.swap u hu w hw z hz y hy, hc.swap w hw u hu y hy z hz⟩
  have hy' : y ∈ edgeClass C c x y := mem_edgeClass.2 ⟨hy, rfl⟩
  refine two_mul_card_twins_le (r := fun u w => c u w = c z y) (fun u hu u' hu' => ?_) (fun w hw w' hw' => ?_)
    ⟨z, mem_edgeClass.2 ⟨hz, rfl⟩, y, hy', rfl⟩ ?_ hv
  · rw [mem_edgeClass] at hu hu'
    rw [beige_neighbors u hu.1, beige_neighbors u' hu'.1]
    exact hc.count x hx u hu.1 x hx u' hu'.1 (hu.2.trans hu'.2.symm) _ _
  · rw [mem_edgeClass] at hw hw'
    rw [edgeClass, filter_filter, filter_filter]
    exact hc.count x hx w hw.1 x hx w' hw'.1 (hw.2.trans hw'.2.symm) _ _
  · by_contra! complete
    have cyan_degree : #(edgeClass C c x z) ≤ #(C.filter fun u => c u y = c z y) :=
      card_le_card fun u hu => mem_filter.2 ⟨(mem_edgeClass.1 hu).1, complete u hu y hy'⟩
    have disjoint : #(C.filter fun u => c u y = c x z) + #(C.filter fun u => c u y = c z y) ≤ #C :=
      card_filter_add_le fun u _ aqua cyan' => cyan (cyan'.symm.trans aqua)
    rw [← hc.card_out_eq_card_in hom hx hy] at disjoint
    unfold edgeClass at big cyan_degree
    omega

end

variable {Ω : Type} [DecidableEq Ω] {Γ V C Φ : Finset (Finset Ω)} {l k : ℕ} {K : Subgroup (Perm Ω)} {Z : Shape Ω}

/-! `splitStart` and `designStart` are defined here: what the texts of these names return. -/

derive_text Text.splitStart Text.designStart (def value : Alg.Always)

section
variable {c c' : Finset Ω → Finset Ω → ℕ}

private theorem shrunk_splitStart (hΓ : Tiles Γ) (hC : C ⊆ Γ) :
    Shrunk Γ (#C * (#C * #C + 1) + 1) #Γ (splitStart Γ C c) := by
  unfold splitStart
  split
  · exact (Shrunk.partsOpt hΓ _).mono (Nat.le_add_left ..) le_rfl
  refine (Shrunk.biUnion fun x _ => ?_).mono (Nat.le_succ _) le_rfl
  split
  · exact (Shrunk.colorOpt hC _).mono (Nat.le_add_left ..) le_rfl
  · refine (Shrunk.graphOpts _).mono ?_ le_rfl
    grw [card_filter_le, card_product, card_le_card bigClass_subset, ← Nat.le_add_right]

@[canonical] private theorem splitStart_smul (g : Perm Ω) :
    splitStart (g • Γ) (g • C) c = g • splitStart Γ C fun u v => c (g • u) (g • v) := by
  canonicity [splitStart, cyanGraphs, cyanGraph, edgeClass, disconnected]

variable (hC : C ⊆ Γ) (hc : IsCC C c) (hom : ∀ u ∈ C, ∀ v ∈ C, c u u = c v v)
include hC hc hom

private theorem valid_cyanGraph (hΓ : Tiles Γ) {x y z : Finset Ω} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (big : 2 * #Γ < 3 * #(edgeClass C c x z)) (beige : c x y ≠ c x z) (cyan : c z y ≠ c x z) :
    (cyanGraph C c x z y).Valid Γ := by
  have card_le : #C ≤ #Γ := card_le_card hC
  have sub (v : Finset Ω) : edgeClass C c x v ⊆ Γ := (filter_subset ..).trans hC
  have apart : ∀ w ∈ C, c x w = c x z → c x w ≠ c x y := fun _ _ aqua beige' => beige (beige'.symm.trans aqua)
  have sides : #(edgeClass C c x z) + #(edgeClass C c x y) ≤ #C := card_filter_add_le apart
  have subset_iff {a B : Finset Ω} (ha : a ∈ Γ) (hB : B ∈ Γ) : a ⊆ B ↔ a = B := by
    simpa using hΓ.toApart.subset_sup_iff (singleton_subset_iff.2 hB) ha
  refine ⟨sub z, ?_, ?_, hΓ.mono (sub y), fun B hB => ?_, fun B hB v hv h => ?_, filter_subset .., fun v hv => ?_⟩
  · exact show #Γ ≤ 3 * #(edgeClass C c x z) by omega
  · exact show 3 * #(edgeClass C c x y) ≤ 2 * #Γ by omega
  · rw [filter_congr fun a ha => subset_iff ha (sub y hB), filter_eq', ite_eq_left (sub y hB), sup_singleton, id]
  · obtain rfl : v = B := (subset_iff (sub z hv) (sub y hB)).1 h
    exact apart v (mem_edgeClass.1 hv).1 (mem_edgeClass.1 hv).2 (mem_edgeClass.1 hB).2
  · have twins : 2 * #((cyanGraph C c x z y).twinClass v) ≤ #(edgeClass C c x z) := by
      rw [cyanGraph, Graph.twinClass_of (W₁ := edgeClass C c x z) hv]
      exact hc.two_mul_card_twins_cyan_le hom hx hy hz (by omega) cyan hv
    omega

/-- [HBD17, Theorem 5.3], the first part of the proof. -/
theorem splitStart_nonempty (hΓ : Tiles Γ) (large : #Γ ≤ 3 * #C) (not : ¬Clique C c) :
    (splitStart Γ C c).Nonempty := by
  unfold splitStart
  split_ifs with imprimitive
  · exact disjSum_nonempty.2 (.inl (partsOpt_nonempty hC hc hom large imprimitive))
  obtain ⟨x, hx⟩ : C.Nonempty := nonempty_of_ne_empty fun empty => not (by simp [empty, Clique])
  refine biUnion_nonempty.2 ⟨x, hx, ?_⟩
  split_ifs with none
  · exact disjSum_nonempty.2 (.inl (colorOpt_nonempty hC large none))
  obtain ⟨v, hv⟩ := nonempty_of_ne_empty none
  obtain ⟨hv, big : 2 * #Γ < 3 * #(edgeClass C c x v)⟩ := mem_filter.1 hv
  have card_le : #C ≤ #Γ := card_le_card hC
  obtain ⟨z, hz, y, hy, aqua, beige, cyan⟩ :=
    hc.exists_beige_cyan hom not (fun _ hu _ hv => card_parts_lt_two imprimitive hu hv) hx hv (by omega)
  rw [edgeClass, ← aqua] at big
  rw [← aqua] at beige cyan
  have valid := valid_cyanGraph hC hc hom hΓ hx hy hz big beige cyan
  exact disjSum_nonempty.2 (.inr (biUnion_nonempty.2 ⟨(z, y),
    mem_filter.2 ⟨mk_mem_product (mem_filter.2 ⟨hz, big⟩) hy, beige, cyan⟩, opt_nonempty.2 ⟨valid, valid.small⟩⟩))

end

/-! ## The descent from a relational structure -/

/-- The descent from a coloring of `V^k`, `V ⊆ Γ`: Weisfeiler-Leman, the Design Lemma, Split-or-Johnson. -/
@[expose] def shapes (l : ℕ) (Γ V : Finset (Finset Ω)) {k : ℕ} (c : (Fin k → Finset Ω) → ℕ) : Finset (Shape Ω) :=
  rounds l Γ (designStart Γ V (refinement V c))

section
variable {c c' : (Fin k → Finset Ω) → ℕ}

private theorem shrunk_designStart (hΓ : Tiles Γ) (hV : V ⊆ Γ) :
    Shrunk Γ (#Γ ^ k * k * (#Γ + 1) ^ 3) #Γ (designStart Γ V c) := by
  refine (Shrunk.biUnion (N := (#Γ + 1) ^ 3) fun p _ => ?_).mono ?_ le_rfl
  · split_ifs
    · exact (Shrunk.colorOpt hV _).mono (Nat.one_le_pow' ..) le_rfl
    · refine (shrunk_splitStart hΓ (bigClass_subset.trans hV)).mono ?_ le_rfl
      grw [card_le_card (bigClass_subset.trans hV)]
      exact Nat.le.intro (k := 2 * #Γ + 3 * #Γ ^ 2) (by ring)
    · exact .empty
  · grw [card_product, card_range, card_tuples, card_le_card hV]

theorem shapes_smul (g : Perm Ω) (h : ∀ t ∈ tuples V k, c' (g • t) = c t) :
    shapes l (g • Γ) (g • V) c' = g • shapes l Γ V c := by
  canonicity [shapes, ← rounds_smul, designStart, product_biUnion, Clique, slice_smul g (refinement_smul g h)]

/-- The descent reads the colors of the tuples in `V` only. -/
theorem shapes_table [Enc Ω] : shapes l Γ V (Table.of V c).color = shapes l Γ V c := by
  have same t (ht : t ∈ tuples V k) : (Table.of V c).color ((1 : Perm Ω) • t) = c t := by rw [one_smul, color_of ht]
  simpa only [one_smul] using shapes_smul (l := l) (Γ := Γ) 1 same

variable (hΓ : Tiles Γ) (hl : #Γ < 2 ^ l) (hV : V ⊆ Γ)
include hΓ hl hV

/-- The end of Section 5.1 of [HBD17]: one of the two conclusions of the Design Lemma holds. -/
theorem shapes_nonempty (large : #Γ ≤ 3 * #V) (four : 4 ≤ #V) (hk : 2 ≤ k) (twins : bigTwin V c = ∅) :
    (shapes l Γ V c).Nonempty := by
  refine rounds_nonempty hΓ hl (shrunk_designStart hΓ hV).toFine ?_
  obtain ⟨a, ha, i, hi, conclusion⟩ := design coherent_refinement four hk (bigTwin_refinement twins)
  refine biUnion_nonempty.2 ⟨(a, i), mk_mem_product ha (mem_range.2 hi), ?_⟩
  dsimp only
  by_cases none : bigClass #Γ V (fun v => slice (refinement V c) a i v v) = ∅
  · exact ite_eq_left none ▸ disjSum_nonempty.2 (.inl (colorOpt_nonempty hV large none))
  have card_le : #V ≤ #Γ := card_le_card hV
  obtain ⟨v, hv, dominant, big_v⟩ := exists_colorClass card_le none
  obtain no_dominant | ⟨lt, w, hw, big, not⟩ := conclusion
  · have small := no_dominant v hv
    omega
  have same : colorClass V (slice (refinement V c) a i) v = colorClass V (slice (refinement V c) a i) w :=
    colorClass_eq (by omega)
  rw [ite_eq_right none, dominant, ite_eq_left ⟨lt, same ▸ not⟩]
  exact splitStart_nonempty (colorClass_subset.trans hV) ((coherent_refinement.isCC_slice ha lt).colorClass v)
    colorClass_hom hΓ (by omega) (same ▸ not)

theorem good_shapes (h : Z ∈ shapes l Γ V c) : Z.Good Γ := good_rounds hΓ hl (shrunk_designStart hΓ hV).toFine h

theorem card_shapes_le : #(shapes l Γ V c) ≤ shapeBound #Γ l k := by
  set N := #Γ + k + l + 2
  have arity : k ≤ N ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have split : (#Γ + 1) ^ 3 ≤ N ^ (4 * l) := by
    rcases l with _ | l
    · simp [show #Γ = 0 by omega]
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have le_sq : l ≤ l ^ 2 := Nat.le_self_pow two_ne_zero l
  calc #(shapes l Γ V c) ≤ #Γ ^ k * k * (#Γ + 1) ^ 3 * (#Γ + l + 2) ^ (10 * l * (2 * l + 1)) := by
        grw [shapes, card_rounds_le hΓ hl (shrunk_designStart hΓ hV).toFine, (shrunk_designStart hΓ hV).card_le]
    _ ≤ N ^ k * N ^ k * N ^ (4 * l) * N ^ (10 * l * (2 * l + 1)) := by gcongr <;> omega
    _ = N ^ (2 * k + (20 * l ^ 2 + 14 * l)) := by ring
    _ ≤ shapeBound #Γ l k := Nat.pow_le_pow_right (by omega) (by omega)

end

/-! ## The descent from a group -/

/-- The coloring of the pairs by the set `O`. -/
@[expose] def indicator (O : Finset (Finset Ω × Finset Ω)) (t : Fin 2 → Finset Ω) : ℕ := if (t 0, t 1) ∈ O then 1 else 0

/-- The orbits of `K` on the pairs of distinct points of `V`, unless `K` is doubly transitive on `V`. -/
@[expose] def orbitals (K : Subgroup (Perm Ω)) (V : Finset (Finset Ω)) : Finset (Finset (Finset Ω × Finset Ω)) :=
  (orbits K V.offDiag).erase V.offDiag

/-- The number `d - 1`, where `d ≤ k` is the degree of transitivity of the transitive group `K` on `Φ`: the least number
of points whose stabilizer is not doubly transitive on the other points. -/
@[expose] def fixedNumber (k : ℕ) (K : Subgroup (Perm Ω)) (Φ : Finset (Finset Ω)) : Option ℕ :=
  (List.range k).find? fun j => ∃ a ∈ Φ.powersetCard j, (orbitals (fixer K a) (Φ \ a)).Nonempty

/-- What `Text.groupShapes` returns. -/
@[expose] def groupShapes (l k : ℕ) (Γ : Finset (Finset Ω)) (K : Subgroup (Perm Ω)) (Φ : Finset (Finset Ω)) :
    Finset (Shape Ω) :=
  (fixedNumber k K Φ).elim ∅ fun j => (Φ.powersetCard j).biUnion fun a =>
    (orbitals (fixer K a) (Φ \ a)).biUnion fun O => shapes l Γ (Φ \ a) (indicator O)

private theorem orbitals_nonempty :
    (orbitals K V).Nonempty ↔ ∃ p ∈ V.offDiag, orbitIn K V.offDiag p ≠ V.offDiag := by
  simp only [orbitals, orbits, Finset.Nonempty, mem_erase, mem_image]
  exact ⟨fun ⟨_, ne, p, hp, e⟩ => ⟨p, hp, e ▸ ne⟩, fun ⟨p, hp, ne⟩ => ⟨_, ne, p, hp, rfl⟩⟩

private theorem fixedNumber_eq_some {j : ℕ} : fixedNumber k K Φ = some j ↔
    (∃ a ∈ Φ.powersetCard j, (orbitals (fixer K a) (Φ \ a)).Nonempty) ∧ j < k ∧
      ∀ i < j, ¬∃ a ∈ Φ.powersetCard i, (orbitals (fixer K a) (Φ \ a)).Nonempty := by
  simp only [fixedNumber, List.find?_range_eq_some, List.mem_range, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]

private theorem keeps_sdiff {a : Finset (Finset Ω)} (h : Keeps K Φ) : Keeps (fixer K a) (Φ \ a) :=
  (h.mono inf_le_left).sdiff keeps_fixer

/-- The coloring by an orbital of a group that is transitive but not doubly transitive has no large twin class: else
all points are twins, and two transpositions carry any pair to any other. -/
private theorem bigTwin_orbital {p : Finset Ω × Finset Ω} (keeps : Keeps K V) (trans : ∀ u ∈ V, orbitIn K V u = V)
    (hp : p ∈ V.offDiag) (ne : orbitIn K V.offDiag p ≠ V.offDiag) :
    bigTwin V (indicator (orbitIn K V.offDiag p)) = ∅ := by
  have invariant {g : Perm Ω} (hg : g ∈ K) :
      g • bigTwin V (indicator (orbitIn K V.offDiag p)) = bigTwin V (indicator (orbitIn K V.offDiag p)) := by
    rw [← bigTwin_smul (c' := indicator (orbitIn K V.offDiag p)) g fun t _ => ?_, keeps.smul_eq hg]
    exact if_congr ((keeps_orbitIn keeps.offDiag).smul_mem_iff (a := (t 0, t 1)) hg) rfl rfl
  refine eq_empty_of_forall_notMem fun z hz => ne (orbitIn_subset.antisymm fun (u, v) huv => ?_)
  have all v (hv : v ∈ V) : v ∈ bigTwin V (indicator (orbitIn K V.offDiag p)) := by
    obtain ⟨-, g, hg, rfl⟩ := mem_orbitIn.1 ((trans z (mem_filter.1 hz).1).ge hv)
    exact invariant hg ▸ smul_mem_smul_finset hz
  have swapped {a b u v : Finset Ω} (ha : a ∈ V) (hb : b ∈ V) (mem : (u, v) ∈ orbitIn K V.offDiag p) :
      (swap a b u, swap a b v) ∈ orbitIn K V.offDiag p := by
    obtain ⟨hu, hv, -⟩ := mem_offDiag.1 (orbitIn_subset mem)
    have same : indicator (orbitIn K V.offDiag p) (swap a b ∘ ![u, v]) = indicator (orbitIn K V.offDiag p) ![u, v] :=
      twin_of_mem_bigTwin (all a ha) (all b hb) _ (mem_tuples.2 (Fin.forall_fin_two.2 ⟨hu, hv⟩))
    simpa [indicator, mem] using same
  obtain ⟨hu, hv, ne⟩ := mem_offDiag.1 huv
  obtain ⟨w, first⟩ : ∃ w, (u, w) ∈ orbitIn K V.offDiag p :=
    ⟨_, by simpa using swapped (mem_offDiag.1 hp).1 hu (self_mem_orbitIn hp)⟩
  obtain ⟨-, hw, ne'⟩ := mem_offDiag.1 (orbitIn_subset first)
  simpa [swap_apply_of_ne_of_ne ne' ne] using swapped hw hv first

/-- Case 2b of Section 6.2 of [HBD17]. -/
theorem groupShapes_nonempty [Fintype Ω] (hΓ : Tiles Γ) (hΦ : Φ ⊆ Γ) (large : #Γ < 2 * #Φ)
    (hk : 8 * testSize (Fintype.card Ω) < #Γ) (keeps : Keeps K Φ) (trans : ∀ a ∈ Φ, orbitIn K Φ a = Φ)
    (not : ¬Giant K Φ) : (groupShapes (Crypto.bitLen (Fintype.card Ω)) (testSize (Fintype.card Ω)) Γ K Φ).Nonempty := by
  have card_le : #Γ ≤ Fintype.card Ω := hΓ.toApart.card_le
  have size_ge : 4096 ≤ testSize (Fintype.card Ω) := le_testSize _
  obtain ⟨b, hb, few, not_doubly⟩ :=
    exists_fixer_not_two_transitive trans keeps ((card_le_card hΦ).trans card_le) (by omega) not
  generalize testSize (Fintype.card Ω) = k at few size_ge hk ⊢
  obtain ⟨j, found⟩ : ∃ j, fixedNumber k K Φ = some j := Option.isSome_iff_exists.1 (List.find?_isSome.2
    ⟨#b, List.mem_range.2 few, decide_eq_true ⟨b, mem_powersetCard.2 ⟨hb, rfl⟩, orbitals_nonempty.2 not_doubly⟩⟩)
  obtain ⟨⟨a, chosen, some_orbital⟩, lt, least⟩ := fixedNumber_eq_some.1 found
  obtain ⟨ha, card_a⟩ := mem_powersetCard.1 chosen
  have transitive := transitive_fixer trans ha fun b hb lt p hp => by_contra fun ne =>
    least #b (lt.trans_eq card_a) ⟨b, mem_powersetCard.2 ⟨hb, rfl⟩, orbitals_nonempty.2 ⟨p, hp, ne⟩⟩
  obtain ⟨p, hp, ne⟩ := orbitals_nonempty.1 some_orbital
  have rest : #(Φ \ a) = #Φ - #a := card_sdiff_of_subset ha
  rw [groupShapes, found]
  refine biUnion_nonempty.2 ⟨a, chosen, biUnion_nonempty.2 ⟨_, mem_erase.2 ⟨ne, mem_image_of_mem _ hp⟩, ?_⟩⟩
  exact shapes_nonempty hΓ (card_le.trans_lt (Crypto.lt_two_pow_bitLen _)) (sdiff_subset.trans hΦ)
    (by omega) (by omega) le_rfl
    (bigTwin_orbital (keeps_sdiff keeps) transitive hp ne)

theorem good_groupShapes (hΓ : Tiles Γ) (hl : #Γ < 2 ^ l) (hΦ : Φ ⊆ Γ) (h : Z ∈ groupShapes l k Γ K Φ) : Z.Good Γ := by
  rw [groupShapes] at h
  rcases found : fixedNumber k K Φ with _ | j <;> rw [found] at h
  · cases h
  simp only [Option.elim_some, mem_biUnion] at h
  obtain ⟨a, -, p, -, mem⟩ := h
  exact good_shapes hΓ hl (sdiff_subset.trans hΦ) mem

theorem card_groupShapes_le (hΓ : Tiles Γ) (hl : #Γ < 2 ^ l) (hΦ : Φ ⊆ Γ) :
    #(groupShapes l k Γ K Φ) ≤ groupBound #Γ l k := by
  have pairs (a : Finset (Finset Ω)) : #(orbitals (fixer K a) (Φ \ a)) ≤ #Γ ^ 2 := by
    grw [orbitals, card_erase_le, orbits, card_image_le, offDiag_card, Nat.sub_le,
      card_le_card (sdiff_subset.trans hΦ), sq]
  rw [groupShapes]
  rcases found : fixedNumber k K Φ with _ | j
  · exact Nat.zero_le _
  calc _ ≤ #(Φ.powersetCard j) * (#Γ ^ 2 * shapeBound #Γ l 2) := by
        refine card_biUnion_le_card_mul _ _ _ fun a _ => ?_
        grw [card_biUnion_le_card_mul _ _ _ fun p _ => card_shapes_le hΓ hl (sdiff_subset.trans hΦ), pairs]
    _ ≤ (#Γ + 1) ^ k * (#Γ ^ 2 * shapeBound #Γ l 2) := by
        grw [card_powersetCard, Nat.choose_le_pow, (card_le_card hΦ).trans (Nat.le_succ _),
          Nat.pow_le_pow_right (Nat.succ_pos _) (fixedNumber_eq_some.1 found).2.1.le]
    _ = groupBound #Γ l k := by rw [groupBound, mul_assoc]

theorem groupShapes_smul {g : Perm Ω} :
    groupShapes l k (g • Γ) (MulAut.conj g • K) (g • Φ) = g • groupShapes l k Γ K Φ := by
  have moved (a : Finset (Finset Ω)) :
      orbitals (fixer (MulAut.conj g • K) (g • a)) (g • (Φ \ a)) = g • orbitals (fixer K a) (Φ \ a) := by
    canonicity [orbitals, orbits, fixer_conj, orbitIn_conj]
  have degree : fixedNumber k (MulAut.conj g • K) (g • Φ) = fixedNumber k K Φ := by canonicity [fixedNumber, moved]
  have colored (V : Finset (Finset Ω)) (O) :
      shapes l (g • Γ) (g • V) (indicator (g • O)) = g • shapes l Γ V (indicator O) :=
    shapes_smul g fun t _ => by canonicity [indicator]
  rw [groupShapes, groupShapes, degree]
  cases fixedNumber k K Φ <;> canonicity [Option.elim, moved, colored, smul_finset_empty]

/-- The orbits of `K` on `Γ`, colored by their lengths. -/
@[expose] def orbitShapes (Γ : Finset (Finset Ω)) (K : Subgroup (Perm Ω)) : Finset (Shape Ω) :=
  colorOpt Γ Γ (fun a => #(orbitIn K Γ a)) ∪
    Γ.biUnion fun a => partsOpt Γ ((Γ.filter fun b => #(orbitIn K Γ b) = #(orbitIn K Γ a)).image (orbitIn K Γ))

theorem lengthShapes_orbits : lengthShapes Γ (orbits K Γ) = orbitShapes Γ K := by
  have length (a) (ha : a ∈ Γ) : ((orbits K Γ).filter (a ∈ ·)).sup card = #(orbitIn K Γ a) := by
    have one : (orbits K Γ).filter (a ∈ ·) = {orbitIn K Γ a} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_image_of_mem _ ha, self_mem_orbitIn ha⟩, fun O hO => ?_⟩
      obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_filter.1 hO).1
      exact (orbitIn_eq (mem_filter.1 hO).2).symm
    rw [one, sup_singleton]
  have colors : colorOpt Γ Γ (fun a => ((orbits K Γ).filter (a ∈ ·)).sup card) =
      colorOpt Γ Γ fun a => #(orbitIn K Γ a) := by simp +contextual only [colorOpt, length]
  rw [lengthShapes, orbitShapes, colors]
  simp only [orbits, image_biUnion, filter_image]

/-- Case 1 of Section 6.2 of [HBD17]. -/
theorem orbitShapes_nonempty (moved : 2 * #(ofSize (orbits K Γ) (· = 1)) ≤ #Γ)
    (short : ∀ a ∈ Γ, 2 * #(orbitIn K Γ a) ≤ #Γ) : (orbitShapes Γ K).Nonempty := by
  simp only [orbitShapes, union_nonempty, biUnion_nonempty, colorOpt, partsOpt, opt_nonempty]
  by_cases! dominant : ∀ v ∈ Γ, 3 * #(Γ.filter fun w => #(orbitIn K Γ w) = #(orbitIn K Γ v)) ≤ 2 * #Γ
  · exact .inl ⟨by simp, dominant⟩
  obtain ⟨v, hv, big⟩ := dominant
  have pos : 0 < #(orbitIn K Γ v) := card_pos.2 ⟨v, self_mem_orbitIn hv⟩
  have ne_one : #(orbitIn K Γ v) ≠ 1 := fun one => by
    have : #(Γ.filter fun w => #(orbitIn K Γ w) = 1) ≤ #(ofSize (orbits K Γ) (· = 1)) :=
      card_le_card fun _ h => mem_ofSize_orbits.2 (mem_filter.1 h)
    rw [one] at big
    omega
  have le_half : 2 * #(orbitIn K Γ v) ≤ #Γ := short v hv
  refine .inr ⟨v, hv, partsOK_image (n := #(orbitIn K Γ v)) (filter_subset ..) (fun _ _ => orbitIn_subset) ?_
    (fun _ _ _ => orbitIn_eq) (fun a ha => (mem_filter.1 ha).2) (by omega) (by omega) (by omega)⟩
  exact fun a ha => self_mem_orbitIn (mem_filter.1 ha).1

theorem good_orbitShapes (hΓ : Tiles Γ) (h : Z ∈ orbitShapes Γ K) : Z.Good Γ := by
  simp only [orbitShapes, mem_union, mem_biUnion] at h
  obtain color | ⟨a, -, parts⟩ := h
  exacts [good_colorOpt Subset.rfl color, good_partsOpt hΓ parts]

theorem card_orbitShapes_le : #(orbitShapes Γ K) ≤ #Γ + 1 := by
  unfold orbitShapes colorOpt partsOpt
  grw [card_union_le, card_opt_le, card_biUnion_le_card_mul _ _ 1 fun _ _ => card_opt_le, mul_one, add_comm]

theorem orbitShapes_smul {g : Perm Ω} : orbitShapes (g • Γ) (MulAut.conj g • K) = g • orbitShapes Γ K := by
  canonicity [orbitShapes, orbitIn_conj]

/-! ## Time -/

variable {Θ : Ctx} {Ω : Θ.ι → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)] {l k : Θ.ι → ℕ}
  {Γ V : ∀ i, Finset (Finset (Ω i))} {X : Θ.ι → Interface} [∀ i, InterfaceCode (X i)] {ans : ∀ i, AllowedAnswers (X i)}
  {ok w n}

private derive_poly edgeClass cyanGraph cyanGraphs

private theorem course_splitStart {c : ∀ i, Finset (Ω i) → Finset (Ω i) → ℕ} (hΓ : Poly Θ Γ) (hV : Poly Θ V)
    (hc : Poly (Θ.all fun i => Finset (Ω i) × Finset (Ω i)) fun p => c p.1 p.2.1.1 p.2.1.2) :
    Course Θ ans ok w (fun i => Text.splitStart (Γ i) (V i) (c i)) (fun i => splitStart (Γ i) (V i) (c i)) n := by
  refine .step_share (by poly) ?_
  keep colors
  refine .ite colors.finset_nonempty (.step (by poly)) (.biUnion hV.weakenSub ?_)
  enter primitive, x hx mem
  refine .step_share hx ?_
  keep hx
  refine .step_share (by poly) ?_
  keep aqua
  exact .ite aqua.finset_eq_empty (.step (by poly)) (.step (by poly))

private theorem course_designStart {c : ∀ i, (Fin (k i) → Finset (Ω i)) → ℕ} (hk : PolyU Θ k) (hΓ : Poly Θ Γ)
    (hV : Poly Θ V) (hc : Poly (Θ.all fun i => Fin (k i) → Finset (Ω i)) fun p => c p.1 p.2.1)
    (tuples_bd : PBd Θ fun i => (#(V i) + k i + 1) ^ k i) :
    Course Θ ans ok w (fun i => Text.designStart (Γ i) (V i) (c i)) (fun i => designStart (Γ i) (V i) (c i)) n := by
  refine .biUnion (by poly) ?_
  enter p hp mem
  refine .step_share hp ?_
  keep hp
  refine .step_share (by poly) ?_
  keep dominant
  refine .ite dominant.finset_eq_empty (.step (by poly)) (.test (by poly) ?_ (.pure (by poly)))
  exact course_splitStart hΓ.weaken⁺ dominant.weaken⁺ (by poly)

theorem course_shapes {c : ∀ i, (Fin (k i) → Finset (Ω i)) → ℕ} (hl : PolyU Θ l) (hk : PolyU Θ k) (hΓ : Poly Θ Γ)
    (hV : Poly Θ V)
    (hc : Poly (Θ.ext (fun i => Fin (k i) → Finset (Ω i)) fun i t => t ∈ tuples (V i) (k i)) fun p => c p.1 p.2.1)
    (tuples_bd : PBd Θ fun i => (#(V i) + k i + 1) ^ k i) (rounds_bd : PBd Θ fun i => (#(Γ i) + l i + 2) ^ l i ^ 2)
    (tiles : ∀ i, Tiles (Γ i)) (lt : ∀ i, #(Γ i) < 2 ^ l i) (sub : ∀ i, V i ⊆ Γ i) :
    Course Θ ans ok w (fun i => Text.shapes (l i) (Γ i) (V i) (c i)) (fun i => shapes (l i) (Γ i) (V i) (c i)) n := by
  refine .first (course_refinement hV hk tuples_bd hc) ?_
  keep coherent
  refine .first (course_designStart hk hΓ hV (Table.color.poly coherent.weaken .var) tuples_bd) ?_
  keep start
  exact (course_rounds hl hΓ start rounds_bd tiles lt fun i => (shrunk_designStart (tiles i) (sub i)).toFine).congr
    fun i => by rw [color_refinement, shapes]

derive_poly lengthShapes

variable [∀ i, Enumeration (Ω i)] [∀ i, Fintype (Ω i)] {S : ∀ i, List (Perm (Ω i))}

private theorem course_orbitals {a : ∀ i, Finset (Finset (Ω i))} (hΩ : PolyEnum Θ Ω) (hS : Poly Θ S) (hV : Poly Θ V)
    (ha : Poly Θ a) (apart : ∀ i, Apart (V i)) (keeps : ∀ i, Keeps (gen (S i)) (V i)) (sub : ∀ i, a i ⊆ V i) :
    Course Θ ans ok w (fun i => Text.orbitals (S i) (V i) (a i))
      (fun i => orbitals (fixer (gen (S i)) (a i)) (V i \ a i)) n := by
  refine .step_share ha ?_
  keep ha
  refine (course_fixGens hΩ hS ha keeps sub fun i => (apart i).card_le).first ?_
  keep stabilizer
  have pairs i : Keeps (gen (fixGens (S i) (a i))) (V i \ a i).offDiag := by
    rw [gen_fixGens]
    exact (keeps_sdiff (keeps i)).offDiag
  refine (course_orbits stabilizer (by poly) pairs).first ?_
  keep found
  exact (Course.step (by poly)).congr fun i => by rw [gen_fixGens, orbitals]

/-- The sets of `j` points with their orbitals. -/
private def withOrbitals {Ω : Type} [DecidableEq Ω] [Enc Ω] (K : Subgroup (Perm Ω)) (Φ : Finset (Finset Ω)) (j : ℕ) :
    List (Finset (Finset Ω) × Finset (Finset (Finset Ω × Finset Ω))) :=
  (elems (Φ.powersetCard j)).map fun a => (a, orbitals (fixer K a) (Φ \ a))

private theorem course_fixedSets (hΩ : PolyEnum Θ Ω) (hk : PolyU Θ k) (hS : Poly Θ S) (hV : Poly Θ V)
    (subsets_bd : PBd Θ fun i => (#(V i) + 1) ^ k i) (apart : ∀ i, Apart (V i)) (keeps : ∀ i, Keeps (gen (S i)) (V i)) :
    Course Θ ans ok w (fun i => Text.fixedSets (k i) (S i) (V i))
      (fun i => (fixedNumber (k i) (gen (S i)) (V i)).map (withOrbitals (gen (S i)) (V i))) n := by
  refine .congr (.firstSome (v := fun i j => if ∃ p ∈ withOrbitals (gen (S i)) (V i) j, p.2.Nonempty then
    some (withOrbitals (gen (S i)) (V i) j) else none) (.list_range hk) ?_) fun i => ?_
  · enter j hj small
    have le i : j i ≤ k i := (List.mem_range.1 (small i)).le
    have sets : Poly Θ fun i => (V i).powersetCard (j i) := .finset_powersetCard (.of_bd hj (hk.bd.of_le le)) hV
      (subsets_bd.of_le fun i => (min_le_left ..).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le i)))
    refine .first (b := fun i => withOrbitals (gen (S i)) (V i) (j i)) (.mapA₀ sets.finset_elems ?_) ?_
    · enter a ha chosen
      exact .map _ (course_orbitals hΩ hS hV ha apart keeps fun i => (mem_powersetCard.1 (mem_elems.1 (chosen i))).1)
        fun found => ha.weaken.mk found
    · keep found
      exact .step (by poly)
  · rw [fixedNumber, List.find?_eq_findSome?_guard, List.map_findSome?]
    refine congrArg (List.findSome? · _) (funext fun j => ?_)
    simp [withOrbitals, Option.guard, apply_ite (Option.map _)]

theorem course_groupShapes (hΩ : PolyEnum Θ Ω) (hl : PolyU Θ l) (hk : PolyU Θ k) (hΓ : Poly Θ Γ) (hS : Poly Θ S)
    (hV : Poly Θ V) (subsets_bd : PBd Θ fun i => (#(Γ i) + 1) ^ k i)
    (rounds_bd : PBd Θ fun i => (#(Γ i) + l i + 2) ^ l i ^ 2) (tiles : ∀ i, Tiles (Γ i)) (lt : ∀ i, #(Γ i) < 2 ^ l i)
    (sub : ∀ i, V i ⊆ Γ i) (keeps : ∀ i, Keeps (gen (S i)) (V i)) :
    Course Θ ans ok w (fun i => Text.groupShapes (l i) (k i) (Γ i) (S i) (V i))
      (fun i => groupShapes (l i) (k i) (Γ i) (gen (S i)) (V i)) n := by
  refine (course_fixedSets hΩ hk hS hV (subsets_bd.of_le fun i => by grw [sub i])
    (fun i => (tiles i).toApart.mono (sub i)) keeps).first ?_
  keep found
  refine (Course.unionOver (v := fun i p => p.2.biUnion fun O => shapes (l i) (Γ i) (V i \ p.1) (indicator O))
    (d := fun _ _ => 0) (by poly) ?_ fun i Z => ?_).mono (by simp)
  swap
  · rw [groupShapes]
    cases fixedNumber (k i) (gen (S i)) (V i) <;> simp [withOrbitals]
  enter p hp chosen
  refine .biUnion hp.snd ?_
  enter O hO mem
  refine .step_share hO ?_
  keep hO
  exact course_shapes (k := fun _ => 2) hl (by poly) hΓ (by poly) (by poly) (by poly) rounds_bd tiles lt
    fun i => sdiff_subset.trans (sub i)

end QL.Bab16
