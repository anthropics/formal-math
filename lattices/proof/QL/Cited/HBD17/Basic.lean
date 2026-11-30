/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.GroupTheory.Perm.ClosureSwap
public import QL.Algebra.Action.Finset
public import QL.Data.Sets.Closure
public import QL.Data.Sizes.Rules
public import QL.Data.Real.Rounding
public import QLStatement.Cited.Text.Groups.HBD17Notions

/-! # Babai's algorithm for string isomorphism: the notions that all parts share

The source is Helfgott's exposition [HBD17] of [Bab16], with the branch that does not use the classification of the
finite simple groups (end of its Section 3.1). The group `G` always acts on one set `Ω`. The set `Γ` on which a quotient
of `G` acts (blocks, parts of a colored partition, points of a Johnson scheme) is always a family of disjoint subsets of
`Ω`, so that the homomorphism `φ : G → Sym(Γ)` is the action on subsets. A structure that is canonical up to a few
arbitrary choices is replaced by the canonical set of the structures that all these choices give. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv
open scoped Pointwise

/-! ## Numbers -/

/-- A bound for the size of the sets that are gone through: on few points there are no test sets. -/
@[expose] def reach (n : ℕ) : ℕ := min (testSize n) (n + 1)

/-- The quasi-polynomial number in which the time of one level of the recursion is polynomial. -/
@[expose] def big (n : ℕ) : ℕ := (n + 1) ^ reach n

/-- The smaller number in which the rounds of Split-or-Johnson are polynomial. -/
@[expose] def low (n : ℕ) : ℕ := (n + Crypto.bitLen n + 2) ^ Crypto.bitLen n ^ 2

/-- A bound for the number of structures that come from a `k`-ary coloring, `|Γ| = M < 2 ^ l`. -/
@[expose] def shapeBound (M l k : ℕ) : ℕ := (M + k + l + 2) ^ (2 * k + 100 * l ^ 2)

/-- A bound for the number of structures that come from a group that is not a giant. -/
@[expose] def groupBound (M l k : ℕ) : ℕ := (M + 1) ^ k * M ^ 2 * shapeBound M l 2

theorem le_testSize (n : ℕ) : 4096 ≤ testSize n := Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)

theorem reach_pos (n : ℕ) : 0 < reach n := lt_min (Nat.zero_lt_of_lt (le_testSize n)) n.succ_pos

theorem pow_le_big {n m j : ℕ} (hm : m ≤ n + 1) (hj : j ≤ testSize n) (few : j ≤ n) : m ^ j ≤ big n :=
  (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right n.succ_pos (le_min hj (Nat.le_succ_of_le few)))

theorem big_eq {n : ℕ} (h : testSize n ≤ n) : big n = (n + 1) ^ testSize n := by
  rw [big, reach, min_eq_left (Nat.le_succ_of_le h)]

theorem descents_lt {m m' : ℕ} (h : 3 * m' ≤ 2 * m) (pos : 0 < m) : descents m' < descents m := by
  have double : (m' * m') <<< 1 ≤ m * m := by rw [Nat.shiftLeft_eq]; nlinarith
  rcases eq_or_ne m' 0 with rfl | ne
  · simpa [descents, Nat.size_pos] using pos.ne'
  · exact (Nat.size_shiftLeft (mul_ne_zero ne ne) 1).ge.trans (Nat.size_le_size double)

theorem descents_mono {m m' : ℕ} (h : m' ≤ m) : descents m' ≤ descents m := Nat.size_le_size (Nat.mul_le_mul h h)

theorem descents_le {m l : ℕ} (h : m < 2 ^ l) : descents m ≤ 2 * l :=
  Nat.size_le.2 (by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h h)

/-! ## Finite sets -/

section
variable {α : Type} {s : Finset α}

theorem card_filter_add_le {p q : α → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, p a → ¬q a) :
    #(s.filter p) + #(s.filter q) ≤ #s := by
  classical
  rw [← card_union_of_disjoint (disjoint_filter.2 h)]
  exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))

/-- The rank of a key among the keys of the members of `s` is strictly monotone. -/
theorem card_filter_key_lt {β : Type} [Preorder β] [DecidableLT β] {key : α → β} {v : α} {b : β} (hv : v ∈ s)
    (lt : key v < b) : #{u ∈ s | key u < key v} < #{u ∈ s | key u < b} :=
  card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ h => h.trans lt)).2 ⟨v, by simp [hv, lt]⟩)

theorem three_mul_card_sdiff_le [DecidableEq α] {t : Finset α} (sub : t ⊆ s) (large : #s ≤ 3 * #t) :
    3 * #(s \ t) ≤ 2 * #s := by
  rw [card_sdiff_of_subset sub]
  omega

/-- The classes `cl a` of an equivalence relation on `s`: the points whose classes are large form one class. -/
theorem filter_large_eq [DecidableEq α] {cl : α → Finset α} (sub : ∀ a, cl a ⊆ s) (self : ∀ a ∈ s, a ∈ cl a)
    (eq : ∀ a ∈ s, ∀ b ∈ cl a, cl b = cl a) {P : ℕ → Prop} [DecidablePred P] (large : ∀ n, P n → #s < 2 * n) {a : α}
    (ha : a ∈ s) (h : P #(cl a)) : s.filter (fun b => P #(cl b)) = cl a := by
  ext b
  refine ⟨fun hb => ?_, fun hb => mem_filter.2 ⟨sub a hb, by rwa [eq a ha b hb]⟩⟩
  obtain ⟨hb, h'⟩ := mem_filter.1 hb
  obtain ⟨c, hc⟩ := inter_nonempty_of_card_lt_card_add_card (sub a) (sub b)
    (by have := large _ h; have := large _ h'; omega)
  rw [← eq a ha c (mem_inter.1 hc).1, eq b hb c (mem_inter.1 hc).2]
  exact self b hb

theorem exists_enum [DecidableEq α] {k : ℕ} (h : #s = k) : ∃ e : Fin k → α, e.Injective ∧ univ.image e = s :=
  ⟨fun i => (equivFinOfCardEq h).symm i, Subtype.val_injective.comp (Equiv.injective _),
    Finset.ext fun a => by
      simpa using ⟨fun ⟨i, e⟩ => e ▸ Subtype.prop _, fun ha => ⟨equivFinOfCardEq h ⟨a, ha⟩, by simp⟩⟩⟩

/-- A permutation that moves points along `r` is a product of transpositions of related points. -/
theorem mem_closure_swaps [DecidableEq α] {r : α → α → Prop} {π : Perm α} (finite : {a | π a ≠ a}.Finite)
    (along : ∀ a, π a ≠ a → r a (π a)) : π ∈ Subgroup.closure {σ | ∃ a b, a ≠ b ∧ r a b ∧ σ = swap a b} := by
  refine (mem_closure_isSwap (by rintro _ ⟨a, b, ne, -, e⟩; exact ⟨a, b, ne, e⟩)).2 ⟨finite, fun a => ?_⟩
  obtain fixed | moved := eq_or_ne (π a) a
  · exact fixed.symm ▸ MulAction.mem_orbit_self a
  · exact ⟨⟨_, Subgroup.subset_closure ⟨a, π a, moved.symm, along a moved, rfl⟩⟩, swap_apply_left ..⟩

theorem disjSum_nonempty {β : Type} {t : Finset β} : (s.disjSum t).Nonempty ↔ s.Nonempty ∨ t.Nonempty := by
  simp [Finset.Nonempty]

variable {p : Prop} {a b : α}

@[simp] theorem mem_opt : b ∈ opt p a ↔ b = a ∧ p := by unfold opt; split <;> simp [*]

@[simp] theorem opt_nonempty : (opt p a).Nonempty ↔ p := by simp [Finset.Nonempty]

theorem card_opt_le : #(opt p a) ≤ 1 := by unfold opt; split <;> simp

end

theorem opt_smul {H α : Type} [Group H] [MulAction H α] [DecidableEq α] (g : H) {p q : Prop} {a b : α} (h : q ↔ p)
    (e : b = g • a) : opt q b = g • opt p a := by
  by_cases hp : p <;> simp [opt, h, hp, e]

/-! ## Groups -/

section
variable {H U : Type} [Group H] [MulAction H U]

/-- `K` maps `s` into itself. -/
@[expose] def Keeps (K : Subgroup H) (s : Finset U) : Prop := ∀ g ∈ K, ∀ a ∈ s, g • a ∈ s

open Classical in
/-- The part in `s` of the orbit of `a`. -/
@[expose] def orbitIn (K : Subgroup H) (s : Finset U) (a : U) : Finset U := s.filter fun b => ∃ g ∈ K, g • a = b

/-- The action of `K` on `s` contains `Alt(s)`. -/
@[expose] def Giant [DecidableEq U] (K : Subgroup H) (s : Finset U) : Prop := alternatingGroup s ≤ induced K s

/-- No orbit of `K` on `s` has more than `2b/3` points. -/
@[expose] def Short (K : Subgroup H) (s : Finset U) (b : ℕ) : Prop := ∀ a ∈ s, 3 * #(orbitIn K s a) ≤ 2 * b

variable {K K' : Subgroup H} {s t : Finset U} {g : H} {a b : U}

theorem mem_orbitIn : b ∈ orbitIn K s a ↔ b ∈ s ∧ ∃ g ∈ K, g • a = b := by simp [orbitIn]

theorem orbitIn_subset : orbitIn K s a ⊆ s := fun _ h => (mem_orbitIn.1 h).1

theorem orbitIn_mono (le : K' ≤ K) (sub : t ⊆ s) : orbitIn K' t a ⊆ orbitIn K s a := fun _ h =>
  have ⟨h, g, hg, e⟩ := mem_orbitIn.1 h; mem_orbitIn.2 ⟨sub h, g, le hg, e⟩

theorem self_mem_orbitIn (h : a ∈ s) : a ∈ orbitIn K s a := mem_orbitIn.2 ⟨h, 1, one_mem _, one_smul ..⟩

theorem orbitIn_eq (h : b ∈ orbitIn K t a) : orbitIn K s b = orbitIn K s a := by
  obtain ⟨-, g, hg, rfl⟩ := mem_orbitIn.1 h
  ext c
  simp only [mem_orbitIn]
  exact and_congr_right fun _ => ⟨fun ⟨h, hh, e⟩ => ⟨h * g, mul_mem hh hg, by rw [mul_smul, e]⟩,
    fun ⟨h, hh, e⟩ => ⟨h * g⁻¹, mul_mem hh (inv_mem hg), by rw [mul_smul, inv_smul_smul, e]⟩⟩

/-- An orbit is its own orbit. -/
theorem orbitIn_orbitIn (h : b ∈ orbitIn K s a) : orbitIn K (orbitIn K s a) b = orbitIn K s a :=
  orbitIn_subset.antisymm fun _ hd => mem_orbitIn.2 ⟨hd, (mem_orbitIn.1 ((orbitIn_eq h).ge hd)).2⟩

theorem keeps_orbitIn (h : Keeps K s) : Keeps K (orbitIn K s a) := fun g hg _ hb =>
  have ⟨hb, f, hf, e⟩ := mem_orbitIn.1 hb; mem_orbitIn.2 ⟨h g hg _ hb, g * f, mul_mem hg hf, by rw [mul_smul, e]⟩

theorem mem_fixer : g ∈ fixer K s ↔ g ∈ K ∧ ∀ a ∈ s, g • a = a := by simp [fixer, mem_fixingSubgroup_iff]

theorem keeps_fixer : Keeps (fixer K s) s := fun _ hg a ha => ((mem_fixer.1 hg).2 a ha).symm ▸ ha

theorem keeps_univ [Fintype U] : Keeps K (univ : Finset U) := fun _ _ _ _ => mem_univ _

theorem Keeps.mono (h : Keeps K s) (le : K' ≤ K) : Keeps K' s := fun g hg => h g (le hg)

theorem Keeps.orbitIn_subset (h : Keeps K t) (ha : a ∈ t) : orbitIn K s a ⊆ t := fun _ hb =>
  have ⟨_, g, hg, e⟩ := mem_orbitIn.1 hb; e ▸ h g hg a ha

theorem Keeps.smul_mem_iff (h : Keeps K s) (hg : g ∈ K) : g • a ∈ s ↔ a ∈ s :=
  ⟨fun h' => by simpa using h _ (K.inv_mem hg) _ h', h g hg a⟩

theorem Keeps.offDiag (h : Keeps K s) : Keeps K s.offDiag := fun g hg p hp => by
  rw [mem_offDiag] at hp ⊢
  exact ⟨h g hg _ hp.1, h g hg _ hp.2.1, (MulAction.injective g).ne hp.2.2⟩

theorem Keeps.encard_orbit_le {N : ℕ} (h : Keeps K s) (ha : a ∈ s) (card : #s ≤ N) :
    (MulAction.orbit K a).encard ≤ N + 1 := by
  have inside : MulAction.orbit K a ⊆ s := by
    rintro _ ⟨g, rfl⟩
    exact h g g.2 a ha
  grw [Set.encard_le_encard inside, Set.encard_coe_eq_coe_finsetCard, card]
  exact le_self_add

/-- The action of `K` on an invariant set. -/
@[expose] def Keeps.hom (h : Keeps K s) : K →* Perm s where
  toFun g := (MulAction.toPerm g.1).subtypePerm fun _ => h.smul_mem_iff g.2
  map_one' := by ext; simp
  map_mul' g g' := Perm.ext fun a => Subtype.ext (mul_smul g.1 g'.1 a.1)

theorem Keeps.over (h : Keeps K s) (g : K) : Over g.1 (h.hom g) := fun _ => rfl

theorem Short.mono {n : ℕ} (h : Short K s n) (le : K' ≤ K) (sub : t ⊆ s) : Short K' t n := fun a ha =>
  (Nat.mul_le_mul_left _ (card_le_card (orbitIn_mono le sub))).trans (h a (sub ha))

theorem mem_conj {h : H} : h ∈ MulAut.conj g • K ↔ g⁻¹ * h * g ∈ K := by
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]

variable [DecidableEq U]

/-- The orbits of `K` on `s`. -/
@[expose] def orbits (K : Subgroup H) (s : Finset U) : Finset (Finset U) := s.image (orbitIn K s)

theorem Keeps.sdiff (h : Keeps K s) (h' : Keeps K t) : Keeps K (s \ t) := fun g hg a ha => by
  simpa [h.smul_mem_iff hg, h'.smul_mem_iff hg] using ha

theorem Keeps.smul_eq (h : Keeps K s) (hg : g ∈ K) : g • s = s := by
  ext a
  rw [← inv_smul_mem_iff, h.smul_mem_iff (inv_mem hg)]

theorem Keeps.of_smul_eq (h : ∀ g ∈ K, g • s = s) : Keeps K s := fun g hg _ ha => h g hg ▸ smul_mem_smul_finset ha

theorem fixer_conj : fixer (MulAut.conj g • K) (g • s) = MulAut.conj g • fixer K s := Subgroup.ext fun k => by
  simp only [mem_fixer, mem_conj, forall_smul, mul_smul, inv_smul_eq_iff]

theorem orbitIn_conj (a : U) : orbitIn (MulAut.conj g • K) (g • s) (g • a) = g • orbitIn K s a := by
  ext b
  obtain ⟨b, rfl⟩ := (MulAction.toPerm g).surjective b
  simp only [MulAction.toPerm_apply, smul_mem_smul_finset_iff, mem_orbitIn]
  refine and_congr_right fun _ => ⟨fun ⟨k, hk, e⟩ => ⟨_, mem_conj.1 hk, by simp [mul_smul, e]⟩, fun ⟨k, hk, e⟩ =>
    ⟨g * k * g⁻¹, mem_conj.2 (by simpa [mul_assoc] using hk), by simp [mul_smul, e]⟩⟩

theorem Giant.mono (h : Giant K s) (le : K ≤ K') : Giant K' s := fun _ hπ => have ⟨g, hg, e⟩ := h hπ; ⟨g, le hg, e⟩

/-- `Alt(s)` is generated by the 3-cycles. -/
theorem giant_iff : Giant K s ↔ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c →
    ∃ g ∈ K, ∀ z ∈ s, g • z = swap a b (swap a c z) := by
  have over (a b c : s) (g : H) : Over g (swap a b * swap a c) ↔ ∀ z ∈ s, g • z = swap a.1 b.1 (swap a.1 c.1 z) := by
    simp only [Over, Perm.mul_apply, ← Subtype.val_injective.swap_apply, Subtype.forall]
  refine ⟨fun h a ha b hb c hc ab ac => ?_, fun h => ?_⟩
  · simpa only [← over ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩] using! h (Perm.mem_alternatingGroup.2 (by simp [ab, ac]))
  rw [Giant, ← Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro π (hπ : π.IsThreeCycle)
  obtain ⟨a, ha⟩ := card_pos.1 (hπ.card_support ▸ three_pos)
  have := hπ.nodup_iff_mem_support.2 ha
  rw [hπ.eq_swap_mul_swap_iff_mem_support.2 ha, swap_comm a]
  simpa only [← over] using! h (π a) (π a).2 a a.2 (π (π a)) (π (π a)).2 (by grind) (by grind)

theorem giant_conj : Giant (MulAut.conj g • K) (g • s) ↔ Giant K s := by
  have e (a b z : U) : swap (g • a) (g • b) (g • z) = g • swap a b z := (MulAction.injective g).swap_apply ..
  simp only [giant_iff, forall_smul, ne_eq, smul_left_cancel_iff, e]
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => forall₂_congr fun c _ => forall₂_congr fun _ _ =>
    ⟨fun ⟨k, hk, e⟩ => ⟨_, mem_conj.1 hk, by simpa [mul_smul, inv_smul_eq_iff] using e⟩, fun ⟨k, hk, e⟩ =>
    ⟨g * k * g⁻¹, mem_conj.2 (by simpa [mul_assoc] using hk), by simpa [mul_smul] using e⟩⟩

end

variable {Ω : Type} [DecidableEq Ω]

section
variable {Γ Γ' p top : Finset (Finset Ω)} {a B : Finset Ω}

omit [DecidableEq Ω] in
theorem Apart.mono (h : Apart Γ) (sub : Γ' ⊆ Γ) : Apart Γ' :=
  ⟨fun a ha => h.1 a (sub ha), fun a ha b hb => h.2 a (sub ha) b (sub hb)⟩

omit [DecidableEq Ω] in
theorem Tiles.mono (h : Tiles Γ) (sub : Γ' ⊆ Γ) : Tiles Γ' :=
  ⟨h.toApart.mono sub, fun a ha b hb => h.card_eq a (sub ha) b (sub hb)⟩

theorem Apart.card_le [Fintype Ω] (h : Apart Γ) : #Γ ≤ Fintype.card Ω := by
  refine le_trans ?_ (card_le_univ (Γ.biUnion fun a => a))
  rw [card_biUnion h.disjoint, card_eq_sum_ones]
  exact sum_le_sum fun a ha => card_pos.2 (h.nonempty a ha)

theorem Apart.subset_sup_iff (hΓ : Apart Γ) (hp : p ⊆ Γ) (ha : a ∈ Γ) : a ⊆ p.sup id ↔ a ∈ p := by
  refine ⟨fun h => ?_, fun h => le_sup (f := id) h⟩
  obtain ⟨x, hx⟩ := hΓ.nonempty a ha
  obtain ⟨b, hb, hx'⟩ := mem_sup.1 (h hx)
  by_contra n
  exact disjoint_left.1 (hΓ.disjoint a ha b (hp hb) fun e => n (e ▸ hb)) hx hx'

theorem Apart.filter_subset_eq (ht : Apart top) (ha : a.Nonempty) (hB : B ∈ top) (h : a ⊆ B) :
    top.filter (a ⊆ ·) = {B} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨hB, h⟩, fun B' h' => ?_⟩
  obtain ⟨x, hx⟩ := ha
  by_contra n
  exact disjoint_left.1 (ht.disjoint B' (mem_filter.1 h').1 B hB n) ((mem_filter.1 h').2 hx) (h hx)

theorem Tiles.card_sup (hΓ : Tiles Γ) (hp : p ⊆ Γ) (ha : a ∈ Γ) : #(p.sup id) = #p * #a := by
  rw [sup_eq_biUnion, card_biUnion (t := id) fun x hx y hy n => hΓ.disjoint x (hp hx) y (hp hy) n]
  exact sum_const_nat fun x hx => hΓ.card_eq x (hp hx) a ha

/-- The unions of the classes of a partition into classes of one size. -/
theorem Tiles.image_sup {P : Finset (Finset (Finset Ω))} (hΓ : Tiles Γ) (sub : ∀ p ∈ P, p ⊆ Γ)
    (ne : ∀ p ∈ P, p.Nonempty) (disj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p q) (eq : ∀ p ∈ P, ∀ q ∈ P, #p = #q) :
    Tiles (P.image (·.sup id)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp only [forall_mem_image]
  · intro p hp
    obtain ⟨a, ha⟩ := ne p hp
    exact (hΓ.nonempty a (sub p hp ha)).mono (le_sup (f := id) ha)
  · intro p hp q hq n
    refine Finset.disjoint_sup_left.2 fun a ha => Finset.disjoint_sup_right.2 fun b hb =>
      hΓ.disjoint a (sub p hp ha) b (sub q hq hb) fun e => ?_
    exact disjoint_left.1 (disj p hp q hq fun e => n (e ▸ rfl)) ha (e ▸ hb)
  · intro p hp q hq
    obtain ⟨a, ha⟩ := ne p hp
    rw [hΓ.card_sup (sub p hp) (sub p hp ha), hΓ.card_sup (sub q hq) (sub p hp ha), eq p hp q hq]

end

/-- The invariant of the descent from `Γ` to smaller sets ([HBD17], Sections 5.3, A.1): a subgroup of `G` without long
orbits on `Γ` has no orbit of more than `2ν/3` points on the window `Δ`. -/
@[expose] def Ctrl (G : Subgroup (Perm Ω)) (Γ : Finset (Finset Ω)) (Δ : Finset Ω) (ν : ℕ) : Prop :=
  ∀ K ≤ G, Short K Γ #Γ → Short K Δ ν

/-! ## The structures that the reductions give -/

theorem Shape.smul_def (g : Perm Ω) (X : Shape Ω) :
    g • X = ⟨g • X.top, X.cells.image fun p => (g • p.1, p.2.1, g • p.2.2)⟩ := rfl

theorem Shape.smul_of (g : Perm Ω) {Γ top : Finset (Finset Ω)} {lab lab' : Finset Ω → ℕ × Finset (Finset Ω)}
    (h : ∀ a ∈ Γ, lab' (g • a) = ((lab a).1, g • (lab a).2)) :
    Shape.of (g • Γ) (g • top) lab' = g • Shape.of Γ top lab := by
  simp only [Shape.of, Shape.smul_def, image_smul_left, image_image, Function.comp_def]
  exact congrArg _ (image_congr fun a ha => Prod.ext rfl (h a ha))

/-- What a reduction must give. -/
structure Shape.Good (Γ : Finset (Finset Ω)) (X : Shape Ω) : Prop where
  labels : ∃ lab, X.Labels Γ lab
  apart : Apart X.top
  small : 3 * #X.top ≤ 2 * #Γ
  ne_one : #X.top ≠ 1
  ctrl : ∀ K : Subgroup (Perm Ω), (∀ g ∈ K, g • X = X) → Short K X.top #X.top → Short K Γ #Γ

instance : MulAction (Perm Ω) (Graph Ω) where
  smul g X := ⟨g • X.V₁, g • X.V₂, g • X.A⟩
  one_smul _ := Graph.ext (one_smul ..) (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Graph.ext (mul_smul ..) (mul_smul ..) (mul_smul ..)

/-! ## Encodings -/

derive_enc Shape Graph

end QL.Bab16
