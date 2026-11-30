/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.One.Group
public import QLStatement.P01.Data.Groups
public import QL.Tactic.Small
public import PaperDetails.P01.Splitting

/-! # Finite Boolean algebras of commuting idempotents

The part of the proofs of 2.3 (c), 5.2 (Step 2), 5.3, 33.2 (c) and 36.5 that takes place in a ring. -/

public section

namespace QL.Pair

variable {R : Type} [Ring R] {B : Set R} {l l' : List R} {p p' q x : R}

theorem one_sub_mul_one_sub (p p' : R) : (1 - 2 • p) * (1 - 2 • p') = 1 - 2 • (p + p' - 2 • (p * p')) := by
  noncomm_ring

theorem one_sub_mul_self (hp : p * p = p) : (1 - 2 • p) * (1 - 2 • p) = 1 := by
  rw [one_sub_mul_one_sub, hp, two_smul ℕ p, sub_self, smul_zero, sub_zero]

/-- A finite set of commuting idempotents that is closed under the Boolean operations. -/
structure Idems (B : Set R) : Prop where
  finite : B.Finite
  idem : ∀ {p}, p ∈ B → p * p = p
  comm : ∀ {p q}, p ∈ B → q ∈ B → Commute p q
  zero : 0 ∈ B
  mul : ∀ {p q}, p ∈ B → q ∈ B → p * q ∈ B
  sub : ∀ {p q}, p ∈ B → q ∈ B → p - p * q ∈ B
  join : ∀ {p q}, p ∈ B → q ∈ B → p + q - p * q ∈ B

namespace Idems

variable (hB : Idems B)
include hB

theorem inter {σ : Type} [SetLike σ R] [AddSubgroupClass σ R] {A : σ} (hA : ∀ {x y}, x ∈ A → y ∈ A → x * y ∈ A) :
    Idems (B ∩ A) where
  finite := hB.finite.inter_of_left _
  idem h := hB.idem h.1
  comm h h' := hB.comm h.1 h'.1
  zero := ⟨hB.zero, zero_mem A⟩
  mul h h' := ⟨hB.mul h.1 h'.1, hA h.2 h'.2⟩
  sub h h' := ⟨hB.sub h.1 h'.1, sub_mem h.2 (hA h.2 h'.2)⟩
  join h h' := ⟨hB.join h.1 h'.1, sub_mem (add_mem h.2 h'.2) (hA h.2 h'.2)⟩

theorem preimage {R' : Type} [Ring R'] {f : R' →+* R} (hf : Function.Injective f) : Idems (f ⁻¹' B) where
  finite := hB.finite.preimage hf.injOn
  idem h := hf (by simpa using hB.idem h)
  comm h h' := hf (by simpa using (hB.comm h h').eq)
  zero := by simpa using hB.zero
  mul h h' := by simpa using hB.mul h h'
  sub h h' := by simpa using hB.sub h h'
  join h h' := by simpa using hB.join h h'

/-- Distinct atoms have product zero. -/
theorem mul_eq_zero_of_atoms (hp : p ∈ atoms B) (hp' : p' ∈ atoms B) (hne : p ≠ p') : p * p' = 0 := by
  obtain ⟨mem, ne_zero, minimal⟩ := hp
  obtain ⟨mem', -, minimal'⟩ := hp'
  have below : p * (p * p') = p * p' := by rw [← mul_assoc, hB.idem mem]
  refine (minimal _ (hB.mul mem mem') below).resolve_right fun (e : p * p' = p) => ?_
  exact (minimal' p mem ((hB.comm mem mem').eq ▸ e)).elim ne_zero hne

theorem finite_atoms : (atoms B).Finite := hB.finite.subset fun _ h => h.1

/-- The order `p' ≤ p ↔ p p' = p'`, with meet `p p'` and join `p + p' - p p'`. -/
@[expose, reducible] def lattice : Lattice B where
  le p' p := p.1 * p'.1 = p'.1
  le_refl p := hB.idem p.2
  le_trans a b c (h : _ = _) (h' : _ = _) := show _ = _ by rw [← h, ← mul_assoc, h']
  le_antisymm a b (h : _ = _) (h' : _ = _) := Subtype.ext (by rw [← h, (hB.comm b.2 a.2).eq, h'])
  inf p q := ⟨p * q, hB.mul p.2 q.2⟩
  sup p q := ⟨p + q - p * q, hB.join p.2 q.2⟩
  inf_le_left a b := show _ * (_ * _) = _ by rw [← mul_assoc, hB.idem a.2]
  inf_le_right a b := show _ * (_ * _) = _ * _ by rw [(hB.comm a.2 b.2).eq, ← mul_assoc, hB.idem b.2]
  le_inf a b c (h : _ = _) (h' : _ = _) := show _ * _ * _ = _ by rw [mul_assoc, h', h]
  le_sup_left a b := show (_ + _ - _ * _) * _ = _ by
    rw [(hB.comm a.2 b.2).eq, sub_mul, add_mul, mul_assoc, hB.idem a.2, add_sub_cancel_right]
  le_sup_right a b := show (_ + _ - _ * _) * _ = _ by
    rw [sub_mul, add_mul, mul_assoc, hB.idem b.2, add_sub_cancel_left]
  sup_le a b c (h : _ = _) (h' : _ = _) := show _ * (_ + _ - _ * _) = _ by
    rw [mul_sub, mul_add, ← mul_assoc, h, h']

theorem mul_join (hp : p ∈ B) (hq : q ∈ B) (x : R) : p * (q + x - q * x) = p * q + p * x - p * q * (p * x) := by
  rw [mul_sub, mul_add, mul_assoc p q, (hB.comm hq hp).left_comm, ← mul_assoc p p, hB.idem hp]

theorem mul_mul_sub (hp : p ∈ B) (hq : q ∈ B) : p * q * (p - p * q) = 0 := by
  rw [mul_sub, hB.idem (hB.mul hp hq), (hB.comm hp hq).eq, mul_assoc, hB.idem hp, sub_self]

/-- The meet distributes over the join, `0` is the least element, and `p - p p'` is the relative complement. -/
@[expose, reducible] def generalizedBooleanAlgebra : GeneralizedBooleanAlgebra B :=
  letI := hB.lattice
  { DistribLattice.ofInfSupLe fun a b d => le_of_eq (Subtype.ext (hB.mul_join a.2 b.2 d)) with
    bot := ⟨0, hB.zero⟩
    sdiff p q := ⟨p - p * q, hB.sub p.2 q.2⟩
    sup_inf_sdiff a b := Subtype.ext (show _ * _ + (_ - _ * _) - _ * _ * (_ - _ * _) = _ by
      rw [hB.mul_mul_sub a.2 b.2, sub_zero, add_sub_cancel])
    inf_inf_sdiff a b := Subtype.ext (hB.mul_mul_sub a.2 b.2) }

/-- As `B` is finite, it has a greatest element, the join of all elements. -/
@[expose, reducible] noncomputable def booleanAlgebra : BooleanAlgebra B :=
  letI := hB.generalizedBooleanAlgebra
  letI := hB.finite.fintype
  haveI : Nonempty B := ⟨⊥⟩
  letI := Fintype.toOrderTop B
  GeneralizedBooleanAlgebra.toBooleanAlgebra

theorem exists_top : ∃ e ∈ B, ∀ p ∈ B, e * p = p :=
  letI := hB.booleanAlgebra
  ⟨(⊤ : B), Subtype.property _, fun p hp => (le_top : (⟨p, hp⟩ : B) ≤ ⊤)⟩

theorem coe_symmDiff (p p' : B) :
    letI := hB.booleanAlgebra; (symmDiff p p').1 = p.1 + p'.1 - 2 • (p.1 * p'.1) := by
  let := hB.booleanAlgebra
  have inf_le : (p ⊔ p').1 * (p ⊓ p').1 = (p ⊓ p').1 := (inf_le_sup : p ⊓ p' ≤ p ⊔ p')
  rw [symmDiff_eq_sup_sdiff_inf, two_smul, ← sub_sub]
  exact congrArg (_ - ·) inf_le

protected theorem symmDiff (hp : p ∈ B) (hp' : p' ∈ B) : p + p' - 2 • (p * p') ∈ B :=
  hB.coe_symmDiff ⟨p, hp⟩ ⟨p', hp'⟩ ▸ Subtype.property _

/-- `B` is a Boolean algebra for the order `p' ≤ p ↔ p p' = p'`. -/
theorem exists_booleanAlgebra : ∃ _ : BooleanAlgebra B, (∀ p p' : B, p' ≤ p ↔ p.1 * p'.1 = p'.1) ∧ (⊥ : B).1 = 0 ∧
    ∀ p p' : B, (symmDiff p p').1 = p.1 + p'.1 - 2 • (p.1 * p'.1) :=
  ⟨hB.booleanAlgebra, fun _ _ => Iff.rfl, rfl, hB.coe_symmDiff⟩

/-- `atoms B` are the atoms of the Boolean algebra. -/
theorem isAtom_iff (a : B) : letI := hB.booleanAlgebra; IsAtom a ↔ a.1 ∈ atoms B := by
  let := hB.booleanAlgebra
  constructor
  · refine fun atom => ⟨a.2, fun e => atom.ne_bot (Subtype.ext e), fun q hq below => ?_⟩
    exact ((atom.le_iff (x := ⟨q, hq⟩)).1 below).imp (congrArg Subtype.val) (congrArg Subtype.val)
  · rintro ⟨-, ne_zero, minimal⟩
    refine ⟨fun e => ne_zero (congrArg _ e), fun q hq => Subtype.ext ?_⟩
    exact (minimal q q.2 hq.le).resolve_right (Subtype.coe_ne_coe.2 hq.ne)

variable [DecidableEq R]

theorem mul_sum_atoms {t : Finset R} (hp : p ∈ atoms B) (ht : (t : Set R) ⊆ atoms B) :
    p * ∑ a ∈ t, a = if p ∈ t then p else 0 := by
  rw [Finset.mul_sum, ← Finset.sum_ite_eq t p fun _ => p]
  refine Finset.sum_congr rfl fun a ha => ?_
  split_ifs with e
  · exact e ▸ hB.idem hp.1
  · exact hB.mul_eq_zero_of_atoms hp (ht ha) e

/-- A property of `0` and of the atoms that passes to symmetric differences holds for sums of distinct atoms. -/
theorem sum_atoms_induction {P : R → Prop} (zero : P 0) (atom : ∀ a ∈ atoms B, P a)
    (diff : ∀ {p q}, P p → P q → P (p + q - 2 • (p * q))) {t : Finset R} (ht : (t : Set R) ⊆ atoms B) :
    P (∑ a ∈ t, a) := by
  induction t using Finset.induction_on with
  | empty => exact zero
  | insert a t ha ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at ht
    simpa [hB.mul_sum_atoms ht.1 ht.2, ha] using diff (atom a ht.1) (ih ht.2)

theorem sum_atoms_mem {t : Finset R} (ht : (t : Set R) ⊆ atoms B) : ∑ a ∈ t, a ∈ B :=
  hB.sum_atoms_induction hB.zero (fun _ => And.left) hB.symmDiff ht

/-- The atoms below `p`. -/
private noncomputable def below (p : R) : Finset R := {a ∈ hB.finite_atoms.toFinset | p * a = a}

private theorem mem_below : x ∈ hB.below p ↔ x ∈ atoms B ∧ p * x = x := by simp [below]

private theorem below_subset : (hB.below p : Set R) ⊆ atoms B := fun _ ha => (hB.mem_below.1 ha).1

/-- Hence every element is the join, that is, the sum, of the atoms below it. -/
private theorem eq_sum_below (hp : p ∈ B) : p = ∑ a ∈ hB.below p, a := by
  let := hB.booleanAlgebra
  have := hB.finite.to_subtype
  let sum : B := ⟨_, hB.sum_atoms_mem (hB.below_subset (p := p))⟩
  have join : IsLUB {a | IsAtom a ∧ a ≤ ⟨p, hp⟩} sum := by
    refine ⟨fun a ⟨ha, le⟩ => ?_, fun q hq => (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun a ha => ?_)⟩
    · have atom := (hB.isAtom_iff a).1 ha
      exact (hB.comm sum.2 a.2).eq.trans
        ((hB.mul_sum_atoms atom hB.below_subset).trans (ite_eq_left (hB.mem_below.2 ⟨atom, le⟩)))
    · obtain ⟨atom, le⟩ := hB.mem_below.1 ha
      exact hq (a := ⟨a, atom.1⟩) ⟨(hB.isAtom_iff _).2 atom, le⟩
  exact congrArg Subtype.val
    (le_antisymm (BooleanAlgebra.le_iff_atom_le_imp.2 fun _ ha le => join.1 ⟨ha, le⟩) (join.2 fun _ => And.right))

/-- Every element is a sum of atoms. -/
theorem exists_sum_atoms (hp : p ∈ B) : ∃ s : Finset R, (s : Set R) ⊆ atoms B ∧ ∑ a ∈ s, a = p :=
  ⟨_, hB.below_subset, (hB.eq_sum_below hp).symm⟩

theorem eq_sum_atoms (hp : p ∈ B) : p = ∑ᶠ a ∈ {a ∈ atoms B | p * a = a}, a := by
  refine (hB.eq_sum_below hp).trans ?_
  rw [← finsum_mem_coe_finset]
  simp [below]

private theorem one_le_card_below (hp : p ∈ B) (h0 : p ≠ 0) : 1 ≤ (hB.below p).card :=
  Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 fun empty => h0 (by rw [hB.eq_sum_below hp, empty]; rfl))

private theorem disjoint_below (orth : p * q = 0) : Disjoint (hB.below p) (hB.below q) := by
  refine Finset.disjoint_left.2 fun a ha ha' => ?_
  obtain ⟨⟨-, ne_zero, -⟩, le_p⟩ := hB.mem_below.1 ha
  obtain ⟨-, le_q⟩ := hB.mem_below.1 ha'
  exact ne_zero (by rw [← le_p, ← le_q, ← mul_assoc, orth, zero_mul])

/-- Proof of 5.3: pairwise orthogonal nonzero members are sums over disjoint nonempty sets of atoms; so they are at most
as many as the atoms, and in case of equality they are the atoms. -/
theorem length_le_ncard_atoms (mem : ∀ p ∈ l, p ∈ B ∧ p ≠ 0) (orth : l.Pairwise fun p p' => p * p' = 0) :
    l.length ≤ (atoms B).ncard ∧ ((atoms B).ncard ≤ l.length → {p | p ∈ l} = atoms B) := by
  have nodup : l.Nodup := orth.imp_of_mem fun {p _} hp _ e e' =>
    (mem p hp).2 ((hB.idem (mem p hp).1).symm.trans (by rwa [← e'] at e))
  have nonempty (p) (hp : p ∈ l.toFinset) : 1 ≤ (hB.below p).card :=
    hB.one_le_card_below (mem p (List.mem_toFinset.1 hp)).1 (mem p (List.mem_toFinset.1 hp)).2
  have disjoint : (l.toFinset : Set R).PairwiseDisjoint hB.below := by
    have : Std.Symm fun p q => Disjoint (hB.below p) (hB.below q) := ⟨fun _ _ h => h.symm⟩
    exact fun p hp q hq => (orth.imp hB.disjoint_below).forall (by simpa using hp) (by simpa using hq)
  have card_le : ∑ _ ∈ l.toFinset, 1 ≤ ∑ p ∈ l.toFinset, (hB.below p).card := Finset.sum_le_sum nonempty
  have sum_le : ∑ p ∈ l.toFinset, (hB.below p).card ≤ (atoms B).ncard := by
    rw [← Finset.card_biUnion disjoint, Set.ncard_eq_toFinset_card _ hB.finite_atoms]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun _ _ => Finset.filter_subset ..)
  rw [← List.toFinset_card_of_nodup nodup, ← List.coe_toFinset]
  refine ⟨by simpa using card_le.trans sum_le, fun le => ?_⟩
  refine Set.eq_of_subset_of_ncard_le (fun p hp => ?_) (by rwa [Set.ncard_coe_finset]) hB.finite_atoms
  have tight : ∑ _ ∈ l.toFinset, 1 = ∑ p ∈ l.toFinset, (hB.below p).card :=
    card_le.antisymm (sum_le.trans (by simpa using le))
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 ((Finset.sum_eq_sum_iff_of_le nonempty).1 tight p hp).symm
  have p_eq : p = ∑ a ∈ hB.below p, a := hB.eq_sum_below (mem p (List.mem_toFinset.1 hp)).1
  rw [p_eq, ha, Finset.sum_singleton]
  exact (hB.mem_below.1 (ha.ge (Finset.mem_singleton_self a))).1

/-- The argument of 5.3: a list with at least as many members as a complete one is complete. -/
theorem eq_atoms_of_length_le (mem : ∀ p ∈ l, p ∈ B ∧ p ≠ 0) (orth : l.Pairwise fun p p' => p * p' = 0)
    (all : {p | p ∈ l'} = atoms B) (le : l'.length ≤ l.length) : {p | p ∈ l} = atoms B := by
  refine (hB.length_le_ncard_atoms mem orth).2 ?_
  rw [← all, ← List.coe_toFinset, Set.ncard_coe_finset]
  exact (List.toFinset_card_le _).trans le

end Idems

/-! ## Step 2 of the proof of Theorem 5.2 -/

private theorem prod_one_sub_mul (h : ∀ p ∈ l, p * x = 0) : (l.map (1 - ·)).prod * x = x := by
  induction l with
  | nil => simp
  | cons p l ih => simp_all [mul_assoc, sub_mul]

/-- For a list `l` of pairwise orthogonal projections: `q` is the sum over a subfamily of `l` (`isSumIn_iff`). -/
private structure IsSumIn (l : List R) (q : R) : Prop where
  mul_entry : ∀ p ∈ l, q * p = 0 ∨ q * p = p
  mul_eq_zero : ∀ x, (∀ p ∈ l, p * x = 0) → q * x = 0

private theorem IsSumIn.zero : IsSumIn l 0 := ⟨fun _ _ => .inl (zero_mul _), fun _ _ => zero_mul _⟩

private theorem IsSumIn.symmDiff (hp : IsSumIn l p) (hq : IsSumIn l q) : IsSumIn l (p + q - 2 • (p * q)) where
  mul_entry a ha := by
    rcases hp.mul_entry a ha with e | e <;> rcases hq.mul_entry a ha with e' | e' <;>
      simp [sub_mul, add_mul, mul_assoc, e, e', two_mul]
  mul_eq_zero x hx := by simp [sub_mul, add_mul, mul_assoc, hp.mul_eq_zero x hx, hq.mul_eq_zero x hx]

private theorem IsSumIn.mul (hp : IsSumIn l p) (hq : IsSumIn l q) : IsSumIn l (p * q) where
  mul_entry a ha := by
    rcases hp.mul_entry a ha with e | e <;> rcases hq.mul_entry a ha with e' | e' <;> simp [mul_assoc, e, e']
  mul_eq_zero x hx := by rw [mul_assoc, hq.mul_eq_zero x hx, mul_zero]

/-- The elements that are obtained by products and symmetric differences from the members of `qs`; `0` is the empty
symmetric difference. -/
inductive ObtainedFrom (qs : List R) : R → Prop
  | zero : ObtainedFrom qs 0
  | of {a} : a ∈ qs → ObtainedFrom qs a
  | mul {a b} : ObtainedFrom qs a → ObtainedFrom qs b → ObtainedFrom qs (a * b)
  | symmDiff {a b} : ObtainedFrom qs a → ObtainedFrom qs b → ObtainedFrom qs (a + b - 2 • (a * b))

private theorem mul_sum_eq_zero (h : ∀ q ∈ l, p * q = 0) : p * l.sum = 0 := by
  induction l <;> simp_all [mul_add]

/-- The sum of elements with products zero is their symmetric difference. -/
private theorem sum_induction {P : R → Prop} (zero : P 0)
    (diff : ∀ {p q}, P p → P q → P (p + q - 2 • (p * q))) (h : ∀ p ∈ l, P p)
    (orth : l.Pairwise fun p p' => p * p' = 0) : P l.sum := by
  induction l with
  | nil => exact zero
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.pairwise_cons] at orth
    simpa [mul_sum_eq_zero orth.1] using diff h.1 (ih h.2 orth.2)

theorem prod_one_sub (orth : l.Pairwise fun p p' => p * p' = 0) : (l.map (1 - ·)).prod = 1 - l.sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.pairwise_cons] at orth
    rw [List.map_cons, List.prod_cons, ih orth.2, List.sum_cons, mul_sub, mul_one, sub_mul, mul_sum_eq_zero orth.1,
      one_mul, sub_zero, sub_sub]

section

variable [DecidableEq R]

private theorem mem_splitBy : x ∈ splitBy l q ↔
    ((∃ p ∈ l, x = p * q ∨ x = p - p * q) ∨ x = q * (l.map (1 - ·)).prod) ∧ x ≠ 0 := by
  simp [splitBy, or_and_right]

private theorem mul_sum_eq_filter (h : ∀ p ∈ l, q * p = 0 ∨ q * p = p) :
    q * l.sum = (l.filter fun p => q * p = p).sum := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons, mul_add, ih h.2, List.filter_cons]
    split_ifs with e
    · rw [List.sum_cons, of_decide_eq_true e]
    · rw [h.1.resolve_right (by simpa using e), zero_add]

private theorem mul_eq_zero_of_splitBy (h : ∀ p ∈ splitBy l q, p * x = 0) : (∀ p ∈ l, p * x = 0) ∧ q * x = 0 := by
  have piece (y) (hy : (∃ p ∈ l, y = p * q ∨ y = p - p * q) ∨ y = q * (l.map (1 - ·)).prod) : y * x = 0 := by
    by_cases y_zero : y = 0
    · rw [y_zero, zero_mul]
    · exact h y (mem_splitBy.2 ⟨hy, y_zero⟩)
  have entry (p) (hp : p ∈ l) : p * x = 0 := by
    simpa [sub_mul, piece _ (.inl ⟨p, hp, .inl rfl⟩)] using piece _ (.inl ⟨p, hp, .inr rfl⟩)
  exact ⟨entry, by simpa [mul_assoc, prod_one_sub_mul entry] using piece _ (.inr rfl)⟩

end

variable (hB : Idems B) (hl : ∀ p ∈ l, p ∈ B)
include hB hl

private theorem mul_prod_eq_zero (hp : p ∈ l) : p * (l.map (1 - ·)).prod = 0 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 hp with rfl | tail
    · simp [mul_sub, hB.idem (hl p hp)]
    · have comm : Commute p (1 - q) := (Commute.one_right p).sub_right (hB.comm (hl p hp) (hl q List.mem_cons_self))
      rw [comm.eq, mul_assoc, ih (List.forall_mem_cons.1 hl).2 tail, mul_zero]

theorem ObtainedFrom.mem (h : ObtainedFrom l p) : p ∈ B := by
  induction h with
  | zero => exact hB.zero
  | of h => exact hl _ h
  | mul _ _ h h' => exact hB.mul h h'
  | symmDiff _ _ h h' => exact hB.symmDiff h h'

/-- `p - p q` is the symmetric difference of `p` and `p q`. -/
private theorem ObtainedFrom.sub_mul (hp : ObtainedFrom l p) (hq : ObtainedFrom l q) : ObtainedFrom l (p - p * q) := by
  have diff : ObtainedFrom l (p + p * q - 2 • (p * (p * q))) := hp.symmDiff (hp.mul hq)
  rwa [← mul_assoc, hB.idem (hp.mem hB hl), two_smul, add_sub_add_right_eq_sub] at diff

/-- If every element of `B` is a sum of entries, the entries are the atoms. -/
private theorem eq_atoms (h0 : ∀ p ∈ l, p ≠ 0) (h : ∀ p ∈ B, IsSumIn l p) : {p | p ∈ l} = atoms B := by
  refine Set.ext fun p => ⟨fun hp => ⟨hl p hp, h0 p hp, fun q hq below => ?_⟩, fun ⟨mem, ne_zero, minimal⟩ => ?_⟩
  · simpa [← (hB.comm (hl p hp) hq).eq, below] using (h q hq).mul_entry p hp
  · obtain ⟨q, hq, meets⟩ : ∃ q ∈ l, q * p ≠ 0 := by
      by_contra! orth
      exact ne_zero ((hB.idem mem).symm.trans ((h p mem).mul_eq_zero p orth))
    have below : p * q = q := ((h p mem).mul_entry q hq).resolve_left ((hB.comm (hl q hq) mem).eq ▸ meets)
    exact (minimal q (hl q hq) below).resolve_left (h0 q hq) ▸ hq

variable [DecidableEq R]

private theorem pairwise_splitBy (hq : q ∈ B) (orth : l.Pairwise fun p p' => p * p' = 0) :
    (splitBy l q).Pairwise fun p p' => p * p' = 0 := by
  have comm (p) (hp : p ∈ l) : q * p = p * q := hB.comm hq (hl p hp)
  have left_comm (p) (hp : p ∈ l) (y : R) : q * (p * y) = p * (q * y) := (hB.comm hq (hl p hp)).left_comm y
  have idem (y : R) : q * (q * y) = q * y := by rw [← mul_assoc, hB.idem hq]
  refine .filter _ (List.pairwise_append.2 ⟨List.pairwise_flatMap.2 ⟨fun p hp => ?_, ?_⟩, by simp, ?_⟩)
  · simp [mul_sub, mul_assoc, left_comm p hp, hB.idem hq, comm p hp]
  · refine orth.imp_of_mem fun {p p'} _ hp' e => ?_
    simp [mul_sub, sub_mul, mul_assoc, left_comm p' hp', comm p' hp', e, ← mul_assoc p p']
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ ⟨p, hp, rfl | rfl⟩ _ rfl <;>
      simp [sub_mul, mul_assoc, idem, ← left_comm p hp, mul_prod_eq_zero hB hl hp]

private theorem IsSumIn.splitBy (hq : q ∈ B) (hp : p ∈ B) (h : IsSumIn l p) : IsSumIn (splitBy l q) p := by
  refine ⟨fun x hx => ?_, fun x hx => h.mul_eq_zero x (mul_eq_zero_of_splitBy hx).1⟩
  rcases mem_splitBy.1 hx with ⟨⟨a, ha, rfl | rfl⟩ | rfl, -⟩
  · rcases h.mul_entry a ha with e | e <;> simp [← mul_assoc, e]
  · rcases h.mul_entry a ha with e | e <;> simp [← mul_assoc, mul_sub, e]
  · rw [(hB.comm hp hq).left_comm, h.mul_eq_zero _ fun a => mul_prod_eq_zero hB hl, mul_zero]
    exact .inl rfl

private theorem isSumIn_splitBy (hq : q ∈ B) : IsSumIn (splitBy l q) q := by
  refine ⟨fun x hx => ?_, fun x hx => (mul_eq_zero_of_splitBy hx).2⟩
  rcases mem_splitBy.1 hx with ⟨⟨a, ha, rfl | rfl⟩ | rfl, -⟩
  · exact .inr (by rw [(hB.comm hq (hl a ha)).left_comm, hB.idem hq])
  · exact .inl (by rw [mul_sub, (hB.comm hq (hl a ha)).left_comm, hB.idem hq, (hB.comm hq (hl a ha)).eq, sub_self])
  · exact .inr (by rw [← mul_assoc, hB.idem hq])

private theorem ObtainedFrom.splitBy (h : ∀ p ∈ l', ObtainedFrom l p)
    (hq : ObtainedFrom l q) (hx : x ∈ splitBy l' q) : ObtainedFrom l x := by
  rcases mem_splitBy.1 hx with ⟨⟨p, hp, rfl | rfl⟩ | rfl, -⟩
  · exact (h p hp).mul hq
  · exact (h p hp).sub_mul hB hl hq
  · clear hx
    induction l' generalizing q with
    | nil => simpa
    | cons p l' ih =>
      rw [List.forall_mem_cons] at h
      simpa [← mul_assoc, mul_sub] using ih h.2 (hq.sub_mul hB hl h.1)

/-- The invariant of Step 2, from any list `l'` on. -/
private theorem foldl_splitBy_invariant {qs : List R} (hq : ∀ q ∈ qs, q ∈ l) (mem : ∀ p ∈ l', ObtainedFrom l p ∧ p ≠ 0)
    (orth : l'.Pairwise fun p p' => p * p' = 0) :
    (∀ p ∈ qs.foldl splitBy l', ObtainedFrom l p ∧ p ≠ 0) ∧ (qs.foldl splitBy l').Pairwise (fun p p' => p * p' = 0) ∧
      ∀ p ∈ B, p ∈ qs ∨ IsSumIn l' p → IsSumIn (qs.foldl splitBy l') p := by
  induction qs generalizing l' with
  | nil => exact ⟨mem, orth, by simp⟩
  | cons q qs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.1 hq
    have hl' p hp := (mem p hp).1.mem hB hl
    obtain ⟨mem', orth', sum⟩ := ih tail
      (fun _ h => ⟨.splitBy hB hl (fun p hp => (mem p hp).1) (.of head) h, (mem_splitBy.1 h).2⟩)
      (pairwise_splitBy hB hl' (hl q head) orth)
    refine ⟨mem', orth', fun p hp h => sum p hp ?_⟩
    rcases h with (_ | ⟨_, later⟩) | before
    · exact .inr (isSumIn_splitBy hB hl' (hl _ head))
    · exact .inl later
    · exact .inr (before.splitBy hB hl' (hl q head) hp)

private theorem isSumIn_iff (orth : l.Pairwise fun p p' => p * p' = 0) :
    IsSumIn l q ↔ ∃ s, List.Sublist s l ∧ s.sum = q := by
  refine ⟨fun h => ⟨_, List.filter_sublist, (mul_sum_eq_filter h.mul_entry).symm.trans ?_⟩, ?_⟩
  · have rest : q * (l.map (1 - ·)).prod = 0 := h.mul_eq_zero _ fun p => mul_prod_eq_zero hB hl
    rwa [prod_one_sub orth, mul_sub, mul_one, sub_eq_zero, eq_comm] at rest
  · rintro ⟨s, hs, rfl⟩
    have both : l.Pairwise fun p p' => p * p' = 0 ∧ p' * p = 0 := orth.imp_of_mem fun hp hp' e =>
      ⟨e, (hB.comm (hl _ hp') (hl _ hp)).eq.trans e⟩
    have : Std.Symm fun p p' : R => p * p' = 0 ∧ p' * p = 0 := ⟨fun _ _ => And.symm⟩
    refine sum_induction .zero .symmDiff (fun p hp => ⟨fun a ha => ?_, fun x hx => hx p (hs.subset hp)⟩)
      (orth.sublist hs)
    obtain rfl | ne := eq_or_ne p a
    · exact .inr (hB.idem (hl p ha))
    · exact .inl (both.forall (hs.subset hp) ha ne).1

/-- Proof of Theorem 5.2, Step 2, and of 36.5, first sentence: the sums over the subfamilies of the list are the
elements obtained by products and symmetric differences from the `q_a` already treated. -/
theorem sum_foldl_splitBy : (∃ s, List.Sublist s (l.foldl splitBy []) ∧ s.sum = x) ↔ ObtainedFrom l x := by
  obtain ⟨mem, orth, sum⟩ := foldl_splitBy_invariant hB hl (l' := []) (fun _ => id) nofun .nil
  refine ⟨?_, fun h => (isSumIn_iff hB (fun p hp => (mem p hp).1.mem hB hl) orth).1 ?_⟩
  · rintro ⟨s, hs, rfl⟩
    exact sum_induction .zero .symmDiff (fun p hp => (mem p (hs.subset hp)).1) (orth.sublist hs)
  · induction h with
    | zero => exact .zero
    | of h => exact sum _ (hl _ h) (.inl h)
    | mul _ _ h h' => exact h.mul h'
    | symmDiff _ _ h h' => exact h.symmDiff h'

/-- Theorem 5.2, Step 2: the list consists of nonzero, pairwise orthogonal elements of `B`, … -/
theorem Idems.foldl_splitBy : (∀ p ∈ l.foldl splitBy [], p ∈ B ∧ p ≠ 0) ∧
    (l.foldl splitBy []).Pairwise fun p p' => p * p' = 0 :=
  have ⟨mem, orth, _⟩ := foldl_splitBy_invariant hB hl (l' := []) (fun _ => id) nofun .nil
  ⟨fun p hp => (mem p hp).imp_left (·.mem hB hl), orth⟩

/-- … and of the atoms, if the `q_a` generate `B`. -/
theorem Idems.foldl_splitBy_eq_atoms (gen : ∀ p ∈ B, ObtainedFrom l p) : {p | p ∈ l.foldl splitBy []} = atoms B := by
  obtain ⟨mem, orth⟩ := hB.foldl_splitBy hl
  refine eq_atoms hB (fun p hp => (mem p hp).1) (fun p hp => (mem p hp).2) fun p hp => ?_
  exact (isSumIn_iff hB (fun p hp => (mem p hp).1) orth).2 ((sum_foldl_splitBy hB hl).2 (gen p hp))

end QL.Pair
