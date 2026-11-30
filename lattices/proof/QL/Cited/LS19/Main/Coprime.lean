/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Arith.Primes

/-! # Coprime bases (the task of reference [2] in LS19, Algorithm 16.3 (iv))

A list of positive numbers is refined until its members are pairwise coprime: two members `a`, `b` with the greatest
common divisor `g > 1` are replaced by `a / g`, `g`, `b / g`. Each round divides the product by `g`. -/

public section

namespace QL.LS

/-- Two members of the list, at different places, that are not coprime. -/
@[expose] def clash (l : List ℕ) : Option (ℕ × ℕ) :=
  (l.flatMap fun a => (l.erase a).map fun b => (a, b)).find? fun p => ¬p.1.Coprime p.2

/-- The members `a` and `b` are replaced by `a / g`, `g` and `b / g`; ones are left out. -/
@[expose] def splitPair (l : List ℕ) (a b : ℕ) : List ℕ :=
  [a / a.gcd b, a.gcd b, b / a.gcd b].filter (1 < ·) ++ (l.erase a).erase b

/-- One round of the refinement. -/
@[expose] def refineOnce (l : List ℕ) : List ℕ := (clash l).elim l fun p => splitPair l p.1 p.2

/-- Pairwise coprime numbers above one of which every positive member of `S` is a product. -/
@[expose] def refinedBase (S : List ℕ) : List ℕ := refineOnce^[(S.filter (1 < ·)).prod.size] (S.filter (1 < ·))

variable {S l : List ℕ} {a b s t : ℕ}

/-! ## The refinement -/

private theorem of_clash (h : clash l = some (a, b)) : l.Perm (a :: b :: (l.erase a).erase b) ∧ ¬a.Coprime b := by
  obtain ⟨a', ha, hb⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some h)
  obtain ⟨b', hb', same⟩ := List.mem_map.1 hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  exact ⟨(List.perm_cons_erase ha).trans ((List.perm_cons_erase hb').cons _), by simpa using List.find?_some h⟩

private theorem pairwise_of_erase (h : ∀ a ∈ l, ∀ b ∈ l.erase a, a.Coprime b) : l.Pairwise Nat.Coprime := by
  induction l with
  | nil => exact .nil
  | cons x l ih =>
    refine .cons (by simpa using h x List.mem_cons_self) (ih fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b ?_)
    exact ((List.sublist_cons_self x l).erase a).subset hb

private theorem pairwise_of_clash (h : clash l = none) : l.Pairwise Nat.Coprime :=
  pairwise_of_erase fun a ha b hb => by
    simpa using List.find?_eq_none.1 h (a, b) (List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩)

private theorem prod_filter_one_lt (pos : ∀ x ∈ l, 0 < x) : (l.filter (1 < ·)).prod = l.prod := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have tail := ih fun y hy => pos y (List.mem_cons_of_mem _ hy)
    by_cases hx : 1 < x
    · simp [hx, tail]
    · obtain rfl : x = 1 := by have := pos x List.mem_cons_self; omega
      simpa using tail

/-- The list `l` refines `S`: its members are above one and generate the members of `S`. -/
private structure Refines (l S : List ℕ) : Prop where
  one_lt : ∀ t ∈ l, 1 < t
  closure : ∀ s ∈ S, 0 < s → s ∈ Submonoid.closure {t | t ∈ l}

private theorem refines_filter (S : List ℕ) : Refines (S.filter (1 < ·)) S where
  one_lt t ht := by simpa using (List.mem_filter.1 ht).2
  closure s hs pos := by
    obtain rfl | lt : s = 1 ∨ 1 < s := by omega
    exacts [one_mem _, Submonoid.subset_closure (List.mem_filter.2 ⟨hs, by simpa⟩)]

private theorem Refines.pieces_pos (h : Refines l S) (hc : clash l = some (a, b)) :
    ∀ x ∈ [a / a.gcd b, a.gcd b, b / a.gcd b], 0 < x := by
  have a_pos : 0 < a := (h.one_lt a ((of_clash hc).1.mem_iff.2 (by simp))).le
  have b_pos : 0 < b := (h.one_lt b ((of_clash hc).1.mem_iff.2 (by simp))).le
  have gcd_pos := Nat.gcd_pos_of_pos_left b a_pos
  simp only [List.forall_mem_cons]
  exact ⟨Nat.div_pos (Nat.gcd_le_left b a_pos) gcd_pos, gcd_pos, Nat.div_pos (Nat.gcd_le_right a b_pos) gcd_pos, nofun⟩

private theorem Refines.split (h : Refines l S) (hc : clash l = some (a, b)) : Refines (splitPair l a b) S := by
  have perm := (of_clash hc).1
  have rest {t} (ht : t ∈ (l.erase a).erase b) : t ∈ l := perm.mem_iff.2 (by simp [ht])
  have piece (x) (hx : x ∈ [a / a.gcd b, a.gcd b, b / a.gcd b]) : x ∈ Submonoid.closure {t | t ∈ splitPair l a b} := by
    obtain rfl | lt : x = 1 ∨ 1 < x := by have := h.pieces_pos hc x hx; omega
    exacts [one_mem _, Submonoid.subset_closure (List.mem_append_left _ (List.mem_filter.2 ⟨hx, by simpa⟩))]
  refine ⟨fun t ht => ?_, fun s hs pos => Submonoid.closure_le.2 (fun t ht => ?_) (h.closure s hs pos)⟩
  · obtain ht | ht := List.mem_append.1 ht
    exacts [by simpa using (List.mem_filter.1 ht).2, h.one_lt t (rest ht)]
  · have left := mul_mem (piece (a / a.gcd b) (by simp)) (piece (a.gcd b) (by simp))
    have right := mul_mem (piece (b / a.gcd b) (by simp)) (piece (a.gcd b) (by simp))
    obtain rfl | rfl | ht : t = a ∨ t = b ∨ t ∈ (l.erase a).erase b := by simpa using perm.mem_iff.1 ht
    · rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left t b)] at left
    · rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right a t)] at right
    · exact Submonoid.subset_closure (List.mem_append_right _ ht)

private theorem Refines.two_mul_prod_le (h : Refines l S) (hc : clash l = some (a, b)) :
    2 * (splitPair l a b).prod ≤ l.prod := by
  obtain ⟨perm, not_coprime⟩ := of_clash hc
  have two_le : 2 ≤ a.gcd b := by
    have := h.pieces_pos hc (a.gcd b) (by simp)
    have : a.gcd b ≠ 1 := not_coprime
    omega
  calc 2 * (splitPair l a b).prod ≤ a.gcd b * (splitPair l a b).prod := by gcongr
    _ = a / a.gcd b * a.gcd b * (b / a.gcd b * a.gcd b * ((l.erase a).erase b).prod) := by
        rw [splitPair, List.prod_append, prod_filter_one_lt (h.pieces_pos hc)]
        simp only [List.prod_cons, List.prod_nil]
        ring
    _ = l.prod := by
        rw [Nat.div_mul_cancel (Nat.gcd_dvd_left a b), Nat.div_mul_cancel (Nat.gcd_dvd_right a b), perm.prod_eq,
          List.prod_cons, List.prod_cons]

/-- After `j` rounds the refinement has come to its end, or the product has fallen by the factor `2 ^ j`. -/
private structure Reached (S : List ℕ) (j : ℕ) (l : List ℕ) : Prop where
  refines : Refines l S
  prod_le : l.prod ≤ (S.filter (1 < ·)).prod
  progress : clash l = none ∨ 2 ^ j * l.prod ≤ (S.filter (1 < ·)).prod

private theorem Reached.start (S : List ℕ) : Reached S 0 (S.filter (1 < ·)) :=
  ⟨refines_filter S, le_rfl, .inr (by simp)⟩

private theorem Reached.step {j : ℕ} (h : Reached S j l) : Reached S (j + 1) (refineOnce l) := by
  unfold refineOnce
  rcases hc : clash l with _ | ⟨a, b⟩
  · exact ⟨h.refines, h.prod_le, .inl hc⟩
  have halved := h.refines.two_mul_prod_le hc
  refine ⟨h.refines.split hc, le_trans (by simpa using by omega) h.prod_le, .inr ?_⟩
  calc 2 ^ (j + 1) * (splitPair l a b).prod = 2 ^ j * (2 * (splitPair l a b).prod) := by ring
    _ ≤ 2 ^ j * l.prod := by gcongr
    _ ≤ _ := h.progress.resolve_left (by simp [hc])

private theorem reached (S : List ℕ) (j : ℕ) : Reached S j (refineOnce^[j] (S.filter (1 < ·))) := by
  induction j with
  | zero => exact .start S
  | succ j ih => exact Function.iterate_succ_apply' refineOnce j _ ▸ ih.step

private theorem refines_refinedBase (S : List ℕ) : Refines (refinedBase S) S := (reached S _).refines

private theorem one_lt_of_mem_refinedBase (ht : t ∈ refinedBase S) : 1 < t := (refines_refinedBase S).one_lt t ht

private theorem pairwise_coprime_refinedBase (S : List ℕ) : (refinedBase S).Pairwise Nat.Coprime := by
  refine pairwise_of_clash ((reached S _).progress.resolve_right (not_le.2 ?_))
  have pos : 0 < (refinedBase S).prod := List.prod_pos fun t ht => (one_lt_of_mem_refinedBase ht).le
  exact (Nat.lt_size_self _).trans_le (Nat.le_mul_of_pos_right _ pos)

/-! ## The exponents -/

private theorem padicValNat_mul_of_coprime {m : ℕ} (ht : 1 < t) (hs : 0 < s) (hm : 0 < m) (h : t.Coprime m) :
    padicValNat t (m * s) = padicValNat t s := by
  refine eq_of_forall_le_iff fun k => ?_
  rw [← padicValNat_dvd_iff_le_of_ne_one ht.ne' (by positivity),
    ← padicValNat_dvd_iff_le_of_ne_one ht.ne' hs.ne', (h.pow_left k).dvd_mul_left]

private theorem coprime_of_mem_closure (h : ∀ u ∈ l, t.Coprime u) (hs : s ∈ Submonoid.closure {u | u ∈ l}) :
    t.Coprime s :=
  Submonoid.closure_induction h (Nat.coprime_one_right t) (fun _ _ _ _ => Nat.Coprime.mul_right) hs

private theorem prod_pow_of_closure (one_lt : ∀ t ∈ l, 1 < t) (coprime : l.Pairwise Nat.Coprime) (pos : 0 < s)
    (hs : s ∈ Submonoid.closure {t | t ∈ l}) : (l.map fun t => t ^ padicValNat t s).prod = s := by
  induction l generalizing s with
  | nil => simpa [eq_comm] using hs
  | cons t l ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.1 coprime
    have ht := one_lt t List.mem_cons_self
    have others (u) (hu : u ∈ l) := one_lt u (List.mem_cons_of_mem _ hu)
    obtain ⟨k, s', hs', rfl⟩ : ∃ k, ∃ s' ∈ Submonoid.closure {u | u ∈ l}, t ^ k * s' = s := by
      rw [show {u | u ∈ t :: l} = {t} ∪ {u | u ∈ l} by ext; simp, Submonoid.closure_union] at hs
      obtain ⟨_, hx, s', hs', rfl⟩ := Submonoid.mem_sup.1 hs
      obtain ⟨k, rfl⟩ := Submonoid.mem_closure_singleton.1 hx
      exact ⟨k, s', hs', rfl⟩
    have s'_pos : 0 < s' := Nat.pos_of_mul_pos_left pos
    have first : padicValNat t (t ^ k * s') = k := by
      rw [mul_comm, padicValNat_mul_of_coprime ht (by positivity) s'_pos (coprime_of_mem_closure head hs'),
        padicValNat_base_pow ht]
    have rest : (l.map fun u => u ^ padicValNat u (t ^ k * s')) = l.map fun u => u ^ padicValNat u s' :=
      List.map_congr_left fun u hu => by
        rw [padicValNat_mul_of_coprime (others u hu) s'_pos (by positivity) ((head u hu).symm.pow_right k)]
    rw [List.map_cons, List.prod_cons, first, rest, ih others tail s'_pos hs']

/-- Properties (a) and (b) of LS19, Algorithm 16.3 (iv), with `e(s, t)` the exponent of `t` in `s`. -/
structure IsCoprimeBase (S T : List ℕ) : Prop where
  one_lt : ∀ t ∈ T, 1 < t
  coprime : T.Pairwise Nat.Coprime
  eq_prod : ∀ s ∈ S, s = (T.map fun t => t ^ padicValNat t s).prod

theorem isCoprimeBase_refinedBase (pos : ∀ s ∈ S, 0 < s) : IsCoprimeBase S (refinedBase S) :=
  have h := refines_refinedBase S
  ⟨h.one_lt, pairwise_coprime_refinedBase S, fun s hs =>
    (prod_pow_of_closure h.one_lt (pairwise_coprime_refinedBase S) (pos s hs) (h.closure s hs (pos s hs))).symm⟩

namespace IsCoprimeBase

variable {T : List ℕ} {p : ℕ} (h : IsCoprimeBase S T)
include h

theorem coprime_of_ne {t' : ℕ} (ht : t ∈ T) (ht' : t' ∈ T) (ne : t ≠ t') : t.Coprime t' :=
  have : Std.Symm Nat.Coprime := ⟨fun _ _ => Nat.Coprime.symm⟩
  h.coprime.forall ht ht' ne

theorem coprime_of_eq_zero (hs : s ∈ S) (ht : t ∈ T) (zero : padicValNat t s = 0) : s.Coprime t := by
  rw [h.eq_prod s hs]
  refine Nat.coprime_list_prod_left_iff.2 (List.forall_mem_map.2 fun u hu => ?_)
  obtain rfl | ne := eq_or_ne u t
  · simp [zero]
  · exact (h.coprime_of_ne hu ht ne).pow_left _

/-- A prime divisor of a member of `S` divides a member of the base. -/
theorem exists_dvd (hp : p.Prime) (hs : s ∈ S) (dvd : p ∣ s) : ∃ t ∈ T, p ∣ t ∧ 0 < padicValNat t s := by
  rw [h.eq_prod s hs] at dvd
  obtain ⟨_, hx, dvd⟩ := hp.prime.dvd_prod_iff.1 dvd
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
  exact ⟨t, ht, hp.dvd_of_dvd_pow dvd, Nat.pos_of_ne_zero fun zero => hp.ne_one (by simpa [zero] using dvd)⟩

theorem prime_mem (hp : p.Prime) (mem : p ∈ S) : p ∈ T := by
  obtain ⟨t, ht, -, pos⟩ := h.exists_dvd hp mem dvd_rfl
  have dvd : t ∣ p := (dvd_pow_self t pos.ne').trans pow_padicValNat_dvd
  rwa [← (hp.eq_one_or_self_of_dvd t dvd).resolve_left (h.one_lt t ht).ne']

end IsCoprimeBase

/-! ## Size and time -/

/-- A list of numbers above one has about as many bits as its product. -/
private theorem leafCount_le_size_prod (h : ∀ t ∈ l, 1 < t) {P : ℕ} (le : l.prod ≤ P) :
    leafCount l ≤ P.size * 5 + 1 := by
  refine (Nat.pow_le_pow_iff_right one_lt_two).1 ?_
  calc 2 ^ leafCount l ≤ 2 * l.prod ^ 5 := two_pow_leafCount_le_prod h
    _ ≤ 2 * (2 ^ P.size) ^ 5 := by gcongr; exact le.trans P.lt_size_self.le
    _ = _ := by ring

variable {Γ : Ctx}

private derive_poly clash splitPair refineOnce

@[poly] theorem poly_refinedBase {S : Γ.ι → List ℕ} (hS : Poly Γ S) : Poly Γ fun i => refinedBase (S i) := by
  have rounds : PolyU Γ fun i => ((S i).filter (1 < ·)).prod.size := by poly
  have small : Small Γ (fun _ => List ℕ) fun i l => ∃ j ≤ ((S i).filter (1 < ·)).prod.size, Reached (S i) j l :=
    .of_le (by poly) fun _ _ ⟨_, _, h⟩ => leafCount_le_size_prod h.refines.one_lt h.prod_le
  exact .iterate_inv (fun i => Reached (S i)) rounds (by poly) (fun _ => .start _) (fun _ _ _ _ => Reached.step) small
    (by poly)

end QL.LS
