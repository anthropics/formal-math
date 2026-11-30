/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.HBD17.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import QL.Num.Prime.Count
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-! # The facts on permutation groups

[HBD17] quotes Lemma 4.1 from the classification of the finite simple groups or from Pyber, and derives Lemma 4.3 and
Proposition 4.4 (a) from it. Here 4.4 (a) is proved directly, for `k ≥ testSize n`, and 4.4 (b) with the factor `1/2` in
place of `1/k`; this costs the exponent `6` in the time `2^((lg n)^6)`. -/

public noncomputable section

namespace QL.Bab16

/-! ## Elements of small support

The tools that replace the classification of the finite simple groups in Section 4.1 and in Case 2b of Section 6.2 of
[HBD17]: an element over a product of cycles of many prime lengths has a power of small support, and a commutator of two
elements whose supports meet in few points has a smaller support. -/

section
open Finset Equiv
open scoped commutatorElement

/-- Odd primes with a large product and a small sum. -/
theorem exists_odd_primes (n : ℕ) :
    ∃ P : Finset ℕ, P.Nonempty ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ n ^ 4 < ∏ p ∈ P, p ∧ 2 * ∑ p ∈ P, p ≤ testSize n := by
  obtain ⟨l, hl⟩ : ∃ l, l = Crypto.bitLen n := ⟨_, rfl⟩
  have l1 : 1 ≤ l := hl ▸ Nat.le_add_left 1 _
  obtain ⟨m, hm⟩ : ∃ m, m = 256 * l ^ 2 := ⟨_, rfl⟩
  let Q := (range (2 * m + 1)).filter Nat.Prime
  have many : 4 * l + 1 ≤ #Q := Nat.le_card_primes (by nlinarith)
  obtain ⟨P, hP, cP⟩ :=
    exists_subset_card_eq (s := Q.erase 2) (n := 4 * l) (by have := pred_card_le_card_erase (s := Q) (a := 2); omega)
  have mem (p) (hp : p ∈ P) : p ≠ 2 ∧ p < 2 * m + 1 ∧ p.Prime := by simpa [Q] using hP hp
  refine ⟨P, card_pos.1 (by omega), fun p hp => ⟨(mem p hp).2.2, (mem p hp).1⟩, ?_, ?_⟩
  · calc n ^ 4 < (2 ^ l) ^ 4 := Nat.pow_lt_pow_left (hl ▸ Crypto.lt_two_pow_bitLen n) (by norm_num)
      _ = 2 ^ #P := by rw [← pow_mul, cP, mul_comm]
      _ ≤ _ := pow_card_le_prod _ _ _ fun p hp => (mem p hp).2.2.two_le
  · have := sum_le_card_nsmul P id (2 * m) fun p hp => Nat.lt_succ_iff.1 (mem p hp).2.1
    simp only [id, smul_eq_mul, cP] at this
    rw [testSize, ← hl]; nlinarith

/-- An even permutation with a cycle of each length in `P`. -/
theorem exists_even_dvd_orderOf {T : Type} [Fintype T] [DecidableEq T] {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hT : ∑ p ∈ P, p ≤ Fintype.card T) : ∃ π : Perm T, Perm.sign π = 1 ∧ ∀ p ∈ P, p ∣ orderOf π := by
  obtain ⟨π, hπ⟩ := (Perm.exists_with_cycleType_iff T (m := P.val)).2
    ⟨by simpa using hT, fun p hp => (hP p hp).1.two_le⟩
  refine ⟨π, ?_, fun p hp => Perm.dvd_of_mem_cycleType (hπ ▸ hp)⟩
  rw [Perm.sign_of_cycleType', hπ]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
  rw [((hP p hp).1.odd_of_ne_two (hP p hp).2).neg_one_pow, neg_neg]

variable {H U : Type} [Group H] [MulAction H U]

open Classical in
/-- The points of `D` that `g` moves. -/
@[expose] noncomputable def moved (g : H) (D : Finset U) : Finset U := D.filter fun a => g • a ≠ a

theorem mem_moved {g : H} {D : Finset U} {a : U} : a ∈ moved g D ↔ a ∈ D ∧ g • a ≠ a := by
  simp [moved]

theorem moved_subset (g : H) (D : Finset U) : moved g D ⊆ D := fun _ h => (mem_moved.1 h).1

theorem smul_mem_moved_conj {K : Subgroup H} {D : Finset U} (hD : Keeps K D) {u : H} (hu : u ∈ K) (g : H) {a : U} :
    u • a ∈ moved (u * g * u⁻¹) D ↔ a ∈ moved g D := by
  simp [mem_moved, hD.smul_mem_iff hu, mul_smul]

theorem card_moved_conj {K : Subgroup H} {D : Finset U} (hD : Keeps K D) {u : H} (hu : u ∈ K) (g : H) :
    #(moved (u * g * u⁻¹) D) = #(moved g D) := by
  refine (card_bij (fun a _ => u • a) (fun a h => (smul_mem_moved_conj hD hu g).2 h) (fun a _ b _ h => by simpa using h)
    fun b hb => ⟨u⁻¹ • b, (smul_mem_moved_conj hD hu g).1 (by simpa using hb), by simp⟩).symm

/-- Some power of `g`, with an exponent prime to a member of `P`, moves at most a quarter of `D`. -/
theorem exists_pow_card_moved_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (big : n ^ 4 < ∏ p ∈ P, p)
    (ne : P.Nonempty) {g : H} {D : Finset U} (hD : ∀ a ∈ D, g • a ∈ D) (hn : #D ≤ n) :
    ∃ p ∈ P, ∃ e, ¬p ∣ e ∧ 4 * #(moved (g ^ e) D) ≤ #D := by
  have permutes : Set.BijOn (MulAction.toPermHom H U g) D D :=
    (D.finite_toSet.injOn_iff_bijOn_of_mapsTo hD).1 (MulAction.injective g).injOn
  have per (a) (ha : a ∈ D) : 0 < MulAction.period g a ∧ MulAction.period g a ≤ n := by
    have inside : MulAction.orbit (Subgroup.zpowers g) a ⊆ D := by
      rintro _ ⟨⟨_, k, rfl⟩, rfl⟩
      exact (map_zpow (MulAction.toPermHom H U) g k ▸ permutes.perm_zpow k).mapsTo ha
    have := (D.finite_toSet.subset inside).fintype
    rw [MulAction.period_eq_minimalPeriod, MulAction.minimalPeriod_eq_card]
    exact ⟨Fintype.card_pos_iff.2 ⟨⟨a, MulAction.mem_orbit_self a⟩⟩,
      ((Set.card_le_card inside).trans_eq (Fintype.card_coe D)).trans hn⟩
  obtain ⟨p, hp, small⟩ : ∃ p ∈ P, 4 * #(D.filter fun a => p ∣ MulAction.period g a) ≤ #D := by
    rcases D.eq_empty_or_nonempty with rfl | hne
    · exact ⟨_, ne.choose_spec, by simp⟩
    by_contra! h
    have : (∏ p ∈ P, p) ^ #D ≤ (n ^ 4) ^ #D :=
      calc (∏ p ∈ P, p) ^ #D = ∏ p ∈ P, p ^ #D := (prod_pow ..).symm
        _ ≤ ∏ p ∈ P, (∏ a ∈ D, if p ∣ MulAction.period g a then p else 1) ^ 4 := prod_le_prod fun p hp => by
          rw [← prod_filter, prod_const, ← pow_mul]
          exact Nat.pow_le_pow_right (hP p hp).pos (by have := h p hp; omega)
        _ = (∏ a ∈ D, ∏ p ∈ P, if p ∣ MulAction.period g a then p else 1) ^ 4 := by rw [prod_pow, prod_comm]
        _ ≤ (n ^ #D) ^ 4 := Nat.pow_le_pow_left (prod_le_pow_card _ _ _ fun a ha => by
          rw [← prod_filter]
          exact (Nat.le_of_dvd (per a ha).1 (prod_primes_dvd _ (fun p hp => (hP p (mem_filter.1 hp).1).prime)
            fun p hp => (mem_filter.1 hp).2)).trans (per a ha).2) _
        _ = _ := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact absurd this (not_le.2 (Nat.pow_lt_pow_left big (card_pos.2 hne).ne'))
  refine ⟨p, hp, ∏ a ∈ D with ¬p ∣ MulAction.period g a, MulAction.period g a, fun h => ?_,
    le_trans (Nat.mul_le_mul_left _ (card_le_card fun a ha => ?_)) small⟩
  · obtain ⟨a, ha, h⟩ := ((hP p hp).prime.dvd_finsetProd_iff _).1 h
    exact (mem_filter.1 ha).2 h
  · obtain ⟨ha, mv⟩ := mem_moved.1 ha
    refine mem_filter.2 ⟨ha, by_contra fun h => mv (MulAction.pow_smul_eq_iff_period_dvd.2 ?_)⟩
    exact dvd_prod_of_mem _ (mem_filter.2 ⟨ha, h⟩)

/-- An even permutation `π` of `T` such that every `g` has a power `g ^ e` of small support with `π ^ e ≠ 1`. -/
theorem exists_even_pow_card_moved_le {T : Type} [Fintype T] [DecidableEq T] {n : ℕ}
    (hT : testSize n ≤ 2 * Fintype.card T) :
    ∃ π : Perm T, Perm.sign π = 1 ∧ ∀ (g : H) (D : Finset U), (∀ a ∈ D, g • a ∈ D) → #D ≤ n →
      ∃ e, π ^ e ≠ 1 ∧ 4 * #(moved (g ^ e) D) ≤ #D := by
  obtain ⟨P, ne, hP, big, sum⟩ := exists_odd_primes n
  obtain ⟨π, sign, dvd⟩ := exists_even_dvd_orderOf (T := T) hP (by omega)
  refine ⟨π, sign, fun g D hD hn => ?_⟩
  obtain ⟨p, hp, e, nd, h⟩ := exists_pow_card_moved_le (fun p hp => (hP p hp).1) big ne hD hn
  exact ⟨e, fun h => nd ((dvd p hp).trans (orderOf_dvd_of_pow_eq_one h)), h⟩

/-- The support of a commutator. -/
theorem card_moved_commutator_le [DecidableEq U] (g h : H) {D : Finset U} (hg : ∀ a ∈ D, g⁻¹ • a ∈ D)
    (hh : ∀ a ∈ D, h⁻¹ • a ∈ D) : #(moved ⁅g, h⁆ D) ≤ 3 * #(moved g D ∩ moved h D) := by
  set S := moved g D ∩ moved h D
  have : moved ⁅g, h⁆ D ⊆ S ∪ S.image (g • ·) ∪ S.image (h • ·) := fun a ha => by
    obtain ⟨ha, mv⟩ := mem_moved.1 ha
    by_contra hn
    simp only [mem_union, mem_image, not_or, not_exists, not_and] at hn
    have h₀ := hn.1.1
    have h₁ := fun x => hn.1.2 (g⁻¹ • a) x (by simp)
    have h₂ := fun x => hn.2 (h⁻¹ • a) x (by simp)
    simp only [S, mem_inter, mem_moved, ha, hg a ha, hh a ha, true_and, smul_inv_smul, not_and, ne_eq, not_not,
      imp_false] at h₀ h₁ h₂
    apply mv
    rw [commutatorElement_def, mul_smul, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul, smul_eq_iff_eq_inv_smul]
    have inv (k : H) (x : U) (e : k • x = x) : k⁻¹ • x = x := by rw [inv_smul_eq_iff, e]
    by_cases eg : g • a = a
    · by_cases eh : h • a = a
      · simp [inv _ _ eg, inv _ _ eh]
      · rw [inv _ _ eg]
        by_contra ne
        exact eh (by nth_rw 1 [h₂ fun e => ne (inv _ _ e)]; simp)
    · have eh := h₀ eg
      rw [inv _ _ eh, inv _ _ (h₁ fun e => eg (by nth_rw 1 [e]; simp))]
  have := (card_le_card this).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) card_image_le))
  omega

/-- The elements of a transitive group that send `a` to `b`. -/
theorem card_smul_eq_mul {N : Subgroup H} [Fintype N] [DecidableEq U] {D : Finset U} (hD : Keeps N D)
    (trans : ∀ a ∈ D, ∀ b ∈ D, ∃ v ∈ N, v • a = b) {a b : U} (ha : a ∈ D) (hb : b ∈ D) :
    #(univ.filter fun v : N => (v : H) • a = b) * #D = Fintype.card N := by
  have same (c) (hc : c ∈ D) :
      #(univ.filter fun v : N => (v : H) • a = c) = #(univ.filter fun v : N => (v : H) • a = b) := by
    obtain ⟨w, hw, e⟩ := trans c hc b hb
    refine card_bij (fun v _ => ⟨w, hw⟩ * v) (fun v hv => ?_) (fun _ _ _ _ h => by simpa using h)
      fun v hv => ⟨(⟨w, hw⟩ : N)⁻¹ * v, ?_, by simp⟩
    · simp_all [mul_smul]
    · simp_all [mul_smul, inv_smul_eq_iff]
  rw [← card_univ, card_eq_sum_card_fiberwise (s := univ) (f := fun v : N => (v : H) • a) (t := D) fun v _ =>
    hD v v.2 a ha, sum_congr rfl same, sum_const, smul_eq_mul, mul_comm]

/-- Averaging over a transitive group. -/
theorem exists_card_smul_mem_le [Finite H] [DecidableEq U] {N : Subgroup H} {D S S' : Finset U} (hD : Keeps N D)
    (trans : ∀ a ∈ D, ∀ b ∈ D, ∃ v ∈ N, v • a = b) (hS : S ⊆ D) (hS' : S' ⊆ D) :
    ∃ v ∈ N, #(S'.filter fun a => v • a ∈ S) * #D ≤ #S * #S' := by
  classical
  have := Fintype.ofFinite N
  by_contra! h
  have lt : ∑ _v : N, #S * #S' < ∑ v : N, #(S'.filter fun a => (v : H) • a ∈ S) * #D :=
    sum_lt_sum_of_nonempty univ_nonempty fun v _ => h v v.2
  have : ∑ v : N, #(S'.filter fun a => (v : H) • a ∈ S) * #D = ∑ a ∈ S', ∑ b ∈ S, Fintype.card N := by
    have e := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := S')
      (r := fun (v : N) a => (v : H) • a ∈ S)
    simp only [bipartiteAbove, bipartiteBelow] at e
    rw [← sum_mul, e, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [card_eq_sum_card_fiberwise (f := fun v : N => (v : H) • a) (t := S) fun v hv => by simpa using hv, sum_mul]
    refine sum_congr rfl fun b hb => (congrArg (#· * #D) ?_).trans (card_smul_eq_mul hD trans (hS' ha) (hS hb))
    ext v; simp +contextual [hb]
  simp [this] at lt
  nlinarith

/-- Averaging, for the supports of `g` and of the conjugates of `h`. -/
theorem exists_card_moved_inter_le [Finite H] [DecidableEq U] {N : Subgroup H} {D : Finset U} (hD : Keeps N D)
    (trans : ∀ a ∈ D, ∀ b ∈ D, ∃ v ∈ N, v • a = b) (g h : H) :
    ∃ v ∈ N, #(moved g D ∩ moved (v * h * v⁻¹) D) * #D ≤ #(moved g D) * #(moved h D) := by
  obtain ⟨v, hv, le⟩ := exists_card_smul_mem_le hD trans (moved_subset g D) (moved_subset h D)
  refine ⟨v, hv, le_trans (Nat.mul_le_mul_right _ (le_of_eq (Eq.symm ?_))) le⟩
  refine card_bij (fun a _ => v • a) (fun a ha => ?_) (fun a _ b _ h => by simpa using h) fun b hb =>
    ⟨v⁻¹ • b, ?_, by simp⟩
  · exact mem_inter.2 ⟨(mem_filter.1 ha).2, (smul_mem_moved_conj hD hv h).2 (mem_filter.1 ha).1⟩
  · exact mem_filter.2 ⟨(smul_mem_moved_conj hD hv h).1 (by simpa using (mem_inter.1 hb).2), by
      simpa using (mem_inter.1 hb).1⟩

/-! ## Stabilizers of unaffected points, for a homomorphism onto a simple group (Section 4.1) -/

variable {G Ω S : Type} [Group G] [Group S] [MulAction G Ω]

/-- In a nonabelian simple group, an element other than `1` does not commute with all its conjugates. -/
private theorem exists_commutator_conj_ne_one [IsSimpleGroup S] (perfect : commutator S = ⊤) {x : S} (hx : x ≠ 1) :
    ∃ y, ⁅x, y * x * y⁻¹⁆ ≠ 1 := by
  by_contra! h
  have top : Subgroup.normalClosure {x} = ⊤ :=
    (Subgroup.normalClosure_normal.eq_bot_or_eq_top).resolve_left fun e =>
      hx (Subgroup.mem_bot.1 (e ▸ Subgroup.subset_normalClosure rfl))
  have le : Subgroup.normalClosure {x} ≤ Subgroup.centralizer {x} := (Subgroup.closure_le _).2 fun z hz => by
    obtain ⟨_, rfl, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨y, rfl⟩ := isConj_iff.1 hc
    exact Subgroup.mem_centralizer_singleton_iff.2 (commutatorElement_eq_one_iff_mul_comm.1 (h y)).symm
  have mem : x ∈ Subgroup.center S := Subgroup.mem_center_iff.2 fun z =>
    Subgroup.mem_centralizer_singleton_iff.1 (le (top ▸ Subgroup.mem_top z))
  have := (Subgroup.Normal.eq_bot_or_eq_top (H := Subgroup.center S) inferInstance).resolve_left fun e =>
    hx (Subgroup.mem_bot.1 (e ▸ mem))
  exact bot_ne_top (((commutator_eq_bot_iff_center_eq_top S).2 this).symm.trans perfect)

/-- If the kernel is transitive on `D`, an element outside the kernel with the least support on `D` fixes `D`. -/
private theorem exists_moved_eq_empty [Finite G] [IsSimpleGroup S] (perfect : commutator S = ⊤) {φ : G →* S}
    (onto : Function.Surjective φ) {D : Finset Ω} (hD : Keeps (⊤ : Subgroup G) D)
    (trans : ∀ a ∈ D, ∀ b ∈ D, ∃ v ∈ φ.ker, v • a = b) (small : ∃ g, φ g ≠ 1 ∧ 4 * #(moved g D) ≤ #D) :
    ∃ h, φ h ≠ 1 ∧ moved h D = ∅ := by
  classical
  obtain ⟨g, hg, small⟩ := small
  obtain ⟨h, hh, least⟩ := (InvImage.wf (fun h : G => #(moved h D)) wellFounded_lt).has_min {h | φ h ≠ 1} ⟨g, hg⟩
  obtain ⟨y, hy⟩ := exists_commutator_conj_ne_one perfect hh
  obtain ⟨u, rfl⟩ := onto y
  obtain ⟨v, hv, le⟩ := exists_card_moved_inter_le (N := φ.ker) (fun g _ => hD g trivial) trans h (u * h * u⁻¹)
  have c := card_moved_commutator_le h (v * (u * h * u⁻¹) * v⁻¹) (hD _ trivial) (hD _ trivial)
  have l₁ : ¬#(moved ⁅h, v * (u * h * u⁻¹) * v⁻¹⁆ D) < #(moved h D) := least _ (by
    simpa [map_commutatorElement, φ.mem_ker.1 hv] using hy)
  have l₂ : ¬#(moved g D) < #(moved h D) := least g hg
  rw [card_moved_conj hD trivial] at le
  refine ⟨h, hh, card_eq_zero.1 (by_contra fun ne => ?_)⟩
  have := card_le_card (moved_subset h D)
  generalize #(moved h D ∩ moved (v * (u * h * u⁻¹) * v⁻¹) D) = i, #(moved h D) = s at *
  have h₁ : s * #D ≤ 3 * i * #D := Nat.mul_le_mul_right _ (by omega)
  have h₂ : s * (4 * s) ≤ s * #D := Nat.mul_le_mul_left _ (by omega)
  have : 0 < s * s := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- If the stabilizer of each point of `Z` maps onto `S`, so does the pointwise stabilizer of `Z`. -/
theorem exists_map_eq_of_unaffected [Finite G] [IsSimpleGroup S] (perfect : commutator S = ⊤) {φ : G →* S}
    (onto : Function.Surjective φ) {Z : Finset Ω} (hZ : Keeps (⊤ : Subgroup G) Z)
    (un : ∀ ω ∈ Z, ∀ y, ∃ g, φ g = y ∧ g • ω = ω)
    (small : ∀ D ⊆ Z, Keeps (⊤ : Subgroup G) D → ∃ g, φ g ≠ 1 ∧ 4 * #(moved g D) ≤ #D) (y : S) :
    ∃ g, φ g = y ∧ ∀ ω ∈ Z, g • ω = ω := by
  classical
  have one (ω) (hω : ω ∈ Z) : ∃ N : Subgroup G, N.Normal ∧ N.map φ = ⊤ ∧ ∀ g ∈ N, g • ω = ω := by
    have hD : Keeps (⊤ : Subgroup G) (orbitIn (⊤ : Subgroup G) Z ω) := keeps_orbitIn hZ
    obtain ⟨h, hh, e⟩ := exists_moved_eq_empty perfect onto hD (fun a ha b hb => by
      obtain ⟨ha, u, -, rfl⟩ := mem_orbitIn.1 ha
      obtain ⟨-, w, -, rfl⟩ := mem_orbitIn.1 hb
      obtain ⟨g, hg, fix⟩ := un _ ha (φ (w * u⁻¹))⁻¹
      exact ⟨w * u⁻¹ * g, by rw [MonoidHom.mem_ker, map_mul, hg, mul_inv_cancel], by
        rw [mul_smul, fix]; simp [mul_smul]⟩)
      (small _ orbitIn_subset hD)
    have normal : (fixer (⊤ : Subgroup G) (orbitIn (⊤ : Subgroup G) Z ω)).Normal :=
      ⟨fun n hn g => mem_fixer.2 ⟨trivial, fun a ha => by
      rw [mul_smul, mul_smul, (mem_fixer.1 hn).2 _ (hD _ trivial a ha), smul_inv_smul]⟩⟩
    refine ⟨_, normal, (normal.map φ onto).eq_bot_or_eq_top.resolve_left fun bot => hh ?_,
      fun g hg => (mem_fixer.1 hg).2 ω (self_mem_orbitIn hω)⟩
    refine Subgroup.mem_bot.1
      (bot ▸ Subgroup.mem_map_of_mem φ (mem_fixer.2 ⟨trivial, fun a ha => by_contra fun ne => ?_⟩))
    exact notMem_empty a (e ▸ mem_moved.2 ⟨ha, ne⟩)
  have all (s : Finset Ω) (hs : s ⊆ Z) : ∃ N : Subgroup G, N.Normal ∧ N.map φ = ⊤ ∧ ∀ g ∈ N, ∀ ω ∈ s, g • ω = ω := by
    induction s using Finset.induction_on with
    | empty => exact ⟨⊤, inferInstance, Subgroup.map_top_of_surjective φ onto, by simp⟩
    | insert ω s _ ih =>
      obtain ⟨N, _, hN, fix⟩ := ih ((subset_insert ..).trans hs)
      obtain ⟨N', _, hN', fix'⟩ := one ω (hs (mem_insert_self ..))
      refine ⟨⁅N, N'⁆, inferInstance, by rw [Subgroup.map_commutator, hN, hN']; exact perfect, fun g hg => ?_⟩
      have := Subgroup.commutator_le_inf N N' hg
      exact (forall_mem_insert ..).2 ⟨fix' g this.2, fix g this.1⟩
  obtain ⟨N, -, hN, fix⟩ := all Z Subset.rfl
  obtain ⟨g, hg, rfl⟩ : y ∈ N.map φ := hN ▸ Subgroup.mem_top y
  exact ⟨g, rfl, fix g hg⟩

end

/-! ## Alternating quotients and the degree of transitivity ([HBD17], Section 4.1 and Case 2b of Section 6.2)

Without the classification of the finite simple groups, for `k ≥ testSize n`. -/

open Finset Equiv MulAction
open scoped commutatorElement

section
variable {T : Type} [Fintype T] [DecidableEq T] {G : Subgroup (Perm T)}

private theorem moved_univ (g : Perm T) : moved g (univ : Finset T) = g.support := by
  ext; simp [mem_moved]

omit [DecidableEq T] in
/-- Any permutation agrees on any `k` points with a member of a `k`-fold transitive group. -/
private theorem exists_agree {k : ℕ} (h : IsMultiplyPretransitive G T k) (hk : k ≤ Fintype.card T) (π : Perm T)
    (s : Finset T) (card : #s ≤ k) : ∃ g ∈ G, ∀ a ∈ s, g a = π a := by
  have := isMultiplyPretransitive_of_le (G := G) card (hk.trans_eq Nat.card_eq_fintype_card.symm)
  let e : Fin #s ↪ T := s.equivFin.symm.toEmbedding.trans (.subtype _)
  obtain ⟨g, hg⟩ := exists_smul_eq G e (π • e)
  exact ⟨g, g.2, fun a ha => by simpa [e, Subgroup.smul_def] using congr($hg (s.equivFin ⟨a, ha⟩))⟩

/-- Bochert's argument: a conjugate of `h` that does not commute with `h` and whose support meets that of `h` little. -/
private theorem exists_conj (three : IsMultiplyPretransitive G T 3) {h : Perm T} (hG : h ∈ G) (ne : h ≠ 1)
    (hs : #h.support < Fintype.card T) :
    ∃ h' ∈ G, ⁅h, h'⁆ ≠ 1 ∧ (#(h.support ∩ h'.support) - 1) * (Fintype.card T - 2) ≤ #h.support * #h.support := by
  have h₃ := exists_agree three ((Perm.two_le_card_support_of_ne_one ne).trans_lt hs)
  obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 (mt Perm.support_eq_empty_iff.1 ne)
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card (t := univ) hs
  have ac : a ≠ c := fun e => hc (e ▸ ha)
  have ab : h a ≠ a := Perm.mem_support.1 ha
  obtain ⟨u, uG, hu⟩ := h₃ (swap (h a) c) {a, h a} (card_le_two.trans (by omega))
  have ua : u a = a := by rw [hu a (by simp), swap_apply_of_ne_of_ne ab.symm ac]
  have ub : u (h a) = c := by rw [hu (h a) (by simp), swap_apply_left]
  have keeps : Keeps (fixer G ({a, c} : Finset T)) {a, c}ᶜ := keeps_univ.sdiff keeps_fixer
  obtain ⟨v, hv, le⟩ := exists_card_moved_inter_le keeps (fun x hx y hy => by
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at hx hy
    obtain ⟨g, gG, hg⟩ := h₃ (swap x y) {x, a, c} card_le_three
    refine ⟨g, mem_fixer.2 ⟨gG, ?_⟩, by simp [hg]⟩
    simp [hg, swap_apply_of_ne_of_ne, Ne.symm hx.1, Ne.symm hx.2, Ne.symm hy.1, Ne.symm hy.2]) h (u * h * u⁻¹)
  obtain ⟨vG, hv⟩ := mem_fixer.1 hv
  have va : v a = a := hv a (by simp)
  have vc : v c = c := hv c (by simp)
  set h' := v * (u * h * u⁻¹) * v⁻¹ with def'
  have ha' : h' a = c := by
    simp [def', (symm_apply_eq v).2 va.symm, (symm_apply_eq u).2 ua.symm, ub, vc]
  refine ⟨h', G.mul_mem (G.mul_mem vG (G.mul_mem (G.mul_mem uG hG) (G.inv_mem uG))) (G.inv_mem vG), fun e => ab ?_, ?_⟩
  · have := congrArg (· a) (commutatorElement_eq_one_iff_mul_comm.1 e)
    simp only [Perm.coe_mul, Function.comp_apply, ha', Perm.notMem_support.1 hc] at this
    exact h'.injective (this.symm.trans ha'.symm)
  · have sub : ∀ (g : Perm T) D, #(moved g D) ≤ #g.support := fun g D =>
      card_le_card fun x hx => Perm.mem_support.2 (mem_moved.1 hx).2
    refine le_trans (Nat.mul_le_mul ?_ ?_)
      (le.trans (Nat.mul_le_mul (sub _ _) ((sub _ _).trans Perm.card_support_conj.le)))
    · refine Nat.sub_le_of_le_add ((card_le_card fun x hx => ?_).trans (card_insert_le a _))
      have : x ≠ c := fun e => hc (e ▸ (mem_inter.1 hx).1)
      simp only [mem_inter, Perm.mem_support] at hx
      by_cases e : x = a <;> simp [mem_moved, e, this, hx]
    · rw [card_compl, card_pair ac]

/-- A threefold transitive group on many points with an element that moves at most a quarter of them is a giant. -/
private theorem alternating_le_of_support (h₃ : IsMultiplyPretransitive G T 3) (big : 200 ≤ Fintype.card T)
    {g : Perm T} (gG : g ∈ G) (ne : g ≠ 1) (small : 4 * #g.support ≤ Fintype.card T) : alternatingGroup T ≤ G := by
  classical
  obtain ⟨h, hh, least⟩ := exists_min_image (univ.filter fun h => h ∈ G ∧ h ≠ 1) (fun h => #h.support) ⟨g, by simp [*]⟩
  simp only [mem_filter, mem_univ, true_and, and_imp] at hh least
  have hg := least g gG ne
  obtain ⟨h', hG, ne', le⟩ := exists_conj h₃ hh.1 hh.2 (by omega)
  have cG : ⁅h, h'⁆ ∈ G := G.mul_mem (G.mul_mem (G.mul_mem hh.1 hG) (G.inv_mem hh.1)) (G.inv_mem hG)
  have comm := card_moved_commutator_le h h' (D := (univ : Finset T)) (by simp) (by simp)
  simp only [moved_univ] at comm
  have lo := (least _ cG ne').trans comm
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card T = m + 2 := ⟨Fintype.card T - 2, by omega⟩
  have one : #(h.support ∩ h'.support) ≤ 1 := by
    by_contra! two
    obtain ⟨x, hx⟩ : ∃ x, #(h.support ∩ h'.support) = x + 1 := ⟨_, (Nat.sub_add_cancel two.le).symm⟩
    rw [hx, hm, Nat.add_sub_cancel, Nat.add_sub_cancel] at le
    have : 4 * (x * m) ≤ (m + 2) * (3 * (x + 1)) := by
      calc _ ≤ 4 * #h.support * #h.support := by rw [mul_assoc]; omega
        _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
    have : x ≤ 3 := by nlinarith
    have : #h.support * #h.support ≤ 12 * 12 := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  refine Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem (isPreprimitive_of_is_two_pretransitive
    (isMultiplyPretransitive_of_le (n := 3) (by omega) (by simp; omega))) (card_support_eq_three_iff.1 ?_) cG
  have two : #⁅h, h'⁆.support ≠ 2 := fun e => by
    have := (Perm.card_support_eq_two.1 e).sign_eq
    simp [commutatorElement_def, mul_comm, mul_left_comm] at this
  have := Perm.two_le_card_support_of_ne_one ne'
  omega

/-- A `testSize n`-fold transitive group on at least `testSize n` and at most `n` points is a giant. -/
private theorem alternating_le_of_card {n : ℕ} (trans : IsMultiplyPretransitive G T (testSize n))
    (hn : Fintype.card T ≤ n) (hk : testSize n ≤ Fintype.card T) : alternatingGroup T ≤ G := by
  have big := le_testSize n
  obtain ⟨s, -, card⟩ := exists_subset_card_eq (s := (univ : Finset T)) hk
  obtain ⟨π, -, hπ⟩ := exists_even_pow_card_moved_le (H := Perm T) (U := T) (T := s) (n := n) (by simp; omega)
  obtain ⟨g, gG, hg⟩ := exists_agree trans hk (Perm.ofSubtype π) s card.le
  obtain ⟨e, ne, small⟩ := hπ g univ (by simp) hn
  have pow (e) (a : s) : (g ^ e) a = (π ^ e) a := by
    induction e with
    | zero => rfl
    | succ e ih => rw [pow_succ', pow_succ', Perm.mul_apply, ih, hg _ (Subtype.prop _), Perm.ofSubtype_apply_coe]; rfl
  rw [moved_univ] at small
  exact alternating_le_of_support (isMultiplyPretransitive_of_le (n := testSize n) (by omega) (by simpa)) (by omega)
    (G.pow_mem gG e)
    (fun h => ne (Perm.ext fun a => Subtype.ext (by rw [← pow, h]; rfl))) small

end

section
variable {H U : Type} [Group H] [MulAction H U] [DecidableEq U] {P : Subgroup H} {Φ : Finset U}
  (trans : ∀ a ∈ Φ, orbitIn P Φ a = Φ)
include trans

/-- If the stabilizers of fewer points are doubly transitive on the other points, that of `a` is transitive. -/
theorem transitive_fixer {a : Finset U} (aΦ : a ⊆ Φ)
    (two : ∀ b ⊆ Φ, #b < #a → ∀ p ∈ (Φ \ b).offDiag, orbitIn (fixer P b) (Φ \ b).offDiag p = (Φ \ b).offDiag) :
    ∀ u ∈ Φ \ a, orbitIn (fixer P a) (Φ \ a) u = Φ \ a := by
  induction a using Finset.induction with
  | empty => simpa [fixer] using trans
  | insert x a xa =>
    intro u hu
    rw [insert_subset_iff] at aΦ
    refine orbitIn_subset.antisymm fun v hv => ?_
    have mem : ∀ w ∈ Φ \ insert x a, (x, w) ∈ (Φ \ a).offDiag := by
      simp +contextual [aΦ.1, xa, eq_comm]
    have := mem v hv
    rw [← two a aΦ.2 (card_lt_card (ssubset_insert xa)) _ (mem u hu)] at this
    obtain ⟨-, g, hg, e⟩ := mem_orbitIn.1 this
    rw [mem_fixer] at hg
    refine mem_orbitIn.2 ⟨hv, g, mem_fixer.2 ⟨hg.1, ?_⟩, congrArg Prod.snd e⟩
    exact forall_mem_insert _ _ _ |>.2 ⟨congrArg Prod.fst e, hg.2⟩

omit trans in
/-- If the pointwise stabilizers of fewer than `k` points are transitive on the other points, the group is `k`-fold
transitive. -/
private theorem isMultiplyPretransitive_of_fixers {k : ℕ} (hΦ : Keeps P Φ)
    (fixers : ∀ a ⊆ Φ, #a < k → ∀ u ∈ Φ \ a, orbitIn (fixer P a) (Φ \ a) u = Φ \ a) :
    IsMultiplyPretransitive (induced P Φ) Φ k := by
  suffices agree : ∀ (π : Perm Φ) (s : Finset Φ), #s ≤ k → ∃ g ∈ induced P Φ, ∀ a ∈ s, g a = π a by
    refine ⟨fun x y => ?_⟩
    obtain ⟨π, rfl⟩ := (Perm.isMultiplyPretransitive Φ k).exists_smul_eq x y
    obtain ⟨g, hg, e⟩ := agree π (univ.map x) (by simp)
    exact ⟨⟨g, hg⟩, Function.Embedding.ext fun i => e _ (by simp)⟩
  intro π s
  induction s using Finset.induction with
  | empty => exact fun _ => ⟨1, one_mem _, by simp⟩
  | insert x s new ih =>
    intro card
    rw [card_insert_of_notMem new] at card
    obtain ⟨_, ⟨g, hg, over⟩, agree⟩ := ih (by omega)
    let a := s.image fun z => (π z : U)
    have outside {ρ : Perm Φ} (h : ∀ z ∈ s, ρ z = π z) : (ρ x : U) ∈ Φ \ a := mem_sdiff.2 ⟨(ρ x).2, fun mem => by
      obtain ⟨z, hz, e⟩ := mem_image.1 mem
      exact new (ρ.injective (Subtype.ext (h z hz ▸ e)) ▸ hz)⟩
    obtain ⟨-, f, hf, e⟩ := mem_orbitIn.1 ((fixers a (image_subset_iff.2 fun z _ => (π z).2)
      (card_image_le.trans_lt card) _ (outside agree)).ge (outside fun _ _ => rfl))
    obtain ⟨mem, fixes⟩ := mem_fixer.1 hf
    have over' := hΦ.over ⟨f, mem⟩
    refine ⟨_, ⟨_, mul_mem mem hg, over'.mul over⟩, forall_mem_insert .. |>.2 ⟨?new, fun z hz => ?old⟩⟩
    case new => exact Subtype.ext ((over' _).symm.trans e)
    case old => exact Subtype.ext ((over' _).symm.trans (by rw [agree z hz, fixes _ (mem_image_of_mem _ hz)]))

/-- A transitive group that is not a giant has a pointwise stabilizer of fewer than `testSize n` points that is not
doubly transitive on the other points. -/
theorem exists_fixer_not_two_transitive {n : ℕ} (hΦ : Keeps P Φ) (hn : #Φ ≤ n) (hk : testSize n + 2 ≤ #Φ)
    (not : ¬Giant P Φ) : ∃ a ⊆ Φ, #a < testSize n ∧
      ∃ p ∈ (Φ \ a).offDiag, orbitIn (fixer P a) (Φ \ a).offDiag p ≠ (Φ \ a).offDiag := by
  by_contra! two
  exact not (alternating_le_of_card (isMultiplyPretransitive_of_fixers hΦ fun a aΦ few =>
    transitive_fixer trans aΦ fun b bΦ lt => two b bΦ (lt.trans few)) (by simpa) (by simpa using by omega))

end

/-! ## Affected and unaffected points -/

variable {Ω U : Type} [Fintype Ω] [MulAction (Perm Ω) U] [DecidableEq U]

/-- [HBD17, Proposition 4.4 (a)], for `k ≥ testSize n`: the pointwise stabilizer of an invariant set of unaffected
points still acts on `T` as a giant. -/
theorem giant_fixer {A : Subgroup (Perm Ω)} {T : Finset U} {Z : Finset Ω} (hT : Keeps A T)
    (hk : testSize (Fintype.card Ω) ≤ #T) (hA : Giant A T) (hZ : Keeps A Z) (un : ∀ ω ∈ Z, Giant (fixer A {ω}) T) :
    Giant (fixer A Z) T := by
  let φ := hT.hom.subgroupComap (alternatingGroup T)
  have lift (K : Subgroup (Perm Ω)) (le : K ≤ A) (hK : Giant K T) (y : alternatingGroup T) :
      ∃ g, φ g = y ∧ g.1.1 ∈ K := by
    obtain ⟨g, hg, e⟩ := hK y.2
    have : hT.hom ⟨g, le hg⟩ = y := Perm.ext fun a => Subtype.ext (e a)
    exact ⟨⟨⟨g, le hg⟩, Subgroup.mem_comap.2 (this ▸ y.2)⟩, Subtype.ext this, hg⟩
  have five : 5 ≤ Nat.card T := by simpa using le_trans (by omega) ((le_testSize _).trans hk)
  have := alternatingGroup.isSimpleGroup five
  obtain ⟨π, sign, hπ⟩ := exists_even_pow_card_moved_le (H := (alternatingGroup T).comap hT.hom) (U := Ω) (T := T)
    (n := Fintype.card Ω) (by rw [Fintype.card_coe]; omega)
  intro σ hσ
  obtain ⟨g, e, fix⟩ := exists_map_eq_of_unaffected (φ := φ) (Z := Z) (commutator_alternatingGroup_eq_top five)
    (fun y => (lift A le_rfl hA y).imp fun _ h => h.1) (fun g _ a ha => hZ _ g.1.2 a ha)
    (fun ω hω y => by
      obtain ⟨g, e, hg⟩ := lift _ (fun _ h => (mem_fixer.1 h).1) (un ω hω) y
      exact ⟨g, e, (mem_fixer.1 hg).2 ω (mem_singleton_self ω)⟩)
    (fun D _ hD => by
      obtain ⟨g, hg, -⟩ := lift A le_rfl hA ⟨π, sign⟩
      obtain ⟨e, ne, le⟩ := hπ g D (hD g trivial) (card_le_univ D)
      exact ⟨g ^ e, fun h => ne (by rw [map_pow, hg] at h; exact congrArg Subtype.val h), le⟩) ⟨σ, hσ⟩
  exact ⟨g.1.1, mem_fixer.2 ⟨g.1.2, fix⟩, fun a => congrArg (fun y : alternatingGroup T => (y.1 a : U)) e⟩

/-- [HBD17, Proposition 4.4 (b)], in the form that is used: at an affected point, the orbit of the kernel is at most
half the orbit of `A`. -/
theorem two_mul_card_orbitIn_le [DecidableEq Ω] {A : Subgroup (Perm Ω)} {T : Finset U} (hA : Giant A T) {ω : Ω}
    (aff : ¬Giant (fixer A {ω}) T) : 2 * #(orbitIn (fixer A T) univ ω) ≤ #(orbitIn A univ ω) := by
  obtain ⟨π, even, aff⟩ := SetLike.not_le_iff_exists.1 aff
  obtain ⟨g, hg, e⟩ := hA even
  have apart : Disjoint (orbitIn (fixer A T) univ ω) ((orbitIn (fixer A T) univ ω).image (g • ·)) :=
    disjoint_left.2 fun a ha hb => by
    obtain ⟨-, k', hk', rfl⟩ := mem_orbitIn.1 ha
    obtain ⟨b, hb, eq⟩ := mem_image.1 hb
    obtain ⟨-, k, hk, rfl⟩ := mem_orbitIn.1 hb
    rw [mem_fixer] at hk hk'
    refine aff ⟨k'⁻¹ * g * k, mem_fixer.2 ⟨mul_mem (mul_mem (inv_mem hk'.1) hg) hk.1, fun a ha => ?_⟩, fun a => ?_⟩
    · rw [mem_singleton.1 ha, mul_smul, mul_smul, eq, inv_smul_smul]
    · rw [mul_smul, mul_smul, hk.2 _ a.2, e, inv_smul_eq_iff, hk'.2 _ (π a).2]
  rw [two_mul]
  nth_rw 2 [← card_image_of_injective _ (MulAction.injective g)]
  rw [← card_union_of_disjoint apart]
  refine card_le_card (union_subset (fun a ha => ?_) (image_subset_iff.2 fun a ha => ?_)) <;>
    obtain ⟨-, k, hk, rfl⟩ := mem_orbitIn.1 ha
  · exact mem_orbitIn.2 ⟨mem_univ _, k, (mem_fixer.1 hk).1, rfl⟩
  · exact mem_orbitIn.2 ⟨mem_univ _, g * k, A.mul_mem hg (mem_fixer.1 hk).1, mul_smul ..⟩

end QL.Bab16
