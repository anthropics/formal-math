/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.SortedLists
public import QL.Poly.Tactic.Derive
import QL.Algo.Lattice.Data.Words
import QL.Data.ZModule.Subgroup

/-! # Sorted lists of sublattices (Convention A.9)

A sublattice is written as the Hermite normal form of a basis, followed by zero rows, with `κ` words an entry. The order
of these bit strings does not depend on `κ`, as long as `κ` words hold the entries. -/

public section

namespace QL

open Matrix MLWE

/-! ## The order of the strings and the number of words -/

private theorem append_le_append_iff {u v : List Bool} (len : u.length = v.length) (ne : u ≠ v) (s t : List Bool) :
    u ++ s ≤ v ++ t ↔ u ≤ v := by
  induction u generalizing v with
  | nil => exact absurd (List.length_eq_zero_iff.1 len.symm).symm ne
  | cons a u ih =>
    obtain _ | ⟨b, v⟩ := v
    · simp at len
    obtain rfl | differ := eq_or_ne a b
    · simpa [← not_lt] using ih (by simpa using len) (by simpa using ne)
    · simp [← not_lt, List.cons_lt_cons_iff, differ.symm]

private theorem append_le_append_left (u s t : List Bool) : u ++ s ≤ u ++ t ↔ s ≤ t := by
  induction u with
  | nil => rfl
  | cons a u ih => simpa [← not_lt] using ih

private theorem prefixCode_rails_cons (b : Bool) (l : List Bool) :
    (enc (rails (b :: l))).prefixCode = [true, true, b, !b, false, false] ++ (enc (rails l)).prefixCode := by
  cases b <;> rfl

/-- PAPER. Convention A.9, Superposition, entries of fixed length: the number of qubits depends on the length only. -/
theorem length_ser_rails (l : List Bool) : (enc (rails l)).prefixCode.length = 6 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [prefixCode_rails_cons, List.length_append, ih, List.length_cons (as := l)]
    simp
    omega

/-- The order of strings of the same length is that of their codes. -/
theorem prefixCode_rails_le_iff {u v : List Bool} (len : u.length = v.length) :
    (enc (rails u)).prefixCode ≤ (enc (rails v)).prefixCode ↔ u ≤ v := by
  induction u generalizing v with
  | nil => rw [List.length_eq_zero_iff.1 len.symm, iff_true_intro le_rfl, iff_true_intro le_rfl]
  | cons a u ih =>
    obtain _ | ⟨b, v⟩ := v
    · simp at len
    have rest := ih (Nat.succ_injective len)
    rw [prefixCode_rails_cons, prefixCode_rails_cons]
    rw [← not_lt, ← not_lt, not_iff_not] at rest ⊢
    cases a <;> cases b <;> simp [List.cons_lt_cons_iff, rest]

variable {κ κ' : ℕ}

private theorem intBits_prefix (le : κ ≤ κ') (z : ℤ) : intBits κ z <+: intBits κ' z := by
  have low : (z % 2 ^ (64 * κ)).toNat = (z % 2 ^ (64 * κ')).toNat % 2 ^ (64 * κ) := by
    zify
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), Int.emod_emod_of_dvd _ (pow_dvd_pow _ (by omega))]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [intBits, intBits, mul_add, List.range_add, List.map_append, ← mul_add]
  refine (List.map_congr_left fun t ht => ?_) ▸ List.prefix_append ..
  simp [low, List.mem_range.1 ht]

private theorem intBits_ne {x y : ℤ} (hx : FitsWords κ x) (hy : FitsWords κ y) (ne : x ≠ y) :
    intBits κ x ≠ intBits κ y := fun same => by
  have words : BitVec.ofInt (64 * κ) x = BitVec.ofInt (64 * κ) y := BitVec.eq_of_getLsbD_eq fun t ht => by
    simpa [BitVec.ofInt, BitVec.getLsbD] using List.map_inj_left.1 same t (List.mem_range.2 ht)
  have value {z} (hz : FitsWords κ z) : (BitVec.ofInt (64 * κ) z).toInt = z := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le_mul_two (by push_cast; linarith [hz.1]) (by push_cast; linarith [hz.2])
  exact ne (by rw [← value hx, words, value hy])

private theorem flatMap_le_iff (le : κ ≤ κ') {a b : List ℤ} (len : a.length = b.length) (ha : ∀ z ∈ a, FitsWords κ z)
    (hb : ∀ z ∈ b, FitsWords κ z) :
    a.flatMap (intBits κ') ≤ b.flatMap (intBits κ') ↔ a.flatMap (intBits κ) ≤ b.flatMap (intBits κ) := by
  induction a generalizing b with
  | nil => simp [← not_lt]
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · simp at len
    rw [List.forall_mem_cons] at ha hb
    simp only [List.flatMap_cons]
    obtain rfl | ne := eq_or_ne x y
    · rw [append_le_append_left, append_le_append_left, ih (by simpa using len) ha.2 hb.2]
    · have differ := append_le_append_iff (by simp [intBits]) (intBits_ne ha.1 hb.1 ne)
      obtain ⟨s, hs⟩ := intBits_prefix le x
      obtain ⟨t, ht⟩ := intBits_prefix le y
      rw [← hs, ← ht, List.append_assoc, List.append_assoc, differ, differ]

namespace IntLat

variable {m : ℕ} {P Q : Submodule ℤ (Fin m → ℤ)} {l : List (Submodule ℤ (Fin m → ℤ))}

/-- The list is sorted, for every number of words that holds the entries. -/
@[expose] def IsSorted (l : List (Submodule ℤ (Fin m → ℤ))) : Prop :=
  ∀ κ, (∀ P ∈ l, ∀ i j, FitsWords κ (padded P i j)) → l.Pairwise fun P Q => latBits κ P ≤ latBits κ Q

theorem perm_sortBits (l : List (Submodule ℤ (Fin m → ℤ))) : (sortBits l).Perm l := List.perm_insertionSort ..

private theorem latBits_le_iff (le : κ ≤ κ') (hP : ∀ i j, FitsWords κ (padded P i j))
    (hQ : ∀ i j, FitsWords κ (padded Q i j)) : latBits κ' P ≤ latBits κ' Q ↔ latBits κ P ≤ latBits κ Q := by
  have entries κ (P : Submodule ℤ (Fin m → ℤ)) :
      latBits κ P = ((List.ofFn (padded P).row).flatMap fun v => (List.finRange m).map v).flatMap (intBits κ) := by
    simp only [latBits, rowsBits, List.flatMap_assoc, List.flatMap_map]
  simp only [entries]
  refine flatMap_le_iff le (by simp [Function.comp_def]) ?_ ?_ <;>
    simp [List.forall_mem_flatMap, List.forall_mem_ofFn_iff, hP, hQ, -List.mem_flatMap, -List.mem_ofFn]

theorem abs_padded_le (P : Submodule ℤ (Fin m → ℤ)) (i j : Fin m) : |padded P i j| ≤ 2 ^ leafCount P := by
  rcases lt_or_ge (i : ℕ) (List.ofFn (zgen P)).length with hi | hi
  · rw [padded, of_apply, rankBasis, padRows_of_lt hi]
    exact abs_le_of_leafCount ((leafCount_apply_le ..).trans ((leafCount_le_of_mem (List.get_mem ..)).trans
      (Nat.le_add_left ..)))
  · rw [padded, of_apply, rankBasis, padRows_of_le hi]
    simp

private theorem fitsWords_of_le (le : leafCount l ≤ κ) (hP : P ∈ l) (i j : Fin m) : FitsWords κ (padded P i j) := by
  have entry : |padded P i j| ≤ 2 ^ κ :=
    (abs_padded_le P i j).trans (pow_le_pow_right₀ one_le_two ((leafCount_le_of_mem hP).trans le))
  have pos : 0 < leafCount l := (List.length_pos_of_mem hP).trans (length_lt_leafCount l)
  have room : (2 : ℤ) ^ (κ + 2) ≤ 2 ^ (64 * κ) := pow_le_pow_right₀ one_le_two (by omega)
  have := abs_le.1 entry
  have : (0 : ℤ) < 2 ^ κ := by positivity
  rw [pow_add] at room
  constructor <;> linarith

theorem isSorted_sortBits (l : List (Submodule ℤ (Fin m → ℤ))) : IsSorted (sortBits l) := by
  intro κ fits
  have : Std.Total fun P Q : Submodule ℤ (Fin m → ℤ) => latBits (leafCount l) P ≤ latBits (leafCount l) Q :=
    ⟨fun _ _ => le_total ..⟩
  have : IsTrans _ fun P Q : Submodule ℤ (Fin m → ℤ) => latBits (leafCount l) P ≤ latBits (leafCount l) Q :=
    ⟨fun _ _ _ => le_trans⟩
  refine (List.pairwise_insertionSort ..).imp_of_mem fun hP hQ => ?_
  obtain le | le := le_total κ (leafCount l)
  · exact (latBits_le_iff le (fits _ hP) (fits _ hQ)).1
  · exact (latBits_le_iff le (fitsWords_of_le le_rfl ((perm_sortBits l).subset hP))
      (fitsWords_of_le le_rfl ((perm_sortBits l).subset hQ))).2

private theorem length_latBits (P : Submodule ℤ (Fin m → ℤ)) : (latBits κ P).length = m * (m * (64 * κ)) := by
  simp [latBits, rowsBits, intBits, List.length_flatMap, List.map_ofFn, List.sum_ofFn]

theorem IsSorted.entries (h : IsSorted l) (short : l.length ≤ m) (le : leafCount l ≤ κ) : SortedEntries κ l :=
  have fits _ hP := fitsWords_of_le le hP
  ⟨short, fits, (h κ fits).imp (prefixCode_rails_le_iff ((length_latBits _).trans (length_latBits _).symm)).2⟩

end IntLat

namespace Poly

derive_poly rails

open IntLat

variable {Γ : Ctx} {m κ : Γ.ι → ℕ} {P : ∀ i, Submodule ℤ (Fin (m i) → ℤ)}
  {l : ∀ i, List (Submodule ℤ (Fin (m i) → ℤ))} (hm : PolyU Γ m)

include hm

@[poly] theorem padded (hP : Poly Γ P) : Poly Γ fun i => padded (P i) := by
  poly [IntLat.padded]

@[poly] private theorem latBits (hκ : PolyU Γ κ) (hP : Poly Γ P) : Poly Γ fun i => latBits (κ i) (P i) := by
  have length : PBd Γ fun i => 2 * (m i * (m i * (64 * κ i))) + 1 := by poly [hm.bd, hκ.bd]
  refine resize (by poly [IntLat.latBits, Poly.rowsBits]) (length.of_le fun i => (leafCount_bits_le _).trans_eq ?_)
  rw [length_latBits]

theorem sortBits (hl : Poly Γ l) : Poly Γ fun i => sortBits (l i) := by
  have width := hl.un_leafCount
  poly [IntLat.sortBits, Poly.bits_le]

theorem latEntries (hκ : PolyU Γ κ) (hl : Poly Γ l) : Poly Γ fun i => entries (κ i) (l i) := by
  poly [IntLat.entries, entry]

end Poly

end QL
