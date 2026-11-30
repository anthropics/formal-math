/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.Nat
public import QL.Comb.Enum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! # The sizes of index types, functions, vectors and permutations -/

public section

namespace QL

/-! ## Index types -/

section
variable {ι : Type} [Enumeration ι] [Enc ι]

theorem leafCount_le_enum (j : ι) : leafCount j ≤ leafCount (Enumeration.list : List ι) :=
  leafCount_le_of_mem (Enumeration.complete j)

theorem card_le_leafCount_enum : Enumeration.card ι ≤ leafCount (Enumeration.list : List ι) :=
  (length_lt_leafCount _).le

theorem leafCount_enum_le_mul {k : ℕ} (h : ∀ j : ι, leafCount j ≤ k) :
    leafCount (Enumeration.list : List ι) ≤ Enumeration.card ι * k + 1 := leafCount_le_mul fun j _ => h j

open Classical in
theorem enc_enum_subtype (P : ι → Prop) :
    enc (Enumeration.list : List {j // P j}) = enc ((Enumeration.list : List ι).filter P) := by
  change enc (List.filterMap _ _) = _
  induction (Enumeration.list : List ι) with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a <;> simp [h, ih]
    rfl

end

theorem leafCount_enum_fin {n : ℕ} : leafCount (Enumeration.list : List (Fin n)) = leafCount (List.finRange n) := rfl

theorem leafCount_finRange_succ (n : ℕ) :
    leafCount (List.finRange (n + 1)) = leafCount (List.finRange n) + leafCount n := by
  rw [List.finRange_succ_last, leafCount_list, leafCount_list, List.map_append, List.map_map, List.sum_append,
    add_right_comm]
  rfl

theorem leafCount_finRange_mono : Monotone fun n => leafCount (List.finRange n) :=
  monotone_nat_of_le_succ fun n => (Nat.le_add_right ..).trans_eq (leafCount_finRange_succ n).symm

theorem leafCount_finRange_le_mul {n k : ℕ} (h : ∀ j : Fin n, leafCount j ≤ k) :
    leafCount (List.finRange n) ≤ n * k + 1 := (leafCount_enum_le_mul h).trans_eq (by rw [Enumeration.card_fin])

theorem leafCount_finRange_le (n : ℕ) : leafCount (List.finRange n) ≤ 3 * (n * n) + 1 :=
  (leafCount_finRange_le_mul (k := 3 * n) fun j => (leafCount_le_of_le (n := j) le_rfl).trans (by omega)).trans_eq
    (by rw [mul_left_comm])

theorem leafCount_enum_fin_le (n : ℕ) : leafCount (Enumeration.list : List (Fin n)) ≤ 3 * (n * n) + 1 :=
  leafCount_finRange_le n

private theorem leafCount_finRange_two_mul_le (k : ℕ) :
    leafCount (List.finRange (2 * k)) ≤ 2 * leafCount (List.finRange k) + 4 * k := by
  induction k with
  | zero => exact (Nat.le_mul_of_pos_left _ two_pos).trans (Nat.le_add_right ..)
  | succ k ih =>
    have even : leafCount (2 * k) ≤ leafCount k + 2 := by simpa [Nat.bit_val] using leafCount_bit_le false k
    have odd : leafCount (2 * k + 1) ≤ leafCount k + 2 := by simpa [Nat.bit_val] using leafCount_bit_le true k
    rw [mul_add, mul_one, leafCount_finRange_succ, leafCount_finRange_succ, leafCount_finRange_succ]
    omega

theorem leafCount_finRange_add_le (m n : ℕ) :
    leafCount (List.finRange (m + n)) ≤ 6 * (leafCount (List.finRange m) + leafCount (List.finRange n)) := by
  wlog le : m ≤ n
  · exact add_comm m n ▸ (this n m (le_of_not_ge le)).trans_eq (by rw [add_comm])
  have double : leafCount (List.finRange (m + n)) ≤ leafCount (List.finRange (2 * n)) :=
    leafCount_finRange_mono (by omega)
  have length := length_lt_leafCount (List.finRange n)
  rw [List.length_finRange] at length
  have := leafCount_finRange_two_mul_le n
  omega

/-! ## Functions -/

section
variable {ι : Type} {δ : ι → Type} [Enumeration ι] [Enc ι] [∀ j, Enc (δ j)] (f : ∀ j, δ j)

theorem leafCount_fun :
    leafCount f = leafCount (Enumeration.list : List ι) +
      ((Enumeration.list : List ι).map fun j => leafCount (f j)).sum := by
  change leafCount ((Enumeration.list : List ι).map fun j => (⟨j, f j⟩ : Σ j, δ j)) = _
  rw [leafCount_list, leafCount_list, List.map_map, add_right_comm, ← List.sum_map_add]
  rfl

theorem sum_leafCount_le : ((Enumeration.list : List ι).map fun j => leafCount (f j)).sum ≤ leafCount f :=
  leafCount_fun f ▸ Nat.le_add_left ..

theorem finsetSum_leafCount_le [Fintype ι] : ∑ j, leafCount (f j) ≤ leafCount f :=
  (Enumeration.sum_map_list _).ge.trans (sum_leafCount_le f)

theorem leafCount_apply_le (j : ι) : leafCount (f j) ≤ leafCount f :=
  (List.single_le_sum (by simp) _ (List.mem_map_of_mem (Enumeration.complete j))).trans (sum_leafCount_le f)

theorem leafCount_enum_le : leafCount (Enumeration.list : List ι) ≤ leafCount f := leafCount_fun f ▸ Nat.le_add_right ..

theorem card_lt_leafCount : Enumeration.card ι < leafCount f := (length_lt_leafCount _).trans_le (leafCount_enum_le f)

theorem card_le_two_pow_leafCount [Fintype ι] : Fintype.card ι ≤ 2 ^ leafCount f :=
  (Enumeration.card_eq ι ▸ (card_lt_leafCount f).le).trans Nat.lt_two_pow_self.le

theorem prod_le_two_pow [Fintype ι] {d : ι → ℕ} (h : ∀ j, d j ≤ 2 ^ leafCount (f j)) : ∏ j, d j ≤ 2 ^ leafCount f := by
  refine (Finset.prod_le_prod fun j _ => h j).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right two_pos (finsetSum_leafCount_le f)

theorem leafCount_fun_le {b : ℕ} (h : ∀ j, leafCount (f j) ≤ b) :
    leafCount f ≤ leafCount (Enumeration.list : List ι) + Enumeration.card ι * b := by
  have sum_le := List.sum_le_length_nsmul ((Enumeration.list : List ι).map fun j => leafCount (f j)) b (by simpa)
  simpa [leafCount_fun, Enumeration.card] using sum_le

theorem leafCount_fun_le_add {δ' : ι → Type} [∀ j, Enc (δ' j)] {g : ∀ j, δ' j} {c : ι → ℕ}
    (h : ∀ j, leafCount (g j) ≤ leafCount (f j) + c j) :
    leafCount g ≤ leafCount f + ((Enumeration.list : List ι).map c).sum := by
  rw [leafCount_fun, leafCount_fun, add_assoc, ← List.sum_map_add]
  exact Nat.add_le_add_left (List.sum_le_sum fun j _ => h j) _

theorem leafCount_fun_mono {δ' : ι → Type} [∀ j, Enc (δ' j)] {g : ∀ j, δ' j}
    (h : ∀ j, leafCount (g j) ≤ leafCount (f j)) : leafCount g ≤ leafCount f := by
  simpa using leafCount_fun_le_add f (c := fun _ => 0) h

theorem leafCount_update_le [DecidableEq ι] (j : ι) (a : δ j) :
    leafCount (Function.update f j a) ≤ leafCount f + leafCount a := by
  refine (leafCount_fun_le_add f (c := fun k => if k = j then leafCount a else 0) fun k => ?_).trans_eq ?_
  · obtain rfl | ne := eq_or_ne k j
    · simp
    · simp [ne]
  · rw [← List.sum_toFinset _ Enumeration.nodup]
    simp

end

theorem leafCount_restrict_le {ι : Type} {δ : ι → Type} [Enumeration ι] [Enc ι] [∀ j, Enc (δ j)] (P : ι → Prop)
    (f : ∀ j, δ j) :
    leafCount (fun j : {j // P j} => f j) ≤ leafCount f := by
  rw [leafCount_fun, leafCount_fun]
  refine add_le_add ?_ ?_
  · rw [leafCount, enc_enum_subtype]
    exact leafCount_le_of_sublist List.filter_sublist
  · change (List.map _ (List.filterMap _ _)).sum ≤ _
    induction (Enumeration.list : List ι) with
    | nil => rfl
    | cons a l ih => by_cases h : P a <;> simp [h, -List.map_subtype] <;> omega

section
variable {ι δ ε : Type} [Enumeration ι] [Enc ι] [Enc δ] [Enc ε]

theorem leafCount_fun_le_mul {f : ι → δ} {g : ι → ε} {k : ℕ}
    (h : ∀ j, leafCount (g j) ≤ leafCount (f j) * (k + 1)) : leafCount g ≤ leafCount f * (k + 1) := by
  rw [leafCount_fun, leafCount_fun, add_mul, ← List.sum_map_mul_right]
  exact add_le_add (Nat.le_mul_of_pos_right _ k.succ_pos) (List.sum_le_sum fun j _ => h j)

theorem leafCount_values_le (f : ι → δ) : leafCount ((Enumeration.list : List ι).map f) ≤ leafCount f := by
  have := (enc (Enumeration.list : List ι)).size_pos
  rw [leafCount_list, leafCount_fun, List.map_map, add_comm]
  exact Nat.add_le_add_right this _

theorem leafCount_comp_le {μ : Type} [Enumeration μ] [Enc μ] {e : μ → ι} (he : e.Injective) (f : ι → δ) :
    leafCount (fun j => f (e j)) ≤ leafCount (Enumeration.list : List μ) + leafCount f := by
  rw [leafCount_fun]
  exact Nat.add_le_add_left ((Enumeration.sum_map_list_comp_le he fun j =>
    leafCount (f j)).trans (sum_leafCount_le f)) _

theorem leafCount_perm_le (e : Equiv.Perm ι) : leafCount e ≤ 2 * leafCount (Enumeration.list : List ι) := by
  have values : ((Enumeration.list : List ι).map e).Perm Enumeration.list :=
    (List.perm_ext_iff_of_nodup (Enumeration.nodup.map e.injective) Enumeration.nodup).2 fun j => by
      simpa using e.surjective j
  have values_size : ((Enumeration.list : List ι).map fun j => leafCount (e j)).sum + 1 =
      leafCount (Enumeration.list : List ι) := by
    rw [← leafCount_perm values, leafCount_list, List.map_map]
    rfl
  change leafCount (⇑e) ≤ _
  rw [leafCount_fun]
  omega

end

/-! ## Vectors -/

section
variable {δ : Type} [Enc δ] {n m b : ℕ}

theorem leafCount_fin_fun (f : Fin n → δ) :
    leafCount f + 1 = leafCount (List.finRange n) + leafCount (List.ofFn f) := by
  rw [leafCount_fun, leafCount_list (List.ofFn f), List.ofFn_eq_map, List.map_map]
  rfl

theorem leafCount_ofFn_le (f : Fin n → δ) : leafCount (List.ofFn f) ≤ leafCount f :=
  List.ofFn_eq_map ▸ leafCount_values_le f

theorem dim_lt_leafCount (f : Fin n → δ) : n < leafCount f := (Enumeration.card_fin n).ge.trans_lt (card_lt_leafCount f)

theorem dim_le_leafCount (f : Fin n → δ) : n ≤ leafCount f := (dim_lt_leafCount f).le

theorem mul_le_leafCount {f : Fin n → δ} (h : ∀ j, b ≤ leafCount (f j)) : n * b ≤ leafCount f := by
  simpa using (Finset.card_nsmul_le_sum .univ _ b fun j _ => h j).trans (finsetSum_leafCount_le f)

theorem leafCount_vector_le {f : Fin n → δ} (h : ∀ j, leafCount (f j) ≤ b) : leafCount f ≤ 3 * (n * n) + 1 + n * b :=
  (leafCount_fun_le f h).trans (Nat.add_le_add (leafCount_finRange_le n) (by rw [Enumeration.card_fin]))

/-- The indices have at most `m` digits. -/
theorem leafCount_fin_fun_le {f : Fin n → δ} (h : ∀ j, leafCount (f j) ≤ b)
    (hn : n ≤ 2 ^ m := by exact Nat.lt_two_pow_self.le) : leafCount f ≤ n * (2 * m + 1 + b) + 1 :=
  calc leafCount f ≤ leafCount (List.finRange n) + Enumeration.card (Fin n) * b := leafCount_fun_le f h
    _ ≤ n * (2 * m + 1) + 1 + n * b := by
        grw [leafCount_finRange_le_mul fun j => leafCount_nat_le_of_lt (j.2.trans_le hn), Enumeration.card_fin]
    _ = n * (2 * m + 1 + b) + 1 := by ring

theorem leafCount_fin_succ_le (f : Fin n → δ) {g : Fin (n + 1) → δ}
    (h : leafCount (List.ofFn g) ≤ leafCount (List.ofFn f) + b) : leafCount g ≤ 3 * leafCount f + b := by
  have parts_f := leafCount_fin_fun f
  have parts_g := leafCount_fin_fun g
  have indices := leafCount_finRange_succ n
  have new_index : leafCount n ≤ 2 * n + 1 := leafCount_le_of_le le_rfl
  have dim_lt := dim_lt_leafCount f
  omega

theorem leafCount_fin_append_le (f : Fin m → δ) (g : Fin n → δ) :
    leafCount (Fin.append f g) ≤ 7 * (leafCount f + leafCount g) := by
  have parts := leafCount_fin_fun (Fin.append f g)
  have values := leafCount_append_le (List.ofFn f) (List.ofFn g)
  rw [← List.ofFn_fin_append] at values
  have indices := leafCount_finRange_add_le m n
  have left := leafCount_enum_le f
  have right := leafCount_enum_le g
  rw [leafCount_enum_fin] at left right
  have := leafCount_ofFn_le f
  have := leafCount_ofFn_le g
  omega

theorem leafCount_fin_pred_le (g : Fin (n + 1) → δ) {f : Fin n → δ}
    (h : (List.ofFn f).Sublist (List.ofFn g)) : leafCount f ≤ leafCount g := by
  have parts_f := leafCount_fin_fun f
  have parts_g := leafCount_fin_fun g
  have indices := leafCount_finRange_succ n
  have values := leafCount_le_of_sublist h
  omega

end

end QL
