/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.Fun
public import QL.Tree.Size.Rat
public import Mathlib.Data.Matrix.Basic

/-! # The sizes of matrices -/

public section

namespace QL

open Matrix

theorem leafCount_entry_le {ι κ δ : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] [Enc δ]
    (A : Matrix ι κ δ) (j k) :
    leafCount (A j k) ≤ leafCount A := (leafCount_apply_le (A j) k).trans (leafCount_apply_le (δ := fun _ => κ → δ) A j)

/-- A matrix holds two indices and an entry. -/
theorem eight_le_leafCount {r : ℕ} (A : Matrix (Fin r) (Fin r) ℚ) (j : Fin r) : 8 ≤ leafCount A := by
  have index {δ : Type} [Enc δ] (f : Fin r → δ) : 2 + leafCount (f j) ≤ leafCount f := leafCount_fun f ▸ Nat.add_le_add
    ((Nat.succ_le_succ (List.length_pos_of_mem (Enumeration.complete j))).trans (length_lt_leafCount _))
    (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun j => leafCount (f j)) (Enumeration.complete j)))
  have row : 2 + leafCount (A j) ≤ leafCount A := index A
  have entry := index (A j)
  have number := size_add_size_le (A j j)
  have := Nat.size_pos.2 (A j j).den_pos
  omega

theorem rows_le_leafCount {κ δ : Type} [Enumeration κ] [Enc κ] [Enc δ] {m : ℕ} (A : Matrix (Fin m) κ δ) :
    m ≤ leafCount A :=
  dim_le_leafCount A.row

theorem abs_entry_le_leafCount {ι κ : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] (A : Matrix ι κ ℤ) (j k) :
    |A j k| ≤ 2 ^ leafCount A :=
  abs_le_of_leafCount (leafCount_entry_le A j k)

section
variable {ι κ δ ε : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] [Enc δ] [Enc ε]

theorem card_mul_card_le (A : Matrix ι κ δ) : Enumeration.card ι * Enumeration.card κ ≤ leafCount A := by
  refine le_trans ?_ (sum_leafCount_le A.row)
  simpa [Enumeration.card] using List.sum_le_sum (l := (Enumeration.list : List ι)) fun j _ =>
    (card_lt_leafCount (A.row j)).le

/-- The number of entries of a family of matrices. -/
theorem mul_mul_le_leafCount {n m : ℕ} (t : Fin n → Matrix (Fin m) (Fin m) δ) : n * (m * m) ≤ leafCount t :=
  mul_le_leafCount fun k => by simpa only [Enumeration.card_fin] using card_mul_card_le (t k)

theorem leafCount_matrix_le_of_rows {A : Matrix ι κ δ} {k : ℕ} (h : ∀ j, leafCount (A j) ≤ k) :
    leafCount A ≤ leafCount (Enumeration.list : List ι) + Enumeration.card ι * k := leafCount_fun_le A.row h

theorem leafCount_matrix (A : Matrix ι κ δ) :
    leafCount A = leafCount (Enumeration.list : List ι) + (Enumeration.card ι * leafCount (Enumeration.list : List κ) +
    ((Enumeration.list : List κ).map fun k => ((Enumeration.list : List ι).map fun j =>
      leafCount (A j k)).sum).sum) := by
  refine (leafCount_fun (δ := fun _ => κ → δ) A).trans (congrArg _ ?_)
  simp only [leafCount_fun (A _), List.sum_map_add, List.map_const', List.sum_replicate_nat, Enumeration.card]
  congr 1
  induction (Enumeration.list : List κ) <;> simp [List.sum_map_add, *]

theorem leafCount_matrix_le {A : Matrix ι κ δ} {a : ι → ℕ} {b : κ → ℕ} (h : ∀ j k, leafCount (A j k) ≤ a j + b k) :
    leafCount A ≤ leafCount (Enumeration.list : List ι) + (Enumeration.card ι * leafCount (Enumeration.list : List κ) +
      (Enumeration.card κ * (Enumeration.list.map a).sum + Enumeration.card ι * (Enumeration.list.map b).sum)) := by
  rw [leafCount_matrix]
  gcongr
  refine (List.sum_le_sum fun k _ => List.sum_le_sum fun j _ => h j k).trans_eq ?_
  simp [List.sum_map_add, List.sum_map_mul_left, Enumeration.card]

theorem leafCount_matrix_le_of_le {A : Matrix ι κ δ} {b : ℕ} (h : ∀ j k, leafCount (A j k) ≤ b) :
    leafCount A ≤ leafCount (Enumeration.list : List ι) +
      (Enumeration.card ι * leafCount (Enumeration.list : List κ) + Enumeration.card ι * Enumeration.card κ * b) := by
  simpa [Enumeration.card, mul_assoc] using leafCount_matrix_le (a := fun _ => 0) (b := fun _ => b) (by simpa using h)

private theorem shape_le (A : Matrix ι κ δ) :
    leafCount (Enumeration.list : List ι) + Enumeration.card ι * leafCount (Enumeration.list : List κ) ≤
      leafCount A := by
  rw [leafCount_matrix A]
  omega

/-- A matrix of the shape of `A` whose entries have at most `b` leaves. -/
theorem leafCount_le_of_shape (A : Matrix ι κ ε) {B : Matrix ι κ δ} {b : ℕ} (h : ∀ j k, leafCount (B j k) ≤ b) :
    leafCount B ≤ leafCount A + Enumeration.card ι * Enumeration.card κ * b := by
  grw [leafCount_matrix_le_of_le h, ← add_assoc, shape_le A]

/-- A matrix whose entries are at most `c` times as long as those of `A`. -/
theorem leafCount_matrix_le_mul {A : Matrix ι κ ε} {B : Matrix ι κ δ} {c : ℕ} [NeZero c]
    (h : ∀ j k, leafCount (B j k) ≤ leafCount (A j k) * c) : leafCount B ≤ leafCount A * c := by
  rw [leafCount_matrix A, leafCount_matrix B, add_mul, add_mul, ← List.sum_map_mul_right]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (NeZero.pos c)) (Nat.add_le_add
    (Nat.le_mul_of_pos_right _ (NeZero.pos c))
    (List.sum_le_sum fun k _ => (List.sum_le_sum fun j _ => h j k).trans_eq (List.sum_map_mul_right ..)))

theorem leafCount_submatrix_le {μ ν : Type} [Enumeration μ] [Enc μ] [Enumeration ν] [Enc ν] {e : μ → ι} {e' : ν → κ}
    (he : e.Injective) (he' : e'.Injective) (A : Matrix ι κ δ) : leafCount (A.submatrix e e') ≤
      leafCount (Enumeration.list : List μ) +
        (leafCount (Enumeration.list : List μ) * leafCount (Enumeration.list : List ν) + leafCount A) := by
  have entries_le : (Enumeration.list.map fun k => (Enumeration.list.map fun j => leafCount (A (e j) (e' k))).sum).sum ≤
      leafCount A :=
    calc _ ≤ (Enumeration.list.map fun k => (Enumeration.list.map fun j => leafCount (A j (e' k))).sum).sum :=
          List.sum_le_sum fun k _ => Enumeration.sum_map_list_comp_le he fun j => leafCount (A j (e' k))
      _ ≤ (Enumeration.list.map fun k => (Enumeration.list.map fun j => leafCount (A j k)).sum).sum :=
          Enumeration.sum_map_list_comp_le he' fun k => (Enumeration.list.map fun j => leafCount (A j k)).sum
      _ ≤ leafCount A := (leafCount_matrix A).ge.trans' (by omega)
  rw [leafCount_matrix]
  gcongr
  exacts [(length_lt_leafCount _).le, entries_le]

theorem leafCount_kronecker_le {μ ν ζ : Type} [Enumeration μ] [Enc μ] [Enumeration ν] [Enc ν] [Enc ζ] (A : Matrix ι κ δ)
    (B : Matrix μ ν ε) {C : Matrix (ι × μ) (κ × ν) ζ} {b : ℕ} (h : ∀ j k, leafCount (C j k) ≤ b) :
    leafCount C ≤ leafCount A * leafCount B * (b + 5) + 1 := by
  have rows_A := le_self_add.trans (shape_le A)
  have cols_A := le_add_self.trans (shape_le A)
  have rows_B := le_self_add.trans (shape_le B)
  have cols_B := le_add_self.trans (shape_le B)
  have card_A := card_le_leafCount_enum.trans rows_A
  have card_B := card_le_leafCount_enum.trans rows_B
  have rows_le : leafCount (Enumeration.list : List (ι × μ)) ≤ 2 * (leafCount A * leafCount B) + 1 :=
    calc _ ≤ Enumeration.card μ * leafCount (Enumeration.list : List ι) +
      Enumeration.card ι * leafCount (Enumeration.list : List μ) + 1 :=
          leafCount_product_le ..
      _ ≤ leafCount B * leafCount A + leafCount A * leafCount B + 1 := by gcongr
      _ = _ := by ring
  have cols_le : Enumeration.card (ι × μ) * leafCount (Enumeration.list : List (κ × ν)) ≤
      3 * (leafCount A * leafCount B) :=
    calc _ ≤ Enumeration.card ι * Enumeration.card μ *
            (Enumeration.card ν * leafCount (Enumeration.list : List κ) +
              Enumeration.card κ * leafCount (Enumeration.list : List ν) + 1) :=
          Enumeration.card_prod ι μ ▸ Nat.mul_le_mul_left _ (leafCount_product_le ..)
      _ = Enumeration.card ι * leafCount (Enumeration.list : List κ) * (Enumeration.card μ * Enumeration.card ν) +
            Enumeration.card ι * Enumeration.card κ * (Enumeration.card μ * leafCount (Enumeration.list : List ν)) +
              Enumeration.card ι * Enumeration.card μ := by
              ring
      _ ≤ leafCount A * leafCount B + leafCount A * leafCount B + leafCount A * leafCount B := by
          grw [cols_A, cols_B, card_mul_card_le A, card_mul_card_le B, card_A, card_B]
      _ = _ := by ring
  have entries_le : Enumeration.card (ι × μ) * Enumeration.card (κ × ν) ≤ leafCount A * leafCount B := by
    grw [Enumeration.card_prod, Enumeration.card_prod, mul_mul_mul_comm, card_mul_card_le A, card_mul_card_le B]
  grw [leafCount_matrix_le_of_le h, rows_le, cols_le, entries_le]
  exact le_of_eq (by ring)

private theorem sum_sum_leafCount_le (A : Matrix ι κ δ) :
    (Enumeration.list.map fun j => (Enumeration.list.map fun k => leafCount (A j k)).sum).sum ≤ leafCount A :=
  (List.sum_le_sum fun j _ => sum_leafCount_le (A j)).trans (sum_leafCount_le A.row)

theorem leafCount_transpose_sq_le (A : Matrix ι ι δ) : leafCount Aᵀ ≤ leafCount A + leafCount A := by
  have := sum_sum_leafCount_le A
  have := leafCount_matrix A
  rw [leafCount_matrix]
  simp only [transpose_apply]
  omega

theorem leafCount_transpose_le (A : Matrix ι κ δ) :
    leafCount Aᵀ ≤ leafCount (Enumeration.list : List κ) +
      Enumeration.card κ * leafCount (Enumeration.list : List ι) + leafCount A := by
  have := sum_sum_leafCount_le A
  rw [leafCount_matrix]
  simp only [transpose_apply]
  omega

end

end QL
