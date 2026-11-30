/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Matrix.Basic
import QL.Data.Index.Strings
import Batteries.Data.BitVec.Lemmas
import Crypto.Words.Memory
public import QL.Host.Device.Input
import QL.Comb.List.Blocks
import QL.Num.Bits.Basic
public import QLStatement.Base.Data.WordBits
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! Integer matrices as lists of bits: how the input words are read and the output word is written. -/

namespace QL.MLWE

open Crypto Machine

/-- A block of a list is read as the word with the same bits. -/
theorem intAt_eq {κ i : ℕ} {l : List Bool} {v : BitVec (64 * κ)}
    (h : ∀ b < 64 * κ, l.getD (64 * κ * i + b) false = v.getLsbD b) : intAt κ l i = v.toInt := by
  rw [intAt, BitVec.toInt_eq_toNat_bmod]
  congr 2
  refine Nat.eq_of_testBit_eq fun b => ?_
  rw [testBit_natOfBits, BitVec.testBit_toNat]
  by_cases hb : b < 64 * κ
  · rw [← h b hb]; simp [hb]
  · simp [hb, BitVec.getLsbD_of_ge v b (by omega)]

public theorem _root_.QL.Machine.length_toWords_mat {κ r c : ℕ} (y : MatrixInMemory κ r c) :
    (toWords y).length = κ * (r * c) := by
  simp only [length_toWords, words, matrixBits, wordBits, Nat.mul_assoc]; omega

/-- A matrix whose words stand in the input after `κ o` words is read at block `o`. -/
public theorem matAt_of_infix {κ r c o L : ℕ} (y : MatrixInMemory κ r c) (u v : List Word) (hu : u.length = κ * o)
    (hL : κ * (o + r * c) ≤ L) : matAt κ (inputBits L (u ++ toWords y ++ v)) o r c = y.mat := by
  ext i j
  refine intAt_eq fun b hb => ?_
  have hk : κ * (c * i + j + 1) ≤ κ * (r * c) := Nat.mul_le_mul_left _ (by
    have := (finProdFinEquiv (i, j)).isLt; simp at this; omega)
  have hw := length_toWords_mat y
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_one] at *
  have e : (64 * (κ * o) + (64 * (κ * (c * i)) + 64 * (κ * j)) + b) / 64 =
      u.length + (64 * (κ * (c * i)) + 64 * (κ * j) + b) / 64 := by omega
  rw [inputBits, List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left (by omega), Option.getD_some,
    testBit_wordsNum, blocks, BitVec.getLsbD_extractLsb', ← getLsbD_getD_toWords y, List.getD_eq_getElem?_getD]
  simp only [wordBits, e, finProdFinEquiv_apply_val]
  rw [List.getElem?_append_left (by simp only [List.length_append]; omega), List.getElem?_append_right (by omega)]
  simp only [Nat.mul_assoc, hb, decide_true, Bool.true_and]
  congr 1; congr 2
  all_goals simp only [Nat.mul_add]; omega

/-- A number followed by a matrix. -/
public theorem matAt_pair {κ r c L : ℕ} (q : MatrixInMemory κ 1 1) (y : MatrixInMemory κ r c)
    (hL : κ * (1 + r * c) ≤ L) :
    matAt κ (inputBits L (toWords q ++ toWords y)) 0 1 1 = q.mat ∧
      matAt κ (inputBits L (toWords q ++ toWords y)) 1 r c = y.mat :=
  ⟨matAt_of_infix q [] _ rfl ((Nat.mul_le_mul_left _ (Nat.le_add_right 1 _)).trans hL),
    List.append_nil (toWords q ++ toWords y) ▸ matAt_of_infix y _ [] (length_toWords_mat q) hL⟩

/-- An entry of a list of blocks of one length `k`. -/
public theorem getElem?_flatMap {α β : Type} {f : α → List β} {k b : ℕ} (hf : ∀ a, (f a).length = k) (hb : b < k)
    (l : List α) (i : ℕ) : (l.flatMap f)[k * i + b]? = l[i]?.bind fun a => (f a)[b]? :=
  k.mul_comm i ▸ List.getElem?_flatMap_of_forall (fun a _ => hf a) hb i

variable {κ D m n L : ℕ}

/-- An entry of a word lies below `2^(64 κ - 1)`. -/
public theorem mat_lt {r c : ℕ} (x : MatrixInMemory κ r c) (i j) : x.mat i j < 2 ^ (64 * κ - 1) :=
  BitVec.toInt_lt

/-- Rows are read back modulo `2^(64 κ)`; the rows after them are zero. -/
public theorem mat_word_apply {r c : ℕ} (rows : List (Fin c → ℤ)) (i : Fin r) (j : Fin c) :
    MatrixInMemory.mat (κ := κ) (r := r) (c := c) (word _ (rowsBits κ rows)) i j =
      (BitVec.ofInt (64 * κ) (rows.getD i 0 j)).toInt := by
  refine congrArg BitVec.toInt (BitVec.eq_of_getLsbD_eq fun b (hb : b < 64 * κ) => ?_)
  have hk : 64 * κ * (c * i + j + 1) ≤ 64 * κ * (r * c) := Nat.mul_le_mul_left _ (by
    have := (finProdFinEquiv (i, j)).isLt; simp at this; omega)
  have hj : 64 * κ * (j + 1) ≤ 64 * κ * c := Nat.mul_le_mul_left _ j.isLt
  have e : wordBits * κ * (finProdFinEquiv (i, j) : ℕ) + b = 64 * κ * c * i + (64 * κ * j + b) := by
    simp [wordBits]; ring
  simp only [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hk hj
  rw [blocks, BitVec.getLsbD_extractLsb', e, BitVec.getLsbD_eq_getElem (by
    simp only [wordBits, ← Nat.mul_assoc]; omega), word, BitVec.getElem_ofFnLE, rowsBits,
    List.getD_eq_getElem?_getD, getElem?_flatMap (k := 64 * κ * c) (by simp [intBits, Nat.mul_comm]) (by omega)]
  simp only [getElem?_flatMap (k := 64 * κ) (f := fun j => intBits κ _) (by simp [intBits]) hb]
  rw [List.getD_eq_getElem?_getD]
  cases rows[i.1]? <;> simp [intBits, hb, BitVec.ofInt, BitVec.getLsbD]

/-- Rows that fit are read back; the rows after them are zero. -/
public theorem mat_word {r c : ℕ} (hκ : 1 ≤ κ) {rows : List (Fin c → ℤ)}
    (h : ∀ v ∈ rows, ∀ j, |v j| < 2 ^ (64 * κ - 1)) (i : Fin r) :
    MatrixInMemory.mat (κ := κ) (r := r) (c := c) (word _ (rowsBits κ rows)) i = rows.getD i 0 := by
  funext j
  have hz : |rows.getD i 0 j| < 2 ^ (64 * κ - 1) := by
    by_cases hi : i < rows.length
    · exact h _ (by simp [hi]) j
    · simp [Nat.not_lt.1 hi]
  rw [mat_word_apply, BitVec.toInt_ofInt_eq_self (by omega) (abs_lt.1 hz).1.le (abs_lt.1 hz).2]

theorem abs_intAt_le (κ l o) : |intAt κ l o| ≤ 2 ^ (64 * κ) := by
  have h : 0 < 2 ^ (64 * κ) := by positivity
  have := Int.le_bmod (x := (natOfBits ((l.drop (64 * κ * o)).take (64 * κ)) : ℤ)) h
  have := Int.bmod_lt (x := (natOfBits ((l.drop (64 * κ * o)).take (64 * κ)) : ℤ)) h
  rw [intAt, abs_le]
  push_cast at *
  omega

end QL.MLWE

namespace QL.Poly

open MLWE

variable {Γ : Ctx} {n d m κ : Γ.ι → ℕ}

theorem intAt {l : Γ.ι → List Bool} {o : Γ.ι → ℕ} (hκ : PolyU Γ κ) (hl : Poly Γ l) (ho : PolyU Γ o) :
    Poly Γ fun i => intAt (κ i) (l i) (o i) :=
  have h := un_mul (m := fun _ => 64) (const _) hκ
  resize_small ((list_take_un h (list_drop_un (h.un_mul ho) hl)).nat_ofBits.int_natCast.int_bmod ((const 2).nat_pow h))
    (.int_abs_le_two_pow h.bd) fun _ => abs_intAt_le ..

@[poly] public theorem matAt {l : Γ.ι → List Bool} {o r c : Γ.ι → ℕ} (hκ : PolyU Γ κ) (hl : Poly Γ l) (ho : PolyU Γ o)
    (hr : PolyU Γ r) (hc : PolyU Γ c) : Poly Γ fun i => matAt (κ i) (l i) (o i) (r i) (c i) := by
  have h : Poly (Γ.all fun i => Fin (r i) × Fin (c i)) fun p => p.2.1 := var
  exact resize_small (matrix_ext (.fin hr) (.fin hc) <| intAt hκ.weaken hl.weaken <| ho.weaken.un_add <|
    (hc.weaken.un_mul (h.fst.un_fin_val hr.bd.weaken)).un_add (h.snd.un_fin_val hc.bd.weaken))
    (.finPi hr.bd (.finPi hc.bd (.int_abs_le_two_pow ((PBd.const 64).mul hκ.bd)))) fun _ _ _ => abs_intAt_le ..

theorem intBits {z : Γ.ι → ℤ} (hκ : PolyU Γ κ) (hz : Poly Γ z) : Poly Γ fun i => intBits (κ i) (z i) := by
  poly [MLWE.intBits]

theorem rowBits {v : ∀ i, Fin (n i) → ℤ} (hκ : PolyU Γ κ) (hv : Poly Γ v) :
    Poly Γ fun i => (List.finRange (n i)).flatMap fun j => MLWE.intBits (κ i) (v i j) :=
  list_flatMap hv.enum_of_fun (intBits hκ.weaken (hv.weaken.app var))

public theorem rowsBits {l : ∀ i, List (Fin (n i) → ℤ)} (hκ : PolyU Γ κ) (hl : Poly Γ l) :
    Poly Γ fun i => rowsBits (κ i) (l i) := hl.list_flatMap (rowBits hκ.weaken var)

end QL.Poly
