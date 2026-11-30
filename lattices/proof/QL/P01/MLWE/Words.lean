/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Data.Words
public import QLStatement.P01.Text.Decoding.Samples
import QL.Comb.List.Blocks
import QL.Num.Bits.Basic

/-! # Instances and keys of Module-LWE as words -/

namespace QL.MLWE

open Crypto Machine

variable {κ D m n L : ℕ}

public theorem matAt_inputBits (x : InstanceWord κ D m n) (hL : κ * (1 + m * D * n + m * n) ≤ L) :
    matAt κ (inputBits L x.words) 0 1 1 = x.1.mat ∧ matAt κ (inputBits L x.words) 1 (m * D) n = x.2.1.mat ∧
      matAt κ (inputBits L x.words) (1 + m * D * n) m n = x.2.2.mat := by
  refine ⟨?_, matAt_of_infix _ _ _ (length_toWords_mat _) ?_, ?_⟩
  · simpa [InstanceWord.words] using matAt_of_infix x.1 [] (toWords x.2.1 ++ toWords x.2.2) (o := 0) rfl
      (le_trans (Nat.mul_le_mul_left _ (by omega)) hL)
  · exact le_trans (Nat.mul_le_mul_left _ (by omega)) hL
  · simpa [InstanceWord.words] using matAt_of_infix x.2.2 (toWords x.1 ++ toWords x.2.1) []
      (by simp only [List.length_append, length_toWords_mat, Nat.mul_add]) hL

theorem one_lt_bound (hκ : 1 ≤ κ) : |(1 : ℤ)| < 2 ^ (64 * κ - 1) := one_lt_pow₀ one_lt_two (by omega)

theorem abs_pairRows_lt (hκ : 1 ≤ κ) {p : Pair D m n} (h₁ : ∀ i j, |p.1 i j| < 2 ^ (64 * κ - 1))
    (h₂ : ∀ i j, |p.2 i j| < 2 ^ (64 * κ - 1)) (i j) : |pairRows p i j| < 2 ^ (64 * κ - 1) := by
  unfold pairRows
  induction i using Fin.addCases with
  | left i => simpa using one_lt_bound hκ
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.addCases
    exacts [(Fin.append_left ..).symm ▸ h₁ _ j, (Fin.append_right ..).symm ▸ h₂ _ j]

public theorem isKeyWord_keyBits (hκ : 1 ≤ κ) {p : Pair D m n} (h₁ : ∀ i j, |p.1 i j| < 2 ^ (64 * κ - 1))
    (h₂ : ∀ i j, |p.2 i j| < 2 ^ (64 * κ - 1)) : IsKeyWord (κ := κ) (word _ (keyBits κ p)) p.1 p.2 := by
  funext i
  rw [keyBits, mat_word hκ fun v hv => ?_]
  · simp; rfl
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    exact abs_pairRows_lt hκ h₁ h₂ i

public theorem spells_listBits {ℓ : ℕ} (hκ : 1 ≤ κ) {l : List (Pair D m n)} (hl : l.length ≤ ℓ)
    (h : ∀ p ∈ l, (∀ i j, |p.1 i j| < 2 ^ (64 * κ - 1)) ∧ ∀ i j, |p.2 i j| < 2 ^ (64 * κ - 1)) :
    ListWord.Spells (κ := κ) (ℓ := ℓ) (word _ (listBits κ l)) {p | p ∈ l} := by
  have hm := mat_word (r := 1 + ℓ * (1 + (D + m))) hκ
    (rows := 1 :: l.flatMap fun p => List.ofFn (pairRows p)) fun v hv j => by
      simp only [List.mem_cons, List.mem_flatMap, List.mem_ofFn] at hv
      obtain rfl | ⟨p, hp, i, rfl⟩ := hv
      exacts [one_lt_bound hκ, abs_pairRows_lt hκ (h p hp).1 (h p hp).2 i j]
  have hb (j : Fin ℓ) : ListWord.block (κ := κ) (word _ (listBits κ l)) j = (l[j.1]?.map pairRows).getD 0 := by
    funext i
    rw [ListWord.block, listBits, hm, Fin.val_natAdd, finProdFinEquiv_apply_val, Nat.add_comm 1 (_ + _ * _),
      List.getD_cons_succ, Nat.add_comm _ (_ * _), List.getD_eq_getElem?_getD, getElem?_flatMap (by simp) i.isLt]
    cases l[j.1]? <;> simp
  refine ⟨hm _, fun j => ?_, fun p hp => ?_⟩
  · rw [hb]
    cases e : l[j.1]?
    exacts [.inl rfl, .inr ⟨_, List.mem_of_getElem? e, rfl⟩]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    exact ⟨⟨j, hj.trans_le hl⟩, by simp [hb, hj]⟩

end QL.MLWE

namespace QL.Poly

open MLWE

variable {Γ : Ctx} {n d m κ : Γ.ι → ℕ}

theorem pairRows {p : ∀ i, Pair (d i) (m i) (n i)} (hn : PolyU Γ n) (hp : Poly Γ p) : Poly Γ fun i => pairRows (p i) :=
  fin_append (vecCons (pi_one (.fin hn) (const _)) vecEmpty) (fin_append hp.fst hp.snd)

@[poly] public theorem keyBits {p : ∀ i, Pair (d i) (m i) (n i)} (hκ : PolyU Γ κ) (hn : PolyU Γ n) (hp : Poly Γ p) :
    Poly Γ fun i => keyBits (κ i) (p i) := rowsBits hκ (pairRows hn hp).ofFn_fun

@[poly] public theorem listBits {l : ∀ i, List (Pair (d i) (m i) (n i))} (hκ : PolyU Γ κ) (hn : PolyU Γ n)
    (hl : Poly Γ l) : Poly Γ fun i => listBits (κ i) (l i) := by poly [rowsBits, pairRows, MLWE.listBits]

theorem normSq {v : ∀ i, Fin (n i) → ℤ} (h : Poly Γ v) : Poly Γ fun i => normSq (v i) :=
  (dotProduct (const _) h h).congr fun _ => Finset.sum_congr rfl fun _ _ => (sq _).symm

theorem sum_normSq {s : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} (h : Poly Γ s) :
    Poly Γ fun i => ∑ j, QL.normSq (s i j) :=
  finset_sum (const _) (finset_univ h.enum_of_matrix) (normSq (h.weaken.matrix_app var))

@[poly] public theorem keyNormSq {p : ∀ i, Pair (d i) (m i) (n i)} (hp : Poly Γ p) :
    Poly Γ fun i => keyNormSq (p i).1 (p i).2 := hp.fst.sum_normSq.int_add hp.snd.sum_normSq

end QL.Poly
