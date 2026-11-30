/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Short.FP
public import QL.Machine.Table.Tabled
public import QL.Host.Device.Formats
import QL.Poly.Given.Held
public import QL.Poly.Given.Arguments

/-! # From the trusted machine to `Poly` -/

public section

namespace QL

open Crypto ProgramTable

/-- The interpreter: the result of a classical program that halts within `n` steps; its table is given. -/
theorem Poly.result_of_table {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word} {m n : Γ.ι → ℕ}
    {P : Γ.ι → Prog Empty Empty} (text : Poly Γ fun i => (table nofun (P i)).1)
    (number : Poly Γ fun i => (table nofun (P i)).2) (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum)
    (hi : Poly Γ input) (hm : PolyU Γ m) (hn : PolyU Γ n) (hP : ∀ i, (P i).Classical)
    (halts : ∀ i, (P i).Within .empty (ps i) 0 (n i) (· = input i)) :
    Poly Γ fun i => (P i).result .empty nofun (ps i) (input i) (m i) (n i) := by
  let M i := (ps i).sum + n i * 128
  have start : Poly Γ fun i => Config.start (table nofun (P i)).2 (ps i) (input i) := Config.start.poly number hps hi
  have run : Poly Γ fun i =>
      (step (table nofun (P i)).1 (M i) (0, []))^[n i] (.start (table nofun (P i)).2 (ps i) (input i)) :=
    poly_iterate text (by poly) (by poly) hn start fun _ => Nat.add_le_add_right (peak_start ..) _
  exact (Config.out.poly text hm run).congr fun i =>
    ((at_table nofun (P i)).result (hP i) (halts i) (by simp only [M]; omega) _).symm

/-- The same for one program. -/
theorem Poly.result {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word} {m n : Γ.ι → ℕ}
    (P : Prog Empty Empty) [Tabled nofun P] (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hP : Γ.ι → P.Classical)
    (halts : ∀ i, P.Within .empty (ps i) 0 (n i) (· = input i)) :
    Poly Γ fun i => P.result .empty nofun (ps i) (input i) (m i) (n i) := by
  have tabled : Poly Γ fun _ => table nofun P := Tabled.poly Γ
  exact .result_of_table tabled.fst tabled.snd hps le hi hm hn hP halts

/-- Polynomial time, on one input. -/
theorem PolyTime.halts {V C} (h : PolyTime V C) {input : List Crypto.Word} (some : 1 ≤ input.length) :
    V.Within .empty [input.length] 0 ((64 * input.length) ^ C) (· = input) :=
  (h.uses some).time.on

theorem length_wordsOf_pos {α : Type} [Enc α] (x : α) : 1 ≤ (wordsOf x).length := by
  have : 0 < bitSize x := (BinaryTree.size_pos _).trans_le (leafCount_le_length_bitsOf x)
  rw [wordsOf, length_toWords, words_eq]
  omega

theorem gives_wordsOf {α : Type} [Enc α] (x : α) : Gives (wordsOf x).length (wordsOf x) x :=
  have read := Machine.inputBits_pack (wordsOf x).length (bitsOf x)
  ⟨rfl, read.symm.subst (motive := (bitsOf x <+: ·))
    (prefix_bitList_word (by simpa [wordsOf, mul_comm 64] using le_words_mul _))⟩

section
variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {x : ∀ i, α i} {f : ∀ i, β i}

@[poly] theorem Poly.wordsOf (h : Poly Γ x) : Poly Γ fun i => wordsOf (x i) := by
  poly [QL.wordsOf]

/-- The number of bits of these words, with its true size. -/
theorem Poly.un_wordBits (h : Poly Γ x) : PolyU Γ fun i => 64 * (QL.wordsOf (x i)).length := by
  refine .of_bd (by poly) ((((PBd.const 2).mul h.leafCount).add (.const 64)).of_le fun i => ?_)
  have := length_bitsOf (x i)
  rw [QL.wordsOf, length_toWords, words_eq, bitSize]
  omega

/-- The object that a word spells after its first bit; the word is computed once. -/
theorem Poly.of_says {m : Γ.ι → ℕ} {r : ∀ i, BitVec (m i)} (hm : PolyU Γ m) (hr : Poly Γ r)
    (h : ∀ i, Says (r i) (f i)) : Poly Γ f := by
  have read : Poly Γ fun i => bitList (r i) := hr.share (poly_bitList hm.weaken)
  have bits := read.resize_small (Small.bool.list hm.bd) fun _ => ⟨by simp, fun _ _ => trivial⟩
  refine bits.list_tail.val_parse.of_enc fun i => ?_
  obtain ⟨rest, spelled⟩ := h i
  rw [← spelled, bitsOf_eq]
  exact BinaryTree.parse_prefixCode_append ..

end

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {x : ∀ i, α i} {f : ∀ i, β i}

/-- What a program of the trusted machine computes in polynomial time is `Poly`. -/
theorem FPBy.poly {V C} [Tabled nofun V] (h : FPBy V C x f) : Poly (.given x) f := by
  have input : Poly (.given x) fun i => wordsOf (x i) := Poly.given.wordsOf
  have time : PolyU (.given x) fun i => (64 * (wordsOf (x i)).length) ^ C := Poly.given.un_wordBits.un_pow C
  have told : PBd (.given x) fun i => [(wordsOf (x i)).length].sum := (PBd.length input).of_le fun _ => by simp
  exact .of_says time (.result V (input.list_length.cons .nil) told input time time (fun _ => h.1.classical) fun _ =>
    h.1.halts (length_wordsOf_pos _)) fun i => (h.2 i _ _ (gives_wordsOf _)).2

theorem FP.poly (h : FP x f) : Poly (.given x) f :=
  have ⟨_, _, h⟩ := h
  h.poly

end QL
