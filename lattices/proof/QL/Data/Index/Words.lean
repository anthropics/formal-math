/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Hiding
public import PaperDetails.Common.ProgramCode
public import QLStatement.Base.Model.Lawful
public import QL.Data.Index.List
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
import Crypto.Util.NatBits
public import QL.Data.Index.Pack

/-! # Polynomial time: words of the trusted machine -/

public section

namespace QL

open Crypto

instance {n : ℕ} : Enc.Injective (BitVec n) := ⟨fun _ _ h => BitVec.eq_of_toNat_eq (Enc.Injective.inj h)⟩
instance : Enc.Injective Op := ⟨fun f g h => by cases f <;> cases g <;> first | rfl | exact absurd h (by decide)⟩

theorem leafCount_bitVec {n : ℕ} (x : BitVec n) : leafCount x ≤ 2 * n + 1 := leafCount_nat_le_of_lt x.isLt

variable {Γ : Ctx} {n a : Γ.ι → ℕ} {x : ∀ i, BitVec (n i)} {ws : Γ.ι → List Word}

theorem Small.bitVec (hn : PBd Γ n) : Small Γ (fun i => BitVec (n i)) fun _ _ => True :=
  .of_le (by poly) fun _ x _ => leafCount_bitVec x

theorem Small.word : Small Γ (fun _ => Word) fun _ _ => True := bitVec (.const 64)

instance injMachineGate : Enc.Injective Crypto.Gate := ⟨fun g g' => by cases g <;> cases g' <;> decide⟩

namespace Poly

/-- The size of a string of bits is given by its width. -/
theorem bv_resize (h : Poly Γ x) (hn : PBd Γ n) : Poly Γ x := h.resize_small (.bitVec hn) fun _ => trivial

/-- The size of a list of words is given by its length. -/
theorem words_resize (h : Poly Γ ws) (hn : PBd Γ n) (le : ∀ i, (ws i).length ≤ n i) : Poly Γ ws :=
  h.resize_small (Small.word.list hn) fun i => ⟨le i, fun _ _ => trivial⟩

@[poly] theorem bv_toNat (h : Poly Γ x) : Poly Γ fun i => (x i).toNat := h

@[poly] theorem bv_ofNat (hn : PolyU Γ n) (ha : Poly Γ a) : Poly Γ fun i => BitVec.ofNat (n i) (a i) :=
  bv_resize ((ha.nat_mod ((const 2).nat_pow hn)).of_enc fun _ => rfl) hn.bd

@[poly] theorem bv_zero : Poly Γ fun i => (0 : BitVec (n i)) :=
  (const (0 : ℕ)).of_enc fun _ => congrArg enc BitVec.toNat_zero.symm

@[poly] theorem bv_getLsbD (h : Poly Γ x) (ha : Poly Γ a) : Poly Γ fun i => (x i).getLsbD (a i) :=
  h.bv_toNat.nat_testBit ha

/-- A word is computed from the list of its bits. -/
private theorem bv_of_list {l : Γ.ι → List Bool} (h : Poly Γ l) (len : ∀ i, (l i).length = n i)
    (bit : ∀ i j, j < n i → (l i).getD j false = (x i).getLsbD j) : Poly Γ x := by
  refine h.nat_ofBits.of_enc fun i => congrArg enc (Nat.eq_of_testBit_eq fun j => ?_)
  rw [List.testBit_foldr_bit, BitVec.testBit_toNat]
  obtain lt | ge := lt_or_ge j (n i)
  · exact bit i j lt
  · rw [BitVec.getLsbD_of_ge _ _ ge, List.getD_eq_default _ _ ((len i).trans_le ge)]

/-- A word whose bits are computed. -/
theorem bv_of_bits (hn : PolyU Γ n) (h : Poly (Γ.ext (fun _ => ℕ) fun i j => j < n i) fun p => (x p.1).getLsbD p.2.1) :
    Poly Γ x := by
  have bits : Poly Γ fun i => (List.range (n i)).map (x i).getLsbD :=
    hn.list_range.list_map (h.extMono fun _ _ => List.mem_range.1)
  exact (bv_of_list bits (by simp) fun i j hj => by simp [hj]).bv_resize hn.bd

@[poly] theorem bv_ofFnLE {f : ∀ i, Fin (n i) → Bool} (hn : PolyU Γ n)
    (h : Poly (Γ.ext (fun i => Fin (n i)) fun _ _ => True) fun p => f p.1 p.2.1) :
    Poly Γ fun i => BitVec.ofFnLE (f i) :=
  (bv_of_list (hn.list_ofFn h) (by simp) fun i j hj => by simp [hj, BitVec.getElem_ofFnLE]).bv_resize hn.bd

section
variable {x y : Γ.ι → Word} (hx : Poly Γ x) (hy : Poly Γ y)
include hx hy

private theorem w_add : Poly Γ fun i => x i + y i :=
  (bv_ofNat (un_const 64) (hx.bv_toNat.nat_add hy.bv_toNat)).congr fun _ => by simp [BitVec.ofNat_add]
private theorem w_sub : Poly Γ fun i => x i - y i :=
  (bv_ofNat (un_const 64) (((const (2 ^ 64)).nat_sub hy.bv_toNat).nat_add hx.bv_toNat)).congr fun _ =>
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat])
private theorem w_mul : Poly Γ fun i => x i * y i :=
  (bv_ofNat (un_const 64) (hx.bv_toNat.nat_mul hy.bv_toNat)).congr fun _ => by simp [BitVec.ofNat_mul]
private theorem w_div : Poly Γ fun i => x i / y i :=
  (hx.bv_toNat.nat_div hy.bv_toNat).of_enc fun _ => congrArg enc BitVec.toNat_udiv.symm
private theorem w_mod : Poly Γ fun i => x i % y i :=
  (hx.bv_toNat.nat_mod hy.bv_toNat).of_enc fun _ => congrArg enc BitVec.toNat_umod.symm
private theorem w_and : Poly Γ fun i => x i &&& y i :=
  bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_and]; poly)
private theorem w_or : Poly Γ fun i => x i ||| y i := bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_or]; poly)
private theorem w_xor : Poly Γ fun i => x i ^^^ y i :=
  bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_xor]; poly)
private theorem w_shl : Poly Γ fun i => x i <<< (y i).toNat :=
  bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_shiftLeft]; poly)
private theorem w_shr : Poly Γ fun i => x i >>> (y i).toNat :=
  bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_ushiftRight]; poly)
private theorem w_sra : Poly Γ fun i => (x i).sshiftRight (y i).toNat :=
  bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last]; poly)
private theorem w_rotl : Poly Γ fun i => (x i).rotateLeft (y i).toNat :=
  bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_rotateLeft]; poly)

end

private theorem eval_eq (f : Op) (x y : Word) : f.eval x y =
    if f = .add then x + y else if f = .sub then x - y else if f = .mul then x * y else
    if f = .mulh then BitVec.ofNat wordBits (x.toNat * y.toNat / 2 ^ wordBits) else
    if f = .udiv then x / y else if f = .urem then x % y else if f = .and then x &&& y else if f = .or then x ||| y else
    if f = .xor then x ^^^ y else if f = .shl then x <<< y.toNat else if f = .shr then x >>> y.toNat else
    if f = .sra then x.sshiftRight y.toNat else if f = .rotl then x.rotateLeft y.toNat else
    if f = .popcnt then BitVec.ofNat wordBits ((List.range wordBits).countP fun i => x.getLsbD i) else
    if f = .clz then BitVec.ofNat wordBits (wordBits - x.toNat.size) else
    if f = .eq then if x = y then 1 else 0 else if x.toNat < y.toNat then 1 else 0 := by cases f <;> rfl

@[poly] theorem op_eval {f : Γ.ι → Op} {x y : Γ.ι → Word} (hf : Poly Γ f) (hx : Poly Γ x) (hy : Poly Γ y) :
    Poly Γ fun i => (f i).eval (x i) (y i) := by
  simp only [eval_eq]
  poly [w_add hx hy, w_sub hx hy, w_mul hx hy, w_div hx hy, w_mod hx hy, w_and hx hy, w_or hx hy, w_xor hx hy,
    w_shl hx hy, w_shr hx hy, w_sra hx hy, w_rotl hx hy]

@[poly] theorem words (ha : Poly Γ a) : Poly Γ fun i => words (a i) := by
  simp only [words_eq]
  poly

@[poly] theorem un_words (ha : PolyU Γ a) : PolyU Γ fun i => Crypto.words (a i) :=
  .of_le ha.toPoly.words ha fun _ => words_le _

@[poly] theorem wordsNum (h : Poly Γ ws) : Poly Γ fun i => wordsNum (ws i) := by
  have lt (l : List Word) : Crypto.wordsNum l < 2 ^ (64 * l.length) := Crypto.wordsNum_lt l
  have hn : PolyU Γ fun i => 64 * (ws i).length := by poly
  refine (bv_of_bits (x := fun i => Crypto.wordsBits (ws i) (64 * (ws i).length)) hn ?_).of_enc fun i =>
    congrArg enc (Nat.mod_eq_of_lt (lt _))
  simp only [getLsbD_wordsBits]
  poly

@[poly] theorem wordsBits (h : Poly Γ ws) (hn : PolyU Γ n) : Poly Γ fun i => wordsBits (ws i) (n i) :=
  bv_ofNat hn h.wordsNum

@[poly] theorem toWords (hn : PolyU Γ n) (h : Poly Γ x) : Poly Γ fun i => toWords (x i) := by
  exact words_resize (hn.un_words.list_range.list_map (f := fun i j => (x i).extractLsb' (wordBits * j) wordBits)
    (bv_of_bits (un_const 64) (by simp only [BitVec.getLsbD_extractLsb']; poly))) hn.un_words.bd
    fun _ => by simp [Crypto.toWords]

end Poly

open Common (word)

@[poly] theorem poly_bitList {Γ : Ctx} {b : Γ.ι → ℕ} {x : ∀ i, BitVec (b i)} (hb : PolyU Γ b) (h : Poly Γ x) :
    Poly Γ fun i => bitList (x i) := by poly [bitList]

theorem poly_word {Γ : Ctx} {b : Γ.ι → ℕ} {l : Γ.ι → List Bool} (hb : PolyU Γ b) (h : Poly Γ l) :
    Poly Γ fun i => word (b i) (l i) :=
  .bv_ofFnLE hb (by poly)

end QL
