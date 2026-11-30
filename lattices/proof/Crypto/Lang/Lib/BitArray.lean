/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Lib.Vec
import Batteries.Data.BitVec.Lemmas

/-! # Bit strings kept one bit in each word: packing, counting

No index is computed on words, so the lengths are not bounded. -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {n k : ℕ}

/-- Words from their bits. -/
@[expose] public proc packWords {k : ℕ} (size k) (in m : vec k (vec 64)) (var y : vec k) :=
  word : for bits in m, w in y do
    w := 0
    for b in rev bits do w := (w <<< 1) ||| b

theorem den_word (z : Fin 64 → Bool) (w : Word) :
    ⟦packWords.word⟧ { bits := fun j => bitW (z j) } { w } = .done { w := .ofFnLE z } := by
  run_proc [packWords.word]
  refine congrArg (fun x => ITree.done (x, ())) ((foldl_eq (fun k => BitVec.ofFnLE z >>> (64 - k))
    (BitVec.ushiftRight_eq_zero le_rfl).symm fun i => BitVec.eq_of_getLsbD_eq fun j (hj : j < 64) => ?_).trans rfl)
  have bit (b : Bool) : (bitW b).getLsbD j = (j = 0 && b) := by cases b <;> simp [hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofFnLE, bit]
  rcases j with _ | j
  · simp [show 63 - i.1 < 64 by omega, Fin.rev]
  · simp [hj, show 63 - i.1 + (j + 1) = 64 - i.1 + j by omega]

theorem den_packWords (z : Fin k → Fin 64 → Bool) (y : Fin k → Word) :
    ⟦packWords⟧ { m := fun i j => bitW (z i j) } { y } = .done { y := fun i => .ofFnLE (z i) } := by
  run_proc [packWords, den_word]

/-- The words of the string of the bits in `m`. -/
@[expose] public proc packBits {n k : ℕ} (h : n ≤ k * 64) (size n k) (in m : vec n) (var y : vec k) :=
  var t : vec (k * 64)
  copy m t[0 ..+ n]
  packWords (chunk k 64 t) y

public theorem den_packBits (h : n ≤ k * 64) (z : Fin n → Bool) (y : Fin k → Word) :
    ⟦packBits h⟧ { m := fun i => bitW (z i) } { y } = .done { y := wordsOfBits k (.ofFnLE z) } := by
  run_proc [packBits]
  rw [show (Shape.Iso.chunk k 64 .one).hom _ =
      fun (i : Fin k) (j : Fin 64) => bitW ((BitVec.ofFnLE z).getLsbD (64 * i + j)) from
    funext₂ fun i j => by simp [splice, BitVec.getLsbD_ofFnLE, Nat.add_comm]; split <;> rfl, den_packWords]
  exact congrArg (fun x => ITree.done (x, ())) (funext fun i => BitVec.eq_of_getLsbD_eq fun j (hj : j < 64) => by
    simp [hj])

/-- The same for words that are known to be bits. -/
public theorem den_packBits_of (h : n ≤ k * 64) (z : Fin n → Bool) {m : Fin n → Word} (bits : ∀ i, m i = bitW (z i))
    (y : Fin k → Word) : ⟦packBits h⟧ { m } { y } = .done { y := wordsOfBits k (.ofFnLE z) } :=
  funext bits ▸ den_packBits h z y

/-- The first `n` bits of `x`. -/
@[expose] public proc unpackBits {n k : ℕ} (h : n ≤ k * 64) (size n k) (in x : vec k) (var m : vec n) :=
  var t : vec (k * 64)
  for w in x, bits in chunk k 64 t do
    for j in range 64, b in bits do b := (w >>> j) &&& 1
  copy t[0 ..+ n] m

public theorem den_unpackBits (h : n ≤ k * 64) (x : Fin k → Word) (m : Fin n → Word) :
    ⟦unpackBits h⟧ { x } { m } = .done { m := fun i => bitW ((natOfWords x).testBit i) } := by
  run_proc [unpackBits, shiftRight_and_one]
  refine congrArg (fun x => ITree.done (x, ())) (funext fun i => ?_)
  simp [slice, testBit_natOfWords, show i / 64 < k by omega, Fin.divNat, Fin.modNat, -BitVec.getLsbD_eq_getElem]

/-- A bit written to a vector of one word is its first bit. -/
public theorem bitsOfWords_bitW (y : Fin 1 → Word) (z : Bool) :
    bitsOfWords 1 (Function.update y 0 (bitW z)) = .ofBool z := by
  rw [show Function.update y 0 (bitW z) = fun _ => bitW z from funext fun i => by simp [Fin.fin_one_eq_zero i]]
  cases z <;> decide

/-- The number whose binary digits are the lowest bits of the words. -/
@[expose] public def natOfBits (x : Fin n → Word) : ℕ := ∑ i, 2 ^ i.1 * ((x i).getLsbD 0).toNat

public theorem natOfBits_lt (x : Fin n → Word) : natOfBits x < 2 ^ n := by
  induction n with
  | zero => simp [natOfBits]
  | succ n ih =>
    have := ih fun i => x i.castSucc
    have := Nat.mul_le_mul_left (2 ^ n) (Bool.toNat_le ((x (.last n)).getLsbD 0))
    simp only [natOfBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at *; omega

/-- Add one; `c` is the carry. -/
@[expose] public proc increment {n : ℕ} (size n) (var x : vec n) (var c : word) :=
  c := 1
  for b in x do
    let s := b &&& c
    b := b ^^^ c
    c := s

public theorem den_increment (x : Fin n → Word) (c : Word) : ∃ y d,
    ⟦increment⟧ {} { x, c } = .done { x := y, c := bitW d } ∧ natOfBits y + 2 ^ n * d.toNat = natOfBits x + 1 := by
  run_proc [increment]
  obtain ⟨d, e, h⟩ := foldl_inv (n := n) (s := (x, (1 : Word), ()))
    (f := fun s i => (Function.update s.1 i (s.1 i ^^^ s.2.1), s.1 i &&& s.2.1, s.2.2))
    (fun k s => ∃ d, s.2.1 = bitW d ∧ natOfBits s.1 + 2 ^ k * d.toNat = natOfBits x + 1) ⟨true, rfl, by simp⟩
    fun i (z, c, ()) ⟨d, (e : c = _), h⟩ => by
      subst e
      have split (y : Fin n → Word) :=
        Finset.add_sum_erase _ (fun i => 2 ^ i.1 * ((y i).getLsbD 0).toNat) (Finset.mem_univ i)
      refine ⟨(z i).getLsbD 0 && d, by cases d; exacts [by simp, by simpa using shiftRight_and_one (z i) 0], ?_⟩
      rw [← h, natOfBits, natOfBits, ← split, ← split]
      dsimp only
      rw [Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
      cases d <;> cases hz : (z i).getLsbD 0 <;> simp [hz, -BitVec.getLsbD_eq_getElem, pow_succ] <;> omega
  exact ⟨_, d, congrArg _ (Prod.ext rfl (Prod.ext e rfl)), h⟩

end Crypto.Lang
