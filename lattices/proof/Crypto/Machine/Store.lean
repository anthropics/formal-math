/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Words.Word
public import Crypto.Words.Vector
import Crypto.Words.Memory

/-! # Stores: setting a register, the result, the start -/

namespace Crypto.Prog

/-- The store with a bit in data register `d`. -/
public abbrev Store.setBit (C : Store) (d : ℕ) (m : Bool) : Store :=
  { C with regs := writeAt C.regs d [bitW m] }

namespace Store

/-- The store with data register `d` set. -/
@[expose] public def setReg (C : Store) (d : ℕ) (w : Word) : Store := { C with regs := Function.update C.regs d w }

/-- The store with address register `a` set. -/
@[expose] public def setAddr (C : Store) (a v : ℕ) : Store := { C with aregs := Function.update C.aregs a v }

variable (C : Store) (d a v : ℕ) (w : Word)

@[simp] public theorem setReg_regs : (C.setReg d w).regs = Function.update C.regs d w := rfl
@[simp] public theorem setReg_aregs : (C.setReg d w).aregs = C.aregs := rfl
@[simp] public theorem setReg_mem : (C.setReg d w).mem = C.mem := rfl
@[simp] public theorem setAddr_regs : (C.setAddr a v).regs = C.regs := rfl
@[simp] public theorem setAddr_aregs : (C.setAddr a v).aregs = Function.update C.aregs a v := rfl
@[simp] public theorem setAddr_mem : (C.setAddr a v).mem = C.mem := rfl

end Store

/-! ## The result -/

/-- The `m` bits at the address in address register 0. -/
public abbrev Store.result (C : Store) (m : ℕ) : BitVec m := readBits C.mem (C.aregs 0) m

/-- The `m` words at the address in address register 0. -/
@[expose] public def Store.words (C : Store) (m : ℕ) : Fin m → Word := fun j => C.mem (C.aregs 0 + j)

public theorem Store.ofFn_words (C : Store) (m : ℕ) : List.ofFn (C.words m) = readWords C.mem (C.aregs 0) m :=
  List.ext_getElem (by simp [readWords]) fun _ _ _ => by simp [readWords, words]

public theorem Store.bitsOfWords_words (C : Store) {m b : ℕ} (h : Crypto.words b ≤ m) :
    bitsOfWords b (C.words m) = C.result b := by
  have := le_words_mul b
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  rw [result, readBits, ← ofFn_words, ← bitsOfWords]
  simp only [getLsbD_bitsOfWords, testBit_natOfWords, words]
  rw [dite_eq_left (by omega), dite_eq_left (by omega)]

@[simp] public theorem Store.answered_nil (C : Store) (v n : ℕ) (y : BitVec 0) : C.answered v n y = C := by
  simp [Store.answered, toWords, Crypto.words, wordBits, Store.write]

/-- An answer is the result if register 0 points at it. -/
public theorem Store.result_answered {C : Store} {v n m : ℕ} (h : m = 0 ∨ C.aregs 0 = v + Crypto.words n)
    (y : BitVec m) : (C.answered v n y).result m = y := by
  obtain rfl | h := h
  exacts [Subsingleton.elim .., (congrArg (readBits _ · m) h).trans (readBits_writeAt ..)]

/-! ## The start -/

/-- The memory that holds a list from address 0 on. -/
@[expose] public def memOf (l : List Word) : ℕ → Word := fun i => l.getD i 0

public theorem mem_start (ps : List ℕ) (l : List Word) : (Store.start ps l).mem = memOf l := rfl

/-- The memory from address `a` on. -/
@[expose] public def memFrom (a : ℕ) (μ : ℕ → Word) : ℕ → Word := fun i => μ (a + i)

@[simp] public theorem memFrom_memFrom (a b : ℕ) (μ : ℕ → Word) : memFrom b (memFrom a μ) = memFrom (a + b) μ :=
  funext fun _ => congrArg μ (Nat.add_assoc ..).symm

@[simp] public theorem memFrom_zero (μ : ℕ → Word) : memFrom 0 μ = μ := funext fun _ => congrArg μ (Nat.zero_add _)

@[simp] public theorem memFrom_memOf (a : ℕ) (l : List Word) : memFrom a (memOf l) = memOf (l.drop a) := by
  funext i; simp [memFrom, memOf]

/-- Zeros after the input make no difference. -/
public theorem Store.start_congr {l l' : List Word} (h : wordsNum l = wordsNum l') (ps : List ℕ) :
    Store.start ps l = .start ps l' := by
  suffices memOf l = memOf l' from congrArg (fun μ => { Store.start ps [] with mem := μ, input := μ }) this
  refine funext fun j => BitVec.eq_of_getLsbD_eq fun i (hi : i < 64) => ?_
  have bit (l : List Word) : (memOf l j).getLsbD i = (wordsNum l).testBit (64 * j + i) := by
    simp [testBit_wordsNum, memOf, wordBits, Nat.mul_add_div, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  rw [bit, bit, h]

/-- A register that is not told holds zero. -/
public theorem Store.start_append_zero (ps : List ℕ) (l : List Word) : Store.start (ps ++ [0]) l = .start ps l := by
  refine congrArg (Store.mk _ · _ _) (funext fun a => ?_)
  simp only [writeAt_apply, List.length_append]
  grind

/-- The address registers of a start store hold the parameters. -/
public theorem aregs_start_le {ps : List ℕ} {M : ℕ} (h : ∀ p ∈ ps, p ≤ M) (input : List Word) (j : ℕ) :
    (Store.start ps input).aregs j ≤ M := by
  simp only [Store.start, writeAt]; split
  · cases e : ps[j - 1]? with
    | none => exact Nat.zero_le _
    | some p => exact h p (List.mem_of_getElem? e)
  · exact Nat.zero_le _

end Crypto.Prog
