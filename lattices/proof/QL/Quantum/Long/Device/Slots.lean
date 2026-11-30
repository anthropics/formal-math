/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Asm.MacroSound
import Crypto.Words.WriteAt
public import QL.Host.Device.Main
import QL.Num.Logs.Basic

/-! # Sixteen numbers are read from memory; sums, powers of two, levels -/

public section

namespace QL.Long.Slots

open Crypto Crypto.Asm Code Code.Reaches
open Prog (Store awt)

/-! ## The texts -/

/-- `a := 2 a` -/
@[expose] def dbl (a : ℕ) : Code Empty Empty := atom (.acopy 40 (.reg a)) ;; (Macro.addA a (.reg 40) 3 42).body

/-- The bit `p` of data register 0 is appended to the number in address register `10 + p % 16`. -/
@[expose] def bitStep (p : ℕ) : Code Empty Empty :=
  dbl (10 + p % 16) ;; atom (.op .shr 2 (.reg 0) (.lit (.ofNat _ p))) ;; atom (.op .and 2 (.reg 2) (.lit 1)) ;;
    atom (.aadd (10 + p % 16) (.reg 2))

/-- The bits below `p`, the highest first. -/
@[expose] def bitSteps : ℕ → Code Empty Empty
  | 0 => skip
  | p + 1 => bitStep p ;; bitSteps p

/-- The given number of address registers, from 10 on, are cleared. -/
@[expose] def clear : ℕ → Code Empty Empty
  | 0 => skip
  | f + 1 => atom (.aset (10 + f) (.lit 0)) ;; clear f

/-- The words below the address in register 8, down to that in register 6, are read and cleared. -/
@[expose] def horner : Code Empty Empty :=
  clear 16 ;;
    whileNot (.eq (.reg 8) (.reg 6))
      (atom (.asub 8 (.lit 1)) ;; atom (.ld 0 (.reg 8)) ;; atom (.st (.reg 8) (.lit 0)) ;; bitSteps 64)

/-- Two to the power in register `r` is added to register `d`. -/
@[expose] def addPow (d r : ℕ) : Code Empty Empty :=
  atom (.aset 38 (.lit 1)) ;; whileNot (.eq (.reg r) (.lit 0)) (atom (.asub r (.lit 1)) ;; dbl 38) ;;
    (Macro.addA d (.reg 38) 3 42).body

/-- The level from the four numbers in the registers from `r` on. -/
@[expose] def lev (d r : ℕ) : Asm.Code Empty Empty :=
  atom (.acopy d (.reg (r + 3))) ;; addPow d (r + 2) ;; addPow d (r + 1) ;; addPow d r

variable {C : Store} {T a v : ℕ}

/-! ## Sums and powers of two -/

private theorem reaches_add {r x : ℕ} (ha : a < 40) (hr : r < 42) (ne : r ≠ a) (hv : C.aregs a = v)
    (hx : C.aregs r = x) (h : v + x ≤ T) :
    Reaches (.addr a 3 42) (Macro.addA a (.reg r) 3 42).body C fun D n =>
      D.aregs a = v + x ∧ n ≤ 4 + 6 * x := by
  have apart : ∀ s ∈ insert a (Set.Ici 42), (Operand.reg r : AOp) ≠ .reg s := by
    rintro s hs ⟨⟩
    simp at hs
    omega
  refine (Macro.reaches_addA (T := T) (N := x) (by omega) apart hv hx (.inl (by omega)) le_rfl).mono
    fun D n ⟨sum, steps⟩ => ⟨sum, steps.trans ?_⟩
  simp only [Macro.cost, Macro.addSteps]
  omega

private theorem reaches_dbl (ha : a < 40) (hv : C.aregs a = v) (h : 2 * v ≤ T) :
    Reaches (.addr a 3 40) (dbl a) C fun D n => D.aregs a = 2 * v ∧ n ≤ 5 + 6 * v + awt T := by
  have copy_le : awt v ≤ awt T := Prog.awt_mono (by omega)
  refine atom_seq (by simp) ?_
  refine (reaches_add (T := T) (v := v) (x := v) ha (by decide) ha.ne' (by simp [hv, ha.ne]) (by simp [hv])
    (by omega)).use (by write_set) fun D n ⟨sum, steps⟩ _ => ⟨by omega, ?_⟩
  simp only [Atom.steps, Operand.eval_reg, hv] at *
  omega

/-- After `i` rounds of doubling. -/
private structure Doubled (d r e v i : ℕ) (D : Store) : Prop where
  counter : D.aregs r = e - i
  power : D.aregs 38 = 2 ^ i
  target : D.aregs d = v

private theorem reaches_addPow {d r e : ℕ} (hr : r < d) (hd : d < 38) (he : C.aregs r = e) (hv : C.aregs d = v)
    (h : 2 ^ e + v ≤ T) :
    Reaches ⟨cells (Set.Ici 3) (insert r (insert d (Set.Ici 38))) ∅, 0⟩ (addPow d r) C fun D n =>
      D.aregs d = 2 ^ e + v ∧ n ≤ 40 * T * (1 + awt T) := by
  have exponent_lt : e < 2 ^ e := Nat.lt_two_pow_self
  have counter_ne : r ≠ 38 := by omega
  refine atom_seq (by simp) (seq ?_)
  refine whileNot (fun i D n => Doubled d r e v i D ∧ n ≤ 20 * 2 ^ i * (1 + awt T)) e
    ⟨⟨by simp [he, counter_ne], by simp, by simp [hv, hd.ne]⟩, by simp⟩ ?_ ?_
  · rintro i hi D n ⟨⟨counter, power, target⟩, steps⟩
    have power_le : 2 ^ (i + 1) ≤ 2 ^ e := Nat.pow_le_pow_right two_pos hi
    have power_pos : 0 < 2 ^ i := i.two_pow_pos
    refine ⟨by simp [counter]; omega, atom_seq (by simp) ?_⟩
    refine (reaches_dbl (T := T) (v := 2 ^ i) (by decide) (by simp [power, counter_ne.symm]) (by omega)).use
      (by write_set) fun E m ⟨doubled, more⟩ same => ⟨⟨?_, by omega, ?_⟩, ?_⟩
    · rw [same.aregs _ (by simp; omega)]
      simp [counter]
      omega
    · rw [same.aregs _ (by simp; omega)]
      simp [target, hr.ne']
    · simp [Nat.pow_succ]
      linarith [Nat.le_mul_of_pos_left (awt T) power_pos]
  · rintro D n ⟨⟨counter, power, target⟩, steps⟩
    refine ⟨by simp [counter], ?_⟩
    refine (reaches_add (T := T) (by omega) (by decide) hd.ne' target power (by omega)).use (by write_set)
      fun E m ⟨sum, more⟩ _ => ⟨by omega, ?_⟩
    simp
    linarith [Nat.mul_le_mul_right (awt T) (le_of_add_le_left h), (T * awt T).zero_le]

theorem reaches_lev {d r a b j L : ℕ} (hr : r + 3 < d) (hd : d < 38) (ha : C.aregs r = a) (hb : C.aregs (r + 1) = b)
    (hj : C.aregs (r + 2) = j) (hL : C.aregs (r + 3) = L) (h : Machine.packed a b j L ≤ T) :
    Reaches ⟨cells (Set.Ici 3) (insert d (Set.Ico r (r + 3) ∪ Set.Ici 38)) ∅, 0⟩ (lev d r) C fun D n =>
      D.aregs d = Machine.packed a b j L ∧ n ≤ 121 * (T + 1) * (1 + awt T) := by
  unfold Machine.packed at *
  have first_le : 2 ^ j + L ≤ T := le_trans (le_add_left (Nat.le_add_left ..)) h
  have second_le : 2 ^ b + (2 ^ j + L) ≤ T := (Nat.le_add_left ..).trans h
  have copy_le : awt L ≤ awt T := Prog.awt_mono ((Nat.le_add_left ..).trans first_le)
  have kept (i) (hi : i < 3 := by decide) : ((Atom.acopy d (.reg (r + 3))).act C).aregs (r + i) = C.aregs (r + i) := by
    simp [show r + i ≠ d by omega]
  refine atom_seq (by simp) (seq ?_)
  refine (reaches_addPow (T := T) (e := j) (v := L) (by omega) hd ((kept 2).trans hj) (by simp [hL]) first_le).use
    (by write_set) fun D₁ n₁ ⟨sum₁, steps₁⟩ same₁ => seq ?_
  have hb₁ : D₁.aregs (r + 1) = b := (same₁.aregs _ (by simp; omega)).trans ((kept 1).trans hb)
  have ha₁ : D₁.aregs r = a := (same₁.aregs _ (by simp; omega)).trans ((kept 0).trans ha)
  refine (reaches_addPow (T := T) (by omega) hd hb₁ sum₁ second_le).use (by write_set)
    fun D₂ n₂ ⟨sum₂, steps₂⟩ same₂ => ?_
  have ha₂ : D₂.aregs r = a := (same₂.aregs _ (by simp; omega)).trans ha₁
  refine (reaches_addPow (T := T) (by omega) hd ha₂ sum₂ h).use (by write_set) fun D₃ n₃ ⟨sum₃, steps₃⟩ _ => ⟨sum₃, ?_⟩
  simp only [Atom.steps, Operand.eval_reg, hL, Nat.mul_assoc, Nat.add_mul, Nat.mul_add] at *
  omega

/-! ## Reading sixteen numbers -/

/-- The registers that the reading of a word writes. -/
private abbrev wordFoot : WriteSet := .temps 2 10

/-- The numbers as far as the bits from `g` on determine them. -/
private def Read (x : ℕ → ℕ) (g : ℕ) (D : Store) : Prop := ∀ f < 16, D.aregs (10 + f) = x f / 2 ^ ((g + 15 - f) / 16)

/-- The sum of these numbers, which pays for the doublings. -/
private def sofar (x : ℕ → ℕ) (g : ℕ) : ℕ := ∑ f ∈ Finset.range 16, x f / 2 ^ ((g + 15 - f) / 16)

/-- A further bit at least doubles one of the numbers. -/
private theorem sofar_succ (x : ℕ → ℕ) (g : ℕ) : sofar x (g + 1) + x (g % 16) / 2 ^ (g / 16) / 2 ≤ sofar x g := by
  have mem : g % 16 ∈ Finset.range 16 := Finset.mem_range.2 (Nat.mod_lt _ (by decide))
  have others : ∑ f ∈ (Finset.range 16).erase (g % 16), x f / 2 ^ ((g + 1 + 15 - f) / 16) =
      ∑ f ∈ (Finset.range 16).erase (g % 16), x f / 2 ^ ((g + 15 - f) / 16) := Finset.sum_congr rfl fun f hf => by
    simp only [Finset.mem_erase, Finset.mem_range] at hf
    congr 2
    omega
  rw [sofar, sofar, ← Finset.add_sum_erase _ _ mem, ← Finset.add_sum_erase _ _ mem, others,
    show (g + 1 + 15 - g % 16) / 16 = g / 16 + 1 by omega, show (g + 15 - g % 16) / 16 = g / 16 by omega, pow_succ,
    ← Nat.div_div_eq_div_mul]
  omega

private theorem sofar_le {x : ℕ → ℕ} (hx : ∀ f < 16, x f ≤ T) (g : ℕ) : sofar x g ≤ 16 * T :=
  (Finset.sum_le_card_nsmul _ _ T fun f hf => (Nat.div_le_self ..).trans (hx f (Finset.mem_range.1 hf))).trans_eq
    (by simp)

private theorem reaches_bitStep {x : ℕ → ℕ} {i : ℕ} {p : ℕ} (hp : p < 64) (hx : ∀ f < 16, x f ≤ T)
    (bit : (C.regs 0).getLsbD p = (x (p % 16)).testBit (4 * i + p / 16)) (h : Read x (64 * i + (p + 1)) C) :
    Reaches wordFoot (bitStep p) C fun D n => Read x (64 * i + p) D ∧
      n + 6 * sofar x (64 * i + (p + 1)) ≤ 8 + awt T + 6 * sofar x (64 * i + p) := by
  have slot_lt : p % 16 < 16 := Nat.mod_lt _ (by decide)
  obtain ⟨y, hy⟩ : ∃ y, y = x (p % 16) / 2 ^ (4 * i + p / 16) := ⟨_, rfl⟩
  have before : C.aregs (10 + p % 16) = y / 2 := by
    rw [h _ slot_lt, hy, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    congr 2
    omega
  have value_le : y ≤ T := hy ▸ (Nat.div_le_self ..).trans (hx _ slot_lt)
  have low_bit : (C.regs 0).toNat >>> p % 2 = y % 2 := by
    rw [hy, Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit, ← Nat.toNat_testBit, ← bit]
    rfl
  have appended : 2 * (y / 2) + y % 2 = y := by omega
  have shift : p % 2 ^ 64 = p := Nat.mod_eq_of_lt (by omega)
  refine seq ((reaches_dbl (T := T) (by omega) before (by omega)).use (by write_set) fun D n ⟨doubled, steps⟩ same =>
    ?_)
  have word : D.regs 0 = C.regs 0 := same.regs _ (by simp)
  refine atom_seq (by simp) (atom_seq (by simp) (.atom (by simp) ⟨fun f hf => ?_, ?_⟩))
  all_goals simp [Op.eval, word, doubled, shift, low_bit, appended]
  · obtain rfl | ne := eq_or_ne f (p % 16)
    · rw [Function.update_self, hy]
      congr 2
      omega
    · rw [Function.update_of_ne (by omega), same.aregs _ (by simp; omega), h f hf]
      congr 2
      omega
  · have grown := sofar_succ x (64 * i + p)
    rw [show (64 * i + p) % 16 = p % 16 by omega, show (64 * i + p) / 16 = 4 * i + p / 16 by omega, ← hy,
      Nat.add_assoc] at grown
    omega

private theorem reaches_bitSteps {x : ℕ → ℕ} {i : ℕ} (p : ℕ) (hp : p ≤ 64) (hx : ∀ f < 16, x f ≤ T)
    (bit : ∀ p < 64, (C.regs 0).getLsbD p = (x (p % 16)).testBit (4 * i + p / 16)) (h : Read x (64 * i + p) C) :
    Reaches wordFoot (bitSteps p) C fun D n => Read x (64 * i) D ∧
      n + 6 * sofar x (64 * i + p) ≤ p * (8 + awt T) + 6 * sofar x (64 * i) := by
  induction p generalizing C with
  | zero => exact .skip ⟨h, by simp⟩
  | succ p ih =>
    refine seq ((reaches_bitStep hp hx (bit p hp) h).use le_rfl fun D n ⟨read, steps⟩ same => ?_)
    refine (ih (by omega) (same.regs 0 (by simp) ▸ bit) read).mono fun E m ⟨read', steps'⟩ => ⟨read', ?_⟩
    rw [Nat.add_one_mul p]
    omega

private theorem reaches_clear (n : ℕ) : Reaches ⟨cells ∅ (Set.Ico 10 (10 + n)) ∅, 0⟩ (clear n) C fun D m =>
    (∀ f < n, D.aregs (10 + f) = 0) ∧ m = n := by
  induction n generalizing C with
  | zero => exact .skip ⟨nofun, rfl⟩
  | succ n ih =>
    refine atom_seq (by simp) (ih.use (by write_set) fun D m ⟨zero, steps⟩ same => ⟨fun f hf => ?_, ?_⟩)
    · obtain rfl | ne := eq_or_ne f n
      · rw [same.aregs _ (by simp)]
        simp
      · exact zero f (by omega)
    · simp [steps, Nat.add_comm]

/-- The registers of the parameters stay. -/
abbrev aboveTold : WriteSet := ⟨cells .univ (Set.Ici 5) .univ, 0⟩

/-- The words from `k + j` on have been read and cleared. -/
private structure Consumed (x : ℕ → ℕ) (k R : ℕ) (μ : ℕ → Word) (j : ℕ) (D : Store) : Prop where
  start : D.aregs 6 = k
  pointer : D.aregs 8 = k + j
  read : Read x (64 * j) D
  mem : ∀ v, D.mem v = if k + j ≤ v ∧ v < k + R then 0 else μ v

private theorem reaches_word {x : ℕ → ℕ} {k R j : ℕ} {μ : ℕ → Word} (hx : ∀ f < 16, x f ≤ T) (hj : j < R)
    (bit : ∀ p < 64, (μ (k + j)).getLsbD p = (x (p % 16)).testBit (4 * j + p / 16)) (h : Consumed x k R μ (j + 1) C) :
    Reaches aboveTold (atom (.asub 8 (.lit 1)) ;; atom (.ld 0 (.reg 8)) ;; atom (.st (.reg 8) (.lit 0)) ;; bitSteps 64)
      C fun D n => Consumed x k R μ j D ∧
        n + 6 * sofar x (64 * (j + 1)) ≤ 3 + 64 * (8 + awt T) + 6 * sofar x (64 * j) := by
  obtain ⟨start, pointer, read, mem⟩ := h
  refine atom_seq (by simp) (atom_seq (by simp) (atom_seq (by simp) ?_))
  refine (reaches_bitSteps (T := T) (x := x) (i := j) 64 le_rfl hx (fun p hp => ?_) fun f hf => ?_).use
    (by write_set) fun D n ⟨read', steps⟩ same => ⟨⟨?_, ?_, read', fun v => ?_⟩, ?_⟩
  · simpa [pointer, mem] using bit p hp
  · simpa [show 10 + f ≠ 8 by omega, Nat.mul_succ] using read f hf
  · rw [same.aregs _ (by simp)]
    simp [start]
  · rw [same.aregs _ (by simp)]
    simp [pointer]
  · rw [same.mem _ id]
    simp only [Atom.act, Operand.eval, Store.write, writeAt_single_ite]
    simp [pointer, mem]
    grind
  · simp [Nat.mul_succ]
    omega

/-- Word `i` holds the bits `4 i` to `4 i + 3` of the sixteen numbers `x`; the time is linear in them. -/
theorem reaches_horner {x : ℕ → ℕ} {k R Z : ℕ} (hx : ∀ f < 16, x f ≤ T ∧ x f < 2 ^ (4 * R)) (h₆ : C.aregs 6 = k)
    (h₈ : C.aregs 8 = k + R) (hZ : k + R + 1 ≤ 40 * Z)
    (bit : ∀ i < R, ∀ p < 64, (C.mem (k + i)).getLsbD p = (x (p % 16)).testBit (4 * i + p / 16)) :
    Reaches aboveTold horner C fun D n => (∀ f < 16, D.aregs (10 + f) = x f) ∧
      (∀ v, D.mem v = if k ≤ v ∧ v < k + R then 0 else C.mem v) ∧
      n ≤ 2 ^ 20 * (Z * (1 + awt T) + T) := by
  refine seq ((reaches_clear 16).use (by write_set) ?_)
  rintro C' _ ⟨zero, rfl⟩ same
  have first : Consumed x k R C.mem R C' := by
    refine ⟨(same.aregs _ (by simp)).trans h₆, (same.aregs _ (by simp)).trans h₈, fun f hf => ?_, fun v => ?_⟩
    · rw [zero f hf, show (64 * R + 15 - f) / 16 = 4 * R by omega, Nat.div_eq_of_lt (hx f hf).2]
    · simp [same.mem v id]
  refine whileNot (fun i D n => Consumed x k R C.mem (R - i) D ∧
    n ≤ i * (600 * (1 + awt T)) + 6 * sofar x (64 * (R - i))) R ⟨first, by simp⟩ ?_ ?_
  · rintro i hi D n ⟨consumed, steps⟩
    obtain ⟨j, hj⟩ : ∃ j, R - i = j + 1 := ⟨R - i - 1, by omega⟩
    rw [hj] at consumed steps
    rw [show R - (i + 1) = j by omega]
    refine ⟨by simp [consumed.start, consumed.pointer], ?_⟩
    refine (reaches_word (fun f hf => (hx f hf).1) (by omega) (bit j (by omega)) consumed).mono
      fun E m ⟨consumed', more⟩ => ⟨consumed', ?_⟩
    simp [Nat.succ_mul i]
    omega
  · rintro D n ⟨⟨start, pointer, read, mem⟩, steps⟩
    refine ⟨by simp [start, pointer], fun f hf => ?_, by simpa using mem, ?_⟩
    · simpa [show (15 - f) / 16 = 0 by omega] using read f hf
    · have words : (R + 1) * (600 * (1 + awt T)) ≤ 2 ^ 20 * (Z * (1 + awt T)) := by logs [R + 1 ≤ 40 * Z]
      have numbers := sofar_le (fun f hf => (hx f hf).1) (64 * (R - R))
      simp only [Nat.succ_mul R, Test.size] at *
      omega

end QL.Long.Slots
