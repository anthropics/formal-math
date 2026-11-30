/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Within
public import Crypto.Lang.Program.Poly
import Crypto.Asm.LogSound
import Mathlib.Data.Nat.Size
public import QL.Tactic.Small

/-! # A level computed from several parameters

A program of the library `Crypto` is told one number, its level. `Par.before` puts code in front of it that computes the
level
from up to four parameters by sums, products, logarithms and powers. -/

public section

namespace QL.Machine

open Crypto Crypto.Asm Crypto.Lang Code Code.Reaches
open Prog (Store awt)

/-- Expressions in four parameters. -/
inductive Par : Type
  | par (i : Fin 4)
  | lit (k : Fin 3)
  | add (x y : Par)
  | mul (x y : Par)
  | log2 (x : Par)
  | pow (b x : Par)

namespace Par

/-- The value. -/
@[expose] def eval (ρ : Fin 4 → ℕ) : Par → ℕ
  | par i => ρ i
  | lit k => k
  | add x y => x.eval ρ + y.eval ρ
  | mul x y => x.eval ρ * y.eval ρ
  | log2 x => (x.eval ρ).log2
  | pow b x => b.eval ρ ^ x.eval ρ

/-- The values of all parts are at most `T`. -/
@[expose] def Below (ρ : Fin 4 → ℕ) (T : ℕ) : Par → Prop
  | par i => ρ i ≤ T
  | lit k => k ≤ T
  | add x y => x.Below ρ T ∧ y.Below ρ T ∧ x.eval ρ + y.eval ρ ≤ T
  | mul x y => x.Below ρ T ∧ y.Below ρ T ∧ x.eval ρ * y.eval ρ ≤ T
  | log2 x => x.Below ρ T
  | pow b x => b.Below ρ T ∧ x.Below ρ T ∧ 0 < b.eval ρ ∧ b.eval ρ ^ x.eval ρ ≤ T

/-- The number of parts. -/
@[expose] def size : Par → ℕ
  | par _ | lit _ => 1
  | add x y | mul x y | pow x y => x.size + y.size + 1
  | log2 x => x.size + 1

/-- One round of a power: count `a + 2` down and multiply `a` by `a + 1`. -/
@[expose] def round (a : ℕ) : Code Empty Empty :=
  atom (.asub (a + 2) (.lit 1)) ;; atom (.acopy (a + 3) (.reg a)) ;; atom (.aset a (.lit 0)) ;;
    Macro.mulAdd a (.reg (a + 3)) (.reg (a + 1)) 0 (a + 4)

/-- Code that leaves the value in address register `a`, using the registers above. -/
@[expose] def code : Par → ℕ → Code Empty Empty
  | par i, a => atom (.acopy a (.reg (i + 1)))
  | lit k, a => atom (.acopy a (.lit k))
  | add x y, a => x.code a ;; y.code (a + 1) ;; (Macro.addA a (.reg (a + 1)) 0 (a + 2)).body
  | mul x y, a => x.code (a + 1) ;; y.code (a + 2) ;; atom (.aset a (.lit 0)) ;;
      Macro.mulAdd a (.reg (a + 1)) (.reg (a + 2)) 0 (a + 3)
  | log2 x, a => x.code (a + 1) ;; Macro.log2 a (.reg (a + 1)) 0 (a + 2)
  | pow b x, a => b.code (a + 1) ;; x.code (a + 2) ;; atom (.aset a (.lit 1)) ;;
      whileNot (.eq (.reg (a + 2)) (.lit 0)) (round a)

variable {ρ : Fin 4 → ℕ} {T a : ℕ} {C : Store} {e : Par}

theorem Below.eval_le (h : e.Below ρ T) : e.eval ρ ≤ T := by
  induction e with
  | par | lit => exact h
  | add | mul => exact h.2.2
  | log2 _ ih => exact (Nat.log2_le_self _).trans (ih h)
  | pow =>
    obtain ⟨-, -, -, le⟩ := h
    exact le

theorem Below.mono {T' : ℕ} (h : e.Below ρ T) (hT : T ≤ T') : e.Below ρ T' := by
  induction e with
  | par | lit => exact h.trans hT
  | add _ _ ihx ihy | mul _ _ ihx ihy =>
    obtain ⟨hx, hy, le⟩ := h
    exact ⟨ihx hx, ihy hy, le.trans hT⟩
  | log2 _ ih => exact ih h
  | pow _ _ ihb ihx =>
    obtain ⟨hb, hx, pos, le⟩ := h
    exact ⟨ihb hb, ihx hx, pos, le.trans hT⟩

/-! ## The code computes the value -/

theorem _root_.Crypto.Prog.awt_le_of_lt {a x : ℕ} (h : a < 2 ^ (wordBits + x)) : awt a ≤ x :=
  Nat.sub_le_of_le_add (Prog.wt_le_iff.2
    ⟨x.succ_pos, h.trans_le (Nat.pow_le_pow_right two_pos (by unfold wordBits; omega))⟩)

theorem awt_le {x : ℕ} (h : x ≤ T) : awt x ≤ T := (Prog.awt_le_self x).trans h

private theorem succ_le_sq (T : ℕ) : T + 1 ≤ (T + 1) ^ 2 := Nat.le_self_pow (by decide) _

private theorem sq_le_cube (T : ℕ) : (T + 1) ^ 2 ≤ (T + 1) ^ 3 := Nat.pow_le_pow_right T.succ_pos (by decide)

private theorem succ_le_cube (T : ℕ) : T + 1 ≤ (T + 1) ^ 3 := (succ_le_sq T).trans (sq_le_cube T)

private theorem reaches_round {x b k : ℕ} (hx : C.aregs a = x) (hb : C.aregs (a + 1) = b) (hk : C.aregs (a + 2) = k)
    (h : x * b ≤ T) (hx' : x ≤ T) (hb' : b ≤ T) :
    Reaches (.temps 0 a) (round a) C fun D n => D.aregs a = x * b ∧ D.aregs (a + 1) = b ∧ D.aregs (a + 2) = k - 1 ∧
      n ≤ 31 * (T + 1) ^ 2 := by
  refine atom_seq (by simp) (atom_seq (by simp) (atom_seq (by simp) ?_))
  refine (Macro.reaches_mulAdd (T := T) (N := T) (A := 0) (B := x) (K := b) (by omega) (by simp; omega)
    (by simp; omega) (by simp) (by simp [hx]) (by simp [hb]) (.inl hx') (.inl hb') (.inl (by omega))
    (by omega)).use (by write_set) fun D n ⟨product, steps⟩ frame => ⟨by omega, ?_, ?_, ?_⟩
  · rw [frame.aregs _ (by simp)]
    simp [hb]
  · rw [frame.aregs _ (by simp)]
    simp [hk]
  · have copy : awt x ≤ T := awt_le hx'
    have square : T + 1 ≤ (T + 1) ^ 2 := succ_le_sq T
    simp only [Atom.steps, Atom.act, hk]
    simp [hx]
    omega

/-- The loop of a power: `x` rounds. -/
private theorem reaches_power {b x : ℕ} (one : C.aregs a = 1) (hb : C.aregs (a + 1) = b) (hx : C.aregs (a + 2) = x)
    (pos : 0 < b) (hb' : b ≤ T) (hx' : x ≤ T) (h : b ^ x ≤ T) :
    Reaches (.temps 0 a) (whileNot (.eq (.reg (a + 2)) (.lit 0)) (round a)) C fun D n =>
      D.aregs a = b ^ x ∧ n ≤ 35 * (T + 1) ^ 3 := by
  have pow_le {i} (hi : i ≤ x) : b ^ i ≤ T := (Nat.pow_le_pow_right pos hi).trans h
  have square : T + 1 ≤ (T + 1) ^ 2 := succ_le_sq T
  refine whileNot (fun i D n => D.aregs a = b ^ i ∧ D.aregs (a + 1) = b ∧ D.aregs (a + 2) = x - i ∧
    n ≤ i * (34 * (T + 1) ^ 2)) x ⟨one, hb, hx, by simp⟩ ?_ ?_
  · rintro i hi D n ⟨power, base, left, steps⟩
    refine ⟨by simp [left]; omega, (reaches_round power base left (pow_le hi) (pow_le hi.le) hb').mono ?_⟩
    rintro E m ⟨power', base', left', steps'⟩
    refine ⟨power', base', left', ?_⟩
    simp [Nat.add_mul]
    omega
  · rintro D n ⟨power, -, left, steps⟩
    have rounds : n ≤ 34 * (T + 1) ^ 3 :=
      calc n ≤ (T + 1) * (34 * (T + 1) ^ 2) := steps.trans (Nat.mul_le_mul_right _ (hx'.trans T.le_succ))
        _ = 34 * (T + 1) ^ 3 := by ring
    have cube : (T + 1) ^ 2 ≤ (T + 1) ^ 3 := sq_le_cube T
    refine ⟨by simp [left], power, ?_⟩
    simp
    omega

/-- The parameters stay where temporary registers are written. -/
theorem keep {D : Store} (ha : 5 ≤ a) (f : Agree (temps 0 a) C D) (hρ : ∀ i : Fin 4, C.aregs (i + 1) = ρ i)
    (i : Fin 4) : D.aregs (i + 1) = ρ i := (f.aregs _ (by simp; omega)).trans (hρ i)

/-- From any register `a ≥ 5` on, the code of `e` computes the value in `40 (T + 1)³` steps for each part. -/
private def Evaluates (ρ : Fin 4 → ℕ) (T : ℕ) (e : Par) : Prop :=
  ∀ ⦃a : ℕ⦄ ⦃C : Store⦄, 5 ≤ a → (∀ i : Fin 4, C.aregs (i + 1) = ρ i) →
    Reaches (.temps 0 a) (e.code a) C fun D n => D.aregs a = e.eval ρ ∧ n ≤ e.size * (40 * (T + 1) ^ 3)

section
variable {x y : Par}

/-- Two operands are computed into the registers `b` and `b + 1`, then `c` runs. -/
private theorem Evaluates.operands (hx : Evaluates ρ T x) (hy : Evaluates ρ T y) {b : ℕ} (ha : 5 ≤ a) (hb : a ≤ b)
    (hρ : ∀ i : Fin 4, C.aregs (i + 1) = ρ i) {c : Code Empty Empty} {P : Store → ℕ → Prop}
    (h : ∀ D n, D.aregs b = x.eval ρ → D.aregs (b + 1) = y.eval ρ → n ≤ (x.size + y.size) * (40 * (T + 1) ^ 3) →
      Reaches (.temps 0 a) c D fun E m => P E (n + m)) :
    Reaches (.temps 0 a) (x.code b ;; y.code (b + 1) ;; c) C P := by
  refine seq ((hx (ha.trans hb) hρ).use (by write_set) ?_)
  rintro D n ⟨first, hn⟩ frame
  refine seq ((hy (by omega) (keep (ha.trans hb) frame hρ)).use (by write_set) ?_)
  rintro E m ⟨second, hm⟩ frame'
  have steps : n + m ≤ (x.size + y.size) * (40 * (T + 1) ^ 3) := by rw [Nat.add_mul]; omega
  exact (h E (n + m) ((frame'.aregs _ (by simp)).trans first) second steps).mono fun _ _ hP => Nat.add_assoc .. ▸ hP

private theorem Evaluates.add (hx : Evaluates ρ T x) (hy : Evaluates ρ T y) (h : (x.add y).Below ρ T) :
    Evaluates ρ T (x.add y) := fun a C ha hρ => by
  obtain ⟨-, right, -⟩ := h
  refine hx.operands hy ha le_rfl hρ fun D n first second hn => ?_
  refine (Macro.reaches_addA (T := T) (N := T) (b := .reg (a + 1)) (by omega) (by simp; omega) first second
    (.inl right.eval_le) right.eval_le).use (by write_set) fun E m ⟨value, hm⟩ _ => ⟨value, ?_⟩
  have cube := succ_le_cube T
  rw [Macro.cost, Macro.addSteps] at hm
  rw [size, Nat.add_mul]
  omega

private theorem Evaluates.mul (hx : Evaluates ρ T x) (hy : Evaluates ρ T y) (h : (x.mul y).Below ρ T) :
    Evaluates ρ T (x.mul y) := fun a C ha hρ => by
  obtain ⟨left, right, product⟩ := h
  refine hx.operands hy ha a.le_succ hρ fun D n first second hn => atom_seq (by simp) ?_
  refine (Macro.reaches_mulAdd (T := T) (N := T) (A := 0) (B := x.eval ρ) (K := y.eval ρ) (by omega)
    (by simp; omega) (by simp; omega) (by simp) (by simp [first]) (by simp [second])
    (.inl left.eval_le) (.inl right.eval_le) (.inl (by omega))
    (max_le product (max_le left.eval_le right.eval_le))).use (by write_set) fun E m ⟨value, hm⟩ _ => ⟨?_, ?_⟩
  · rw [value, Nat.zero_add, eval]
  · have cube := succ_le_cube T
    rw [size, Nat.add_mul, Atom.steps]
    omega

private theorem Evaluates.log2 (hx : Evaluates ρ T x) (h : x.Below ρ T) : Evaluates ρ T x.log2 := fun a C ha hρ => by
  refine seq ((hx (by omega) hρ).use (by write_set) fun D n ⟨operand, hn⟩ _ => ?_)
  refine (Macro.reaches_log2 (T := T) (N := T) (b := .reg (a + 1)) (by omega) operand (.inl h.eval_le)
    h.eval_le).use (by write_set) fun E m ⟨value, hm⟩ _ => ⟨value, ?_⟩
  have cube := succ_le_cube T
  rw [size, Nat.add_mul]
  omega

private theorem Evaluates.pow (hx : Evaluates ρ T x) (hy : Evaluates ρ T y) (h : (x.pow y).Below ρ T) :
    Evaluates ρ T (x.pow y) := fun a C ha hρ => by
  obtain ⟨base, exponent, pos, power⟩ := h
  refine hx.operands hy ha a.le_succ hρ fun D n first second hn => atom_seq (by simp) ?_
  refine (reaches_power (by simp) (by simp [first]) (by simp [second]) pos base.eval_le exponent.eval_le power).mono ?_
  rintro E m ⟨value, hm⟩
  have one : 1 ≤ (T + 1) ^ 3 := Nat.one_le_pow _ _ T.succ_pos
  refine ⟨value, ?_⟩
  rw [size, Nat.add_mul, Atom.steps]
  omega

end

/-- A copy of a number up to `T` fits into the allowance of one part. -/
private theorem copy_fits {x : ℕ} (h : x ≤ T) : 1 + awt x ≤ 40 * (T + 1) ^ 3 := by
  have weight : awt x ≤ T := awt_le h
  have cube := succ_le_cube T
  omega

private theorem Below.evaluates (h : e.Below ρ T) : Evaluates ρ T e := by
  induction e with
  | par i => exact fun a C _ hρ => .atom (by simp) ⟨by simp [hρ, eval], by simpa [hρ, size] using copy_fits h⟩
  | lit k => exact fun a C _ _ => .atom (by simp) ⟨by simp [eval], by simpa [size] using copy_fits h⟩
  | add x y ihx ihy => exact (ihx h.1).add (ihy h.2.1) h
  | mul x y ihx ihy => exact (ihx h.1).mul (ihy h.2.1) h
  | log2 x ih => exact (ih h).log2 h
  | pow b x ihb ihx => exact (ihb h.1).pow (ihx h.2.1) h

theorem reaches (e : Par) (ha : 5 ≤ a) (hρ : ∀ i : Fin 4, C.aregs (i + 1) = ρ i) (h : e.Below ρ T) :
    Reaches (.temps 0 a) (e.code a) C fun D n => D.aregs a = e.eval ρ ∧ n ≤ e.size * (40 * (T + 1) ^ 3) :=
  h.evaluates ha hρ

/-! ## Several expressions -/

/-- The expressions have the values `xs`, and their parts are at most `T`. -/
@[expose] def Values (ρ : Fin 4 → ℕ) (T : ℕ) (es : List Par) (xs : List ℕ) : Prop :=
  List.Forall₂ (fun e x => e.eval ρ = x ∧ e.Below ρ T) es xs

theorem Values.le {es xs} (h : Values ρ T es xs) : ∀ x ∈ xs, x ≤ T := by
  induction h with
  | nil => nofun
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨h.1 ▸ h.2.eval_le, ih⟩

/-- Code that leaves the values in the address registers from `a` on. -/
@[expose] def codes : List Par → ℕ → Code Empty Empty
  | [], _ => skip
  | e :: es, a => e.code a ;; codes es (a + 1)

theorem reaches_codes {es xs} (ha : 5 ≤ a) (hρ : ∀ i : Fin 4, C.aregs (i + 1) = ρ i) (h : Values ρ T es xs) :
    Reaches (.temps 0 a) (codes es a) C fun D n =>
      (∀ i < xs.length, D.aregs (a + i) = xs.getD i 0) ∧ n ≤ (es.map size).sum * (40 * (T + 1) ^ 3) := by
  induction h generalizing a C with
  | nil => exact .skip ⟨nofun, Nat.zero_le _⟩
  | cons he _ ih =>
    obtain ⟨value, below⟩ := he
    refine seq ((reaches _ ha hρ below).use le_rfl ?_)
    rintro D n ⟨first, hn⟩ frame
    refine (ih (by omega) (keep ha frame hρ)).use (by write_set) ?_
    rintro E m ⟨rest, hm⟩ frame'
    constructor
    · rintro (_ | i) hi
      · exact (frame'.aregs _ (by simp)).trans (first.trans value)
      · exact Nat.add_right_comm a 1 i ▸ rest i (by simpa using hi)
    · rw [List.map_cons, List.sum_cons, Nat.add_mul]
      omega

/-! ## Numerals and multiples -/

/-- A number, from its binary digits. -/
@[expose] def num : ℕ → Par := Nat.binaryRec (lit 0) fun b _ x => ((lit 2).mul x).add (lit (bif b then 1 else 0))

private theorem num_bit {b : Bool} {k : ℕ} (h : k = 0 → b) :
    num (k.bit b) = ((lit 2).mul (num k)).add (lit (bif b then 1 else 0)) := Nat.binaryRec_eq _ _ (.inr h)

@[simp] theorem eval_num (k : ℕ) : (num k).eval ρ = k := by
  induction k using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih =>
    rw [num_bit h]
    cases b <;> simp [eval, ih, Nat.bit]

theorem below_num {k : ℕ} (h : k ≤ T) (h₂ : 2 ≤ T) : (num k).Below ρ T := by
  induction k using Nat.binaryRec' with
  | zero => exact T.zero_le
  | bit b k hb ih =>
    rw [num_bit hb]
    cases b <;> simp [Below, eval, Nat.bit] at * <;> grind

theorem size_num (k : ℕ) : (num k).size = 4 * k.size + 1 := by
  induction k using Nat.binaryRec' with
  | zero => rfl
  | bit b k h ih =>
    rw [num_bit h, Nat.size_bit (Nat.bit_ne_zero_iff.2 h)]
    simp only [size, ih]
    omega

/-- `k` times `x`; for `k = 0` nothing is computed. -/
@[expose] def times (k : ℕ) (x : Par) : Par := if k = 0 then lit 0 else (num k).mul x

@[simp] theorem eval_times (k : ℕ) : (times k e).eval ρ = k * e.eval ρ := by
  unfold times
  split <;> simp [eval, *]

theorem below_times {k : ℕ} (h₂ : 2 ≤ T) (h : 0 < k → k ≤ T ∧ e.Below ρ T ∧ k * e.eval ρ ≤ T) :
    (times k e).Below ρ T := by
  unfold times
  split
  · exact T.zero_le
  · obtain ⟨factor, below, product⟩ := h (by omega)
    exact ⟨below_num factor h₂, below, by rwa [eval_num]⟩

theorem size_times (k : ℕ) : (times k e).size ≤ 4 * k.size + e.size + 2 := by
  unfold times
  split <;> simp [size, size_num]
  omega

/-! ## The overhead of the code -/

variable {Ω Ξ : Type}

/-- Compute the level, then run `c`. -/
@[expose] def before (e : Par) (c : Code Ω Ξ) : Code Ω Ξ := (e.code 5 ;; atom (.acopy 1 (.reg 5))).lift ;; c

private theorem overhead_lift_seq_le {c d : Code Empty Empty} {m n : ℕ} (hc : (c.lift : Code Ω Ξ).overhead ≤ m)
    (hd : (d.lift : Code Ω Ξ).overhead ≤ n) : ((c ;; d).lift : Code Ω Ξ).overhead ≤ m + n :=
  (overhead_seq_le ..).trans (Nat.add_le_add hc hd)

private theorem overhead_code (e : Par) (a : ℕ) : ((e.code a).lift : Code Ω Ξ).overhead ≤ e.size * 100 := by
  induction e generalizing a with
  | par => exact of_decide_eq_true (by kernel_rfl)
  | lit k => fin_cases k <;> exact of_decide_eq_true (by kernel_rfl)
  | add _ _ ihx ihy | mul _ _ ihx ihy | pow _ _ ihx ihy =>
    rw [size, Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    exact overhead_lift_seq_le (ihx _) (overhead_lift_seq_le (ihy _) (of_decide_eq_true (by kernel_rfl)))
  | log2 _ ih =>
    rw [size, Nat.add_mul]
    exact overhead_lift_seq_le (ih _) (of_decide_eq_true (by kernel_rfl))

theorem overhead_codes (es : List Par) (a : ℕ) : ((codes es a).lift : Code Ω Ξ).overhead ≤ (es.map size).sum * 100 := by
  induction es generalizing a with
  | nil => exact of_decide_eq_true (by kernel_rfl)
  | cons e es ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mul]
    exact overhead_lift_seq_le (e.overhead_code a) (ih _)

theorem overhead_before (e : Par) (c : Code Ω Ξ) : (e.before c).overhead ≤ e.size * 100 + 1 + c.overhead :=
  (overhead_seq_le ..).trans
    (Nat.add_le_add_right (overhead_lift_seq_le (e.overhead_code 5) (of_decide_eq_true (by kernel_rfl))) _)

/-- The parameters as a function. -/
@[expose] def params (ps : List ℕ) (i : Fin 4) : ℕ := ps.getD i 0

theorem aregs_start (ps : List ℕ) (l : List Word) (i : Fin 4) : (Store.start ps l).aregs (i + 1) = params ps i := by
  simp [Store.start, writeAt, params]

end Par

variable {Ω Ξ : Type}

theorem hostFree_par (e : Par) (a : ℕ) : (e.code a).hostFree := by
  induction e generalizing a with
  | par | lit => rfl
  | add _ _ ih ih' | mul _ _ ih ih' | pow _ _ ih ih' =>
    exact hostFree_seq.2 ⟨ih _, hostFree_seq.2 ⟨ih' _, by kernel_rfl⟩⟩
  | log2 _ ih => exact hostFree_seq.2 ⟨ih _, by kernel_rfl⟩

theorem avoids_codes {q names} (es : List Par) (a : ℕ) : (Par.codes es a).Avoids q names := by
  induction es generalizing a with
  | nil => trivial
  | cons e _ ih => exact ⟨avoids_of_hostFree (hostFree_par e a), ih _⟩

theorem avoids_before {q names} (e : Par) {c : Asm.Code Ω Ξ} (h : c.Avoids q names) : (e.before c).Avoids q names :=
  ⟨avoids_lift.2 ⟨avoids_of_hostFree (hostFree_par e 5), trivial⟩, h⟩

end QL.Machine
