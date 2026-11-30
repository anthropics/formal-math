/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Bitwise
public import Crypto.Circuit.Garbage
import Crypto.Util.ByRecursor

/-! # Natural numbers computed from wires

A `QNat` is a number together with circuits for each window of its binary digits and static bounds on the positions
of its nonzero digits, so that only the digits that are read and may be nonzero are computed. -/

namespace Crypto.Lang

open Circ

variable {R : Ctx} {Q : List Shape} {m n : ℕ}

/-- The `n` binary digits of `v` from position `lo` on. -/
@[expose] public def digits (v lo n : ℕ) : Fin n → Bool := fun j => v.testBit (lo + j)

@[simp] public theorem digits_apply (v lo : ℕ) (j : Fin n) : digits v lo n j = v.testBit (lo + j) := rfl

public theorem testBit_toNat_toBV (x : Fin n → Bool) (j : ℕ) :
    (toBV x).toNat.testBit j = if h : j < n then x ⟨j, h⟩ else false := getLsbD_toBV x j

/-- Wires that hold `f`. -/
public abbrev Holding (R : Ctx) (Q : List Shape) (n : ℕ) (f : R.Val → Basis Q → Fin n → Bool) : Type 1 :=
  {p : Wires R [] Q (.bits n) // ∀ r q, p.get r .nil q = f r q}

/-- A number computed from the classical variables `R` and the wires `Q`. -/
public structure QNat (R : Ctx) (Q : List Shape) : Type 1 where
  val : R.Val → Basis Q → ℕ
  /-- the digits below `low` and from `width` on are zero -/
  (low width : ℕ)
  zero_of : ∀ r q j, j < low ∨ width ≤ j → (val r q).testBit j = false
  /-- the circuit for a window of digits -/
  fn : (lo n : ℕ) → Fn R Q (.bits n) fun r q => digits (val r q) lo n
  /-- wires that already hold the window, if any -/
  wires : (lo n : ℕ) → Option (Holding R Q n fun r q => digits (val r q) lo n) := fun _ _ => none

/-- A classical word from digit `lo` on. -/
@[expose] public def WExp.drop (e : WExp R []) (lo : ℕ) : WExp R [] :=
  if lo = 0 then e else .op .shr e (.lit (.ofNat _ (min lo 64)))

public theorem WExp.getLsbD_drop (e : WExp R []) (r : R.Val) (lo j : ℕ) :
    ((e.drop lo).eval r .nil).getLsbD j = (e.eval r .nil).toNat.testBit (lo + j) := by
  rw [WExp.drop]; split
  · simp [*, BitVec.getLsbD]
  · have : min lo 64 % 2 ^ 64 = min lo 64 := by index_bound
    simp only [WExp.eval, Src.get, Op.eval, BitVec.toNat_ofNat, this, BitVec.getLsbD_ushiftRight]
    rcases le_total lo 64 with h | h
    · rw [min_eq_left h]; rfl
    · rw [BitVec.getLsbD_of_ge _ _ (by simp [h]), BitVec.testBit_toNat, BitVec.getLsbD_of_ge _ _ (show 64 ≤ _ by omega)]

public theorem testBit_word (x : Word) {j : ℕ} (h : 64 ≤ j) : x.toNat.testBit j = false := BitVec.getLsbD_of_ge x j h

namespace QNat

variable (a b : QNat R Q) (r : R.Val) (q : Basis Q)

/-- A number from circuits for the windows in which its digits may be nonzero. -/
@[expose] public def clip (val : R.Val → Basis Q → ℕ) (low width : ℕ)
    (zero_of : ∀ r q j, j < low ∨ width ≤ j → (val r q).testBit j = false)
    (fn : (lo n : ℕ) → low ≤ lo → lo + n ≤ width → Fn R Q (.bits n) fun r q => digits (val r q) lo n) : QNat R Q where
  val; low; width; zero_of
  fn lo n :=
    if h : max lo low < min (lo + n) width then
      ((fn (max lo low) (min (lo + n) width - max lo low) (le_max_right ..) (by index_bound)).at (max lo low - lo)
        (by index_bound)).cast fun r q => funext fun j => by
          simp only [splice, digits]; split
          · congr 1; omega
          · exact (zero_of r q _ (by index_bound)).symm
    else .zero fun r q => funext fun j => zero_of r q _ (by index_bound)

/-- A function of a window of digits. -/
@[expose] public def use {t : Shape} {f : R.Val → Basis [.bits m] → t.Val Bool} (lo : ℕ) (A : Fn R [.bits m] t f) :
    Fn R Q t fun r q => f r (digits (a.val r q) lo m, ()) :=
  match a.wires lo m with
  | some p => (A.subst (.cons p.1 .nil) fun _ _ => List.pairwise_singleton ..).cast (by simp [p.2])
  | none => (a.fn lo m).bind (A.on (.cons .z .nil))

/-- A function of a window of each of two numbers. -/
@[expose] public def use₂ {t : Shape} {f : R.Val → Basis [.bits m, .bits n] → t.Val Bool} (lo lo' : ℕ)
    (A : Fn R [.bits m, .bits n] t f) :
    Fn R Q t fun r q => f r (digits (a.val r q) lo m, digits (b.val r q) lo' n, ()) :=
  let second (p : Holding R Q m fun r q => digits (a.val r q) lo m) :=
    ((b.fn lo' n).bind (A.subst (.cons p.1.up (.cons (.var .z) .nil)) fun r w => by
      simp [Args.Distinct])).cast (by simp [p.2])
  match a.wires lo m, b.wires lo' n with
  | some p, some p' =>
    if h : p.1.apart? p'.1 then
      (A.subst (.cons p.1 (.cons p'.1 .nil)) fun _ _ => List.pairwise_pair.2 (Wires.apart_of_apart? h)).cast
        (by simp [p.2, p'.2])
    else second p
  | some p, none => second p
  | none, some p' => ((a.fn lo m).bind (A.subst (.cons (.var .z) (.cons p'.1.up .nil)) fun r w => by
      simp [Args.Distinct])).cast (by simp [p'.2])
  | none, none => ((a.fn lo m).bind (((b.fn lo' n).on (.tail _ Q) Args.nodup_tail).bind
      (A.on (.cons (.s .z) (.cons .z .nil))))).cast (by simp)

/-! ## Wires, literals and classical words -/

/-- The classical argument of a circuit that reads its size. -/
public abbrev size (n : ℕ) : Args (Src R []) [.nat n] := .cons (.nat n) .nil

/-- The classical arguments of a circuit that reads its size and a word. -/
public abbrev sizeWord (n : ℕ) : Args (Src (.word :: R) []) [.nat n, .word] :=
    .cons (.nat n) (.cons (.r (.var .z)) .nil)

/-- Add the only variable. -/
@[expose] public def copy : Fn R [.bits n] (.bits n) fun _ q => q.1 :=
  .clean (size n) xorVec rfl fun F r y q => perm_xorVec F r (y, q)

/-- The number on wires. -/
@[expose] public def wire (p : Wires R [] Q (.bits m)) : QNat R Q :=
  let window (lo n : ℕ) (h : lo + n ≤ m) : Holding R Q n fun r q => digits (toBV (p.get r .nil q)).toNat lo n :=
    ⟨p.sub (.slice n (.lit lo h) .one), fun r q => funext fun j => by
      simp [slice, testBit_toNat_toBV, show lo + j < m by omega]⟩
  { clip (fun r q => (toBV (p.get r .nil q)).toNat) 0 m
      (fun r q j h => by rw [testBit_toNat_toBV, dite_eq_right (by omega)]) fun lo n _ h =>
      (copy.subst (.cons (window lo n h).1 .nil) fun _ _ => List.pairwise_singleton ..).cast
        (by simp [-Wires.get, (window lo n h).2]) with
    wires lo n := if h : lo + n ≤ m then some (window lo n h) else none }

/-- Zero. -/
@[expose] public def zero : QNat R Q := ⟨fun _ _ => 0, 0, 0, by simp, fun _ _ => .zero fun _ _ => funext (by simp),
    fun _ _ => none⟩

/-- `2 ^ w - 1` -/
@[expose] public def ones (w : ℕ) : QNat R Q :=
  clip (fun _ _ => 2 ^ w - 1) 0 w (fun _ _ _ h => by simp; omega) fun lo n _ h =>
    ((Fn.clean (t := .bits n) (f := fun _ _ _ => true) (size n) notVec rfl fun F r y ⟨⟩ => by simp).on .nil).cast
      fun _ _ => funext fun j => by simp; omega

/-- A classical word. -/
@[expose] public def cl (e : WExp R []) : QNat R Q :=
  clip (fun r _ => (e.eval r .nil).toNat) 0 64 (fun _ _ _ h => testBit_word _ (by omega)) fun lo n _ h =>
    (((Fn.clean (sizeWord n) (xorWord (by omega)) rfl fun F r y q => perm_xorWord F _ r (y, q)).word
      (e.drop lo)).on .nil).cast fun r _ => funext fun _ => e.getLsbD_drop r ..

/-! ## Bitwise operations -/

/-- Exclusive or: both are added to the target. -/
@[expose] public def xor : QNat R Q where
  val r q := a.val r q ^^^ b.val r q
  low := min a.low b.low
  width := max a.width b.width
  zero_of r q j h := by rw [Nat.testBit_xor, a.zero_of r q j (by index_bound), b.zero_of r q j (by index_bound)]; rfl
  fn lo n := Fn.cast (if (a.wires lo n).isSome && (b.wires lo n).isSome then
      a.use₂ b lo lo (.clean (size n) xorVec₂ rfl fun F _ y q => perm_xorVec₂ F y q.1 q.2.1)
    else (a.fn lo n).xor (b.fn lo n)) fun _ _ => funext fun _ => (Nat.testBit_xor ..).symm

public theorem testBit_and_of {x y j : ℕ} (h : x.testBit j = false ∨ y.testBit j = false) : (x &&& y).testBit j =
    false := by
  rcases h with h | h <;> simp [h]

/-- And. -/
@[expose] public def and : QNat R Q :=
  clip (fun r q => a.val r q &&& b.val r q) (max a.low b.low) (min a.width b.width)
    (fun r q j h => testBit_and_of ((by index_bound : (j < a.low ∨ a.width ≤ j) ∨ _).imp (a.zero_of r q j)
      (b.zero_of r q j))) fun lo n _ _ =>
    (a.use₂ b lo lo (.clean (size n) andVec rfl fun F _ y q => perm_andVec F y q.1 q.2.1)).cast
      fun _ _ => funext fun _ => (Nat.testBit_and ..).symm

/-- The digits of `b` where those of `a` are zero. -/
@[expose] public def andNot : QNat R Q :=
  clip (fun r q => b.val r q ^^^ (a.val r q &&& b.val r q)) b.low b.width
    (fun r q j h => by simp [b.zero_of r q j h]) fun lo n _ _ =>
    (a.use₂ b lo lo (.clean (size n) andNotVec rfl fun F _ y q => perm_andNotVec F y q.1 q.2.1)).cast
      fun r q => funext fun j => by cases e : (a.val r q).testBit (lo + j) <;> simp [e]

/-- And with a classical word. -/
@[expose] public def andWord (e : WExp R []) : QNat R Q :=
  clip (fun r q => a.val r q &&& (e.eval r .nil).toNat) a.low (min a.width 64)
    (fun r q j h => testBit_and_of ((by omega : (j < a.low ∨ a.width ≤ j) ∨ _).imp (a.zero_of r q j) (testBit_word _)))
    fun lo n _ h => (a.use lo ((Fn.clean (sizeWord n) (Circ.andWord (by index_bound)) rfl
      fun F r y q => perm_andWord F y q.1 r.2.1 _).word (e.drop lo))).cast
        fun r _ => funext fun _ => by simp [e.getLsbD_drop]

/-- Or; an exclusive or if the operands' digits cannot meet. -/
@[expose] public def or : QNat R Q :=
  clip (fun r q => a.val r q ||| b.val r q) (min a.low b.low) (max a.width b.width)
    (fun r q j h => by rw [Nat.testBit_or, a.zero_of r q j (by omega), b.zero_of r q j (by omega)]; rfl) fun lo n _ _ =>
    if h : a.width ≤ b.low ∨ b.width ≤ a.low then
      ((a.xor b).fn lo n).cast fun r q => funext fun j => by
        rcases (by index_bound : (lo + j < a.low ∨ a.width ≤ lo + j) ∨ _).imp (a.zero_of r q _) (b.zero_of r q (lo + j))
          with e | e <;>
          simp [xor, e]
    else (a.use₂ b lo lo (.clean (size n) orVec rfl fun F _ y q => perm_orVec F y q.1 q.2.1)).cast
      fun _ _ => funext fun _ => (Nat.testBit_or ..).symm

/-- The `l` digits from position `s` on, in their place. -/
@[expose] public def window (s l : ℕ) : QNat R Q :=
  have inside (v lo n) (h : s ≤ lo ∧ lo + n ≤ s + l) : digits v lo n = digits (v &&& (2 ^ l - 1) <<< s) lo n :=
    funext fun j => by simp [show s ≤ lo + j by omega, show lo + j - s < l by omega]
  { clip (fun r q => a.val r q &&& (2 ^ l - 1) <<< s) (max a.low s) (min a.width (s + l))
      (fun r q j h => testBit_and_of ((by index_bound : (j < a.low ∨ a.width ≤ j) ∨ j < s ∨ s + l ≤ j).imp
        (a.zero_of r q j) fun _ => by simp; omega))
      fun lo n low h => (a.fn lo n).cast fun _ _ => inside _ lo n (by index_bound) with
    wires lo n := if h : s ≤ lo ∧ lo + n ≤ s + l then
      (a.wires lo n).map fun p => ⟨p.1, fun r q => (p.2 r q).trans (inside _ lo n h)⟩ else none }

theorem ne_zero_iff : a.val r q ≠ 0 ↔ ∃ j, a.low ≤ j ∧ j < a.width ∧ (a.val r q).testBit j := by
  refine ⟨fun h => ?_, fun ⟨_, _, _, h⟩ e => by simp [e] at h⟩
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero h
  refine ⟨j, ?_, ?_, hj⟩ <;> by_contra out <;> simp [a.zero_of r q j (by omega)] at hj

/-- Whether it is not zero: one digit is copied, several are tested along a chain. -/
@[expose] public def nonzero : Fn R Q .one fun r q => decide (a.val r q ≠ 0) :=
  if h : a.width ≤ a.low + 1 then
    (a.use a.low (.clean (f := fun _ (q : Basis [.bits 1]) => q.1 0) .nil copyBit rfl fun _ _ _ _ => rfl)).cast
      fun r q => by
        refine Bool.eq_iff_iff.2 ⟨fun bit => decide_eq_true fun e => by simp [e] at bit, fun ne => ?_⟩
        obtain ⟨j, _, _, bit⟩ := (a.ne_zero_iff r q).1 (of_decide_eq_true ne)
        rwa [show j = a.low by omega] at bit
  else (a.use a.low (Fn.call (t := .one) (Q := [.bits (a.width - a.low)])
    (f := fun _ q => decide (q.1 ≠ fun _ => false)) ⟨_, Circ.nonzero, rfl, fun F _ y q => perm_nonzero F q.1 y⟩
    (size _))).cast fun r q => by
      refine decide_eq_decide.2 ⟨fun h e => h (funext fun _ => by simp [e]), fun ne e => ?_⟩
      obtain ⟨j, low, _, bit⟩ := (a.ne_zero_iff r q).1 ne
      simpa [Nat.add_sub_cancel' low, bit] using congrFun e ⟨j - a.low, by omega⟩

@[simp] public theorem val_zero : zero.val r q = 0 := rfl
@[simp] public theorem val_ones (w : ℕ) : (ones w).val r q = 2 ^ w - 1 := rfl
@[simp] public theorem val_xor : (a.xor b).val r q = a.val r q ^^^ b.val r q := rfl
@[simp] public theorem val_and : (a.and b).val r q = a.val r q &&& b.val r q := rfl
@[simp] public theorem val_andNot : (a.andNot b).val r q = b.val r q ^^^ (a.val r q &&& b.val r q) := rfl
@[simp] public theorem val_andWord (e) : (a.andWord e).val r q = a.val r q &&& (e.eval r .nil).toNat := rfl
@[simp] public theorem val_or : (a.or b).val r q = a.val r q ||| b.val r q := rfl
@[simp] public theorem val_window (s l : ℕ) : (a.window s l).val r q = a.val r q &&& (2 ^ l - 1) <<< s := rfl

/-! ## Literals -/

by_recursor
/-- The first runs of ones in the digits of `c`, as positions and lengths. -/
@[expose] public def runs : (fuel c : ℕ) → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, c =>
    let s := (c ^^^ (c - 1)).log2
    let l := (c >>> s ^^^ (c >>> s + 1)).log2
    if c = 0 then [] else (s, l) :: runs fuel (c ^^^ (2 ^ l - 1) <<< s)

/-- The number with these runs of ones. -/
@[expose] public def ofRuns (l : List (ℕ × ℕ)) : ℕ := l.foldr (fun p v => (2 ^ p.2 - 1) <<< p.1 ^^^ v) 0

/-- The exclusive or of a number for each run. -/
@[expose] public def xorRuns (g : ℕ → ℕ → QNat R Q) : List (ℕ × ℕ) → QNat R Q
  | [] => zero
  | [p] => g p.1 p.2
  | p :: l => (g p.1 p.2).xor (xorRuns g l)

theorem val_xorRuns {g : ℕ → ℕ → QNat R Q} {x : ℕ} (h : ∀ s l, (g s l).val r q = x &&& (2 ^ l - 1) <<< s)
    (l : List (ℕ × ℕ)) : (xorRuns g l).val r q = x &&& ofRuns l := by
  induction l with
  | nil => simp [xorRuns, ofRuns]
  | cons p l ih => cases l <;> simp_all [xorRuns, ofRuns, Nat.and_xor_distrib_left]

theorem and_low (x c : ℕ) : x &&& c &&& (2 ^ (c.log2 + 1) - 1) = x &&& c := by
  rw [Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt Nat.lt_log2_self]

/-- And with a literal, by copying runs of digits if there are few. -/
@[expose] public def andLit (c : Word) : QNat R Q :=
  if ofRuns (runs 4 c.toNat) = c.toNat then xorRuns a.window (runs 4 c.toNat)
  else (a.window 0 (c.toNat.log2 + 1)).andWord (.lit c)

@[simp] public theorem val_andLit (c : Word) : (a.andLit c).val r q = a.val r q &&& c.toNat := by
  unfold andLit; split
  · rw [val_xorRuns r q fun _ _ => a.val_window ..]; simp [*]
  · rw [val_andWord, val_window, Nat.shiftLeft_zero, Nat.and_assoc, Nat.and_comm (_ - 1), ← Nat.and_assoc]
    exact and_low ..

/-- A literal. -/
@[expose] public def lit (c : Word) : QNat R Q :=
  if ofRuns (runs 4 c.toNat) = c.toNat then (ones 64).andLit c else (cl (.lit c)).window 0 (c.toNat.log2 + 1)

@[simp] public theorem val_lit (c : Word) : (lit c).val r q = c.toNat := by
  unfold lit; split
  · rw [val_andLit, val_ones, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt c.isLt
  · exact (congrArg (· &&& _) (Nat.and_self _).symm).trans ((and_low ..).trans (Nat.and_self _))

end QNat

end Crypto.Lang
