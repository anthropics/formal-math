/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Routines
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.DeriveFintype

/-! # Binary numbers on stacks

Low bit on top, no high zero (`binary`). Addition and subtraction are one ripple loop (`ripple`). -/

namespace Crypto.Complexity.Stacks

open Function Commands

/-- The letters: a bit, and two marks. -/
public inductive Letter : Type where
  | bit (b : Bool)
  /-- ends a key or a value in a table; also the tick of a counter -/
  | mid
  /-- begins an entry of a table -/
  | head
deriving DecidableEq, Inhabited, Fintype

/-- The bit a letter stands for; no letter: 0. -/
@[expose] public def isOne : Option Letter → Bool
  | some (.bit b) => b
  | _ => false

/-- A bit stands for itself. -/
@[simp] public theorem isOne_bit (b : Bool) : isOne (some (.bit b)) = b := rfl

/-- A missing digit is 0. -/
@[simp] public theorem isOne_none : isOne none = false := rfl

/-- A number in binary. -/
@[expose] public def binary (n : ℕ) : List Letter := n.bits.map .bit

/-- The number that letters spell, low bit first. -/
@[simp] def val : List Letter → ℕ
  | [] => 0
  | g :: l => Nat.bit (isOne (some g)) (val l)

/-- A number with `b` appended as its low bit, on top; nothing, if both are zero. -/
@[expose] public def withLowBit (b : Bool) (l : List Letter) : List Letter :=
  if l = [] ∧ b = false then [] else .bit b :: l

/-- Zero has no digits. -/
@[simp] public theorem binary_zero : binary 0 = [] := by simp [binary]

/-- A low bit is appended on top. -/
public theorem binary_bit (b : Bool) (n : ℕ) : binary (Nat.bit b n) = withLowBit b (binary n) := by
  by_cases h : n = 0 ∧ b = false
  · simp [h, withLowBit]
  · have : n.bits = [] → n = 0 := fun e => Nat.size_eq_zero.1 (by rw [← n.size_eq_bits_len, e]; rfl)
    rw [binary, Nat.bits_append_bit n b (by grind), withLowBit,
      ite_eq_right fun e => h ⟨this (List.map_eq_nil_iff.1 e.1), e.2⟩]
    rfl

@[simp] theorem val_binary (n : ℕ) : val (binary n) = n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih => rw [binary_bit, withLowBit]; split <;> simp [*]; grind [val]

/-- A number is determined by its digits. -/
@[simp] public theorem binary_inj {m n : ℕ} : binary m = binary n ↔ m = n :=
  ⟨fun h => by rw [← val_binary m, h, val_binary], congrArg _⟩

/-- Only zero has no digits. -/
@[simp] public theorem binary_eq_nil {n : ℕ} : binary n = [] ↔ n = 0 := binary_zero ▸ binary_inj

/-- A number below `2 ^ Z` has at most `Z` digits. -/
public theorem length_binary_le {n Z : ℕ} (h : n < 2 ^ Z) : (binary n).length ≤ Z := by
  simpa [binary, Nat.size_eq_bits_len] using Nat.size_le.2 h

/-- Popping the top halves the number. -/
public theorem head_tail_binary (n : ℕ) : isOne (binary n).head? = n.bodd ∧ (binary n).tail = binary (n / 2) := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n => rw [binary_bit, withLowBit, Nat.bit_div_two]; split <;> cases b <;> simp_all

variable {K τ : Type} [DecidableEq K] {a b c : K} {s : StackState K Letter (Work Letter τ)}

/-- Append the bit `β` to the number on `a` as its low bit, on top. -/
@[expose] public def appendBit (a : K) (β : Work Letter τ → Bool) : StackCmd K Letter τ :=
  popU a ;; .ite (·.u.isSome) (.act (.push a (·.u.getD default)) ;; .act (.push a fun v => .bit (β v)))
    (.ite β (.act (.push a fun _ => .bit true)) .skip) ;; .act (.load fun v => { v with u := none })

/-- The effect of `appendBit`, for a bit that does not depend on `u`. -/
public theorem eval_appendBit {β : Work Letter τ → Bool} (hβ : ∀ v o, β { v with u := o } = β v) :
    (appendBit a β).eval pushPop s =
      { s with v := { s.v with u := none }, stk := update s.stk a (withLowBit (β s.v) (s.stk a)) } := by
  cases e : s.stk a <;> cases h : β s.v <;> simp [appendBit, Cmd.eval, withLowBit, hβ, e, h]

/-- Lay the digits on `a`, high digit on top, as a number on the empty `b`. -/
@[expose] public def settle (a b : K) : StackCmd K Letter τ := each a (fun _ => true) (appendBit b fun v => isOne v.t)

theorem run_settle (ab : a ≠ b) (hb : s.stk b = []) (hu : s.v.u = none) : Run pushPop (settle a b) s { s with
      v := { s.v with t := none }, stk := update (update s.stk a []) b (binary (val (s.stk a).reverse)) }
    (s.stk a).length := by
  have value (l : List Letter) : l.foldr (fun g r => withLowBit (isOne (some g)) r) [] = binary (val l) := by
    induction l with
    | nil => simp
    | cons g l ih => rw [List.foldr_cons, ih, val, binary_bit]
  refine (run_each (rest := []) rfl (fun l s => { s with
      v := { s.v with t := none, u := if l = [] then s.v.u else none }
      stk := update (update s.stk a []) b (l.foldl (fun r g => withLowBit (isOne (some g)) r) (s.stk b)) }) rfl
    (fun _ _ => by stacks_ext) (fun _ l _ h => ?_) (l := s.stk a) (fun _ _ => rfl) (by simp)).as
    (by simp [hb, hu, ← value]) le_rfl
  rw [eval_appendBit fun _ _ => rfl]
  simp [Cmd.eval, h, ab, ab.symm, update_comm ab]

/-- The carry of a sum of three bits. -/
public abbrev majority (x y κ : Bool) : Bool := x && y || κ && (x || y)

/-- The meaning of `n` turns of `ripple`: the digits (low first) and the last carry of the sum of `l`, `r` and a carry,
the digits of `r` being negated if `neg`. -/
@[simp] def rip (neg : Bool) : ℕ → List Letter → List Letter → Bool → List Letter × Bool
  | 0, _, _, κ => ([], κ)
  | n + 1, l, r, κ =>
    let p := rip neg n l.tail r.tail (majority (isOne l.head?) (isOne r.head? ^^ neg) κ)
    (.bit (isOne l.head? ^^ (isOne r.head? ^^ neg ^^ κ)) :: p.1, p.2)

@[simp] theorem length_rip (neg) (n) (l r : List Letter) (κ : Bool) : (rip neg n l r κ).1.length = n := by
  induction n generalizing l r κ <;> simp [*]

theorem val_eq (r : List Letter) : val r = 2 * val r.tail + (isOne r.head?).toNat := by
  cases r <;> simp [Nat.bit_val]

/-- The loop adds `r`, or its complement `2 ^ n - 1 - val r`. -/
theorem val_rip (neg) {n : ℕ} {l r : List Letter} (hl : l.length ≤ n) (hr : r.length ≤ n) (κ : Bool) :
    let p := rip neg n l r κ
    val p.1 < 2 ^ n ∧ if neg then val p.1 + 2 ^ n * p.2.toNat + val r + 1 = val l + 2 ^ n + κ.toNat
      else val p.1 + 2 ^ n * p.2.toNat = val l + val r + κ.toNat := by
  induction n generalizing l r κ with
  | zero => cases neg <;> simp_all [Nat.add_comm]
  | succ n ih =>
    have := ih (l := l.tail) (r := r.tail) (by grind) (by grind) (majority (isOne l.head?) (isOne r.head? ^^ neg) κ)
    rw [val_eq l, val_eq r]
    simp only [rip, val, Nat.bit_val, pow_succ', mul_assoc]
    revert this
    cases neg <;> cases isOne l.head? <;> cases isOne r.head? <;> cases κ <;> simp [majority] <;> omega

/-- Until `a` and `b` are empty, a digit of each gives a digit on `c` and the next carry in `bit`. -/
@[expose] public def ripple (neg : Bool) (a b c : K) : StackCmd K Letter τ :=
  (popT a ;; popU b) ;; .loop (fun v => v.t.isSome || v.u.isSome)
    ((.act (.push c fun v => .bit (isOne v.t ^^ (isOne v.u ^^ neg ^^ v.bit))) ;;
      .act (.load fun v => { v with bit := majority (isOne v.t) (isOne v.u ^^ neg) v.bit })) ;; popT a ;; popU b)

theorem run_ripple (neg) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    {n : ℕ} (hn : max (s.stk a).length (s.stk b).length = n) :
    Run pushPop (ripple neg a b c) s { s with
      v := { s.v with t := none, u := none, bit := (rip neg n (s.stk a) (s.stk b) s.v.bit).2 }
      stk := update (update (update s.stk a []) b []) c ((rip neg n (s.stk a) (s.stk b) s.v.bit).1.reverse ++ s.stk c) }
      n := by
  refine .line rfl ?_
  induction n generalizing s with
  | zero => exact .as (.done (by simp_all [Cmd.eval, ab.symm])) (by simp only [rip]; stacks_ext) le_rfl
  | succ n ih =>
    have more : s.stk a ≠ [] ∨ s.stk b ≠ [] := by grind
    refine .as (.again (by simpa [Cmd.eval, ab.symm] using more) (.loopFree rfl _) (ih ?_)) ?_ (by omega)
    · simp [Cmd.eval, ab, ab.symm, ac, bc]; omega
    · simp [Cmd.eval, ab, ab.symm, ac, ac.symm, bc, bc.symm, funext_iff, update_apply]; grind

/-- Set the carry. -/
public abbrev setCarry (κ : Bool) : StackCmd K Letter τ := .act (.load fun v => { v with bit := κ })

/-- `a += b`, emptying `b`; digits by way of `c`. -/
@[expose] public def add (a b c : K) : StackCmd K Letter τ :=
  setCarry false ;; ripple false a b c ;; .act (.push c fun v => .bit v.bit) ;; settle c a

/-- `add` adds. -/
public theorem run_add {m n : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : s.stk a = binary m)
    (hb : s.stk b = binary n) (hc : s.stk c = []) : ∃ β, Run pushPop (add a b c) s { s with
      v := { s.v with t := none, u := none, bit := β }, stk := update (update s.stk a (binary (m + n))) b [] }
    (2 * max (binary m).length (binary n).length + 1) := by
  have app (l r : List Letter) : val (l ++ r) = val l + 2 ^ l.length * val r := by
    induction l <;> simp [Nat.bit_val, pow_succ', *]; grind
  let p := rip false (max (binary m).length (binary n).length) (binary m) (binary n) false
  have sum : val (p.1 ++ [.bit p.2]) = m + n := by
    simpa [app, Nat.bit_val, p] using
      (val_rip false (l := binary m) (r := binary n) (le_max_left ..) (le_max_right ..) false).2
  refine ⟨p.2, .as (.line rfl <| .seq (run_ripple _ ab ac bc rfl) <| .line rfl <|
    run_settle ac.symm (by simp [Cmd.eval, ab, ac]) rfl) ?_ (by simp [Cmd.eval, *]; omega)⟩
  simp [Cmd.eval, ha, hb, hc, ← sum, p, funext_iff, update_apply]; grind

/-- `a -= b`, stopping at zero, emptying `b`; digits by way of `c`. The complement of `b` and one are added; without
a last carry the difference is negative. -/
@[expose] public def sub (a b c : K) : StackCmd K Letter τ :=
  setCarry true ;; ripple true a b c ;; .ite (·.bit) (settle c a) (drop c)

/-- `sub` subtracts. -/
public theorem run_sub {m n : ℕ} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : s.stk a = binary m)
    (hb : s.stk b = binary n) (hc : s.stk c = []) : ∃ β, Run pushPop (sub a b c) s { s with
      v := { s.v with t := none, u := none, bit := β }, stk := update (update s.stk a (binary (m - n))) b [] }
    (3 * max (binary m).length (binary n).length) := by
  let p := rip true (max (binary m).length (binary n).length) (binary m) (binary n) true
  have value : if p.2 then val p.1 = m - n else m - n = 0 := by
    have ⟨lt, diff⟩ := val_rip true (l := binary m) (r := binary n) (le_max_left ..) (le_max_right ..) true
    cases carry : p.2 <;> simp [p, show (rip ..).2 = _ from carry] at diff ⊢ <;> omega
  refine ⟨p.2, .as (.line rfl <| .seq (run_ripple _ ab ac bc rfl) <|
    .ite (run_settle ac.symm (by simp [ab, ac]) rfl) (run_drop ..)) ?_ (by simp [Cmd.eval, *]; omega)⟩
  split at value <;> simp_all [Cmd.eval, p, funext_iff, update_apply]
  grind

end Crypto.Complexity.Stacks
