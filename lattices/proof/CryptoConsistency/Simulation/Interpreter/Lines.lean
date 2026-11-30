/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.State
import Crypto.Util.NatBits

/-! # Lines of actions and what they do

A line is a command without loops; `eval_*` give their values.
`scale`, `ofWord` and `peel` are irreducible: a checker that unfolds definitions across modules would otherwise
evaluate their 64 actions on a state that is a variable. -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd Flat
open Function (update update_apply)

variable {X : Type}

/-! ## Lines of actions -/

/-- Bits put below `r`, one after the other. -/
public def shifts (r : Reg) (bs : List (Flags X → Bool)) : Command X := .seqs (bs.map fun b => .act (.shift r b))

/-- `r := n`. -/
public def const (r : Reg) (n : ℕ) : Command X := .act (.zero r) ;; shifts r (n.bits.reverse.map fun b _ => b)

public section

/-- `r := 2 ^ k * r`. -/
irreducible_def scale (r : Reg) (k : ℕ) : Command X := shifts r (.replicate k fun _ => false)

/-- `r := x`. -/
irreducible_def ofWord (r : Reg) : Command X :=
  .act (.zero r) ;; shifts r ((List.range 64).reverse.map fun i v => v.x.getLsbD i)

/-- `x := r % 2 ^ k` and `r := r / 2 ^ k`; by `Nat.rec`, as `irreducible_def` takes no recursion (`peel_succ`). -/
irreducible_def peel (r : Reg) (k : ℕ) : Command X :=
  k.rec (.act (.load fun v => { v with x := 0 })) fun k lower =>
    lower ;; .act (.half r fun v b => { v with x := v.x + .ofNat _ (b.toNat * 2 ^ k) })

end

theorem peel_succ (r : Reg) (k : ℕ) : (peel r (k + 1) : Command X) =
    (peel r k ;; .act (.half r fun v b => { v with x := v.x + .ofNat _ (b.toNat * 2 ^ k) })) := by
  simp only [peel_def]

/-! The next lines write their constant to `lit` or `key`, and `atMost` its difference to `val`. -/

/-- `r := r + 1`. -/
public def inc (r : Reg) : Command X := const .lit 1 ;; .act (.add r .lit)

/-- `r := r - 1`. -/
public def dec (r : Reg) : Command X := const .lit 1 ;; .act (.sub r .lit)

/-- `flag := (r = r')`. -/
public abbrev equal (r r' : Reg) : Command X := .act (.eq r r' fun v β => { v with flag := β })

/-- `flag := (r = 0)`. -/
public def isZero (r : Reg) : Command X := .act (.zero .lit) ;; equal r .lit

/-- `flag := (r ≤ r')`. -/
public def atMost (r r' : Reg) : Command X := .act (.copy .val r) ;; .act (.sub .val r') ;; isZero .val

/-- `r := t[j]`. -/
public def fetch (r : Reg) (t : Tab) (j : ℕ) : Command X := const .key j ;; .act (.get r t .key)

/-- `t[j] := r`. -/
public def assign (t : Tab) (j : ℕ) (r : Reg) : Command X := const .key j ;; .act (.put t .key r)

/-- Scratch and control cleared, but for the place, the request and what the instruction tells. -/
public def tidy : Command X :=
  .seqs (scratchRegs.map fun r => .act (.zero r)) ;;
    .act (.clear .new) ;; .act (.load fun v => { pc := v.pc, req := v.req, taken := v.taken })

variable {s : State X} {r r' : Reg} {t : Tab}

/-! ## Values -/

theorem eval_shifts (bs : List (Flags X → Bool)) : (shifts r bs).eval nums s =
    { s with num := update s.num r (bs.foldl (fun n b => Nat.bit (b s.v) n) (s.num r)) } := by
  induction bs generalizing s with
  | nil => simp [shifts, seqs, eval]
  | cons b bs ih => simpa [shifts, seqs, eval] using ih (s := NumOp.step (.shift r b) s)

/-- `const` sets the register. -/
@[simp] public theorem eval_const (n : ℕ) : (const r n).eval nums s = { s with num := update s.num r n } := by
  simp [const, eval, eval_shifts, List.foldr_map, List.foldr_bit_bits]

/-- `ofWord` sets the register to the word. -/
@[simp] public theorem eval_ofWord : (ofWord r).eval nums s = { s with num := update s.num r s.v.x.toNat } := by
  have := (List.foldr_bit_map_testBit 64 s.v.x.toNat).trans (Nat.mod_eq_of_lt s.v.x.isLt)
  simpa [ofWord_def, eval, eval_shifts, List.foldr_map, BitVec.getLsbD] using congrArg _ (List.foldr_map ▸ this)

/-- `peel` divides with remainder. -/
@[simp] public theorem eval_peel (k : ℕ) : (peel r k).eval nums s =
    { s with v := { s.v with x := .ofNat _ (s.num r % 2 ^ k) }, num := update s.num r (s.num r / 2 ^ k) } := by
  induction k with
  | zero => simp [peel_def, eval, Nat.mod_one]
  | succ k ih =>
    rw [Nat.mod_pow_succ, BitVec.ofNat_add]
    simp [peel_succ, eval, ih, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm, ← Nat.mod_two_of_bodd]

/-- A remainder of 64 bits is the low word. -/
@[simp high] public theorem eval_peel_word : (peel r 64).eval nums s =
    { s with v := { s.v with x := .ofNat _ (s.num r) }, num := update s.num r (s.num r / 2 ^ 64) } := by
  rw [eval_peel, show BitVec.ofNat wordBits (s.num r % 2 ^ 64) = .ofNat _ (s.num r) from
    BitVec.eq_of_toNat_eq (Nat.mod_mod ..)]

/-- `scale` multiplies by a power of two. -/
@[simp] public theorem eval_scale (k : ℕ) : (scale r k).eval nums s =
    { s with num := update s.num r (2 ^ k * s.num r) } := by
  have (k n : ℕ) : (List.replicate k fun _ : Flags X => false).foldl (fun n b => Nat.bit (b s.v) n) n = 2 ^ k * n := by
    induction k generalizing n <;> simp [List.replicate_succ, pow_succ, Nat.mul_assoc, *]
  rw [scale_def, eval_shifts, this]

/-- `inc` adds 1 and leaves 1 in `lit`. -/
@[simp] public theorem eval_inc (h : r ≠ .lit) :
    (inc r).eval nums s = { s with num := update (update s.num .lit 1) r (s.num r + 1) } := by
  simp [inc, eval, h]

/-- `dec` subtracts 1 and leaves 1 in `lit`. -/
@[simp] public theorem eval_dec (h : r ≠ .lit) :
    (dec r).eval nums s = { s with num := update (update s.num .lit 1) r (s.num r - 1) } := by
  simp [dec, eval, h]

/-- `isZero` sets the flag and leaves 0 in `lit`. -/
@[simp] public theorem eval_isZero (h : r ≠ .lit) : (isZero r).eval nums s =
    { s with v := { s.v with flag := decide (s.num r = 0) }, num := update s.num .lit 0 } := by
  simp [isZero, eval, h]

/-- `atMost` sets the flag and leaves the difference in `val`. -/
@[simp] public theorem eval_atMost (h : r' ≠ .val) : (atMost r r').eval nums s = { s with
    v := { s.v with flag := decide (s.num r ≤ s.num r') }
    num := update (update s.num .val (s.num r - s.num r')) .lit 0 } := by
  simp [atMost, eval, h, Nat.sub_eq_zero_iff_le]

/-- `fetch` reads the entry and leaves its key in `key`. -/
@[simp] public theorem eval_fetch (j : ℕ) :
    (fetch r t j).eval nums s = { s with num := update (update s.num .key j) r (s.tab t j) } := by
  simp [fetch, eval]

/-- `assign` writes the entry and leaves its key in `key`. -/
@[simp] public theorem eval_assign (h : r ≠ .key) (j : ℕ) : (assign t j r).eval nums s =
    { s with num := update s.num .key j, tab := update s.tab t (update (s.tab t) j (s.num r)) } := by
  simp [assign, eval, h]

/-! ## Clearing the scratch -/

/-- The numbers with the scratch cleared. -/
@[expose] public def cleared (f : Reg → ℕ) (r : Reg) : ℕ := if r ∈ scratchRegs then 0 else f r

/-- Clearing forgets a write to the scratch and keeps any other. -/
@[simp] public theorem cleared_update (f : Reg → ℕ) (n : ℕ) :
    cleared (update f r n) = if r ∈ scratchRegs then cleared f else update (cleared f) r n := by
  funext r'; split <;> simp only [cleared, update_apply] <;> grind

/-- The state for a flat state has no scratch. -/
@[simp] public theorem cleared_numbers (q) : cleared (numbers q) = numbers q := by
  funext r; cases r <;> simp [cleared, scratchRegs, numbers]

/-- Its scratch table is empty. -/
@[simp] public theorem new_tables (q) : update (tables q) .new (fun _ => 0) = tables q := Function.update_eq_self ..

/-- A write to the scratch table is moved inside the writes to other tables. -/
@[simp] public theorem new_update (T : Tab → ℕ → ℕ) (f g) :
    update (update T t f) .new g = if t = .new then update T .new g else update (update T .new g) t f := by
  split
  exacts [by simp [*], Function.update_comm ‹_› ..]

/-- `tidy` clears numbers, scratch table and control. -/
public theorem eval_tidy : tidy.eval nums s = { s with
    v := { pc := s.v.pc, req := s.v.req, taken := s.v.taken }
    num := cleared s.num, tab := update s.tab .new fun _ => 0 } := by
  have zero (l : List Reg) (s : State X) : (seqs (l.map fun r => .act (.zero r))).eval nums s =
      { s with num := fun r => if r ∈ l then 0 else s.num r } := by
    induction l generalizing s <;> simp [seqs, eval, funext_iff, update_apply, *]
    grind
  simp only [tidy, eval, zero, NumOp.step]
  rfl

/-- None of these commands has a loop. -/
@[simp] public theorem loopFree_lines : let free (c : Command X) := c.loopFree = true
    (∀ r n, free (const r n)) ∧ (∀ r k, free (scale r k)) ∧ (∀ r, free (ofWord r)) ∧ (∀ r k, free (peel r k)) ∧
      (∀ r, free (inc r)) ∧ (∀ r, free (dec r)) ∧ (∀ r, free (isZero r)) ∧ (∀ r r', free (atMost r r')) ∧
      (∀ r t j, free (fetch r t j)) ∧ (∀ t j r, free (assign t j r)) ∧ free tidy := by
  have peel r k : (peel r k : Command X).loopFree := by
    induction k with
    | zero => simp [peel_def, loopFree]
    | succ k ih => simp [peel_succ, loopFree, ih]
  simp [const, scale_def, ofWord_def, peel, inc, dec, isZero, atMost, fetch, assign, tidy, shifts, loopFree]

end Crypto.Complexity.Interpreter
