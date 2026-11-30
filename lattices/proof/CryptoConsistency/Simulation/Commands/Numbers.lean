/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Growth
public import CryptoConsistency.Simulation.Requests
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Bits
public import Crypto.Util.Omega

/-! # The layer of numbers and tables

Registers `R` hold naturals, tables `T` map naturals to naturals, and three counters hold the operands of a request
to the bank, in unary (`NumOp`, `NumState`, `nums`): laid on stacks, a counter is a height. `SizeLe Z` bounds
what a state holds; an action raises the bound by at most one. -/

namespace Crypto.Complexity.Commands

open Function Requests

/-- Actions on numbers and tables; operands are kept. -/
public inductive NumOp (R T τ : Type) : Type where
  /-- change the control -/
  | load (f : τ → τ)
  /-- take the next input bit (`none` at the end) into the control -/
  | read (f : τ → Option Bool → τ)
  /-- put a bit in front of the output -/
  | write (b : τ → Bool)
  /-- `r := 0` -/
  | zero (r : R)
  /-- `r := a` -/
  | copy (r a : R)
  /-- `r := 2 r + b` -/
  | shift (r : R) (b : τ → Bool)
  /-- `r := r / 2`, the control learning the low bit -/
  | half (r : R) (f : τ → Bool → τ)
  /-- `r := r + a` -/
  | add (r a : R)
  /-- `r := r - a`, stopping at 0 -/
  | sub (r a : R)
  /-- the control learns whether `a = b` -/
  | eq (a b : R) (f : τ → Bool → τ)
  /-- `r := t[k]` -/
  | get (r : R) (t : T) (k : R)
  /-- `t[k] := a` -/
  | put (t : T) (k a : R)
  /-- all entries of `t` set to 0 -/
  | clear (t : T)
  /-- `t := t'` -/
  | copyTab (t t' : T)
  /-- `u := u + 1` -/
  | tick (u : Fin 3)
  /-- `u := 0` -/
  | reset (u : Fin 3)
  /-- ask the bank, the operands naming counters; the control learns the reply -/
  | ask (ρ : τ → Request (Fin 3)) (f : τ → Bool → τ)

/-- The control, the numbers, the tables, the counters, the input left, the output so far (latest bit first), and
the dialogue with the bank. -/
@[ext] public structure NumState (R T τ : Type) : Type where
  v : τ
  num : R → ℕ
  tab : T → ℕ → ℕ
  un : Fin 3 → ℕ
  inp : List Bool
  out : List Bool
  talk : Dialogue

variable {R T τ : Type}

/-- At most `Z` entries other than zero, their keys and values of at most `Z` bits. -/
@[expose] public def TabSizeLe (Z : ℕ) (f : ℕ → ℕ) : Prop :=
  ∃ keys : Finset ℕ, keys.card ≤ Z ∧ ∀ k, f k ≠ 0 → k ∈ keys ∧ k < 2 ^ Z ∧ f k < 2 ^ Z

/-- Numbers have at most `Z` bits, tables are small, counters, input and output at most `Z`. -/
public structure SizeLe (Z : ℕ) (s : NumState R T τ) : Prop where
  num : ∀ r, s.num r < 2 ^ Z
  tab : ∀ t, TabSizeLe Z (s.tab t)
  un : ∀ u, s.un u ≤ Z
  inp : s.inp.length ≤ Z
  out : s.out.length ≤ Z

/-- The bound may be raised. -/
public theorem TabSizeLe.mono {Z Z' : ℕ} {f : ℕ → ℕ} (h : TabSizeLe Z f) (le : Z ≤ Z') : TabSizeLe Z' f :=
  have := Nat.pow_le_pow_right Nat.two_pos le
  h.imp fun _ h => ⟨h.1.trans le, fun k hk => have := h.2 k hk; ⟨this.1, by omega, by omega⟩⟩

/-- Every value of a table of size `Z` has at most `Z` bits. -/
public theorem TabSizeLe.lt {Z : ℕ} {f : ℕ → ℕ} (h : TabSizeLe Z f) (k : ℕ) : f k < 2 ^ Z :=
  have ⟨_, _, h⟩ := h
  (Nat.eq_zero_or_pos (f k)).elim (·.trans_lt (Nat.two_pow_pos Z)) fun pos => (h k pos.ne').2.2

/-- The bound may be raised. -/
public theorem SizeLe.mono {Z Z' : ℕ} {s : NumState R T τ} (h : SizeLe Z s) (le : Z ≤ Z') : SizeLe Z' s :=
  ⟨fun r => (h.num r).trans_le (Nat.pow_le_pow_right Nat.two_pos le), fun t => (h.tab t).mono le,
    fun u => (h.un u).trans le, h.inp.trans le, h.out.trans le⟩

/-- The start: control `v`, input `x`, dialogue `d`, all else zero. -/
@[expose] public def NumState.blank (v : τ) (x : List Bool) (d : Dialogue) : NumState R T τ :=
  ⟨v, fun _ => 0, fun _ _ => 0, fun _ => 0, x, [], d⟩

/-- The start is as large as its input. -/
public theorem SizeLe.blank (v : τ) (x : List Bool) (d) : SizeLe x.length (.blank v x d : NumState R T τ) :=
  ⟨fun _ => Nat.two_pow_pos _, fun _ => ⟨∅, by simp [NumState.blank]⟩, by simp [NumState.blank], le_rfl, Nat.zero_le _⟩

variable [DecidableEq R] [DecidableEq T]

/-- What the actions do. -/
@[expose, simp] public def NumOp.step : NumOp R T τ → NumState R T τ → NumState R T τ
  | .load f, s => { s with v := f s.v }
  | .read f, s => { s with v := f s.v s.inp.head?, inp := s.inp.tail }
  | .write b, s => { s with out := b s.v :: s.out }
  | .zero r, s => { s with num := update s.num r 0 }
  | .copy r a, s => { s with num := update s.num r (s.num a) }
  | .shift r b, s => { s with num := update s.num r (Nat.bit (b s.v) (s.num r)) }
  | .half r f, s => { s with v := f s.v (s.num r).bodd, num := update s.num r (s.num r / 2) }
  | .add r a, s => { s with num := update s.num r (s.num r + s.num a) }
  | .sub r a, s => { s with num := update s.num r (s.num r - s.num a) }
  | .eq a b f, s => { s with v := f s.v (decide (s.num a = s.num b)) }
  | .get r t k, s => { s with num := update s.num r (s.tab t (s.num k)) }
  | .put t k a, s => { s with tab := update s.tab t (update (s.tab t) (s.num k) (s.num a)) }
  | .clear t, s => { s with tab := update s.tab t fun _ => 0 }
  | .copyTab t t', s => { s with tab := update s.tab t (s.tab t') }
  | .tick u, s => { s with un := update s.un u (s.un u + 1) }
  | .reset u, s => { s with un := update s.un u 0 }
  | .ask ρ f, s => { s with v := f s.v (s.talk.reply (ρ s.v)), talk := s.talk.ask ((ρ s.v).map s.un) }

/-- The layer of numbers. -/
public abbrev nums : Layer (NumOp R T τ) τ (NumState R T τ) := ⟨NumState.v, NumOp.step⟩

/-- An action raises the size by at most one. -/
public theorem SizeLe.step (a : NumOp R T τ) (Z : ℕ) (s : NumState R T τ) (h : SizeLe Z s) :
    SizeLe (Z + 1) (a.step s) := by
  have up := h.mono Z.le_succ
  have num r n (hn : n < 2 * 2 ^ Z) : SizeLe (Z + 1) { s with num := update s.num r n } :=
    { up with num := fun r' => by have := up.num r'; grind }
  have tab t f (hf : TabSizeLe (Z + 1) f) : SizeLe (Z + 1) { s with tab := update s.tab t f } :=
    { up with tab := fun t' => by have := up.tab t'; grind }
  have := h.num
  cases a with
  | load | eq | ask => exact { up with }
  | read => exact { up with inp := by have := h.inp; simp; omega }
  | write => exact { up with out := Nat.succ_le_succ h.out }
  | zero | copy | add | sub => exact num _ _ (by grind)
  | shift r b => exact num _ _ (by have := Bool.toNat_le (b s.v); have := h.num r; rw [Nat.bit_val]; omega)
  | half r => exact { num r (s.num r / 2) (by grind) with }
  | get r t k => exact num _ _ (by have ⟨_, _, h⟩ := h.tab t; grind)
  | put t k a =>
    obtain ⟨keys, card, h⟩ := h.tab t
    exact tab _ _ ⟨insert (s.num k) keys, (Finset.card_insert_le ..).trans (by omega), by grind⟩
  | clear => exact tab _ _ ⟨∅, Nat.zero_le _, by simp⟩
  | copyTab => exact tab _ _ (up.tab _)
  | tick | reset => exact { up with un := fun u => by have := h.un u; simp only [NumOp.step]; grind }

/-- The bound on what a state holds, as a size. -/
public abbrev numSize : Size (nums (R := R) (T := T) (τ := τ)) := ⟨SizeLe, SizeLe.mono, SizeLe.step⟩

end Crypto.Complexity.Commands
