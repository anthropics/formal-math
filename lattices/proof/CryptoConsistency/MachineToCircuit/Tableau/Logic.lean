/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Formulas.Formula
public import CryptoConsistency.MachineToCircuit.Tableau.Selectors
public import CryptoConsistency.Simulation.Stacks.Machine
import Mathlib.Tactic.DeriveFintype

/-! # One round of the stack machine as Boolean formulas

A tableau is a circuit with one block of wires for each round of a machine, holding its configuration at that round.
A configuration is read in rows: row `r` tells the label and the control, and what lies `r` places below the top of
each stack, of the input and of the output (`rowBit`). A round is local: in row `r`, the bits of the next configuration
and the selectors of the request depend only on the outcome and on rows `0`, `r - 1`, `r`, `r + 1` (`RowAtom`). These
are finitely many bits, so each such dependence is a formula (`next`, `select`), the same for all rows and rounds. So
is the dependence of the first configuration on the input (`start`). -/

namespace Crypto.Complexity.Tableau

open Commands Stacks Requests Formulas

variable (M : StackMachine)

/-- What a row says. -/
public inductive RowBit : Type where
  /-- the label is `x` and the control `v` -/
  | control (x : M.Label) (v : M.σ)
  /-- in this row stack `k` holds `g` -/
  | stack (k : M.K) (g : M.G)
  /-- in this row the input holds `b` -/
  | input (b : Bool)
  /-- in this row the output holds `b` -/
  | output (b : Bool)
deriving Fintype

/-- What a formula of row `r` may read. -/
public inductive RowAtom : Type where
  /-- the outcome of the measurement -/
  | outcome
  /-- a bit of row 0 -/
  | top (j : RowBit M)
  /-- a bit of row `r` -/
  | here (j : RowBit M)
  /-- a bit of row `r - 1`; false in row 0 -/
  | before (j : RowBit M)
  /-- a bit of row `r + 1`; false in the last row -/
  | after (j : RowBit M)
deriving Fintype, Inhabited

/-- Formulas over atoms. -/
public abbrev RowFormula : Type := Formula (RowAtom M)

public noncomputable instance : DecidableEq M.Label := Classical.decEq _
public noncomputable instance : DecidableEq M.G := Classical.decEq _
public noncomputable instance : DecidableEq M.σ := Classical.decEq _

variable {M} {α : Type}

/-- The value of a bit in row `r`. -/
@[expose] public noncomputable def rowBit (c : M.Config) (r : ℕ) : RowBit M → Bool
  | .control x v => c.1 = x ∧ c.2.v = v
  | .stack k g => (c.2.stk k)[r]? = some g
  | .input b => c.2.inp[r]? = some b
  | .output b => c.2.out[r]? = some b

/-- The value of an atom at configuration `c` cut at `H` rows, outcome `m`, row `r`. -/
@[expose] public noncomputable def RowAtom.eval (H : ℕ) (c : M.Config) (m : Bool) (r : ℕ) : RowAtom M → Bool
  | .outcome => m
  | .top j => rowBit c 0 j
  | .here j => rowBit c r j
  | .before j => r ≠ 0 && rowBit c (r - 1) j
  | .after j => r + 1 < H && rowBit c (r + 1) j

/-- The value of a formula. -/
public noncomputable abbrev RowFormula.eval (H : ℕ) (c : M.Config) (m : Bool) (r : ℕ) (e : RowFormula M) : Bool :=
  e.evalBy (RowAtom.eval H c m r)

/-! ## Two rows that give the atoms the same values -/

section

variable {c c' : M.Config} {m m' : Bool} {H H' r r' : ℕ} (same : ∀ a, RowAtom.eval H c m r a = a.eval H' c' m' r')
include same

theorem same_control : c.1 = c'.1 ∧ c.2.v = c'.2.v := by
  simpa [RowAtom.eval, rowBit] using same (.top (.control c'.1 c'.2.v))

/-- Only the first row has no control in the row before it. -/
theorem same_first : r = 0 ↔ r' = 0 := by
  simpa [RowAtom.eval, rowBit, same_control same, not_iff_not] using same (.before (.control c'.1 c'.2.v))

variable [DecidableEq α] {l l' : List α} (col : α → RowBit M)
  (hl : ∀ r a, rowBit c r (col a) = decide (l[r]? = some a) := by intros; rfl)
  (hl' : ∀ r a, rowBit c' r (col a) = decide (l'[r]? = some a) := by intros; rfl)
include hl hl'

/-- The bits `col a` spell the list `l` in `c` and `l'` in `c'`. The two lists agree on top, in the row and in the
row before. -/
theorem same_column : l.head? = l'.head? ∧ l[r]? = l'[r']? ∧ (r ≠ 0 → r' ≠ 0 → l[r - 1]? = l'[r' - 1]?) := by
  refine ⟨Option.ext fun a => ?_, Option.ext fun a => ?_, fun _ _ => Option.ext fun a => ?_⟩
  · simpa [RowAtom.eval, hl, hl', List.head?_eq_getElem?] using same (.top (col a))
  · simpa [RowAtom.eval, hl, hl'] using same (.here (col a))
  · simpa [RowAtom.eval, *] using same (.before (col a))

/-- They agree in the row with the top taken off. -/
theorem same_tail (low : l.length ≤ H) (low' : l'.length ≤ H') : l.tail[r]? = l'.tail[r']? :=
  Option.ext fun a => by have := same (.after (col a)); grind [RowAtom.eval]

/-- They agree in the row with a letter put on top. -/
theorem same_cons (a : α) : (a :: l)[r]? = (a :: l')[r']? := by
  have := same_column same col hl hl'
  have first := same_first same
  grind

end

/-- A bit that depends only on the values of the atoms is the value of a formula. -/
theorem exists_formula (g : M.Config → Bool → ℕ → Bool)
    (depends : ∀ {H c m r H' c' m' r'}, c.2.HeightLe H → c'.2.HeightLe H' →
      (∀ a, RowAtom.eval H c m r a = a.eval H' c' m' r') → g c m r = g c' m' r') :
    ∃ e : RowFormula M, ∀ H c m r, c.2.HeightLe H → e.eval H c m r = g c m r :=
  (Formula.exists_evalBy (fun s : ℕ × M.Config × Bool × ℕ => RowAtom.eval s.1 s.2.1 s.2.2.1 s.2.2.2)
    (fun s => g s.2.1 s.2.2.1 s.2.2.2) Finset.univ.toList (fun s => s.2.1.2.HeightLe s.1)
    fun _ _ low low' h => depends low low' fun a => h a (by simp)).imp fun _ h H c m r => h (H, c, m, r)

variable (M)

theorem exists_next (j : RowBit M) : ∃ e : RowFormula M, ∀ H c m r, c.2.HeightLe H →
    e.eval H c m r = rowBit (StackMachine.next c m) r j := by
  refine exists_formula _ fun {H c m r H' c' m' r'} low low' same => ?_
  obtain rfl : m = m' := same .outcome
  have ⟨label, control⟩ := same_control same
  have first := same_first same
  have stack k := same_column same (.stack k)
  have input := same_column same .input
  have output := (same_column same .output).2.1
  have written b := same_cons same .output (a := b)
  have popped k := same_tail same (.stack k) (low := low.1 k) (low' := low'.1 k)
  have read := same_tail same .input (low := low.2.1) (low' := low'.2.1)
  simp only [StackMachine.next, ← label, ← control]
  rcases M.box c.1 with ⟨_ | _ | _ | _ | _ | _, _⟩ | _ <;> cases j <;>
    simp only [rowBit, Box.run, StackOp.step, Function.update_apply, output, written] <;> first | rfl | grind

theorem exists_select (s : Selector) : ∃ e : RowFormula M, ∀ H c m r, c.2.HeightLe H →
    e.eval H c m r = selects (StackMachine.request c) s r := by
  refine exists_formula _ fun {H c m r H' c' m' r'} _ _ same => ?_
  have ⟨label, control⟩ := same_control same
  have first := same_first same
  have height k : ((c.2.stk k).length ≤ r ↔ (c'.2.stk k).length ≤ r') ∧
      ((c.2.stk k).length = r ↔ (c'.2.stk k).length = r') := by
    have := same_column same (.stack k)
    grind
  simp only [StackMachine.request, ← label, ← control]
  split
  · next ρ _ _ _ => cases ρ c.2.v <;> cases s <;> simp only [selects, Request.map, height]
  · rfl

/-- What row `r` of the first configuration depends on: whether the input has a bit `r` (`true`), and that bit. -/
@[expose] public def inputAtom (x : List Bool) (r : ℕ) : Bool → Bool
  | true => r < x.length
  | false => x.getD r false

theorem exists_start (j : RowBit M) : ∃ e : Formula Bool, ∀ x r, e.evalBy (inputAtom x r) = rowBit (M.start x) r j := by
  obtain ⟨e, he⟩ := Formula.exists_evalBy (S := List Bool × ℕ) (fun s => inputAtom s.1 s.2)
    (fun s => rowBit (M.start s.1) s.2 j) [true, false] (fun _ => True) fun ⟨x, r⟩ ⟨x', r'⟩ _ _ same => by
      have : x[r]? = x'[r']? := by simp [inputAtom] at same; grind
      cases j <;> simp [rowBit, this]
  exact ⟨e, fun x r => he (x, r) trivial⟩

/-- The formula for a bit of the first configuration. -/
public noncomputable def start (j : RowBit M) : Formula Bool := (exists_start M j).choose

/-- The formula for a bit of the next configuration. -/
public noncomputable def next (j : RowBit M) : RowFormula M := (exists_next M j).choose

/-- The formula for a selector of the machine's request, the position being the row. -/
public noncomputable def select (s : Selector) : RowFormula M := (exists_select M s).choose

variable {M} {c : M.Config} {m : Bool} {H r : ℕ}

/-- `start` computes the first configuration. -/
public theorem eval_start (x : List Bool) (j : RowBit M) :
    (start M j).evalBy (inputAtom x r) = rowBit (M.start x) r j :=
  (exists_start M j).choose_spec x r

variable (hc : c.2.HeightLe H)
include hc

/-- `next` computes the next configuration, if no stack exceeds the rows. -/
public theorem eval_next (j : RowBit M) : (next M j).eval H c m r = rowBit (StackMachine.next c m) r j :=
  (exists_next M j).choose_spec H c m r hc

/-- `select` computes the selectors. -/
public theorem eval_select (s : Selector) : (select M s).eval H c m r = selects (StackMachine.request c) s r :=
  (exists_select M s).choose_spec H c m r hc

end Crypto.Complexity.Tableau
