/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Tableau.Layout

/-! # The grids of the tableau

The formulas of `Tableau/Logic` on wires: the selectors and the next configuration, whose atoms are wires of the
configuration (`Spec.leaf`); the marks, and the first configuration, which reads them and the input. -/

namespace Crypto.Complexity.Tableau

open Stacks Formulas Plans

variable {n t r b : ℕ}

/-- The row, as a form. -/
@[expose] public def row : Affine := ⟨.const 0, .const 0, .const 1⟩

/-- Its value is the number of the row. -/
@[simp] public theorem eval_row : row.eval n t r = r := by simp [row, Affine.eval, LenExpr.eval]

namespace Spec

variable (S : Spec)

/-! ## Reading a configuration -/

/-- The wire of bit `j` in row `i + d·r`, the row of zeros being row 0. -/
@[expose] public noncomputable def wire (i d : ℕ) (j : RowBit S.M) : Affine :=
  ⟨.add S.first (.const (Grid.wire S.span 0 i j)), S.roundWires, .const (S.rowWires * d)⟩

theorem eval_wire (i d : ℕ) (j : RowBit S.M) :
    (S.wire i d j).eval n t r = Grid.wire S.span (S.cfgBase n t) (i + d * r) j := by
  simp only [wire, Affine.eval, LenExpr.eval, Grid.wire, cfgBase, rowWires, Nat.mul_add, Nat.mul_assoc]; omega

/-- The wire of an atom, the outcome being on wire `outcome`. -/
@[expose] public noncomputable def leaf (outcome : Affine) : RowAtom S.M → Affine
  | .outcome => outcome
  | .top j => S.wire 1 0 j
  | .here j => S.wire 1 1 j
  | .before j => S.wire 0 1 j
  | .after j => S.wire 2 1 j

variable {S} {outcome : Affine} {V : ℕ → Bool} {c : S.M.Config}

theorem leaf_lt (above : S.base n t ≤ b) (low : outcome.eval n t r < b) (hr : r < S.size.eval n) (a : RowAtom S.M) :
    (S.leaf outcome a).eval n t r < b := by
  have order := (S.order n t).2.1
  cases a <;> simp only [leaf, eval_wire]
  case outcome => exact low
  all_goals exact ((Grid.wire_lt (by simp only [LenExpr.eval]; omega) _).trans_eq order).trans_le above

theorem Holds.leaf (h : S.Holds n t V c) (hr : r < S.size.eval n) (a : RowAtom S.M) :
    V ((S.leaf outcome a).eval n t r) = a.eval (S.size.eval n) c (V (outcome.eval n t r)) r := by
  cases a <;> simp only [Spec.leaf, eval_wire, RowAtom.eval]
  all_goals rw [h _ (by omega)]; grind

variable (S)

/-! ## The grids -/

/-- The record wire, in the round. -/
public noncomputable abbrev recordAt : Affine := ⟨S.record₀, S.roundWires, .const 0⟩

/-- The form gives the record wire. -/
public theorem eval_recordAt : S.recordAt.eval n t r = S.record n t := by simp [Affine.eval, LenExpr.eval, record]

/-- The formulas of the selectors, a row for each position of the pool. They do not read the outcome. -/
public noncomputable abbrev selectGrid : Grid Selector (RowAtom S.M) :=
  ⟨S.size, maxSize (select S.M), S.leaf (.cst (.const 0)), select S.M, fun s => le_add_right (le_maxSize _ s)⟩

/-- The formulas of the next configuration. -/
public noncomputable abbrev nextGrid : Grid (RowBit S.M) (RowAtom S.M) :=
  ⟨S.size, S.span, S.leaf S.recordAt, next S.M, fun j => le_add_right (le_max_of_le_right (le_maxSize _ j))⟩

/-- The marks that are set, one for each bit of the input. -/
public abbrev markGrid : Grid Unit Unit :=
  ⟨S.len, 4, fun _ => .cst (.const 0), fun _ => .always (), fun _ => le_rfl⟩

/-- The formulas of the first configuration; input bit `r` is on wire `r`. -/
public noncomputable abbrev startGrid : Grid (RowBit S.M) Bool :=
  ⟨S.size, S.span, (cond · (Grid.wireAt 4 S.past (.const 0) ()) row), start S.M,
    fun j => le_add_right (le_max_of_le_left (le_maxSize _ j))⟩

variable {S}

/-- The selectors read the configuration, which lies below them. -/
public theorem reads_select : S.selectGrid.ReadsBelow n t (S.base n t) :=
  have order := S.order n t
  fun _ => leaf_lt le_rfl (by simp only [Affine.eval_cst, LenExpr.eval]; omega)

/-- The selectors are written below the record wire, and tell the request. -/
public theorem run_select (hc : S.Holds n t V c) (low : c.2.HeightLe (S.size.eval n)) (zero : ZeroFrom (S.base n t) V) :
    let V' := (S.selectGrid.flips n t (S.base n t)).foldl Flip.run V
    Confined (S.base n t) (S.record n t) V V' ∧
      ∀ s, ∀ e < S.size.eval n, V' (S.sel n t s e) = selects (StackMachine.request c) s e :=
  have ⟨frame, values⟩ := Grid.run_flips reads_select zero
  ⟨(S.order n t).2.2.1 ▸ frame, fun s e he =>
    (values e he s).trans ((congrArg (Formula.evalBy · _) (funext (hc.leaf he))).trans (eval_select low s))⟩

/-- The next configuration reads the present one and the record wire. -/
public theorem reads_next : S.nextGrid.ReadsBelow n t (S.rows n (t + 1)) :=
  have := S.order n t
  fun _ => leaf_lt (by unfold rows; omega) (S.eval_recordAt.trans_lt (by unfold rows; omega))

/-- The next configuration is computed from the recorded outcome. -/
public theorem run_next (hc : S.Holds n t V c) (low : c.2.HeightLe (S.size.eval n))
    (zero : ZeroFrom (S.cfgBase n (t + 1)) V) :
    let V' := (S.nextGrid.flips n t (S.rows n (t + 1))).foldl Flip.run V
    V' (S.record n t) = V (S.record n t) ∧ S.Holds n (t + 1) V' (StackMachine.next c (V (S.record n t))) ∧
      ZeroFrom (S.base n (t + 1)) V' := by
  have := S.order n t
  obtain ⟨frame, values⟩ := Grid.run_flips reads_next (zero.mono (Nat.le_add_right ..))
  refine ⟨frame.below _ (by unfold rows; omega), .of_written zero frame fun r hr j => (values r hr j).trans ?_,
    frame.above.mono (le_of_add_le_left rows_add.le)⟩
  simp only [hc.leaf hr, eval_recordAt]
  exact eval_next low j

theorem reads_marks : S.markGrid.ReadsBelow n 0 (S.past.eval n) :=
  fun _ _ _ => (Affine.eval_cst ..).trans_lt (Nat.succ_pos _)

theorem reads_start : S.startGrid.ReadsBelow n 0 (S.rows n 0) :=
  have := S.order n 0
  fun _ (hr : _ < S.size.eval n) => Bool.rec (eval_row.trans_lt (by unfold rows; omega))
    ((Grid.eval_wireAt ..).trans_lt (Nat.lt_add_right _ (mark_lt (Nat.lt_add_left _ hr))))

variable (S n) in
/-- The flips that set the marks and write the first configuration. -/
public noncomputable abbrev opening : List (Flip ℕ) :=
  S.markGrid.flips n 0 (S.past.eval n) ++ S.startGrid.flips n 0 (S.rows n 0)

theorem marks_le : S.past.eval n + S.markGrid.size.eval n ≤ S.cfgBase n 0 :=
  le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_right ..)) _)

/-- The opening is written below the first round. -/
public theorem fits_opening : ∀ f ∈ S.opening n, Gates.Fits 0 (S.base n 0) f.raw :=
  List.forall_mem_append.2
    ⟨Grid.fits_flips reads_marks (Nat.zero_le _) (marks_le.trans (le_of_add_le_left (S.order n 0).2.1.le)),
      Grid.fits_flips reads_start (Nat.zero_le _) (le_of_add_le_left rows_add.le)⟩

/-- The first configuration is computed from the input. -/
public theorem run_opening {x : List Bool} (len : x.length = S.len.eval n) :
    let V := (S.opening n).foldl Flip.run (x.getD · false)
    S.Holds n 0 V (S.M.start x) ∧ ZeroFrom (S.base n 0) V := by
  have order := S.order n 0
  obtain ⟨marked, set⟩ := Grid.run_flips (reads_marks (S := S) (n := n)) (V := (x.getD · false)) fun i hi =>
    List.getD_eq_default _ _ (by simp only [LenExpr.eval] at hi; omega)
  have zero := marked.above.mono marks_le
  obtain ⟨frame, values⟩ := Grid.run_flips reads_start (zero.mono (Nat.le_add_right ..))
  rw [opening, List.foldl_append]
  refine ⟨.of_written zero frame fun r hr j => (values r hr j).trans
    ((congrArg (Formula.evalBy · _) (funext ?_)).trans (eval_start x j)),
    frame.above.mono (le_of_add_le_left rows_add.le)⟩
  refine Bool.rec ?_ ?_ <;> simp only [cond, eval_row, Grid.eval_wireAt, inputAtom]
  · exact marked.below r (by simp only [LenExpr.eval]; omega)
  rw [len]
  by_cases h : r < S.len.eval n
  · exact (set r h ()).trans (by simp [Formula.evalBy, h])
  · exact (marked.above _ (.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_not_lt h)) _)
      (Grid.le_wire ..))).trans (decide_eq_false h).symm

end Spec

end Crypto.Complexity.Tableau
