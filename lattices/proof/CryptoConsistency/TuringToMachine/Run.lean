/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Strings.Functions
public import CryptoConsistency.TuringToMachine.InputOutput
import Crypto.Lang.Program.Surface

/-! # A Turing machine on the word RAM for `2 ^ B` steps

A counter of `B` bits ends the loop, whatever the machine does. One program serves polynomial time, with logarithmic
`B`, and polynomial space, with polynomial `B`. -/

namespace Crypto.Complexity.TuringToMachine

open Turing Lang TM2 ITree
open scoped PolyBd

variable (A : TM2ComputableAux Bool Bool) {n H B b : ℕ} {x z : List Bool}

/-- Count, and make one step. -/
noncomputable proc turn {n H B : ℕ} (in .. Sizes n H B) (var .. Vars A H B) using noOracle :=
  increment t c
  step A q m

/-- The counter has not overflowed. -/
noncomputable abbrev counting : Cond (Sizes n H B) (Vars A H B) :=
  .zero (.get (.w (place% (in .. Sizes n H B) (var .. Vars A H B) => c)))

variable {A}

theorem den_turn (r : Sizes.Val n H B) (w : Vars.Val A H B) :
    ∃ t d, natOfBits t + 2 ^ B * d.toNat = natOfBits w.t + 1 ∧ ⟦turn A (n := n)⟧ r w =
      (⟦step A⟧ {} (w.q, w.m, ())).map fun s => (w.len, w.y, s.1, s.2.1, t, bitW d, ()) := by
  unpack r
  unpack w
  obtain ⟨t', d, den, sum⟩ := den_increment (Θ := noOracle) t c
  exact ⟨t', d, sum, by run_proc [turn, den]⟩

theorem ends_turn (r : Sizes.Val n H B) (w : Vars.Val A H B) :
    EndsWithin ((counting A).eval r) (⟦turn A⟧ r) (2 ^ B) w := by
  refine .of_variant (fun w : Vars.Val A H B => if w.c = 0 then 2 ^ B - natOfBits w.t else 0)
    (fun (w : Vars.Val A H B) on => ?_) (by split; exacts [Nat.sub_le .., Nat.zero_le _])
  obtain ⟨t, d, sum, den⟩ := den_turn r w
  have := natOfBits_lt w.t
  rw [den, ite_eq_left (show w.c = 0 from of_decide_eq_true on)]
  exact all_map.2 ((Stmt.total ..).mono fun _ _ _ => by cases d <;> simp [Vars.Val.c, Vars.Val.t] at * <;> omega)

/-- From step `j` on, the loop makes the remaining steps. -/
theorem whileM_turn (low : ∀ j < 2 ^ B, InColumns (run A x j).stk b) (room : b + growth A ≤ H + 1) (r : Sizes.Val n H B)
    (len y) {N j : ℕ} (left : j + N = 2 ^ B) {t d} (count : natOfBits t + 2 ^ B * d.toNat = j) : ∃ t' c',
    whileM ((counting A).eval r) (⟦turn A⟧ r) N (vars (run A x j) len y t (bitW d)) =
      .done (vars (run A x (2 ^ B)) len y t' c') := by
  induction N generalizing j t d with
  | zero => exact ⟨t, _, by rw [← left]; rfl⟩
  | succ N ih =>
    obtain rfl : d = false := by cases d; exacts [rfl, by simp at count; omega]
    obtain ⟨t', d', sum, den⟩ := den_turn r (vars (run A x j) len y t (bitW false))
    rw [whileM_succ rfl, den, show ⟦step A⟧ {} (_, _, ()) = _ from den_step _ (low j (by omega)) room, ← run_succ]
    exact ih (by omega) (sum.trans (congrArg (· + 1) count))

variable (A) in
/-- Push the input, make the steps, read the output. -/
noncomputable abbrev whole (h : n ≤ (H + 1) * 64) : Stmt noOracle (Sizes n H B) (Vars A H B) [] :=
  .seq (before A h) <| .seq (.while (counting A) (turn A) _ ends_turn) (after A)

theorem den_whole (h : x.length ≤ (H + 1) * 64) (low : ∀ j < 2 ^ B, InColumns (run A x j).stk b)
    (room : b + growth A ≤ H + 1) (halt : run A x (2 ^ B) = haltWith A z) (short : z.length ≤ H + 1) (r len q m t c) :
    ∃ t' c', ⟦whole A (B := B) h⟧ r (len, fun j => Prog.memOf (inputWords x) j, q, m, t, c, ()) =
      .done (vars (haltWith A z) ⟨z.length, by omega⟩ (outputWords H z) t' c') := by
  obtain ⟨t', c', (loop : whileM _ _ _ (vars (startOn A x) _ _ _ 0) = _)⟩ := whileM_turn low room r len
    (fun j => Prog.memOf (inputWords x) j) (Nat.zero_add _) (t := fun _ => 0) (d := false) (by simp [natOfBits])
  exact ⟨t', c', by rw [Stmt.den_seq, den_before, done_bind, Stmt.den_seq, Stmt.den_while, loop, done_bind, halt,
    den_after short]⟩

variable (A) in
/-- The machine on the input string for `2 ^ B` steps, on columns of height `H + 1`. -/
public noncomputable def simulate (H B : LenExpr) (h : ∀ n, n ≤ (H.eval n + 1) * 64) :
    StrAlg (H.eval · + 1) 0 fun n => 2 ^ B.eval n + 1 where
  R n := Sizes n (H.eval n) (B.eval n)
  W n := (Vars A (H.eval n) (B.eval n)).drop 2
  bound n := H.eval n + 1
  layout _ := layout%
  body n := whole A (h n)
  poly := by
    have := H.polyBd; have := B.polyBd
    have push := poly_push (A := A) (Θ := fun _ => noOracle) H.polyBd
    have step := poly_step (A := A) (Θ := fun _ => noOracle) H.polyBd
    have test : PolyBd fun n =>
        let d := (counting A (n := n) (H := H.eval n) (B := B.eval n)).demand; d.work.ops + d.peak := by
      poly_static
    exact .loop (by poly_stmt) (by poly_stmt) (by poly_stmt) test
  polyBd_bound := by poly_static
  fits _ := Nat.le_mul_of_pos_left _ (by decide)

variable {H B : LenExpr} {h : ∀ n, n ≤ (H.eval n + 1) * 64}

/-- If the stacks fit the columns and the machine has halted by then, its output is returned. -/
public theorem returns_simulate (low : ∀ j < 2 ^ B.eval x.length, InColumns (run A x j).stk b)
    (room : b + growth A ≤ H.eval x.length + 1) (halt : run A x (2 ^ B.eval x.length) = haltWith A z)
    (short : z.length ≤ H.eval x.length + 1) : (simulate A H B h).Returns x z := by
  obtain ⟨⟨q, m, t, c, ⟨⟩⟩, input⟩ := Layout.exists_readW ((simulate A H B h).lengths x.length)
    (Prog.memOf (inputWords x))
  rw [StrAlg.Returns, StrAlg.den, input]
  generalize Layout.readR .. = r
  obtain ⟨t', c', den⟩ := den_whole (h _) low room halt short r 0 q m t c
  exact ⟨(⟨_, Nat.lt_succ_of_le short⟩, outputWords _ z), congrArg (map _) den, bits_outputWords short⟩

end Crypto.Complexity.TuringToMachine
