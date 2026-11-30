/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Stacks.Machine
public import ConsistencyDefs.Strings
public import Crypto.Machine.Tree
import CryptoConsistency.Simulation.Flat.Run
import CryptoConsistency.Simulation.Interpreter.Calls
import CryptoConsistency.Simulation.Interpreter.InOut
import CryptoConsistency.Simulation.Interpreter.Request
import CryptoConsistency.Simulation.Interpreter.Size
import CryptoConsistency.Strings.Input
import Crypto.Words.Memory

/-! # The interpreter follows a run; a stack machine follows a program (`exists_stackMachine`) -/

namespace Crypto.Complexity.Interpreter

open ITree Commands Flat Requests Stacks

variable {F : Program} {x : F.Place} {s s' : Flat.State} {n B S k : ℕ}

/-- One step between states within space `S`. -/
theorem grows_step {ι : Instruction} (hi : F.instr x = some ι) (now : s.WithinSpace n B S)
    (next : (ι.run s).WithinSpace n B S) : Grows numSize (3 * S + 2 * (stateSize n B S + 1)) (step F)
      (encode { pc := x } s) (encode { pc := F.next x (ι.taken s) } (ι.run s)) (ι.moved s + 4 * S) := by
  obtain ⟨act, taken, moved⟩ := ι.act_asked s
  have effect := simulates (x := x) (F.apart hi) (sizeLe_encode (act ▸ next) _)
  rw [act, taken, moved] at effect
  exact (grows_request hi now.win next.width ((grows_dispatch hi rfl effect).andLine rfl)).mono
    (by have := next.win.w; omega)

/-- The steps of a run. -/
theorem exec_steps {Z : ℕ} (room : 3 * S + 3 * (stateSize n B S + 1) + (step F).len ≤ Z)
    (h : F.Runs (·.WithinSpace n B S) x s k s') : ∃ x', Exec nums (SizeLe Z)
      (.loop (fun v => (F.instr v.pc).isSome) (step F)) (encode { pc := x } s) (encode { pc := x' } s')
        (k * (4 * S + 1)) := by
  induction h with
  | halt halted => exact ⟨_, .done (by simp [halted])⟩
  | step hi now rest ih =>
    obtain ⟨x', ih⟩ := ih
    exact ⟨x', (Exec.again (by simp [hi]) ((grows_step hi now rest.good.1).within (sizeLe_encode now _) (by omega)).1
      ih).mono (by nlinarith)⟩

/-- The whole run on `x`, along a run of the flat program that ends holding `y`. -/
theorem exec_main {x y : List Bool} {o}
    (h : F.Runs (·.WithinSpace x.length B S) F.first (.start [x.length] (inputWords x) o) k s)
    (holds : HoldsString y (s.store 0)) :
    let Z := 3 * S + 3 * (stateSize x.length B S + 1) + ((main F).len + 1) * (x.length + y.length + 1)
    ∃ a, Exec nums (SizeLe Z) (main F) (.blank { pc := F.first } x { events := o }) a
      (x.length + k * (4 * S + 1) + y.length) ∧ SizeLe Z a ∧ a.inp = [] ∧ a.out = y ∧ a.talk = s.talk := by
  intro Z
  have room : 3 * S + 3 * (stateSize x.length B S + 1) + (x.length + (input (X := F.Place)).len * (x.length + 1) +
      (step F).len + (output (X := F.Place)).len * (y.length + 1)) ≤ Z := by
    simp only [Z, main, Cmd.len]; nlinarith [Nat.zero_le (step F).len]
  simp only [Nat.mul_succ] at room
  obtain ⟨x', steps⟩ := exec_steps (Z := Z) (by omega) h
  obtain ⟨a, last, ends⟩ := run_output holds { pc := x' }
  have ⟨last, small⟩ := (last.grows numSize).within (z' := Z) (sizeLe_encode h.good.2 _) (by omega)
  have first := (((run_input F.first x o).grows numSize).within (z' := Z) (.blank ..) (by omega)).1
  exact ⟨a, (first.seq (steps.seq last)).mono (by omega), small, ends⟩

/-- One stack machine follows all paths of `P`. If a path on `x` takes `T` steps and space `S` and ends holding `y`, the
machine puts out `y` after the same events, in rounds linear in `T` and cubic in `S`, at heights quadratic in `S`. -/
public theorem exists_stackMachine (P : Prog Empty Empty) : ∃ (M : StackMachine) (C : ℕ), ∀ {x y f es l} {T S : ℕ},
    (P.tree noOracle 0 0 (.start [x.length] (inputWords x)) f).Path es l → l.2.steps ≤ T → l.2.space ≤ S →
      HoldsString y l.1 → M.Outputs x es y (C * ((x.length + T + y.length + 1) * (x.length + S + y.length + 1) ^ 3))
        (C * (x.length + S + y.length + 1) ^ 2) := by
  obtain ⟨M, C, machine⟩ := exists_machine (main (flatten P)) { pc := (flatten P).first }
  let D := 3 * ((flatten P).mentioned + 67) + (main (flatten P)).len + 200
  refine ⟨M, C * (10 * D ^ 2), fun {x y f es l T S} path time space holds => ?_⟩
  obtain ⟨k, hk, s, run, store, ended⟩ := runs_flatten path space ((length_inputWords x).trans_le (words_le _))
  obtain ⟨a, exec, small, inp, rfl, talk⟩ := exec_main run (store ▸ holds)
  have out := machine small inp (talk ▸ ended) exec
  generalize a.out.length = L at out ⊢
  have size : 3 * S + 3 * (stateSize x.length (flatten P).mentioned S + 1) +
      ((main (flatten P)).len + 1) * (x.length + L + 1) + 1 ≤ D * (x.length + S + L + 1) := by
    simp only [stateSize, D]
    nlinarith [Nat.zero_le ((flatten P).mentioned * (x.length + S + L)), Nat.zero_le ((main (flatten P)).len * S)]
  have turns : x.length + k * (4 * S + 1) + L + 1 ≤ 10 * ((x.length + T + L + 1) * (x.length + S + L + 1)) := by
    have : k * (4 * S + 1) ≤ 2 * T * (4 * S + 1) := Nat.mul_le_mul_right _ (by omega)
    nlinarith [Nat.zero_le (x.length * (x.length + S + L)), Nat.zero_le (L * (x.length + S + L)),
      Nat.zero_le (T * (x.length + L))]
  refine out.mono ?_ ?_
  · calc _ ≤ C * (10 * ((x.length + T + L + 1) * (x.length + S + L + 1)) * (D * (x.length + S + L + 1)) ^ 2) := by
          gcongr
      _ = _ := by ring
  · calc _ ≤ C * (10 * (D * (x.length + S + L + 1)) ^ 2) := by
          gcongr; exact (Nat.pow_le_pow_left size 2).trans (Nat.le_mul_of_pos_left _ (by decide))
      _ = _ := by ring

end Crypto.Complexity.Interpreter
