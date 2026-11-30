/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.LayoutSound
public import Crypto.Lang.Sound
public import Crypto.Machine.ClassicalRun
public import Crypto.Asm.Guest
import Crypto.Asm.Lift
import Crypto.Machine.Forget
public import Crypto.Lang.Tactic

/-! # Running a program without oracles inside a statement -/

namespace Crypto.Lang

open Asm ITree Crypto.Comp
open Prog (Store wt)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {Q : List Shape} (ℓ m lv : ℕ)

/-- The sizes of the input and of the output, and the parameter. -/
public abbrev RunR : Ctx := [.nat ℓ, .nat m, .nat lv]

/-- The input area, then the output area. -/
public abbrev RunW : Ctx := [.data (.block ℓ m)]

/-- Enter `G`. -/
@[expose] public def runCode (G : Prog Empty Empty) (E : Env) : Code Ω Ξ :=
  .callClosed G ⟨E.size 0, E.size 1, .lit 0, E.size 2⟩ (E.W.getD 0 (.lit 0)).base

variable {ℓ m lv} in
theorem runs_runCode {E : Env} {A : Bounds} {C : Store} {n wd : ℕ} {r} {w : (RunW ℓ m).Val}
    (h : E.Models (R := RunR ℓ m lv) C n A wd Q r w) {T : ℕ} {G : Prog Empty Empty} {f : List Word → Fin m → Word}
    {p : Prices Ω Ξ} (guest : G.Computes noOracle [lv] 0 (fun l => .done (f l)) fun _ => T) :
    (runCode G E).Runs Θ p ⟨E.writes C n (RunW ℓ m), ⊤⟩ wd C (.done ((w.1.1, f (List.ofFn w.1.1)), ()))
      fun w' D j => (RunW ℓ m).Holds E.W D w' ∧ j ≤ frameSteps noOracle ℓ m A + T := by
  obtain ⟨b, hb, bound⟩ := h.keptW.laid.mem .z
  obtain ⟨input : _ = List.ofFn w.1.1, room, written⟩ := (Place.var .z).areas h (v := b.eval C.aregs) fun j _ =>
    (congrArg (·.site C (0 + j)) hb).trans (by rw [Nat.zero_add]; rfl)
  rw [runCode, show E.W.getD 0 (.lit 0) = .mem b from hb]
  have run := (guest.runs 0 (List.ofFn w.1.1) trivial).forget
  rw [← input] at run
  have hosted := Code.runs_closed (Θ := Θ) (p := p) (w := wd) (M := ⟨E.writes C n (RunW ℓ m), ⊤⟩)
    (fr := ⟨E.size 0, E.size 1, .lit 0, E.size 2⟩)
    ⟨rfl, (h.eval_size .z).1, (h.eval_size (.s .z)).1, rfl, (h.eval_size (.s (.s .z))).1⟩ run room
  refine .congr (.map (f := fun x => ((w.1.1, x.1), ())) (hosted.mono ?_)) (by simp [input])
  rintro ⟨y, _⟩ _ _ ⟨_, κ, ⟨F, _, ⟨rfl, time⟩, rfl, steps, -⟩, rfl, rfl⟩
  refine ⟨Store.ofFn_words F m ▸ written _, ?_⟩
  have := Prog.wt_mono (le_of_add_le_left bound)
  simp only [frameSteps, Prog.frameWords, Finset.univ_eq_empty, Finset.sum_empty, Operand.eval_lit, List.map_singleton,
    List.sum_singleton] at *
  omega

variable (T : ℕ) (G : Prog Empty Empty) (f : Erased (List Word → Fin m → Word))
  (h : G.Computes noOracle [lv] 0 (fun l => .done (f.out l)) fun _ => T) (cl : G.Classical)

/-- Run `G` (computing `f` in time `T` at parameter `lv`) from the first area into the second. -/
@[expose] public def Stmt.run : Stmt Θ (RunR ℓ m lv) (RunW ℓ m) Q := .prim
  { code := runCode G
    den := .mk fun _ w => .done ((w.1.1, f.out (List.ofFn w.1.1)), ())
    cost _ A _ := frameSteps noOracle ℓ m A + T
    calls := 0
    hosted := ⊤
    realizes := fun _ _ _ _ _ _ _ hC => by rw [Erased.out_mk]; exact runs_runCode hC h
    behaves := fun _ _ => by rw [Erased.out_mk]; exact .done
    avoids := fun _ => by simpa [runCode] using fun _ => cl
    work := .cast ⟨3 + ℓ + m + T, 3, by omega⟩
    peak := ℓ + m
    cost_le := fun _ A _ U _ hA hU => Work.le_cast <| by
      have := awt_le_copyCost (le_of_add_le_left hA.mem)
      have := awt_le_copyCost (show ℓ ≤ U by omega); have := awt_le_copyCost (show m ≤ U by omega)
      simp only [frameSteps, Prog.frameWords, Finset.univ_eq_empty, Finset.sum_empty, Prog.wt_eq, Work.steps_nat] at *
      omega }

@[simp, den] public theorem Stmt.den_run (r w) : ⟦(run ℓ m lv T G f h cl : Stmt Θ _ _ Q)⟧ r w =
    .done ((w.1.1, f.out (List.ofFn w.1.1)), ()) := by
  simp [run]

section
variable {lv T G} (within : G.Within .empty [lv] 0 T)

/-- Run a classical program that halts in time on every input; the first `m` words of its result are kept. -/
@[expose] public def Stmt.runTotal : Stmt Θ (RunR ℓ m lv) (RunW ℓ m) Q :=
  .run ℓ m lv T G (.mk fun l => (G.final [lv] T l).words m) (Erased.out_mk _ ▸ within.computes_final cl m) cl

@[simp, den] public theorem Stmt.den_runTotal (r w) : ⟦(runTotal ℓ m cl within : Stmt Θ _ _ Q)⟧ r w =
    .done ((w.1.1, (G.final [lv] T (List.ofFn w.1.1)).words m), ()) := by
  simp [runTotal]

end

end Crypto.Lang
