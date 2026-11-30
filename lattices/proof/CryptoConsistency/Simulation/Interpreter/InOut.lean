/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Interpreter.Instructions
public import ConsistencyDefs.Strings
import CryptoConsistency.Strings.Input
import Crypto.Words.Memory

/-! # Input and output, bit by bit (`run_input`, `run_output`) -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd Flat
open Function (update update_apply)
open Prog (memOf)

variable {X : Type} {s : Flat.State}

@[simp] theorem loopFree_locate : (locate : Command X).loopFree = true := by simp [locate, loopFree]

theorem eval_locate (a : State X) : let p := a.num .cnt / 64 + a.num .src
    locate.eval nums a = { a with
      v := { a.v with x := .ofNat _ (a.tab (.mem 0) p), y := .ofNat _ (a.num .cnt % 64) }
      num := update (update a.num .a p) .val (a.tab (.mem 0) p / 2 ^ 64) } := by
  simp [locate, eval]

theorem toNat_place (n : ℕ) : (BitVec.ofNat wordBits (n % 64)).toNat = n % 64 := by
  simp only [BitVec.toNat_ofNat, wordBits]; omega

/-! ## Input -/

/-- One more bit of input changes one bit of one word. -/
theorem memOf_inputWords_snoc (l : List Bool) (b : Bool) : let w := memOf (inputWords l) (l.length / 64)
    memOf (inputWords (l ++ [b])) = update (memOf (inputWords l)) (l.length / 64)
      (if b then w ||| .twoPow _ (l.length % 64) else w) := by
  refine funext fun a => BitVec.eq_of_getLsbD_eq fun j hj => ?_
  have := getLsbD_input_add l a hj
  rw [getLsbD_input_add _ _ hj, update_apply]
  cases b <;> split <;> simp_all [List.getElem?_append] <;> grind

theorem eval_absorb (a : State X) {w : Word} (src : a.num .src = 0) (h : a.tab (.mem 0) (a.num .cnt / 64) = w.toNat) :
    let w' := if a.v.reply then w ||| .twoPow _ (a.num .cnt % 64) else w
    absorb.eval nums a = { a with
      v := { a.v with x := w', y := .ofNat _ (a.num .cnt % 64) }
      num := update (update (update (update a.num .a (a.num .cnt / 64)) .val w'.toNat) .lit 1) .cnt (a.num .cnt + 1)
      tab := update a.tab (.mem 0) (update (a.tab (.mem 0)) (a.num .cnt / 64) w'.toNat) } := by
  simp only [absorb, eval, eval_locate, NumOp.step, toNat_place, src, Nat.add_zero, h, BitVec.ofNat_toNat,
    BitVec.setWidth_eq, eval_ofWord]
  simp

theorem tables_start (x : List Word) (n : ℕ) (o) : tables (Flat.State.start [n] x o) =
    update (update (fun _ _ => 0) (.mem 0) (wordTab (memOf x))) (.areg 0) (update (fun _ => 0) 1 n) := by
  ext r; cases r <;> simp [tables, Flat.State.start, winTab, update_apply] <;>
    split <;> simp [*, wordTab, memOf, Prog.Store.start, writeAt_single_eq_update, writeAt]

/-- The bits `done` are in the memory, the first of `rest` has just been read. -/
structure Reading (p : X) (o : Comp.Trace noOracle) (done rest : List Bool) (a : State X) : Prop where
  flag : a.v.flag = rest.head?.isSome
  reply : a.v.reply = rest.head?.getD false
  inp : a.inp = rest.tail
  cnt : a.num .cnt = done.length
  src : a.num .src = 0
  tab : a.tab = update (fun _ _ => 0) (.mem 0) (wordTab (memOf (inputWords done)))
  num : cleared a.num = fun _ => 0
  idle : a.un = (fun _ => 0) ∧ a.out = [] ∧ a.talk = { events := o } ∧ a.v.pc = p ∧ a.v.req = .none ∧
    a.v.taken = false

theorem Reading.next {p : X} {o} {done rest : List Bool} {b : Bool} {a} (h : Reading p o done (b :: rest) a) :
    Reading p o (done ++ [b]) rest ((absorb ;; readBit).eval nums a) := by
  rw [eval, eval_absorb a (w := memOf (inputWords done) (done.length / 64)) h.src (by simp [h.tab, h.cnt])]
  simp only [eval, NumOp.step, h.reply, h.inp, h.cnt, h.tab, Function.update_self, Function.update_idem]
  refine ⟨rfl, rfl, rfl, by simp, by simpa using h.src, ?_, by simp [scratchRegs, h.num], h.idle⟩
  dsimp only
  rw [memOf_inputWords_snoc]
  exact congrArg _ (funext fun p => by simp only [wordTab, update_apply]; split <;> rfl)

/-- The input is read into the state for the start of the flat machine. -/
public theorem run_input (p : X) (x : List Bool) (o) : Run nums input (.blank { pc := p } x { events := o })
    (encode { pc := p } (Flat.State.start [x.length] (inputWords x) o)) x.length := by
  obtain ⟨a, run, done, rest, e, len, h⟩ := Exec.loop (M := nums) (t := (·.flag)) (c := absorb ;; readBit) (k := 0)
    (I := fun k a => ∃ done rest, x = done ++ rest ∧ rest.length = k ∧ Reading p o done rest a)
    (by rintro _ ⟨_, _ | _, -, ⟨⟩, h⟩; exact h.flag)
    (by
      rintro _ a ⟨done, _ | ⟨b, rest⟩, e, ⟨⟩, h⟩
      exact ⟨h.flag, _, .loopFree (by simp [absorb, loopFree]) a, done ++ [b], rest, by simp [e], rfl, h.next⟩)
    (m := x.length) (s := readBit.eval nums (.blank { pc := p } x { events := o }))
    ⟨[], x, rfl, rfl, by
      constructor <;> simp [NumState.blank, eval, wordTab, memOf, inputWords, funext_iff, update_apply, cleared]⟩
  obtain rfl := List.length_eq_zero_iff.1 len
  obtain rfl := e.trans (List.append_nil _)
  refine (Exec.line rfl (run.seq (.loopFree (by simp [loopFree]) _))).as ?_ (by simp)
  simp [eval, eval_tidy, h.inp, h.cnt, h.tab, h.idle, h.num, scratchRegs, tables_start]
  exact ⟨funext fun r => by cases r <;> rfl, rfl⟩

/-! ## Output -/

variable {y : List Bool}

/-- `k` bits of `y` are still to be written, the later ones are out. -/
structure Writing (s : Flat.State) (y : List Bool) (k : ℕ) (a : State X) : Prop where
  flag : a.v.flag = decide (k = 0)
  cnt : a.num .cnt = k
  src : a.num .src = (s.store 0).aregs 0
  tab : a.tab = tables s
  inp : a.inp = []
  out : a.out = y.drop k
  talk : a.talk = s.talk

theorem Writing.next {k : ℕ} {a : State X} (h : Writing s y (k + 1) a) (holds : HoldsString y (s.store 0))
    (lt : k < y.length) : Writing s y k (emit.eval nums a) := by
  have last : y.drop k = y[k] :: a.out := h.out ▸ List.drop_eq_getElem_cons _
  simp only [emit, eval, eval_dec (r := .cnt) nofun, eval_locate, NumOp.step, toNat_place]
  constructor <;> simp [h.cnt, h.src, h.tab, h.inp, h.talk, last]
  simp [tables, ← holds.2 k lt, Nat.add_comm]

/-- The string that store 0 holds is written. -/
public theorem run_output (holds : HoldsString y (s.store 0)) (v : Flags X) :
    ∃ a, Run nums output (encode v s) a y.length ∧ a.inp = [] ∧ a.out = y ∧ a.talk = s.talk := by
  obtain ⟨a, run, -, h⟩ := Exec.loop (M := nums) (t := (!·.flag)) (c := emit) (k := 0)
    (I := fun k a => k ≤ y.length ∧ Writing s y k a) (fun _ h => by simp [h.2.flag])
    (fun k a ⟨lt, h⟩ => ⟨by simp [h.flag], _, .loopFree (by simp [emit, loopFree]) a, Nat.le_of_succ_le lt,
      h.next holds lt⟩)
    (s := (fetch .src (.areg 0) 0 ;; fetch .cnt (.areg 0) 2 ;; isZero .cnt).eval nums (encode v s))
    ⟨le_rfl, by constructor <;> simp [eval, tables, holds.1]⟩
  exact ⟨a, .line (by simp [loopFree]) (run.mono (by simp)), h.inp, h.out, h.talk⟩

end Crypto.Complexity.Interpreter
