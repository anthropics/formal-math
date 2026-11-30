/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Flat.Space
public import CryptoConsistency.Simulation.Interpreter.Instructions

/-! # The request of an instruction is laid out and made (`grows_request`) -/

namespace Crypto.Complexity.Interpreter

open Commands Cmd Flat Requests
open Function (update update_apply)

variable {X : Type} {x : X} {s : Flat.State} {ι : Instruction} {S : ℕ}

/-! ## The operands in binary -/

/-- The state `a` is that for `s` at place `x`, but for scratch, words, test and request. -/
structure UpToScratch (x : X) (s : Flat.State) (a : State X) : Prop where
  num : cleared a.num = numbers s
  rest : a.tab = tables s ∧ a.un = (fun _ => 0) ∧ a.inp = [] ∧ a.out = [] ∧ a.talk = s.talk ∧ a.v.pc = x ∧
    a.v.taken = false

/-- The operands are looked up in the window; the request stands if they are distinct qubits of it. -/
theorem eval_requestOn (ρ) (u : ℕ) {k : ℕ} (hk : k ≤ 3) (rs : Fin k → ℕ) :
    let a := (requestOn ρ u hk rs).eval nums (encode { pc := x } s)
    UpToScratch x s a ∧
      (∀ j : Fin 3, a.num (.opd j) = if hj : j < k then winTab s.win ((s.store u).aregs (rs ⟨j, hj⟩)) else 0) ∧
      a.v.req = open Classical in if s.Holds fun j => (s.store u).aregs (rs j) then ρ else .none := by
  have read : tables s .win = winTab s.win ∧ tables s (.areg u) = (s.store u).aregs ∧ numbers s .width = s.win.w ∧
    ∀ j, numbers s (.opd j) = 0 := ⟨rfl, rfl, rfl, fun _ => rfl⟩
  match k with
  | 0 | 1 | 2 | 3 =>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [requestOn, operand, eval, seqs, List.finRange, List.ofFn_succ, Fin.forall_fin_succ,
      scratchRegs, read, Flat.State.Holds, Function.Injective] <;> grind [winTab]

theorem loopFree_operands : (operands ι : Command X).loopFree = true := by
  have fresh r u rk : (fresh r u rk : Command X).loopFree = true := by cases rk <;> simp [Interpreter.fresh, loopFree]
  cases ι <;> simp [operands, requestOn, operand, loopFree, fresh]

/-- `a` holds the request of `ι` with its operands in binary, which are at most `S`. -/
structure Ready (x : X) (s : Flat.State) (S : ℕ) (ι : Instruction) (a : State X) : Prop extends UpToScratch x s a where
  same : a.v.req.map (fun j => a.num (.opd j)) = ι.request s
  few : ∀ j, a.num (.opd j) ≤ S

/-- A gate or a measurement: the request `ρ` on the positions of the qubits, if the window holds them. -/
theorem ready_on (win : s.win.Le S) {u k : ℕ} (hk : k ≤ 3) (rs : Fin k → ℕ) (ρ : Request (Fin 3))
    (hι : ι.request s = open Classical in if s.Holds fun j => (s.store u).aregs (rs j) then
      ρ.map fun j : Fin 3 => if hj : j < k then s.win.pos ((s.store u).aregs (rs ⟨j, hj⟩)) else 0 else .none) :
    Ready x s S ι ((requestOn ρ u hk rs).eval nums (encode { pc := x } s)) := by
  obtain ⟨near, value, req⟩ := eval_requestOn (x := x) (s := s) ρ u hk rs
  generalize eval _ _ _ = a at *
  refine ⟨near, ?_, fun j => by have := win.pos; grind [winTab]⟩
  by_cases h : s.Holds fun j => (s.store u).aregs (rs j)
  exacts [by simp [req, hι, h, value, winTab, h.1 _], by simp [req, hι, h]]

theorem eval_operands (win : s.win.Le S) (next : (ι.run s).width ≤ S) :
    Ready x s S ι ((operands ι).eval nums (encode { pc := x } s)) := by
  cases ι
  case qgate | measure => exact ready_on win _ _ _ (by simp [Instruction.request])
  case enter fr _ =>
    change s.width + s.granted _ fr ≤ S at next
    obtain ⟨_, _, _ | _, _⟩ := fr <;> refine ⟨⟨by simp [operands, fresh, eval, scratchRegs], ?_⟩, ?_, ?_⟩ <;>
      simp_all [operands, fresh, eval, numbers, tables, Instruction.request, Flat.State.granted, Fin.forall_fin_succ,
        Nat.add_comm]
  case ret d =>
    change s.width - (s.frame d).qubits ≤ S at next
    refine ⟨⟨by simp [operands, eval, scratchRegs], ?_⟩, ?_, ?_⟩ <;>
      simp_all [operands, eval, numbers, Instruction.request, Fin.forall_fin_succ]
  all_goals exact ⟨⟨cleared_numbers _, by simp [operands, eval]⟩, rfl, fun _ => S.zero_le⟩

/-! ## The operands in unary -/

/-- The state after `i` units have gone from operand `j` to its counter. -/
def ticked (j : Fin 3) (a : State X) (i : ℕ) : State X := { a with
  v := { a.v with flag := decide (i = a.num (.opd j)) }
  num := update (update a.num .lit 0) (.opd j) (a.num (.opd j) - i), un := update a.un j (a.un j + i) }

/-- Counting an operand down raises its counter. -/
theorem grows_tick (j : Fin 3) (a : State X) : Grows numSize (a.num (.opd j)) (times (.opd j) (.act (.tick j))) a
    (ticked j a (a.num (.opd j))) (a.num (.opd j)) := by
  refine grows_times _ rfl (by simp [ticked, eq_comm, funext_iff, update_apply]) (fun _ _ => rfl) (fun _ _ => ?_)
    fun z h i hi => ?_
  · simp [ticked, eval, funext_iff, update_apply]; grind
  · have up := h.mono (z.le_add_right (a.num (.opd j)))
    refine { up with num := fun r => ?_, un := fun u => ?_ }
    · have := up.num r; have := up.num (.opd j)
      simp only [ticked, update_apply]; split_ifs <;> omega
    · have := h.un u; have := h.un j
      simp only [ticked, update_apply]; split <;> omega

theorem grows_count {a : State X} (h : Ready x s S ι a) : Grows numSize (3 * S) count a
    { encode { pc := x, req := a.v.req } s with un := fun j => a.num (.opd j) } (3 * S) := by
  have paid : a.num (.opd 0) + (a.num (.opd 1) + a.num (.opd 2)) ≤ 3 * S := by
    have := h.few 0; have := h.few 1; have := h.few 2; omega
  have ticks := (grows_tick 0 a).seq ((grows_tick 1 _).seq ((grows_tick 2 _).andLine (d := .skip) rfl))
  refine (ticks.andLine (by simp)).as (by simpa [ticked] using paid) (by simpa [ticked] using paid) ?_
  simp [eval, eval_tidy, ticked, h.rest, h.num, scratchRegs, funext_iff, Fin.forall_fin_succ]

/-! ## The request -/

/-- The request of `ι` is made and the reply is in the control. -/
public theorem grows_request {F : Program} {x : F.Place} {c b k m} (hi : F.instr x = some ι) (win : s.win.Le S)
    (next : (ι.run s).width ≤ S) (rest : Grows numSize k c
      (encode { pc := x, reply := s.talk.reply (ι.request s) } { s with talk := s.talk.ask (ι.request s) }) b m) :
    Grows numSize (3 * S + k) (dispatch F operands ;; count ;; ask ;; c) (encode { pc := x } s) b (3 * S + m) := by
  have ready := eval_operands (x := x) win next
  refine .as (.seq (grows_dispatch hi rfl (.loopFree loopFree_operands)) <| .seq (grows_count ready) <|
    .line (by simp [ask, loopFree]) ?_) (Nat.zero_add _).le (Nat.zero_add _).le rfl
  convert rest using 1
  simp [ask, eval, seqs, List.finRange, funext_iff, Fin.forall_fin_succ, ← ready.same, -Request.map]
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

end Crypto.Complexity.Interpreter
