/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Flowchart
public import CryptoConsistency.Simulation.Stacks.ToStacks
import CryptoConsistency.Simulation.Stacks.Restrict

/-! # A command on finitely many stacks as a machine

In each round the machine carries out one box of the flowchart of its command. Its rounds are a computation whose
effects are the requests to the bank (`StackMachine.rounds`); Turing machines and circuits both follow it. A run of a
command over numbers is a path of this computation (`exists_machine`). -/

namespace Crypto.Complexity.Stacks

open ITree Crypto.Comp Function Commands Requests

/-- A command with finitely many stacks, letters and values of the control, and the control at its start. -/
public structure StackMachine : Type 1 where
  {K G σ : Type}
  [finK : Fintype K] [finG : Fintype G] [finσ : Fintype σ] [decK : DecidableEq K]
  cmd : Cmd (StackOp K G σ) σ
  first : σ

attribute [instance] StackMachine.finK StackMachine.finG StackMachine.finσ StackMachine.decK

namespace StackMachine

variable (M : StackMachine)

/-- The labels: the places of the command, and `none` for its end. -/
public abbrev Label : Type := Option M.cmd.Pos

/-- A configuration: the label and the state. -/
public abbrev Config : Type := M.Label × StackState M.K M.G M.σ

/-- The box at a label; the machine rests at the end. -/
@[expose] public def box : M.Label → Box (StackOp M.K M.G M.σ) M.σ M.Label
  | none => .goto fun _ => none
  | some p => M.cmd.box some none p

/-- The start on the input `x`. -/
public abbrev start (x : List Bool) : M.Config := (some M.cmd.start, { v := M.first, stk _ := [], inp := x, out := [] })

/-- The end with the output `y`; all else is as before the start. -/
public abbrev final (y : List Bool) : M.Config := (none, { v := M.first, stk _ := [], inp := [], out := y })

variable {M}

/-- The request of the next round. -/
@[expose] public def request (c : M.Config) : Request ℕ :=
  match M.box c.1 with
  | .act (.ask ks ρ _) _ => (ρ c.2.v).map fun j => (c.2.stk (ks j)).length
  | _ => .none

/-- The configuration without its dialogue. -/
public abbrev silent (c : M.Config) : M.Config := (c.1, { c.2 with talk := {} })

/-- The configuration after a round in which a measurement would give `m`. -/
@[expose] public def next (c : M.Config) (m : Bool) : M.Config :=
  silent ((M.box c.1).run pushPop { c.2 with talk := { events := [⟨.measure, 0, m⟩] } })

open Classical in
/-- `t` rounds from a bank of width `W`. They break off where a stack is higher than `H` or a request does not fit
the bank. -/
@[expose] public noncomputable def rounds (H : ℕ) : (t : ℕ) → M.Config → (W : ℕ) → Comp noOracle M.Config
  | 0, c, _ => .done c
  | t + 1, c, W =>
    if c.2.HeightLe H ∧ (request c).Fits W then
      ((request c).perform W).bind fun m => rounds H t (next c m) ((request c).widthAfter W)
    else abort

variable (M) in
/-- Given at least `t` rounds and height `h`, the events `es` lead from the input `x` to the output `y`. -/
@[expose] public def Outputs (x : List Bool) (es : Trace noOracle) (y : List Bool) (t h : ℕ) : Prop :=
  ∀ T H, t ≤ T → h ≤ H → (rounds H T (M.start x) 0).Path es (M.final y)

variable {H W t h : ℕ} {a r : M.Config} {x y : List Bool} {es : Trace noOracle}

/-- More rounds and height may be allowed. -/
public theorem Outputs.mono {t' h' : ℕ} (out : M.Outputs x es y t h) (time : t ≤ t') (height : h ≤ h') :
    M.Outputs x es y t' h' :=
  fun T H hT hH => out T H (time.trans hT) (height.trans hH)

/-- The bank does not grow wider than the stacks are high. -/
public theorem widthAfter_request_le (low : a.2.HeightLe H) (le : W ≤ H) : (request a).widthAfter W ≤ H := by
  unfold request; split
  · next ρ _ _ _ => cases ρ a.2.v; exacts [le, le, le, low.1 _]
  · exact le

/-! ## A run of the command is a path -/

/-- The dialogue of `a` is sound, and in `t` rounds the events to come lead to `r`. -/
def Ahead (H t : ℕ) (a r : M.Config) : Prop :=
  a.2.talk.sound ∧ (rounds H t (silent a) a.2.talk.width).Path a.2.talk.events r

/-- One round, on the reply that the dialogue gives. -/
theorem Ahead.succ (low : a.2.HeightLe H) (rest : Ahead H t ((M.box a.1).run pushPop a.2) r) : Ahead H (t + 1) a r := by
  have ⟨talk, same⟩ : ((M.box a.1).run pushPop a.2).2.talk = a.2.talk.ask (request a) ∧
      next (silent a) (a.2.talk.reply (request a)) = silent ((M.box a.1).run pushPop a.2) := by
    unfold next request
    rcases M.box a.1 with ⟨_ | _ | _ | _ | _ | ⟨_, ρ, _⟩, _⟩ | _ <;> try exact ⟨(Dialogue.ask_none _).symm, rfl⟩
    cases e : ρ a.2.v <;> simp [Box.run, Dialogue.reply, e]
  rw [Ahead, talk] at rest
  obtain ⟨⟨sound, fits, first⟩, rest⟩ := rest
  refine ⟨sound, ?_⟩
  rw [rounds, ite_eq_left (by exact ⟨low, fits⟩)]
  exact path_bind.2 ⟨_, _, _, first, same ▸ rest, (List.take_append_drop ..).symm⟩

/-- A run that ends as it began, but for input, output and dialogue. -/
theorem outputs_of_exec {m : ℕ} {d : Dialogue} (low : y.length ≤ h) (ended : d.Ended)
    (run : Exec pushPop (StackState.HeightLe h) M.cmd ⟨M.first, fun _ => [], x, [], { events := es }⟩
      ⟨M.first, fun _ => [], [], y, d⟩ m) : M.Outputs x es y (M.cmd.len * (m + 1)) h := fun T H hT hH => by
  have last : StackState.HeightLe H ⟨M.first, fun _ : M.K => ([] : List M.G), [], y, d⟩ :=
    ⟨fun _ => H.zero_le, H.zero_le, low.trans hH⟩
  have rest t : Ahead H t (none, ⟨M.first, fun _ => [], [], y, d⟩) (M.final y) :=
    t.rec ⟨ended.2, ended.1 ▸ .done _⟩ fun _ => .succ (a := (none, _)) last
  obtain ⟨j, hj, ahead⟩ := (run.weaken (fun _ low => low.mono hH) 0).reach (ι := some) (exit := none)
    (T := fun n a b => ∃ j ≤ n, ∀ t r, Ahead H t b r → Ahead H (t + j) a r)
    (fun ⟨j, hj, h⟩ le => ⟨j, hj.trans le, h⟩)
    (fun ⟨j, _, h⟩ ⟨j', _, h'⟩ => ⟨j' + j, by omega, fun t r e => Nat.add_assoc .. ▸ h _ r (h' t r e)⟩) last
    fun p s low => ⟨1, le_rfl, fun _ _ => .succ (a := (some p, s)) low⟩
  simpa [hj.trans hT] using (ahead (T - j) _ (rest _)).2

end StackMachine

/-! ## The machine of a command -/

variable {K G τ : Type} [DecidableEq K]

/-- The stacks in `l` emptied. -/
theorem run_drops {H : ℕ} (l : List K) (s : StackState K G (Work G τ)) (low : s.HeightLe H) : ∃ v,
    Run pushPop (.seqs (l.map drop)) s { s with v := v, stk := fun k => if k ∈ l then [] else s.stk k }
      (l.length * H) := by
  induction l generalizing s with
  | nil => exact ⟨s.v, .skip⟩
  | cons k l ih =>
    obtain ⟨v, rest⟩ := ih { s with v := { s.v with t := none }, stk := update s.stk k [] }
      ⟨fun j => by have := low.1 j; simp only [update_apply]; grind, low.2⟩
    exact ⟨v, ((run_drop k s).seq rest).as (by stacks_ext)
      (by have := low.1 k; rw [List.length_cons, Nat.succ_mul]; omega)⟩

/-- The command on the stacks that it names, followed by one that empties them. If the command uses up its input in
`m` turns at heights up to `H`, the machine takes `C (m + H + 1)` rounds at heights up to `C (H + 1)`. -/
theorem exists_machine_of_stacks [Finite G] [Finite τ] (c : StackCmd K G τ) (v₀ : Work G τ) :
    ∃ (M : StackMachine) (C : ℕ), ∀ {x s m H es}, s.HeightLe H → s.inp = [] → s.talk.Ended →
      Exec pushPop (StackState.HeightLe H) c ⟨v₀, fun _ => [], x, [], { events := es }⟩ s m →
        M.Outputs x es s.out (C * (m + H + 1)) (C * (H + 1)) := by
  have := Fintype.ofFinite (Work G τ)
  have := Fintype.ofFinite G
  let l := namedStacks c
  let clean : StackCmd {k // k ∈ l} G τ := .seqs (l.attach.map drop) ;; .act (.load fun _ => v₀)
  refine ⟨⟨restrict l c ;; clean, v₀⟩, ((restrict l c ;; clean).len + 1) * (l.length + 1),
    fun {x s m H es} low inp ended run => ?_⟩
  obtain ⟨v, drops⟩ := run_drops l.attach _ (low.restrict l)
  have room : H + clean.len * (l.length * H) + clean.len ≤
      ((restrict l c ;; clean).len + 1) * (l.length + 1) * (H + 1) := by
    rw [show (restrict l c ;; clean).len = (restrict l c).len + clean.len from rfl]
    nlinarith [Nat.zero_le ((restrict l c).len * ((l.length + 1) * (H + 1))), Nat.zero_le (clean.len * l.length),
      Nat.zero_le (clean.len * H), Nat.zero_le (l.length * H)]
  have tail : Run pushPop clean (s.restrict l) ⟨v₀, fun _ => [], [], s.out, s.talk⟩ (l.length * H) :=
    (drops.seq (.loopFree rfl _)).as (by simp [Cmd.eval, StackState.restrict, inp]) (by simp)
  have whole := (exec_restrict run (fun _ => id) fun _ h => (h.restrict l).mono (by omega)).seq
    ((tail.grows stackHeight).within (low.restrict l) room).1
  refine (StackMachine.outputs_of_exec (M := ⟨_, v₀⟩) (low.2.2.trans (by omega)) ended whole).mono ?_ le_rfl
  generalize (restrict l c ;; clean).len = L
  nlinarith [Nat.zero_le (L * l.length * m), Nat.zero_le (l.length * m), Nat.zero_le (L * H),
    Nat.zero_le (L * l.length), Nat.zero_le (l.length * H)]

/-- A command over numbers as a machine: for `m` turns on states of size `Z`, rounds in proportion to
`(m + 1) (Z + 1) ^ 2` and heights in proportion to `(Z + 1) ^ 2`. -/
public theorem exists_machine {R T : Type} [DecidableEq R] [DecidableEq T] [Finite τ] (c : Cmd (NumOp R T τ) τ)
    (v₀ : τ) : ∃ (M : StackMachine) (C : ℕ), ∀ {x a m Z es}, SizeLe Z a → a.inp = [] → a.talk.Ended →
      Exec nums (SizeLe Z) c (.blank v₀ x { events := es }) a m →
        M.Outputs x es a.out (C * ((m + 1) * (Z + 1) ^ 2)) (C * (Z + 1) ^ 2) := by
  obtain ⟨M, C, h⟩ := exists_machine_of_stacks (toStacks c) ⟨v₀, none, none, false⟩
  let D := 40 * c.len + 10002
  refine ⟨M, C * D, fun {x a m Z es} small inp ended run => ?_⟩
  obtain ⟨t, below, held⟩ := exec_toStacks run (.blank ..)
  have pos : 0 < (Z + 1) ^ 2 := by positivity
  have time : m + c.len * (m + 1) * routineTurns Z + heightBound Z + 1 ≤ D * ((m + 1) * (Z + 1) ^ 2) := by
    simp only [routineTurns, heightBound, D]; nlinarith [Nat.zero_le m, Nat.zero_le c.len, Nat.mul_le_mul_left m pos]
  have space : heightBound Z + 1 ≤ D * (Z + 1) ^ 2 := by
    simp only [heightBound, D]; nlinarith [Nat.zero_le c.len]
  rw [← held.out, Nat.mul_assoc, Nat.mul_assoc]
  exact (h (held.heightLe small) (held.inp.trans inp) (held.talk ▸ ended) below).mono (Nat.mul_le_mul_left C time)
    (Nat.mul_le_mul_left C space)

end Crypto.Complexity.Stacks
