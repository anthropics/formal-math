/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Strays
import QL.Machine.Recorded.Silence
import QL.Machine.Events.Occurs
import QL.Machine.Runs.Setting
public import Crypto.Machine.Step
import QL.Text.Alg.Semantics.Event
import QL.Prob.Pmf.Monad

/-! # The exchanges of a branch are those that the executed text shows -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω α : Type} {ar : Arity Ω Empty}

theorem mem_exchanges {es : List (QL.Event ar)} {e} : e ∈ exchanges es ↔ .call e ∈ es := by
  simp only [exchanges, List.mem_filterMap]
  exact ⟨by rintro ⟨_ | _ | _, mem, ⟨⟩⟩; exact mem, fun mem => ⟨_, mem, rfl⟩⟩

theorem exchanges_seen_append (l l' : List (Sight ar)) :
    exchanges ((l ++ l').map (·.1)) = exchanges (l.map (·.1)) ++ exchanges (l'.map (·.1)) := by
  rw [List.map_append]; exact List.filterMap_append

/-- Idle events show no exchange. -/
theorem exchanges_idle_append {first l : List (Sight ar)} (idle : Idle first) :
    exchanges ((first ++ l).map (·.1)) = exchanges (l.map (·.1)) := by
  refine (exchanges_seen_append ..).trans (List.append_left_eq_self.2 (List.filterMap_eq_nil_iff.2 ?_))
  exact List.forall_mem_map.2 fun e he => by obtain ⟨_, _, h | h⟩ := idle e he <;> rw [h]

private theorem exchanges_eventsOf (w) (p : Trace (Rec ar)) :
    exchanges (eventsOf w p) = (Transcript.base (Trace.exchanges p).reverse).reverse := by
  induction p generalizing w with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨(_ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | ⟨⟩, _, a⟩ := e <;> first
      | exact a.elim
      | simpa [eventsOf, eventOf, exchanges, Event.ofExchange, Trace.exchanges, Transcript.base] using ih _

private theorem mem_branches_mute {O : Oracle ar} {t : Comp (Rec ar) α} {R K x b}
    (hb : b ∈ branches O R (mute t) K (Transcript.base x)) :
    ∃ b' ∈ branches (ar := recording ar) (O.adjoin fun _ _ => 0) nofun t K x,
      b'.1 = b.1 ∧ b'.2.1 = b.2.1 ∧ b'.2.2.base = b.2.2 := by
  induction t generalizing K x with
  | done => exact ⟨_, List.mem_singleton_self _, by simp [List.mem_singleton.1 hb]⟩
  | ask e q k ih =>
    rcases e with (_ | o) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | _
    case measure =>
      obtain ⟨r, hr, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨b', hb', same⟩ := ih _ hb
      exact ⟨b', List.mem_flatMap.2 ⟨r, hr, hb'⟩, same⟩
    case abort => cases hb
    all_goals exact ih _ hb

variable [DecidableEq Ω] {O : Oracle (recording ar)} {fuel : ℕ} {c : Cfg (Adjoin Ω) Empty (Transcript (recording ar))}

theorem map_fst_traces (R) : (traces O fuel c).map (·.1) = (exec _ O R fuel c).map (·.1) := by
  obtain rfl : R = nofun := funext nofun
  induction fuel generalizing c with
  | zero => rfl
  | succ fuel ih => simp only [traces, exec, List.map_flatMap, List.map_map, Function.comp_def, ih]; congr 2

variable {fair : Exchange ar.inLen ar.outLen → Prop} {ps : List ℕ} {m T : ℕ} {input : List Word}

/-- A branch of the silent program that halts with positive weight occurs, with the same exchanges. -/
theorem occurs_of_mem_runsWith {P : Prog (Adjoin Ω) Empty} {O : Oracle ar} {r}
    (hr : r ∈ runsWith (silence P) ps T input O m) (weight : r.weight ≠ 0) (isFair : ∀ e ∈ r.side, fair e) :
    ∃ es, Occurs ar fair ps input P O r.out es ∧ exchanges es = r.side.reverse := by
  obtain ⟨r, mem, rfl⟩ := List.mem_map.1 hr
  have ⟨final, time⟩ : r.1.Final ∧ startCost(silence P, ps) + r.2.own ≤ T := by
    by_contra late; simp [late] at weight
  have branch : (r.1.C.result m, r.1.bank, r.1.side) ∈
      branches O nofun ((silence P).output ar.qsig ps 0 T input m) ⟨0, .basis 0⟩ [] := by
    obtain ⟨b, branch, e⟩ := exists_of_map_eq (exec_eq (O := O) (R := nofun) (x := []) (K := ⟨0, .basis 0⟩)
      (c := .root (silence P) 0 id 0 (.start ps input)) Control.wellFormed_start T)
      (List.mem_filter.2 ⟨mem, decide_eq_true final⟩)
    obtain ⟨store, rest⟩ := Prod.mk.inj e
    rw [output, branches_map]
    exact List.mem_map.2 ⟨b, branch, Prod.ext (congrArg (·.result m) store) rest⟩
  obtain ⟨_, loud, out, bank, side⟩ := mem_branches_mute (x := []) (output_silence (P := P) T m ▸ branch)
  obtain ⟨p, path, heeds, e⟩ := heeds_of_mem_branches loud
  simp only [e, List.append_nil] at bank side
  have calls : exchanges (eventsOf 0 p) = r.1.side.reverse := by rw [exchanges_eventsOf, side]
  refine ⟨_, occurs_iff.2 ⟨T, p, ?_, rfl, fun zero => weight ?_, heeds, fun e he => isFair e ?_⟩, calls⟩
  · simpa [final, time, out] using path
  · have none : r.1.bank.qs.trace = 0 := bank ▸ zero
    simp [none]
  · exact List.mem_reverse.1 (calls ▸ mem_exchanges.2 he)

/-- The exchanges with the oracles and with the recorder. -/
@[expose] def heard (es : List (QL.Event ar)) : Transcript (recording ar) := es.filterMap fun
  | .call e => some ⟨some e.1, e.2, e.3⟩
  | .note x => some ⟨none, x, 0⟩
  | .act _ => none

omit [DecidableEq Ω] in
theorem base_heard (es : List (QL.Event ar)) : (heard es).base = exchanges es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simpa [heard, Transcript.base, exchanges] using ih

omit [DecidableEq Ω] in
private theorem heard_eventsOf (w) (p : Trace (Rec ar)) : heard (eventsOf w p) = Trace.exchanges p := by
  induction p generalizing w with
  | nil => rfl
  | cons e p ih =>
    obtain ⟨(_ | _) | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | _ | _ | _ | _ | ⟨⟩, _, a⟩ := e <;> first
      | exact a.elim
      | simpa [eventsOf, eventOf, heard, Event.ofExchange, Trace.exchanges, Subsingleton.elim a 0] using ih _
      | simpa [eventsOf, eventOf, heard, Event.ofExchange, Trace.exchanges] using ih _

/-- A branch of the program with the recorder that halts with positive weight occurs. -/
theorem occurs_of_voiced {P : Prog (Adjoin Ω) Empty} {O : Oracle ar} {r}
    (hr : r ∈ runsWith (ar := recording ar) P ps T input (O.adjoin fun _ _ => 0) m) (weight : r.weight ≠ 0) :
    ∃ es, Occurs ar ⊤ ps input P O r.out es ∧ heard es = r.side.reverse := by
  obtain ⟨r, mem, rfl⟩ := List.mem_map.1 hr
  have ⟨final, time⟩ : r.1.Final ∧ startCost(P, ps) + r.2.own ≤ T := by
    by_contra late; simp [late] at weight
  obtain ⟨b, branch, e⟩ := exists_of_map_eq (exec_eq (ar := recording ar) (O := O.adjoin fun _ _ => 0) (x := [])
    (K := ⟨0, .basis 0⟩) (c := .root P 0 id 0 (.start ps input)) Control.wellFormed_start T)
    (List.mem_filter.2 ⟨mem, decide_eq_true final⟩)
  obtain ⟨store, rest⟩ := Prod.mk.inj e
  obtain ⟨p, path, heeds, e⟩ := heeds_of_mem_branches branch
  obtain ⟨bank, side⟩ := Prod.mk.inj (rest.symm.trans e)
  refine ⟨_, occurs_iff.2 ⟨T, p, path_map.2 ⟨_, path, ?_⟩, rfl, fun zero => weight ?_, heeds, fun _ _ => trivial⟩, ?_⟩
  · simp [final, time, ← store]
  · have none : r.1.bank.qs.trace = 0 := bank ▸ zero
    simp [none]
  · simp [heard_eventsOf, side]

/-- The branches of a program that executes `B`: output and exchanges are those of an execution. -/
theorem _root_.QL.Executes.side {P : Prog Ω Empty} {B : Behavior (Sight ar) α} {spells : BitVec m → α → Prop}
    (h : Executes ar fair ps input P B spells) {O : Oracle ar} {r} (hr : r ∈ runsWith P ps T input O m)
    (weight : r.weight ≠ 0) (isFair : ∀ e ∈ r.side, fair e) :
    ∃ l a, B l (some a) ∧ spells r.out a ∧ exchanges (l.map (·.1)) = r.side.reverse := by
  obtain ⟨P, ⟨rfl, -⟩, h⟩ := h
  obtain ⟨es, occurs, calls⟩ := occurs_of_mem_runsWith hr weight isFair
  obtain ⟨l, last, a, e, idle, run, out⟩ := h O _ es occurs
  refine ⟨l, a, run, out, ?_⟩
  rw [← calls, ← map_fst_annotate _ es, e, exchanges_seen_append, ← List.append_nil last, exchanges_idle_append idle]
  exact (List.append_nil _).symm

end QL.Machine
