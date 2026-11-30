/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Law.Executes
public import PaperDetails.Common.Alg.Logged
import QL.Machine.Recorded.TraceSide
import QL.Host.Stacks.Given
import QL.Text.Alg.Records.Queries
import QL.Text.Alg.Law.Weights

/-! # From «the program executes the text» to «the program computes what the text computes»

The statements of `PaperDefs` speak of the outputs, the law and the queries of a text; those of `QLStatement` say that
a program executes it. Further steps of this kind: `QL/Consistency/Runs`, `QL/Close/Texts`. -/

public section

open scoped ENNReal

namespace QL

open Crypto Machine

/-! ## Queries -/

namespace Alg

variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α} {a : α}

/-- A complete execution has a transcript with the same queries. -/
theorem Shown.out_logged {l} (run : t.Shown (.queries ans) l (some a)) (H : History S) :
    ∃ h, (t.logged H).Out ans (a, h ++ H) ∧ l = (h.map (·.1)).reverse := by
  induction run using Shown.induction generalizing H with
  | pure => exact ⟨[], rfl, rfl⟩
  | ask call => exact ⟨[⟨_, _⟩], ⟨_, call.2 _ rfl, rfl⟩, call.1⟩
  | note noted => exact ⟨[], ⟨(), rfl, rfl⟩, noted⟩
  | bind _ _ ih ih' =>
    obtain ⟨h, first, rfl⟩ := ih H
    obtain ⟨h', rest, rfl⟩ := ih' (h ++ H)
    exact ⟨h' ++ h, ⟨_, first, by rwa [List.append_assoc]⟩, by simp⟩
  | last _ ih =>
    obtain ⟨h, one, rfl⟩ := ih H
    exact ⟨h, .stop ⟨_, one, rfl⟩, rfl⟩
  | more _ _ ih ih' =>
    obtain ⟨h, one, rfl⟩ := ih H
    obtain ⟨h', rest, rfl⟩ := ih' (h ++ H)
    exact ⟨h' ++ h, .more (s' := (_, h ++ H)) ⟨_, one, rfl⟩ (by rwa [List.append_assoc]), by simp⟩

/-- A transcript is that of a complete execution; its answers are allowed. -/
theorem Out.shown_of_logged {H H' : History S} (out : (t.logged H).Out ans (a, H')) :
    ∃ h, H' = h ++ H ∧ t.Shown (.queries ans) (h.map (·.1)).reverse (some a) ∧ ∀ e ∈ h, ans e.1 e.2 := by
  induction t generalizing H H' with
  | pure =>
    cases out
    exact ⟨[], rfl, shown_pure.2 ⟨rfl, rfl⟩, nofun⟩
  | note =>
    obtain ⟨_, -, ⟨⟩⟩ := out
    exact ⟨[], rfl, rfl, nofun⟩
  | ask q =>
    obtain ⟨_, allowed, ⟨⟩⟩ := out
    exact ⟨[⟨q, a⟩], rfl, ⟨rfl, fun _ e => Option.some.inj e ▸ allowed⟩, List.forall_mem_singleton.2 allowed⟩
  | bind t k ih ih' =>
    obtain ⟨⟨x, _⟩, first, rest⟩ := out
    obtain ⟨h, rfl, first, allowed⟩ := ih first
    obtain ⟨h', rfl, rest, allowed'⟩ := ih' x rest
    exact ⟨h' ++ h, by simp, by simpa using first.bind rest, List.forall_mem_append.2 ⟨allowed', allowed⟩⟩
  | loop b s ih =>
    refine Out.loop_rec (I := fun p : _ × History S => ∃ h, H' = h ++ p.2 ∧
      (loop b p.1).Shown (.queries ans) (h.map (·.1)).reverse (some a) ∧ ∀ e ∈ h, ans e.1 e.2) out ?_ ?_
    · rintro p ⟨⟨_ | _, _⟩, one, ⟨⟩⟩
      obtain ⟨h, rfl, one, allowed⟩ := ih _ one
      exact ⟨h, rfl, one.last, allowed⟩
    · rintro p _ ⟨⟨_ | _, _⟩, one, ⟨⟩⟩ - ⟨h', rfl, rest, allowed'⟩
      obtain ⟨h, rfl, one, allowed⟩ := ih _ one
      exact ⟨h' ++ h, by simp, by simpa using one.more rest, List.forall_mem_append.2 ⟨allowed', allowed⟩⟩

/-- The lists of queries of the complete executions are those of the transcripts. -/
theorem shown_queries_iff {l} :
    t.Shown (.queries ans) l (some a) ↔ ∃ h, (t.logged []).Out ans (a, h) ∧ l = (h.map (·.1)).reverse := by
  refine ⟨fun run => by simpa using run.out_logged [], fun ⟨_, out, e⟩ => ?_⟩
  obtain ⟨h, rfl, run, -⟩ := out.shown_of_logged
  simpa [e] using run

end Alg

/-! ## Outputs -/

variable {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {x : α} {T M : ℝ} {ok : β → Prop}

/-- What a program writes in time is the output of one of the executions that it shows. -/
theorem TimeWithOracles.behaves {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {P told}
    {B : Behavior (Sight ar) β} (time : TimeWithOracles ar P x T (space := M) ok told) (runs : BehavesOn ⊤ P x B told) :
    TimeWithOracles ar P x T (space := M) (fun y => ok y ∧ ∃ l, B l (some y)) told := by
  obtain ⟨classical, N, time⟩ := time
  obtain ⟨m, runs⟩ := runs
  refine ⟨classical, N, fun O r run => ?_⟩
  obtain ⟨halted, cost, space, y, fine, spelt⟩ := time O r run
  obtain ⟨l, z, shown, same, -⟩ := (runs.width (spells' := fun r' z => ∀ y, Says r' y → y = z)
    fun _ _ _ agree h _ => Consistency.eq_of_says agree h).side run (weight_ne_zero classical run halted)
    fun _ _ => trivial
  exact ⟨halted, cost, space, y, ⟨fine, l, same y spelt ▸ shown⟩, spelt⟩

/-- What a program that executes `t` writes in time is an output of `t`. -/
theorem TimeWithOracles.out {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {P told} {S : Interface}
    {D : Display S (Sight ar)} {t : Alg S β} (time : TimeWithOracles ar P x T (space := M) ok told)
    (runs : BehavesOn ⊤ P x (t.Shown D) told) {ans : AllowedAnswers S} (answers : D.Answers ans) :
    TimeWithOracles ar P x T (space := M) (fun y => ok y ∧ t.Out ans y) told := by
  obtain ⟨classical, N, time⟩ := time.behaves runs
  refine ⟨classical, N, fun O r run => ?_⟩
  obtain ⟨halted, cost, space, y, ⟨fine, _, shown⟩, spelt⟩ := time O r run
  exact ⟨halted, cost, space, y, ⟨fine, shown.out answers⟩, spelt⟩

/-! ## The law of the output of a program with a coin -/

variable {P : CoinProgram} {t : Alg coinSig β}

/-- The program has at most the chances of the text. -/
theorem BehavesOn.chance_le {told} (runs : BehavesOn ⊤ P x (t.Shown (.coin (ar := .empty))) told) (good : β → Prop) :
    chance P x good told ≤ t.chance (.fresh fairBits) {y | good y} := by
  classical
  obtain ⟨m, runs⟩ := runs
  rw [Alg.chance_fresh, ← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top Alg.prob_le_one),
    ofReal_chance]
  refine iSup_le fun N => ?_
  refine Consistency.mean_le_wp (f := fun r => if ∃ y, good y ∧ Says r y then 1 else 0)
    (runs.width (spells' := fun r' z => ∀ y, Says r' y → y = z) fun _ _ _ agree h _ => Consistency.eq_of_says agree h)
    (Consistency.weighs_coin fun _ _ => rfl) (fun _ _ _ _ _ => trivial) fun r y only => ?_
  split
  next found => exact (ite_eq_left (found.elim fun y' h => only y' h.2 ▸ h.1)).ge
  next => exact zero_le

/-- If the program halts and the output of the text has the law `μ`, then so has the output of the program. -/
theorem BehavesOn.chance_eq (runs : BehavesOn ⊤ P x (t.Shown (.coin (ar := .empty))))
    (time : RandomizedTime P x T (space := M) ok) {μ : PMF β} (law : t.Distributed (.fresh fairBits) μ)
      (good : β → Prop) :
    chance P x good = μ.prob {y | good y} := by
  have upper (good : β → Prop) : chance P x good ≤ μ.prob {y | good y} :=
    (runs.chance_le good).trans_eq law.dist.chance
  have rest : chance P x (¬good ·) ≤ μ.prob {y | good y}ᶜ := upper (¬good ·)
  linarith [upper good, time.chance_add_not good, μ.pr_add_pr_compl {y | good y}]

/-- If the program halts, then so does the text with probability one, and their outputs have the same law. -/
theorem BehavesOn.distributed (runs : BehavesOn ⊤ P x (t.Shown (.coin (ar := .empty))))
    (time : RandomizedTime P x T (space := M) ok) :
    ∃ μ, t.Distributed (.fresh fairBits) μ ∧ ∀ good, chance P x good = μ.prob {y | good y} := by
  obtain ⟨μ, -, law⟩ := time.exists_law
  obtain ⟨w, hw⟩ := Alg.exists_weights (O := fairBits) t
  have weight (y) : t.prob (.one fairBits) (· ∈ ({y} : Set β)) = w y := by
    rw [Alg.prob_def, hw, tsum_eq_single y fun b ne => by simp [ne]]
    simp
  have le (y) : μ y ≤ w y := by
    have real := (law (· = y)).ge.trans ((runs.chance_le _).trans_eq Alg.chance_fresh)
    rw [← weight, ← ENNReal.toReal_le_toReal (μ.apply_ne_top y)
      (ne_top_of_le_ne_top ENNReal.one_ne_top Alg.prob_le_one)]
    exact (μ.pr_singleton y).ge.trans real
  have total : ∑' y, w y ≤ ∑' y, μ y := by
    simpa [Alg.prob_def, hw, μ.tsum_coe] using
      Alg.prob_le_one (t := t) (E := (Laws.one fairBits).fn 0) (P := fun _ => True)
  refine ⟨μ, fun y => ?_, law⟩
  have same : w y = μ y := (le y).antisymm' <| not_lt.1 fun lt =>
    (ENNReal.tsum_lt_tsum (μ.tsum_coe ▸ ENNReal.one_ne_top) le lt).not_ge total
  rw [Alg.chance_fresh, weight, same, PMF.real]

end QL
