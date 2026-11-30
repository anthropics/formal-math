/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Oracle
import QL.Close.Format.Reading
import QL.Close.Words.Shapes
import QL.Close.Short.ToPoly

/-! # Positive probability and single runs -/

public section

namespace QL

open Crypto Tape
open scoped ENNReal

section
variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {O : Oracle ar} {P : Prog Ω Empty}
  {ps : List ℕ} {T m : ℕ} {input : List Word} {r : RunOutcome ar m}

private theorem exec_agree {O' : Oracle ar} {n : ℕ} {c : Prog.Cfg Ω Empty (Transcript ar)} {r}
    (run : r ∈ Prog.exec ar O nofun n c) (agree : ∀ o q a t, ⟨o, q, a⟩ :: t <:+ r.1.side → O' o t q = a) :
    r ∈ Prog.exec ar O' nofun n c ∧ c.side <:+ r.1.side := by
  induction n generalizing c r with
  | zero => exact ⟨run, List.mem_singleton.1 run ▸ List.suffix_rfl⟩
  | succ n ih =>
    obtain ⟨first, step, later⟩ := List.mem_flatMap.1 run
    obtain ⟨last, reached, rfl⟩ := List.mem_map.1 later
    obtain ⟨reached', suffix⟩ := ih reached agree
    have joined (same : Prog.step ar O nofun c = Prog.step ar O' nofun c) :
        (last.1, { space := c.fp } + first.2 + last.2) ∈ Prog.exec ar O' nofun (n + 1) c :=
      List.mem_flatMap.2 ⟨first, same ▸ step, List.mem_map_of_mem reached'⟩
    obtain ⟨_, -, silent | ⟨o, q, asks⟩⟩ := Prog.step_cases c
    · exact ⟨joined (silent O O').1, ((silent O O').2 first step).2 ▸ suffix⟩
    · rw [((asks O O').2 first step).2] at suffix
      exact ⟨joined ((asks O O').1 (agree _ _ _ _ suffix).symm), (List.suffix_cons ..).trans suffix⟩

/-- A run is a run against every oracle that gives its answers. -/
theorem runsWith_agree {O' : Oracle ar} (run : r ∈ runsWith P ps T input O m)
    (agree : ∀ o q a t, ⟨o, q, a⟩ :: t <:+ r.side → O' o t q = a) : r ∈ runsWith P ps T input O' m := by
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 run
  exact List.mem_map_of_mem (exec_agree mem agree).1

omit [DecidableEq Ω] in
/-- The answers in exchanges that can occur are possible. -/
theorem OracleLaw.possible_of_chance {t t' : Transcript ar} {o q a} (occurs : K.chance t ≠ 0)
    (part : ⟨o, q, a⟩ :: t' <:+ t) : K t' o q a ≠ 0 := by
  obtain ⟨later, rfl⟩ := part
  induction later with
  | nil => exact right_ne_zero_of_mul occurs
  | cons _ _ ih => exact ih (left_ne_zero_of_mul occurs)

/-- An event of positive probability holds on a run that halts and can occur. -/
theorem OracleLaw.exists_run {A : RunOutcome ar m → Prop} (h : K.prob P ps T input A ≠ 0) :
    ∃ O, ∃ r ∈ runsWith P ps T input O m, r.halted ∧ K.chance r.side ≠ 0 ∧ A r := by
  by_contra! never
  exact h ((prob_eq_zero_iff (classical_of_mean_ne_zero h)).2 never)

end

end QL
