/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Carried
public import QL.Machine.Recorded.Brief
public import QL.Machine.Runs.Clocked
public import QL.Machine.Recorded.Louder
public import QL.Text.Alg.Hosted.Glossed
import QL.Machine.Recorded.Alike
import Crypto.Machine.Paths
import QL.Machine.Events.Occurs

/-! # A classical program that is run for a number of steps: the computation that is broken off -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog Alg
open Tape (clocked clocked_final clocked_busy path_of_clocked)

variable {Ω α : Type} {ar : Arity Ω Empty} {S : Interface}

/-- The computation as a text: `h` answers the calls, and the words for the recorder are recorded. -/
@[expose] def recited (h : ∀ o, BitVec (ar.inLen o) → Alg S (Option (BitVec (ar.outLen o)))) :
    Comp (Rec ar) α → Alg S (Option α)
  | .done a => .pure (some a)
  | .ask (.call none) x k => (note (enc (BitVec.toNat (w := 64) x))).bind fun _ => recited h (k (0 : BitVec 0))
  | .ask (.call (some o)) q k => (h o q).andThen fun a => recited h (k a)
  | .ask .. => .pure none

variable (ar) in
/-- The steps and the price of the next transition; a record counts as one step. -/
@[expose] noncomputable def clockSteps (c : Control (Adjoin Ω) Empty Unit) : ℕ :=
  match c.next (Rec ar) 0 with
  | .done r => r.2
  | .ask (.call o) .. => o.elim 1 (callCost ar)
  | .ask .. => 0

variable (ar) in
/-- The run from `c`, broken off at a transition that takes more than `left` steps. -/
@[expose] noncomputable def brokenOff (m fuel left : ℕ) (c : Control (Adjoin Ω) Empty Unit) : Comp (Rec ar) (BitVec m)
    :=
  (clocked (Rec ar) ⊤ (clockSteps ar) fuel left c).bind (·.elim abort fun D => .done (D.result m))

variable (ar) in
/-- The computation of `P` with its records, broken off after `T` steps. -/
@[expose] noncomputable def stopped (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (T m : ℕ) :
    Comp (Rec ar) (BitVec m) :=
  if T < startCost(P, ps) then abort else
    brokenOff ar m (T + 1) (T - startCost(P, ps)) (.root (louder P) 0 id 0 (.start ps input))

variable {m fuel left : ℕ} {c : Control (Adjoin Ω) Empty Unit} {P : Prog Ω Empty} {ps : List ℕ} {input : List Word}
  {T : ℕ}

theorem brokenOff_zero : brokenOff ar m 0 left c = abort := rfl

theorem brokenOff_final (final : c.Final) : brokenOff ar m (fuel + 1) left c = .done (c.C.result m) := by
  rw [brokenOff, clocked_final trivial final]
  rfl

theorem brokenOff_silent (busy : ¬c.Final) {r} (e : c.next (Rec ar) 0 = .done r) :
    brokenOff ar m (fuel + 1) left c = if left < r.2 then abort else brokenOff ar m fuel (left - r.2) r.1 := by
  rw [brokenOff, clocked_busy trivial busy, clockSteps, e]
  dsimp only
  split <;> rfl

theorem brokenOff_call (busy : ¬c.Final) {o q} {k : _ → _}
    (e : c.next (Rec ar) 0 = .ask (.call o) q fun a => .done (k a)) : brokenOff ar m (fuel + 1) left c =
      if left < o.elim 1 (callCost ar) then abort else
        .ask (.call o) q fun a => brokenOff ar m fuel (left - o.elim 1 (callCost ar)) (k a).1 := by
  rw [brokenOff, clocked_busy trivial busy, clockSteps, e]
  dsimp only
  split <;> rfl

private theorem brief_brokenOff (sober : Sober c) : Brief left (brokenOff ar m fuel left c) := by
  induction fuel generalizing left c with
  | zero => exact .abort
  | succ fuel ih =>
    by_cases final : c.Final
    · rw [brokenOff_final final]
      exact .done
    obtain ⟨r, e, next⟩ | ⟨o, q, k, e, next⟩ := sober.next (ar := recording ar)
    · rw [brokenOff_silent final e]
      split
      exacts [.abort, (ih next).mono (by omega)]
    · have pos : 0 < o.elim 1 (callCost ar) := by cases o <;> simp [callCost]
      rw [brokenOff_call final e]
      split
      exacts [.abort, (Brief.call fun a => ih (next a)).mono (by omega)]

/-- There are at most `T` calls. -/
theorem brief_stopped (hP : P.Classical) : Brief T (stopped ar P ps input T m) := by
  unfold stopped
  split
  exacts [.abort, (brief_brokenOff (.root (classical_louder hP) _)).mono (by omega)]

/-- A run that is not broken off is a run of the program with its records. -/
theorem path_stopped {p r} (path : (stopped ar P ps input T m).Path p r) :
    ((louder P).output (Rec ar) ps 0 (T + 1) input m).Path p r := by
  unfold stopped at path
  split at path
  · exact (not_path_abort path).elim
  obtain ⟨_, _ | D, _, run, last, rfl⟩ := path_bind.1 path
  · exact (not_path_abort last).elim
  obtain ⟨κ, run⟩ := path_of_clocked run
  obtain ⟨rfl, rfl⟩ := path_done.1 last
  exact path_map.2 ⟨_, by simpa using path_tree_mono run T.le_succ, rfl⟩

/-- An output is the end of a path. -/
theorem exists_path_of_out {h : ∀ o, BitVec (ar.inLen o) → Alg S (Option (BitVec (ar.outLen o)))} {ans n}
    {t : Comp (Rec ar) α} (brief : Brief n t) {a} (out : (recited h t).Out ans (some a)) : ∃ p, t.Path p a := by
  induction brief with
  | done =>
    cases out
    exact ⟨_, .done _⟩
  | abort => cases out
  | @call _ o _ _ _ ih =>
    cases o
    · obtain ⟨_, -, later⟩ := out
      exact (ih _ later).elim fun _ path => ⟨_, .ask _ path⟩
    · obtain ⟨_ | a, -, later⟩ := out
      · cases later
      · exact (ih a later).elim fun _ path => ⟨_, .ask _ path⟩

variable [DecidableEq Ω] {h : ∀ o, BitVec (ar.inLen o) → Alg S (Option (BitVec (ar.outLen o)))}

private theorem glossed_brokenOff (sober : Sober c) :
    Alg.Glossed ((carriedOn (untimed h) m fuel left c).andThen fun r => .pure (some r.1))
      (recited h (brokenOff ar m fuel left c)) := by
  induction fuel generalizing left c with
  | zero => exact .pure .refl
  | succ fuel ih =>
    by_cases final : c.Final
    · rw [carriedOn_final final, brokenOff_final final, recited]
      exact .pure .refl
    obtain ⟨r, e, next⟩ | ⟨_ | o, q, k, e, next⟩ := sober.next (ar := recording ar)
    · rw [carriedOn_silent sober final e, brokenOff_silent final e]
      split
      exacts [.pure .refl, .assoc (.note (ih next))]
    · rw [carriedOn_record sober final e next, brokenOff_call final e, Option.elim]
      split
      exacts [.pure .refl, .assoc (.bind fun _ => ih (next _))]
    · rw [carriedOn_call sober final e next, brokenOff_call final e, Option.elim]
      split
      exacts [.pure .refl, .assoc (.assoc (.bind fun
        | none => .pure (.pure .refl)
        | some a => .pure (ih (next a))))]

/-- The run for `T` steps recites the computation that is broken off. -/
theorem glossed_stopped (hP : P.Classical) :
    Alg.Glossed (forSteps h m P ps input T) (recited h (stopped ar P ps input T m)) := by
  rw [forSteps, forTotal_eq, stopped]
  split
  exacts [.pure .refl, glossed_brokenOff (.root (classical_louder hP) _)]

/-- What is read is the output of an execution, if the program executes a text whatever the answers are. -/
theorem _root_.QL.Executes.sure_forSteps {B : Behavior (Sight ar) α} {spells : BitVec m → α → Prop}
    (runs : Executes ar ⊤ ps input P B spells) (hP : P.Classical) {ans} :
    (forSteps h m P ps input T).Sure ans (∀ r ∈ ·, ∃ l a, B l (some a) ∧ spells r a) := by
  rintro _ out r rfl
  obtain ⟨_, path⟩ := exists_path_of_out (brief_stopped hP) ((glossed_stopped hP).out out)
  obtain ⟨l, a, -, shown⟩ := runs.of_path hP (path_stopped path) fun _ _ => trivial
  exact ⟨l, a, shown⟩

end QL.Machine
