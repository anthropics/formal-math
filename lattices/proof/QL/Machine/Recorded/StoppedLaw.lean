/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Stopped
public import QL.Machine.Value.Law
import QL.Machine.Recorded.Both
import QL.Machine.Runs.Average
import Crypto.Machine.Paths
import QL.Machine.Events.Occurs

/-! # What is broken off: nothing of a program in time, and in the mean the runs that are late -/

public section

namespace QL.Machine

open Crypto ITree Prog Alg Tape
open Crypto.Comp hiding val val_done
open scoped ENNReal

variable {Ω : Type} {ar : Arity Ω Empty} {m fuel left T : ℕ} {c : Control (Adjoin Ω) Empty Unit} {P : Prog Ω Empty}
  {ps : List ℕ} {input : List Word}

/-! ## A program that keeps to its time -/

variable (ar left) in
/-- All runs of the silent program from `c` on end within the fuel and take at most `left` steps. -/
private abbrev EndsWithin (fuel : ℕ) (c : Control Ω Empty Unit) : Prop :=
  (c.tree ar.qsig 0 fuel).All fun es l => l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ left

private theorem EndsWithin.next {c : Control Ω Empty Unit} (timely : EndsWithin ar left (fuel + 1) c) (busy : ¬c.Final)
    {es r}
    (p : (c.next ar.qsig 0).Path es r) {k} (hk : k ≤ r.2 + Trace.weight (Eff.charge ar.prices) es) :
    k ≤ left ∧ EndsWithin ar (left - k) fuel r.1 := by
  rw [EndsWithin, Control.tree_succ busy] at timely
  have rest : (r.1.tree ar.qsig 0 fuel).All fun es' l =>
      r.2 + l.2.steps + Trace.weight (Eff.charge ar.prices) (es ++ es') ≤ left := all_map.1 ((all_bind.1 timely).path p)
  simp only [Trace.weight, List.map_append, List.sum_append] at rest hk
  obtain ⟨_, _, some⟩ := rest.exists
  exact ⟨by omega, rest.mono fun _ _ lt => by simp only [Trace.weight]; omega⟩

/-- A run that keeps to the steps is not broken off. -/
private theorem brokenOff_eq (sober : Sober c) {c'} (silent : Silenced c c') (timely : EndsWithin ar left fuel c') :
    brokenOff ar m (fuel + 1) left c = (c.tree (Rec ar) 0 fuel).map (·.1.result m) := by
  induction fuel generalizing c c' left with
  | zero =>
    by_cases final : c.Final
    · rw [brokenOff_final final, Control.tree_final final]; rfl
    · rw [EndsWithin, Control.tree_zero (mt silent.final.1 final)] at timely
      exact (not_all_abort _ timely).elim
  | succ fuel ih =>
    by_cases final : c.Final
    · rw [brokenOff_final final, Control.tree_final final]; rfl
    have later := @timely.next _ _ _ _ _ (mt silent.final.1 final)
    rw [Control.tree_succ final]
    obtain ⟨r, _, e, next, still, quiet⟩ | ⟨x, k, _, e, next, still, quiet⟩ | ⟨o, q, k, _, e, next, still, quiet⟩ :=
      sober.both (ar := ar) silent <;> rw [quiet] at later <;> rw [e]
    · obtain ⟨lt, later⟩ := later (.done _) le_self_add
      rw [brokenOff_silent final e, ite_eq_right lt.not_gt, ih next still later, done_bind, map_map]
    · obtain ⟨lt, later⟩ := later (.done _) le_self_add
      rw [brokenOff_call final e, Option.elim, ite_eq_right lt.not_gt]
      have each a := ih (next a) (Subsingleton.elim (α := BitVec 0) 0 a ▸ still) later
      simp only [ask_bind, done_bind, map_ask, map_map, each]
    · replace later a := later (k := callCost ar o) (.ask a (.done _)) le_rfl
      rw [brokenOff_call final e, Option.elim, ite_eq_right (later 0).1.not_gt]
      simp only [ask_bind, done_bind, map_ask, map_map, fun a => ih (next a) (still a) (later a).2]

/-- The clock does not stop a program that keeps to its time: nothing of the computation with records is broken off. -/
theorem stopped_eq [DecidableEq Ω] {P : Prog (Adjoin Ω) Empty} [own : Withheld none P] {ps input T}
    (halts : HaltsWith ar (silence P) ps T input) {T' : ℕ} (later : T ≤ T') :
    stopped ar (silence P) ps input T m = P.output (Rec ar) ps 0 T' input m := by
  obtain ⟨classical, timely⟩ := Tape.haltsWith_iff.1 halts
  obtain ⟨_, _, some⟩ := timely.exists
  have start : ¬T < startCost(silence P, ps) := by omega
  have same : (louder (silence P)).output (Rec ar) ps 0 T input m = P.output (Rec ar) ps 0 T' input m := by
    rw [← output_louder_silence own, output, output,
      tree_eq_of_total (all_tree_louder (Φ := ⊤) timely.total).total later]
  rw [stopped, ite_eq_right start, ← same]
  refine brokenOff_eq (.root (classical_louder classical) _) (.root ..) ?_
  rw [← silence_louder (silence P)] at timely
  exact timely.mono fun _ _ le => by rw [silence_louder] at le; omega

/-! ## The law -/

variable {K : OracleLaw ar}

private theorem val_late {t : Comp ar.qsig (Store × Cost)} {g : Store × Cost → Seen ar → ℝ≥0∞} {μ : Seen ar} {k n : ℕ}
    (late : n < k + price μ.1) :
    val (drawn K) t (fun l ν => if k + l.2.steps + price ν.1 ≤ n then g l ν else 0) μ = 0 :=
  nonpos_iff_eq_zero.1 ((val_drawn_mono_of_price (g := 0) fun _ _ _ _ paid => (ite_eq_right (by omega)).le).trans
    (averages_drawn.val_le_const fun _ _ _ _ => le_rfl))

private theorem val_final (final : c.Final) {c'} (silent : Silenced c c') (g : BitVec m → Transcript ar → ℝ≥0∞)
    (μ : Seen ar) {n} :
    val (drawn K) (mute (brokenOff ar m (fuel + 1) left c)) (fun r ν => g r ν.1) μ =
      val (drawn K) (c'.tree ar.qsig 0 n)
        (fun l ν => if l.2.steps + price ν.1 ≤ left + price μ.1 then g (l.1.result m) ν.1 else 0) μ := by
  rw [brokenOff_final final, Control.tree_final (silent.final.2 final), silent.measures.2.2]
  exact (ite_eq_left (by simp)).symm

private theorem val_brokenOff (sober : Sober c) {c'} (silent : Silenced c c') (g : BitVec m → Transcript ar → ℝ≥0∞)
    (μ : Seen ar) :
    val (drawn K) (mute (brokenOff ar m (fuel + 1) left c)) (fun r ν => g r ν.1) μ =
      val (drawn K) (c'.tree ar.qsig 0 fuel)
        (fun l ν => if l.2.steps + price ν.1 ≤ left + price μ.1 then g (l.1.result m) ν.1 else 0) μ := by
  induction fuel generalizing left c c' μ with
  | zero =>
    by_cases final : c.Final
    · exact val_final final silent g μ
    rw [Control.tree_zero (mt silent.final.1 final)]
    obtain ⟨r, e, -⟩ | ⟨o, q, k, e, -⟩ := sober.next (ar := recording ar)
    · rw [brokenOff_silent final e, brokenOff_zero, ite_self]
      rfl
    · rw [brokenOff_call final e]
      split
      · rfl
      · obtain ⟨x, n, ψ⟩ := μ
        cases o <;> simp [mute, brokenOff_zero, Tape.val, drawn]
  | succ fuel ih =>
    by_cases final : c.Final
    · exact val_final final silent g μ
    have rest {d : Control (Adjoin Ω) Empty Unit} (next : Sober d) {d'} (still : Silenced d d') (k k' : ℕ)
        (ν : Seen ar) (fp : ℕ) (paid : k' + price ν.1 = k + price μ.1) :
        val (drawn K) (mute (if left < k then abort else brokenOff ar m (fuel + 1) (left - k) d))
          (fun r ν => g r ν.1) ν = val (drawn K) ((d'.tree ar.qsig 0 fuel).map fun l => (l.1, ⟨k', fp⟩ + l.2))
            (fun l ν => if l.2.steps + price ν.1 ≤ left + price μ.1 then g (l.1.result m) ν.1 else 0) ν := by
      rw [val_map]
      split
      · exact (val_late (k := k') (by omega)).symm
      · rw [ih next still ν]
        congr 1
        funext l ν'
        exact if_congr (by change _ ↔ k' + l.2.steps + _ ≤ _; omega) rfl rfl
    rw [Control.tree_succ (mt silent.final.1 final), val_bind]
    obtain ⟨r, _, e, next, still, quiet⟩ | ⟨x, k, _, e, next, still, quiet⟩ | ⟨o, q, k, _, e, next, still, quiet⟩ :=
      sober.both (ar := ar) silent <;> rw [quiet]
    · rw [brokenOff_silent final e]
      exact rest next still _ _ _ _ rfl
    · rw [brokenOff_call final e, val_done, ← rest (next _) still 1 1 μ _ rfl, Option.elim]
      split <;> rfl
    · obtain ⟨x, n, ψ⟩ := μ
      simp only [Tape.val, drawn]
      have paid (a) : ar.qsig.callSteps (.inl o) + price (⟨o, q, a⟩ :: x) = callCost ar o + price x := by
        simp only [price_cons, callCost, QSig.callSteps, add_assoc]
      rw [brokenOff_call final e, Option.elim, ← funext fun a => congrArg (K x o q a * ·)
        (rest (next a) (still a) (callCost ar o) _ (⟨o, q, a⟩ :: x, ⟨n, ψ⟩) _ (paid a))]
      split
      · simp [mute, Tape.val, drawn]
      · rfl

/-- For any classical program: the runs that halt within `T` steps are those that are not broken off. -/
theorem mean_eq_stopped [DecidableEq Ω] (hP : P.Classical) (g : BitVec m → Transcript ar → ℝ≥0∞) :
    K.mean P ps T input (fun r => g r.out r.side) =
      ∑' z, lawOf K (mute (stopped ar P ps input T m)) [] z * z.1.elim 0 (g · z.2) := by
  rw [OracleLaw.mean_eq_avg hP, avg_eq_timely fun r _ _ x => g r x,
    ← worth_eq_lawOf (brief_stopped hP).mute.classical g [] (Quantum.Ket.zero 0), stopped, worth, worth]
  split
  · exact val_late (by omega)
  · rw [val_brokenOff (.root (classical_louder hP) _) (.root ..) g]
    conv_lhs => rw [← silence_louder P]
    congr 1
    funext l ν
    exact if_congr (by rw [silence_louder, price_nil]; omega) rfl rfl

end QL.Machine
