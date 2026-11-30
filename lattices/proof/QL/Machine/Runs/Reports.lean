/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Timely
public import QL.Machine.Runs.Cut
public import QL.Machine.Runs.Means
public import QL.Machine.Value.Born
import Crypto.Machine.Width
import Crypto.Machine.Paths
import Crypto.Words.Memory
public import QL.Text.Alg.Semantics.Rules

/-! # The branches of a run and the paths of the computation -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {P : Prog Ω Empty} {ps : List ℕ} {T m p : ℕ}
  {input : List Word} {O : Oracle ar} {R : QOracle ar}

omit [DecidableEq Ω] in
variable (P ps T) in
/-- The end `r` of a run, halted in time or not, reports the leaf, the bank and the exchanges `b`. -/
structure Reports (r : RunOutcome ar m) (b : (Option Prog.Store × Cost) × QBank × Transcript ar) : Prop where
  halted : r.halted ↔ b.1.1.isSome ∧ r.cost ≤ T
  out : r.halted → ∀ D, b.1.1 = some D → r.out = D.result m
  weight : r.weight = if r.halted then b.2.1.qs.trace.re else 0
  cost : r.cost = startCost(P, ps) + b.1.2.steps + price b.2.2
  space : r.space = P.length + b.1.2.space
  side : r.side = b.2.2

private theorem Reports.of_reached {p es l c} (h : Prog.Reached (ar := ar) p 0 [] es l c) :
    Reports P ps T (P.outcome ps 0 T m c) (seenOf l, c.1.bank, c.1.side) := by
  have cost : c.2.own = l.2.steps + price c.1.side := by rw [h.own, h.side, List.append_nil, price_exchanges]
  constructor <;> simp +contextual [Prog.outcome, seenOf, h.final, h.store, h.space, cost, Prog.Store.result, add_assoc]

/-- The branches of a run are the branches of the run that is cut off. -/
theorem reports_runsWith (O : Oracle ar) (R : QOracle ar) : List.Forall₂ (Reports P ps T) (runsWith P ps T input O m)
    (branches O R (cutRun ar P ps 0 T input) ⟨0, .basis 0⟩ []) := by
  obtain rfl : R = nofun := funext nofun
  rw [cutRun, ptree, branches_map, List.forall₂_map_right_iff]
  exact List.forall₂_map_left_iff.2 ((Prog.exec_matches_cut (c := .root P 0 id 0 (.start ps input))
    Prog.Control.wellFormed_start T).imp fun _ _ ⟨same, _, _, reached⟩ => same ▸ .of_reached reached)

/-- The same run, with another number of bits read. -/
theorem exists_reread (m' : ℕ) {r} (run : r ∈ runsWith P ps T input O m) : ∃ r' ∈ runsWith P ps T input O m',
    r'.halted = r.halted ∧ r'.side = r.side ∧ ∀ i < m, i < m' → r.out.getLsbD i = r'.out.getLsbD i := by
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 run
  refine ⟨_, List.mem_map_of_mem mem, rfl, rfl, fun i h h' => ?_⟩
  dsimp only
  split
  · rw [getLsbD_readBits _ _ _ _ h, getLsbD_readBits _ _ _ _ h']
  · simp

/-- A branch, halted or not, reports a path of the run that is cut off. -/
theorem exists_path_reports {r} (hr : r ∈ runsWith P ps T input O m) : ∃ es l B,
    (cutRun ar P ps 0 T input).Path es l ∧ Reports P ps T r (l, B, (Trace.exchanges es).reverse) := by
  obtain ⟨⟨l, B, x⟩, branch, reports⟩ := forall₂_mem_left (reports_runsWith O nofun) hr
  obtain ⟨es, path, side⟩ := path_of_mem_branches branch
  exact ⟨es, l, B, path, by simpa only [show x = _ from side, List.append_nil] using reports⟩

/-- A branch that has halted follows a path. -/
theorem path_of_halted {r} (hr : r ∈ runsWith P ps T input O m) (halted : r.halted) :
    ∃ es l, (P.tree ar.qsig 0 0 (.start ps input) T).Path es l ∧ Prog.Along ar P ps 0 r es l :=
  (Prog.path_of_halted (w := 0) hr halted).2

/-- A path in time is followed by a halted branch against some oracle. -/
theorem halted_of_path {es l} (path : (P.tree ar.qsig 0 0 (.start ps input) T).Path es l)
    (time : startCost(P, ps) + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T) :
    ∃ O : Oracle ar, ∃ r ∈ runsWith P ps T input O m, r.halted ∧ Prog.Along ar P ps 0 r es l :=
  Prog.halted_of_path (w := 0) nofun path time

/-- Every path is, if there is time enough. -/
theorem exists_halted_of_path {es l} (path : (P.tree ar.qsig 0 0 (.start ps input) T).Path es l) :
    ∃ (O : Oracle ar) (N : ℕ), ∃ r ∈ runsWith P ps N input O m, r.halted ∧ Prog.Along ar P ps 0 r es l :=
  have ⟨O, run⟩ := halted_of_path (Prog.path_tree_mono path (le_max_left ..)) (le_max_right ..)
  ⟨O, _, run⟩

/-- What holds of output, steps and space of all branches holds of all paths, and conversely. -/
theorem forall_runsWith_iff {Φ : BitVec m → ℕ → ℕ → Prop} :
    (∀ O : Oracle ar, ∀ r ∈ runsWith P ps T input O m, r.halted ∧ Φ r.out r.cost r.space) ↔
      (P.tree ar.qsig 0 0 (.start ps input) T).All fun es l =>
        startCost(P, ps) + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ T ∧ Φ (l.1.result m)
          (startCost(P, ps) + l.2.steps + Trace.weight (Eff.charge ar.prices) es)
          (P.length + l.2.space) := by
  have timely := halted_iff_timely (ar := ar) (R := nofun) (P := P) (K := ⟨0, .basis 0⟩) (ps := ps) (T := T) (m := m)
    (input := input)
  refine ⟨fun h => ?_, fun all O r hr => ?_⟩
  · have time := timely.1 fun O r hr => (h O r hr).1
    refine time.of_path fun es l p => ⟨time.path p, ?_⟩
    obtain ⟨O, r, hr, -, out, cost, space, -⟩ := halted_of_path (m := m) p (time.path p)
    simpa only [out, cost, space, Nat.add_zero] using (h O r hr).2
  · have halted := timely.2 (all.mono fun _ _ h => h.1) O r hr
    obtain ⟨es, l, p, out, cost, space, -⟩ := path_of_halted hr halted
    exact ⟨halted, by simpa only [out, cost, space, Nat.add_zero] using (all.path p).2⟩

theorem ceases_iff : Ceases ar P ps T input ↔ Timely ar P ps T input 0 :=
  (forall_runsWith_iff (Φ := fun _ k _ => k ≤ T)).trans (by simp only [and_self])

theorem haltsWith_iff : HaltsWith ar P ps T input ↔ P.classical ∧ Timely ar P ps T input 0 :=
  and_congr_right fun _ => ceases_iff

theorem _root_.QL.Ceases.steps_le (h : Ceases ar P ps T input) :
    (P.tree ar.qsig 0 0 (.start ps input) T).All fun _ l => P.length + l.2.steps ≤ T :=
  (ceases_iff.1 h).mono fun _ _ _ => by omega

/-- Every path of a program that halts in time is in time. -/
theorem _root_.QL.Ceases.timely (h : Ceases ar P ps T input) : EndsInTime ar P ps T input :=
  fun _ _ => (ceases_iff.1 h).path

theorem _root_.QL.HaltsWith.timely (h : HaltsWith ar P ps T input) : EndsInTime ar P ps T input := Ceases.timely h.2

theorem qubitsWith_iff {s : ℕ} :
    QubitsWith ar P ps input s ↔ ∀ T, QubitsWithin s 0 (P.tree ar.qsig 0 0 (.start ps input) T) := by
  refine ⟨fun h => Prog.width_le_iff.1 fun O f r hr => Nat.cast_le.2 (Nat.cast_le.1 (h O f r hr)),
    fun h O f r hr => ?_⟩
  exact_mod_cast Prog.width_le_iff.2 h O f r hr

omit [DecidableEq Ω] in
/-- The cost of a branch, calls having prices at most `p`. -/
theorem Reports.cost_le (hp : ∀ o, ar.price o ≤ p) {r : RunOutcome ar m} {b} (h : Reports P ps T r b)
    (hb : b ∈ branches O R (cutRun ar P ps 0 T input) ⟨0, .basis 0⟩ []) :
    r.cost ≤ startCost(P, ps) + (p + 1) * b.1.2.steps := by
  obtain ⟨es, path, side⟩ := path_of_mem_branches hb
  have calls := (weight_le_steps hp _ T).path path
  rw [h.cost, side, List.append_nil, price_exchanges, Nat.add_mul]
  omega

/-- A run that has not used up its time has halted. -/
theorem halted_of_cost_lt {r} (hr : r ∈ runsWith P ps T input O m) (lt : r.cost < T) : r.halted := by
  obtain ⟨_, l, _, path, reports⟩ := exists_path_reports hr
  refine reports.halted.2 ⟨Option.isSome_iff_ne_none.2 fun none => ?_, lt.le⟩
  have := (all_ptree _ T).path path none
  have := reports.cost
  dsimp only at this
  omega

end QL.Tape
