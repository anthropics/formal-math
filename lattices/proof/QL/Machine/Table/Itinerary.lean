/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Sim.Tree
public import QLStatement.Base.Tie.Party.Course
import Crypto.Machine.Paths
import Crypto.Machine.Sober

/-! # The interpreter passes through the states of a classical program -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree

/-- What is seen of a configuration. -/
@[expose] def Config.snapshot (s : Config) : Snapshot := (s.pc, s.S.regs, s.S.aregs, s.S.mem)

derive_poly Config.snapshot

theorem Sim.snapshot {Ω : Type} {ar : Arity Ω Empty} {T num base K} {c : Control Ω Empty Unit} {s} {x : Transcript ar}
    (h : Sim T num base c s) : s.snapshot.Of (c.cfg K x) :=
  have ⟨_, act, _, store, _⟩ := h
  ⟨act.pc, fun a => ⟨congrFun store.r a, congrFun store.a a, congrFun store.m a⟩⟩

/-! ## Programs without names -/

variable {T : Table} {num : Empty → ℕ} {M n : ℕ} {c : Control Empty Empty Unit} {s : Config}

/-- The next transition and the rest of the run are paid for; without fuel the program has halted. -/
private theorem Sim.paid (h : Sim T num 0 c s) (paid : Paid M (c.tree noOracle 0 n)) {r}
    (next : c.next noOracle 0 = .done r) :
    s.need T ≤ M ∧ (n ≤ 0 → c.Final) ∧ Paid M (r.1.tree noOracle 0 (n - 1)) := by
  by_cases hc : c.Final
  · obtain rfl := ITree.done.inj ((Control.next_of_final hc).symm.trans next)
    rw [Control.tree_final hc] at paid ⊢
    exact ⟨by simp [Config.need, (h.final.1 hc).1], fun _ => hc, paid⟩
  obtain _ | n := n
  · exact (Comp.not_all_abort _ (Control.tree_zero hc ▸ paid)).elim
  · exact ⟨h.need_le_of_paid paid hc, nofun, (paid.next hc (next ▸ Path.done r)).2⟩

/-- If the run is paid for, the interpreter names no length above `M`; after `n` transitions it has halted; and up to a
moment at which it has halted, its states are those of the machine. -/
private theorem Sim.iterate (h : Sim T num 0 c s) (sober : Sober c) (due : s.due ≤ M)
    (paid : Paid M (c.tree noOracle 0 n)) (k : ℕ) : ((step T M (0, []))^[k] s).need T ≤ M ∧
      (n ≤ k → ((step T M (0, []))^[k] s).Fin T) ∧ (((step T M (0, []))^[k] s).Fin T →
        ∃ c', Passage (ar := .empty) (E := Empty) ⊥ (c.cfg ⟨0, .basis 0⟩ [])
          (((List.iterate (step T M (0, [])) s (k + 1)).map (·.snapshot)).map (.inr <| enc ·)) c') := by
  induction k generalizing c s n
  all_goals
    obtain ⟨r, next, stays⟩ | ⟨⟨⟩, -⟩ := sober.next (ar := .empty)
    obtain ⟨need, fin, rest⟩ := h.paid paid next
  case zero =>
    exact ⟨need, (h.final.1 <| fin ·), fun fin => ⟨_, .last h.snapshot (Control.final_cfg.2 (h.final.2 fin))⟩⟩
  case succ k ih =>
    have follows := h.next_classical (Θ := noOracle) (dec := fun _ => none) nofun due need (next ▸ trivial)
    simp only [next, inext, Option.map_none, Option.bind_fun_none, rel_done] at follows
    obtain ⟨need, fin, passes⟩ := ih follows.1 stays follows.2 rest
    obtain ⟨τ, step, -⟩ := sober.step_silent nofun nofun [] next
    exact ⟨need, fun le => fin (by omega), fun fin => (passes fin).imp fun _ =>
      .next (l := []) h.snapshot (step ▸ List.mem_singleton_self _) (.inl ⟨rfl, rfl⟩)⟩

variable {P : Prog Empty Empty} {j} (h : DescribesAt T num P j) (hP : P.Classical) {ps : List ℕ} {input : List Word}
  (halts : P.Within .empty ps 0 n (· = input)) (room : 64 * n ≤ M)
include h hP halts room

omit h hP in
private theorem paid_root : Paid M ((Control.root P 0 id 0 (.start ps input)).tree noOracle 0 n) :=
  (Prog.within_iff.1 halts _ rfl).mono fun _ _ _ => by omega

theorem DescribesAt.need_le (k : ℕ) : ((step T M (0, []))^[k] (.start j ps input)).need T ≤ M :=
  ((sim_start h ps input).iterate (.root hP _) M.zero_le (paid_root halts room) k).1

theorem DescribesAt.fin : ((step T M (0, []))^[n] (.start j ps input)).Fin T :=
  ((sim_start h ps input).iterate (.root hP _) M.zero_le (paid_root halts room) n).2.1 le_rfl

/-- THE STATES of a classical program that halts within `n` steps, up to a moment at which the interpreter has
halted. -/
theorem DescribesAt.passage {k} (fin : ((step T M (0, []))^[k] (.start j ps input)).Fin T) :
    ∃ c, Passage (ar := .empty) (E := Empty) ⊥ (P.atStart ps input)
      (((List.iterate (step T M (0, [])) (.start j ps input) (k + 1)).map (·.snapshot)).map (.inr <| enc ·)) c :=
  ((sim_start h ps input).iterate (.root hP _) M.zero_le (paid_root halts room) k).2.2 fin

end QL.ProgramTable
