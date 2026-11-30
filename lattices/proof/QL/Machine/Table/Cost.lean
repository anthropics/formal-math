/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Sim.Tree
import Crypto.Machine.Paths

/-! # The interpreter counts the steps of the trusted machine -/

public section

namespace QL.ProgramTable

open Crypto Prog ITree

/-- The steps of a call that a host serves. -/
@[expose] def Config.served (s : Config) (o : ℕ) : ℕ :=
  (s.port o).elim 1 fun x => words x.1.queryWidth + words x.1.answerWidth + 1

/-- The steps of the call of a text. -/
@[expose] def Config.entry (T : Table) (i : Instruction) (s : Config) : ℕ :=
  let widths := ((T.getD (i.e + 1) []).head?.elim [] (·.registers)).map fun r => wt (s.S.areg r)
  1 + s.S.areg i.b + s.S.areg i.c + (wt (s.S.areg i.a) + wt (s.S.areg i.b) + wt (s.S.areg i.c) + widths.sum) +
    s.fresh i + wt (s.S.areg i.d)

/-- The steps of the next transition, unless the world outside answers it. -/
@[expose] def Config.cost (T : Table) (s : Config) : ℕ :=
  match s.ins T with
  | none => 1
  | some i =>
    if i.kind = .callName ∨ i.kind = .qcall then s.served i.a else
    if i.kind = .callText then s.entry T i else
    if i.kind = .acopy then wt (s.S.areg i.b) else 1 + i.moves s.S

theorem Config.cost_pos (T : Table) (s : Config) : 0 < s.cost T := by
  unfold cost
  split
  · exact Nat.one_pos
  split_ifs
  · unfold served
    cases s.port _ <;> exact Nat.succ_pos _
  · simp only [entry]
    omega
  · exact wt_eq _ ▸ Nat.add_pos_left Nat.one_pos _
  · omega

private theorem sum_widthRegs {Ω : Type} [Fintype Ω] (wid : Ω → ℕ × ℕ) (f : ℕ → ℕ) :
    ((widthRegs wid).map f).sum = ∑ o, (f (wid o).1 + f (wid o).2) := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, widthRegs, Multiset.sort_eq, Multiset.map_bind, Multiset.sum_bind]
  simp

variable {T : Table} {Ω : Type} {num : Ω → ℕ} {Θ : QSig Ω Empty} {base : ℕ} {c : Control Ω Empty Unit} {s : Config}

/-- The count is exact. -/
theorem Sim.cost (h : Sim T num base c s (.laid T)) (busy : ¬c.Final) (inner : s.pending T = none) {es r}
    (p : (c.next Θ base).Path es r) : r.2 = s.cost T := by
  refine All.path (Φ := fun _ r => r.2 = s.cost T) ?_ p
  refine Control.next_cases fun t move => ?_
  have ⟨num', act, _, hS, _⟩ := h
  cases move
  case rest e empty => exact (busy ⟨empty, at?_eq_none_iff.1 e⟩).elim
  case back e _ => exact all_map.2 ((Comp.total_free _).mono fun _ _ _ => by rw [Config.cost, act.ins_none e])
  case qask o _ _ _ _ | idle o _ _ _ => exact o.elim
  case ask e name | serve e name =>
    obtain ⟨n, ins, reaches⟩ := h.reaches e
    cases name ▸ reaches with
    | _ port => simp_all [Config.pending, Config.cost, Config.served]
  case qserve e name _ | noServe e name _ =>
    obtain ⟨n, ins, reaches⟩ := h.qreaches e
    cases name ▸ reaches with
    | handler port => simp [Config.cost, Config.served, ins, port]
  case enter fr _ _ _ _ _ _ _ e hv hℓ hn hk hl har =>
    obtain ⟨j, hs, ins, -⟩ := act.ins_some e
    have listed := (Laid.call act.prog (act.pc ▸ e) ins).2
    subst hv hℓ hn hk hl har
    refine all_map.2 ((Comp.total_alloc _).mono fun _ _ _ => ?_)
    simp only [Config.cost, ins, instructionOf, reduceCtorEq, or_self, ite_false, ite_true, entryCost, frameWords, hS.a,
      Config.entry, Config.fresh, List.getD_eq_getElem?_getD] at listed ⊢
    simp only [listed, Option.getD_some, List.head?_cons, Option.elim_some, sum_widthRegs]
    cases fr.k <;> rfl
  case atom u e =>
    obtain ⟨j, hs, ins, -⟩ := act.ins_some e
    refine .done ?_
    rw [Config.cost, ins]
    cases u <;> simp only [Atom.cost, hS.a] <;> rfl
  all_goals
    obtain ⟨j, hs, ins, -⟩ := act.ins_some ‹_›
    simp [show s.cost T = 1 by rw [Config.cost, ins]; rfl]

variable {plan : Plan T} {name : ℕ → Ω} {M : ℕ} (hd : ∀ o, name (num o) = o) (h : Sim T num base c s plan)
  (due : s.due ≤ M)
include hd h due

/-- A transition without effect. -/
theorem Sim.silent {r} (e : c.next Θ base = .done r) :
    s.pending T = none ∧ (s.need T ≤ M → Sim T num base r.1 (step T M (0, []) s) plan) := by
  have follows {M} (due : s.due ≤ M) (need : s.need T ≤ M) :
      s.pending T = none ∧ Sim T num base r.1 (step T M (0, []) s) plan := by
    have next := e ▸ h.next_classical (dec := fun j => some (name j)) (fun o => congrArg some (hd o)) due need
      (by rw [e]; trivial)
    unfold inext at next
    rcases pending : s.pending T with _ | p <;> rw [pending] at next <;> cases next
    exact ⟨rfl, And.left ‹_›⟩
  exact ⟨(follows (le_max_left ..) (le_max_right ..)).1, fun need => (follows due need).2⟩

/-- A call that the world outside answers. -/
theorem Sim.asked {o q} {k : _ → _} (e : c.next Θ base = .ask (.call o) q fun a => .done (k a)) :
    ∃ j v, s.pending T = some (j, v) ∧ name j = o ∧ q = readBits s.S.word v _ ∧ s.need T = 0 ∧
      ∀ a, Sim T num base (k a).1 (step T M (words (Θ.inW o), toWords a) s) plan := by
  have follows {M} (due : s.due ≤ M) (need : s.need T ≤ M) :
      ∃ j v, s.pending T = some (j, v) ∧ name j = o ∧ q = readBits s.S.word v _ ∧
        ∀ a, Sim T num base (k a).1 (step T M (words (Θ.inW o), toWords a) s) plan := by
    have next := e ▸ h.next_classical (dec := fun j => some (name j)) (fun o => congrArg some (hd o)) due need
      (by rw [e]; exact fun _ => trivial)
    unfold inext at next
    rcases pending : s.pending T with _ | ⟨j, v⟩ <;> rw [pending] at next <;> cases next
    next answers => exact ⟨j, v, rfl, rfl, rfl, fun a => by cases answers a; exact And.left ‹_›⟩
  obtain ⟨j, v, pending, -⟩ := follows (le_max_left ..) (le_max_right ..)
  have free : s.need T = 0 := by
    obtain ⟨i, ins, outer⟩ := Option.bind_eq_some_iff.1 pending
    obtain ⟨⟨kind, hosts⟩, -⟩ := Option.ite_none_right_eq_some.1 outer
    simp [Config.need, ins, kind, hosts]
  obtain ⟨j, v, pending, named, query, next⟩ := follows due (free.trans_le M.zero_le)
  exact ⟨j, v, pending, named, query, free, next⟩

omit hd h due

variable {Γ : Ctx} {n : Γ.ι → ℕ}

@[poly] theorem poly_wt (hn : Poly Γ n) : Poly Γ fun i => wt (n i) := by
  unfold wt bitLen
  poly

derive_poly Config.served Config.entry Config.cost

end QL.ProgramTable
