/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Universal
import QL.Quantum.Built.Universal.Rounds
import QL.Quantum.Stages.Rules.Forms

/-! # `Universal.Plays` binds every run of a plan with `Obeys`; a call is carried out by the copy -/

public section

namespace QL.Universal

variable {a o n m : ℕ} {Y : Type} {𝓢 𝓡 : Given a o} {next : List (List Bool) → Y ⊕ Job a o n}
  {marks : List (List Bool) → List BinaryTree} {σ : ℕ → Option Copy}

/-- The configuration before the round `l`, if the qubits hold `x k` at the end of the round `k`. -/
@[expose] def Plan.after (P : Plan 𝓢 Y n m) (x : ℕ → Fin n → Bool) : ∀ l, P.C l
  | 0 => P.start
  | l + 1 => P.move l (P.after x l) (x l)

variable (next) in
/-- The outcomes `u` are those of jobs that `next` has asked for, one after the other. -/
private def Asked (u : List (List Bool)) : Prop := ∃ l : List (Job a o n × List Bool), l.map Prod.snd = u ∧
  ∀ i (h : i < l.length), next ((l.map Prod.snd).take i) = .inr l[i].1 ∧ l[i].2.length = min l[i].1.w n

private theorem Asked.nxt {c : Cfg} (h : Asked next c.1) (τ x) : Asked next (nxt next τ c x).1 := by
  unfold Universal.nxt
  split_ifs with read
  · obtain ⟨l, outcomes, asked⟩ := h
    obtain ⟨J, job⟩ := Sum.isRight_iff.1 (Bool.and_eq_true_iff.1 read).1
    refine ⟨l ++ [(J, (List.ofFn x).take J.w)], by simp [outcomes, job], fun i hi => ?_⟩
    obtain earlier | rfl : i < l.length ∨ i = l.length := by simpa [Nat.lt_succ_iff, le_iff_lt_or_eq] using hi
    · simpa [List.take_append_of_le_length, earlier.le, List.getElem_append_left earlier] using asked i earlier
    · simp [List.take_left' (List.length_map _), outcomes ▸ job]
  all_goals exact h

/-- CONSISTENCY of `Plays` and `Obeys`: whatever is read in the rounds, the output and the records at the end are those
of an execution of the script. -/
theorem Plan.Obeys.shown {P : Plan 𝓢 Y n m} (obeys : P.Obeys next marks σ) {s : Script Y}
    (plays : Plays 𝓡 next marks s) : ∃ out, ∀ x, ∃ es,
      s.text.Shown (seen (n := n) 𝓡 s out) es (some (P.out (P.after x m))) ∧
        P.marks m (P.after x m) = es.filterMap Sum.getRight? := by
  obtain ⟨v, start, -, move, halts, records, -⟩ := obeys
  obtain ⟨out, plays⟩ := plays
  refine ⟨out, fun x => ?_⟩
  have asked l : Asked next (v l (P.after x l)).1 := by
    induction l with
    | zero => exact ⟨[], (congrArg Prod.fst start).symm, nofun⟩
    | succ l ih => exact move l _ _ ▸ ih.nxt ..
  obtain ⟨l, outcomes, jobs⟩ := asked m
  obtain ⟨es, shown, rfl, marked⟩ := plays l _ jobs (outcomes ▸ halts _)
  exact ⟨es, shown, (records m _).1.trans (outcomes ▸ marked es [] (List.append_nil _).symm nofun)⟩

open Staged Matrix Function in
/-- CONSISTENCY of `Serves`: after the copy the call has been carried out, up to the exchange; so what follows in the
round cannot have a part in it. -/
theorem Serves.copy_mulVec [Fintype 𝓢.W] {input U second inv ins outs} {k : Fin n}
    (h : Serves 𝓢 input (some (.inr (.call second inv ins outs k))) U) (distinct : outs.Injective)
    (apart : ∀ i, ins i ∉ Set.range outs) (Φ) (p : Wide 𝓢 n) :
    ((step U ⨾ copy 𝓢 input (some (second, inv))).mat *ᵥ Φ)
        ((Function.extend outs p.1.2 p.1.1, p.1.1 ∘ outs), p.2 ∘ Equiv.swap k.castSucc (.last n)) =
      effect 𝓢 (some (second, inv)) (some (.inr (.call second inv ins outs k))) Φ p := by
  classical
  obtain ⟨rfl, exchanges⟩ := h _ _ _ _ _ rfl
  have before (q : Wide 𝓢 n) : (U *ᵥ Φ) q =
      Φ ((Function.extend outs q.1.2 q.1.1, q.1.1 ∘ outs), q.2 ∘ Equiv.swap k.castSucc (.last n)) := by
    simp [mulVec, dotProduct, exchanges]
  have read : Function.extend outs p.1.2 p.1.1 ∘ ins = p.1.1 ∘ ins :=
    funext fun i => Function.extend_apply' _ _ _ (apart i)
  have twice (y) : Function.extend outs y (Function.extend outs p.1.2 p.1.1) = Function.extend outs y p.1.1 :=
    funext fun j => by by_cases named : ∃ i, outs i = j <;> simp [Function.extend_def, named]
  have registers (w) : update (p.2 ∘ Equiv.swap k.castSucc (.last n)) (.last n) w ∘ Equiv.swap k.castSucc (.last n) =
      Fin.snoc (update (Fin.init p.2) k w) (p.2 (.last n)) := by
    rw [update_comp_equiv, Fin.snoc_update, Fin.snoc_init_self]
    simp [comp_def]
  rw [mat_seq, mat_step, ← mulVec_mulVec, Universal.copy_mulVec, Option.elim_some]
  simp only [before, read, twice, registers, extend_comp distinct, effect, Op.run, finsum_eq_sum_of_fintype]
  simp [Fin.init]

end QL.Universal
