/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Stacks.Given
public import QL.Machine.Recorded.Silence
import Crypto.Machine.Paths
import Crypto.Words.Memory
import QL.Machine.Runs.Halting
public import PaperDetails.Common.Coins

/-! # A program without the calls of its coin runs as the program does with some coins

The coin that is not called leaves the word in the cell for its answer, as a coin does that returns this word. -/

public section

namespace QL

open Crypto Crypto.Comp ITree Prog Tape

namespace Machine

universe u v

variable {α : Type u} {β : Type v} {R : α → β → Prop}

/-- Every path of `t` ends in a result that is related to a result of `u`. -/
private def Among (R : α → β → Prop) (t : Comp noOracle α) (u : Comp Arity.empty.withCoin.qsig β) : Prop :=
  t.All fun _ a => ∃ es b, u.Path es b ∧ R a b

private theorem Among.done {a b} (h : R a b) : Among R (.done a) (.done b) := All.done ⟨_, _, .done _, h⟩

/-- The coin returns the word that is there. -/
private theorem answered_self (C : Store) (v : ℕ) : C.answered v 0 (m := wordBits) (C.mem v) = C := by
  simp [Store.answered, Store.write, toWords_single, words, wordBits, writeAt_single_eq_self]

variable {c : Control (Adjoin Empty) Empty Unit} {c' : Control Empty Empty Unit}

private theorem next_coinless (h : Silenced c c') (base : ℕ) :
    Among (fun r r' => Silenced r'.1 r.1 ∧ r.2 ≤ r'.2) (c'.next _ base) (c.next _ base) := by
  obtain same | ⟨_, v, _, toss, silent, later⟩ := h.next_cases (ar := .empty) ⟨0, wordBits, 1⟩ base
  · rw [Among, ← all_mapNames (φ := Arity.empty.toAdjoin _)]
    exact (all_mapNames.2 c'.total_next).of_path fun _ _ path =>
      have ⟨r, path, later, steps⟩ := same.path path; ⟨_, r, path, later, steps.le⟩
  · rw [toss, silent]
    exact All.done ⟨_, _, .ask (c.C.mem v) (.done _), by rwa [answered_self], Nat.le_add_left ..⟩

private theorem tree_coinless (h : Silenced c c') (base fuel : ℕ)
    (total : (c.tree Arity.empty.withCoin.qsig base fuel).Total) :
    Among (fun l l' => l.1 = l'.1 ∧ l.2 ≤ l'.2) (c'.tree _ base fuel) (c.tree _ base fuel) := by
  have ended {c c'} (h : Silenced c c') (hc : c.Final) (fuel) :
      Among (fun l l' => l.1 = l'.1 ∧ l.2 ≤ l'.2) (c'.tree _ base fuel) (c.tree _ base fuel) := by
    rw [Control.tree_final hc, Control.tree_final (h.final.2 hc), h.measures.2.1, h.measures.2.2]
    exact .done ⟨rfl, le_rfl⟩
  induction fuel generalizing c c' with
  | zero => exact ended h (by_contra fun hc => not_all_abort _ (Control.tree_zero hc ▸ total)) 0
  | succ fuel ih =>
    by_cases hc : c.Final
    · exact ended h hc _
    rw [Control.tree_succ hc] at total ⊢
    rw [Control.tree_succ (mt h.final.1 hc), h.measures.2.1]
    refine all_bind.2 ((next_coinless h base).mono ?_)
    rintro _ ⟨_, k⟩ ⟨es, ⟨_, k'⟩, step, later, cheaper⟩
    have rest := (all_map.1 ((all_bind.1 total).path step)).total
    refine all_map.2 ((ih later rest).mono fun _ _ ⟨es', l', path, same, le⟩ => ?_)
    exact ⟨_, _, path_bind.2 ⟨_, _, _, step, path_map.2 ⟨_, path, rfl⟩, rfl⟩, same,
      Cost.add_le_add ⟨cheaper, le_rfl⟩ le⟩

end Machine

/-- What a program does whatever its coins are, it does without them. -/
theorem RandomizedTime.silence {α β : Type} [Enc α] [Enc β] {A : CoinProgram} {x : α} {T S : ℝ} {ok : β → Prop}
    (h : RandomizedTime A x T (space := S) ok) : DeterministicTime (silence A) x T (space := S) ok := by
  obtain ⟨classical, N, all⟩ := timeWith_iff.1 h
  refine timeWith_iff.2 ⟨classical_silence.2 classical, N, (Machine.tree_coinless (.root ..) 0 N all.total).mono ?_⟩
  rintro es l ⟨es', l', path, same, steps, space⟩
  obtain ⟨time, room, out⟩ := all.path path
  rw [Machine.length_silence, same, weight_empty]
  exact ⟨le_trans (Nat.cast_le.2 (by omega)) time, le_trans (Nat.cast_le.2 (by omega)) room, out⟩

end QL
