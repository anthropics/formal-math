/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Transition
public import Crypto.Machine.Classical
public import QL.Tactic.Small
import Crypto.Machine.Paths

/-! # A run that is stopped by a clock -/

public section

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {c : Control Ω Ξ Unit}

section Clocked

variable {ok : Control Ω Ξ Unit → Prop} {cost : Control Ω Ξ Unit → ℕ} {f T : ℕ}

open Classical in
variable (Θ ok cost) in
/-- The run from `c` until it ends; `none` as soon as a state is not `ok` or the `cost` of the next transition exceeds
what is left. -/
@[expose] noncomputable def clocked : (fuel left : ℕ) → Control Ω Ξ Unit → Comp Θ (Option Store)
  | 0, _, _ => .done none
  | f + 1, T, c => if ok c ∧ ¬c.Final ∧ cost c ≤ T then (c.next Θ 0).bind fun r => clocked f (T - cost c) r.1
    else .done (if ok c ∧ c.Final then some c.C else none)

theorem clocked_final (fine : ok c) (h : c.Final) : clocked Θ ok cost (f + 1) T c = .done (some c.C) := by
  simp [clocked, *]

theorem clocked_busy (fine : ok c) (h : ¬c.Final) : clocked Θ ok cost (f + 1) T c = if T < cost c then .done none else
    (c.next Θ 0).bind fun r => clocked Θ ok cost f (T - cost c) r.1 := by
  simp only [clocked, fine, h, ← not_lt (a := T), true_and, and_false, ite_false, not_false_eq_true, ite_not]

/-- A run that ends on the clock is a run. -/
theorem path_of_clocked {es G} (path : (clocked Θ ok cost f T c).Path es (some G)) :
    ∃ κ, (c.tree Θ 0 (f - 1)).Path es (G, κ) := by
  induction f generalizing c T es with
  | zero => cases path
  | succ f ih =>
    rw [clocked] at path
    split at path
    · next going =>
      obtain ⟨_, r, _, first, rest, rfl⟩ := path_bind.1 path
      obtain ⟨κ, last⟩ := ih rest
      obtain _ | f := f
      · cases rest
      exact ⟨_, Control.tree_succ going.2.1 f ▸ path_bind.2 ⟨_, r, _, first, path_map.2 ⟨_, last, rfl⟩, rfl⟩⟩
    · obtain ⟨rfl, e⟩ := path_done.1 path
      split at e
      · next h => rw [Control.tree_final h.2, Option.some.inj e]; exact ⟨_, .done _⟩
      · cases e

end Clocked

/-! ## Steps and space -/

variable (Θ) in
/-- The steps of the next transition. -/
noncomputable def stepsOf (c : Control Ω Ξ Unit) : ℕ := (Control.next_steps (Θ := Θ) (w := 0) c).choose

theorem all_stepsOf (c : Control Ω Ξ Unit) : (c.next Θ 0).All fun _ r => r.2 = stepsOf Θ c :=
  (Control.next_steps c).choose_spec

variable (Θ) in
/-- The run is stopped as soon as it has taken more than `T` steps or `S` words. -/
noncomputable abbrev bounded (S f T : ℕ) : Control Ω Ξ Unit → Comp Θ (Option Store) :=
  clocked Θ (·.fp ≤ S) (stepsOf Θ) (f + 1) T

/-- A run that ends within the bounds on every path is not cut. -/
theorem rel_bounded {α : Type} {R : Store × Cost → α → Prop} {u : Comp Θ α} {f T S : ℕ} (h : Rel R (c.tree Θ 0 f) u)
    (total : u.Total) (within : ∀ l a, R l a → l.2.steps ≤ T ∧ l.2.space ≤ S) :
    Rel (fun o a => ∃ l, o = some l.1 ∧ R l a) (bounded Θ S f T c) u := by
  induction f generalizing c u T R with
  | zero | succ f ih =>
    have all := (h.total total).of_path fun _ _ p => (h.path p).elim fun _ r => within _ _ r.2
    have sp : c.fp ≤ S := have ⟨_, _, p⟩ := all.exists_path; (Control.fp_le_space p).1.trans (all.path p).2
    by_cases hc : c.Final
    · rw [Control.tree_final hc] at h
      rw [bounded, clocked_final (ok := (·.fp ≤ S)) sp hc]
      cases h with | done h => exact .done ⟨_, rfl, h⟩
    first
    | exact (not_all_abort _ (Control.tree_zero hc ▸ all)).elim
    | rw [Control.tree_succ hc] at h all
      have same := all_stepsOf (Θ := Θ) c
      have cheap : stepsOf Θ c ≤ T :=
        have ⟨_, _, rest, e⟩ := ((all_bind.1 all).and same).exists
        have ⟨_, _, short⟩ := (all_map.1 rest).exists
        e ▸ le_self_add.trans short.1
      rw [bounded, clocked_busy (ok := (·.fp ≤ S)) sp hc, ite_eq_right cheap.not_gt]
      have rest {r : Control Ω Ξ Unit × ℕ} (e : r.2 = stepsOf Θ c) {u} (total : Total u)
          (h : Rel R ((r.1.tree Θ 0 f).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)) u) :
          Rel (fun o a => ∃ l, o = some l.1 ∧ R l a) (bounded Θ S f (T - stepsOf Θ c) r.1) u :=
        e ▸ (ih (rel_map_left.1 h) total fun _ _ h => ⟨Nat.le_sub_of_add_le' (within _ _ h).1,
          (le_max_right ..).trans (within _ _ h).2⟩).mono fun _ _ ⟨l, e, h⟩ => ⟨(l.1, ⟨r.2, c.fp⟩ + l.2), e, h⟩
      rcases c.next_shape (Θ := Θ) (base := 0) with ⟨r, e⟩ | ⟨o, q, r, -, e⟩ <;> rw [e] at h same ⊢
      · exact rest same.result total h
      · cases h with | ask h => exact .ask fun a => rest (same.next a).result (total.next a) (h a)

end QL.Tape
