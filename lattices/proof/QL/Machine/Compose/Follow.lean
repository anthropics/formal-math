/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Partial
public import QL.Machine.Value.Calls
import Crypto.Machine.Paths

/-! # The valuation that follows a computation

The state is what is still to come of a computation. A run has a finite value if and only if it makes this computation;
the value bounds its steps and the prices of its effects. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Store Control)

variable {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {p : Eff Ω Ξ → ℕ} {u : Comp Θ α} {w : ℕ} {P : Prog Ω Ξ} {D : Store}

variable (p) in
/-- An effect is worth its price and the worst answer, if it is the one that comes next. -/
@[expose] noncomputable def follow : FnT (effSig Θ) (Comp Θ α) := fun q f u =>
  ⨅ (k) (_ : u = .ask q.1 q.2 k ∧ Nonempty (Θ.effects.Out q.1)), p q.1 + ⨆ a, f a (k a)

theorem follow_ask {e q} {k : _ → Comp Θ α} (some : Nonempty (Θ.effects.Out e)) (f) :
    follow p ⟨e, q⟩ f (.ask e q k) = p e + ⨆ a, f a (k a) :=
  le_antisymm (iInf₂_le_of_le k ⟨rfl, some⟩ le_rfl) (le_iInf₂ fun _ ⟨same, _⟩ => by cases same; rfl)

theorem good_follow : (follow (Θ := Θ) (α := α) p).Good ⊤ := .of_apply fun q f g c le u => by
  simp only [follow, ENNReal.add_iInf]
  exact iInf₂_mono fun k _ => (add_le_add_right (iSup_le fun a => (le a trivial _).trans
    (add_le_add_right (le_iSup (fun a => g a (k a)) a) c)) _).trans_eq (add_left_comm ..)

/-- A computation that comes first is followed to its ends. -/
theorem val_follow_le {β : Type _} {t : Comp Θ β} {k : β → Comp Θ α} {f : β → Comp Θ α → ℝ≥0∞} {B : ℝ≥0∞}
    (h : t.All fun es b => Trace.weight p es + f b (k b) ≤ B) : val (follow p) t f (t.bind k) ≤ B := by
  suffices ∀ c : ℕ, (t.All fun es b => c + (Trace.weight p es + f b (k b)) ≤ B) →
      c + val (follow p) t f (t.bind k) ≤ B by
    simpa using this 0 (by simpa using h)
  clear h
  induction t with
  | done => exact fun _ h => by simpa using h.result
  | ask e q t ih =>
    intro c h
    have : Nonempty (Θ.effects.Out e) := h.nonempty
    rw [val, ask_bind, follow_ask this, ← add_assoc, ← Nat.cast_add, ENNReal.add_iSup]
    exact iSup_le fun a => ih a _ ((h.next a).mono fun _ _ le => by simpa [add_assoc] using le)

/-- What has a finite value begins with the computation `t`. -/
private theorem exists_rest {β : Type _} {t : Comp Θ β} (total : t.Total) {f : β → Comp Θ α → ℝ≥0∞} {B : ℕ}
    (h : val (follow p) t f u ≤ B) {Φ : Trace Θ → α → Prop}
    (rest : ∀ es b u', t.Path es b → Trace.weight p es + f b u' ≤ B → u'.All fun es' => Φ (es ++ es')) : u.All Φ := by
  induction t generalizing u B Φ with
  | done b => exact rest [] b u (.done b) (by simpa using h)
  | ask e q t ih =>
    obtain ⟨k, rfl, le⟩ : ∃ k, u = .ask e q k ∧ (p e : ℝ≥0∞) + ⨆ a, val (follow p) (t a) f (k a) ≤ B := by
      by_contra! none
      refine (ENNReal.natCast_lt_top B).not_ge (le_trans (le_iInf₂ fun k ⟨same, answered⟩ => ?_) h)
      rw [same, val, follow_ask answered] at h
      exact absurd h (none k same).not_ge
    obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (le_of_add_le_left le))
    rw [Nat.cast_add, ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)] at le
    exact .ask total.nonempty fun a => ih a (total.next a) ((le_iSup _ a).trans le) fun es b u' path paid =>
      rest _ b u' (.ask a path) (by grw [Trace.weight_cons, Nat.cast_add, Nat.cast_add, add_assoc, paid])

/-- A run whose value is finite makes the computation. -/
theorem Goes.runs {R : α → Store → Prop} {N : ℕ}
    (h : Goes (follow p) 1 (fun D u => ⨅ (a) (_ : u = .done a ∧ R a D), 0) ⊤ w P D u N) :
    P.Runs Θ w 0 D (weigh p 0 u) fun a D κ => R a.1 D ∧ κ.steps + a.2 ≤ N := by
  have run n (c : Control Ω Ξ Unit) (u : Comp Θ α) (B : ℕ) (lt : B < n)
      (h : runValue (follow p) 1 (fun D u => ⨅ (a) (_ : u = .done a ∧ R a D), 0) ⊤ w n c u ≤ B) : u.All fun es a =>
        ∃ l, (c.tree Θ w n).Path es l ∧ R a l.1 ∧ l.2.steps + Trace.weight p es ≤ B := by
    induction n generalizing c u B with
    | zero => omega
    | succ n ih =>
      by_cases hc : c.Final
      · rw [runValue_final hc, iInf_pos le_top] at h
        obtain ⟨a, rfl, good⟩ : ∃ a, u = .done a ∧ R a c.C := by
          by_contra none
          exact (ENNReal.natCast_lt_top B).not_ge (le_trans (le_iInf₂ fun a e => (none ⟨a, e⟩).elim) h)
        rw [Control.tree_final hc]
        exact .done ⟨_, .done _, good, Nat.zero_le _⟩
      rw [runValue_succ hc, iInf_pos le_top, iSup_pos watched_idle, iInf_pos allowed_idle] at h
      obtain ⟨k, same⟩ := Control.next_steps (Θ := Θ) (w := w) c
      replace h : (k : ℝ≥0∞) + _ ≤ B := le_trans (le_iInf₂ fun k' cheap => add_le_add_left (by
        obtain ⟨_, r, e, le⟩ := (same.and cheap).exists
        simpa [← e] using le) _) h
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (le_of_add_le_left h))
      rw [Nat.cast_add, ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)] at h
      refine exists_rest c.total_next h fun es r u' path paid => ?_
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le (Nat.cast_le.1 (le_of_add_le_left paid))
      rw [Nat.cast_add, ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)] at paid
      have step := ((Control.steps_next hc).path path).1
      have steps := same.path path
      refine (ih r.1 u' B (by omega) paid).mono fun es' a ⟨l, later, good, le⟩ => ⟨(l.1, ⟨r.2, c.fp⟩ + l.2),
        Control.tree_succ hc n ▸ path_bind.2 ⟨es, r, es', path, path_map.2 ⟨l, later, rfl⟩, rfl⟩, good, ?_⟩
      simp only [Cost.add_steps, Trace.weight_append]
      omega
  have all := run (N + 1) _ u N N.lt_succ_self (h _ le_top _ (Nat.lt_succ_self _))
  refine ⟨fun _ => ((all_weigh (Φ := fun _ => True)).2 all.total), fun es a path => ?_⟩
  obtain ⟨path, weight⟩ := path_weigh.1 path
  obtain ⟨l, run, good, le⟩ := all.path path
  exact ⟨_, l, run, _, le_rfl, good, by omega⟩

end QL.Tape
