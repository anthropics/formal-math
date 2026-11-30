/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Trace
public import Crypto.Machine.Moves
import Crypto.Machine.Paths

/-! # A run that is cut off

`Control.cut` is the run after a number of transitions, ended or not; `Control.tree` keeps the paths that have ended. -/

namespace Crypto.Prog.Control

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {base n : ℕ} {c : Control Ω Ξ Unit} {es : Trace Θ}

variable (Θ base) in
/-- The state after so many transitions and the cost so far; a final state rests. -/
@[expose] public noncomputable def cut : ℕ → Control Ω Ξ Unit → Comp Θ (Control Ω Ξ Unit × Cost)
  | 0, c => .done (c, ⟨0, c.fp⟩)
  | n + 1, c => (next Θ base c).bind fun r => (cut n r.1).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2)

public theorem cut_final (h : c.Final) (n : ℕ) : cut Θ base n c = .done (c, ⟨0, c.fp⟩) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cut, next_of_final h, ih, Cost.ext_iff]

public theorem cut_add (n j : ℕ) :
    cut Θ base (n + j) c = (cut Θ base n c).bind fun l => (cut Θ base j l.1).map fun l' => (l'.1, l.2 + l'.2) := by
  induction n generalizing c with
  | zero =>
    have rest (k) : (⟨0, c.fp⟩ : Cost) + ⟨k, c.fp⟩ = ⟨k, c.fp⟩ := by ext <;> simp
    cases j <;> simp [cut, ← add_assoc, rest]
  | succ n ih => simp [Nat.add_right_comm _ 1, cut, ih, add_assoc]

public theorem tree_eq_cut (n : ℕ) :
    tree Θ base n c = (cut Θ base n c).bind fun l => if l.1.Final then .done (l.1.C, l.2) else abort := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    by_cases hc : c.Final
    · simp [tree_final hc, cut_final hc, hc]
    · simp [tree_succ hc, cut, ih, apply_ite (ITree.map _)]

public theorem path_tree_iff_cut {l} :
    (tree Θ base n c).Path es l ↔ ∃ d, (cut Θ base n c).Path es (d, l.2) ∧ d.Final ∧ d.C = l.1 := by
  rw [tree_eq_cut]
  exact path_guard.trans ⟨fun ⟨d, path, final, e⟩ => e ▸ ⟨d.1, path, final, rfl⟩,
    fun ⟨d, path, final, e⟩ => ⟨_, path, final, Prod.ext e.symm rfl⟩⟩

/-- What a transition adds to `Φ` adds up along the run. -/
public theorem all_cut {Φ : ℕ → Control Ω Ξ Unit → Trace Θ → Control Ω Ξ Unit × Cost → Prop}
    (zero : ∀ c, Φ 0 c [] (c, ⟨0, c.fp⟩)) (step : ∀ n c es r es' l, (next Θ base c).Path es r → Φ n r.1 es' l →
      Φ (n + 1) c (es ++ es') (l.1, ⟨r.2, c.fp⟩ + l.2)) (n c) : (cut Θ base n c).All (Φ n c) := by
  induction n generalizing c with
  | zero => exact .done (zero c)
  | succ n ih =>
    exact all_bind.2 (c.total_next.of_path fun _ r p => all_map.2 ((ih r.1).mono fun _ _ => step _ _ _ _ _ _ p))

public theorem total_cut : (cut Θ base n c).Total := all_cut (Φ := fun _ _ _ _ => True) (by simp) (by simp) ..

public theorem fp_le_cut : (cut Θ base n c).All fun _ l => l.1.fp ≤ l.2.space :=
  all_cut (Φ := fun _ _ _ l => l.1.fp ≤ l.2.space) (fun _ => le_rfl) (fun _ _ _ _ _ _ _ le => le_max_of_le_right le) ..

public theorem total_tree_iff : (tree Θ base n c).Total ↔ (cut Θ base n c).All fun _ l => l.1.Final := by
  rw [tree_eq_cut, Total, all_bind]
  exact ⟨(·.mono fun _ _ all => by_contra fun going => by simp [going] at all),
    (·.mono fun _ _ final => by simp [final])⟩

/-- A run that has not ended has taken a step in each transition; the steps include those of the calls. -/
public theorem steps_cut : (cut Θ base n c).All fun es l =>
    (¬l.1.Final → n ≤ l.2.steps) ∧ Trace.weight (Eff.charge Θ.callSteps) es ≤ l.2.steps := by
  induction n generalizing c with
  | zero => exact .done ⟨fun _ => le_rfl, le_rfl⟩
  | succ n ih =>
    by_cases hc : c.Final
    · exact cut_final hc _ ▸ .done ⟨absurd hc, le_rfl⟩
    refine all_bind.2 ((steps_next hc).mono fun _ r one => all_map.2 (ih.mono fun _ l rest => ?_))
    exact ⟨fun going => (add_comm ..).trans_le (Nat.add_le_add one.1 (rest.1 going)),
      Trace.weight_append .. ▸ Nat.add_le_add one.2 rest.2⟩

/-! ## Two runs in step -/

variable {R : Control Ω Ξ Unit → Control Ω' Ξ' Unit → Prop} {S : Cost → Cost → Prop}

/-- `R` ties the states and `S` the costs; `φ` translates the effects of the second run. -/
public theorem rel_cut {base' : ℕ} {φ : ∀ {α : Type 1}, Comp Θ' α → Comp Θ α}
    (done : ∀ {α} (a : α), φ (.done a) = .done a)
    (bind : ∀ {α β} (t : Comp Θ' α) (k : α → Comp Θ' β), φ (t.bind k) = (φ t).bind fun a => φ (k a))
    (add : ∀ {a a' b b'}, S a a' → S b b' → S (a + b) (a' + b'))
    (rest : ∀ c d, R c d → (c.Final ↔ d.Final) ∧ S ⟨0, c.fp⟩ ⟨0, d.fp⟩) (step : ∀ c d, R c d → ¬c.Final →
      Rel (fun r s => R r.1 s.1 ∧ S ⟨r.2, c.fp⟩ ⟨s.2, d.fp⟩) (next Θ base c) (φ (next Θ' base' d)))
    {d} (h : R c d) (n : ℕ) : Rel (fun l l' => R l.1 l'.1 ∧ S l.2 l'.2) (cut Θ base n c) (φ (cut Θ' base' n d)) := by
  induction n generalizing c d with
  | zero => exact done _ ▸ .done ⟨h, (rest c d h).2⟩
  | succ n ih =>
    by_cases hc : c.Final
    · rw [cut_final hc, cut_final ((rest c d h).1.1 hc), done]
      exact .done ⟨h, (rest c d h).2⟩
    simp only [cut, ← bind_done_comp, bind, done]
    exact (step c d h hc).bind fun _ _ first => (ih first.1).bind fun _ _ later => .done ⟨later.1, add first.2 later.2⟩

/-- The paths that have ended are in step too. -/
public theorem rel_tree_of_cut {t : Comp Θ (Control Ω' Ξ' Unit × Cost)} {Q : Store × Cost → Store × Cost → Prop}
    (h : Rel (fun l l' => (l.1.Final ↔ l'.1.Final) ∧ Q (l.1.C, l.2) (l'.1.C, l'.2)) (cut Θ base n c) t) :
    Rel Q (tree Θ base n c) (t.bind fun l => if l.1.Final then .done (l.1.C, l.2) else abort) :=
  tree_eq_cut n ▸ h.bind fun _ l' same => by
    simp only [same.1]
    split
    exacts [.done same.2, .ask nofun]

end Crypto.Prog.Control
