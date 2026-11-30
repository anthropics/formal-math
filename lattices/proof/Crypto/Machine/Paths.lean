/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Moves

/-! # What holds on every path of a run

Induction along the transitions of a path; fuel, steps and space. -/

namespace Crypto.Prog

open ITree Crypto.Comp

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

namespace Control
variable {base : ℕ} {c : Control Ω Ξ Unit}

@[simp] public theorem final_root {P : Prog Ω Ξ} {pc w : ℕ} {win : ℕ → ℕ} {C : Store} :
    (root P pc win w C).Final ↔ P.at? pc = none := by simp [Final, at?_eq_none_iff]

@[simp] public theorem fp_root (P : Prog Ω Ξ) (pc w : ℕ) (win : ℕ → ℕ) (C : Store) : (root P pc win w C).fp = C.fp :=
  rfl

@[simp] public theorem root_C (P : Prog Ω Ξ) (pc w : ℕ) (win : ℕ → ℕ) (C : Store) : (root P pc win w C).C = C := rfl

public theorem balanced_root (P : Prog Ω Ξ) (pc w : ℕ) (win : ℕ → ℕ) (C : Store) : (root P pc win w C).Balanced := rfl

public theorem tree_final (h : c.Final) (f : ℕ) : tree Θ base f c = .done (c.C, ⟨0, c.fp⟩) := by
  cases f <;> exact ite_eq_left h

public theorem tree_zero (h : ¬c.Final) : tree Θ base 0 c = abort := ite_eq_right h

public theorem tree_succ (h : ¬c.Final) (f : ℕ) : tree Θ base (f + 1) c =
    (next Θ base c).bind fun r => (tree Θ base f r.1).map fun l => (l.1, ⟨r.2, c.fp⟩ + l.2) := ite_eq_right h

/-- Induction along the transitions of a path of a run. -/
public theorem path_tree_induction {motive : ℕ → Control Ω Ξ Unit → Trace Θ → Store × Cost → Prop}
    (final : ∀ f c, c.Final → motive f c [] (c.C, ⟨0, c.fp⟩))
    (step : ∀ f c es₁ r es₂ l, ¬c.Final → (next Θ base c).Path es₁ r → (tree Θ base f r.1).Path es₂ l →
      motive f r.1 es₂ l → motive (f + 1) c (es₁ ++ es₂) (l.1, ⟨r.2, c.fp⟩ + l.2))
    {f : ℕ} {es : Trace Θ} {l : Store × Cost} (h : (tree Θ base f c).Path es l) : motive f c es l := by
  induction f generalizing c es l with
  | zero =>
    by_cases hc : c.Final
    · rw [tree_final hc, path_done] at h; exact h.1 ▸ h.2 ▸ final _ c hc
    · rw [tree_zero hc, path_ask] at h; exact nomatch h.choose
  | succ f ih =>
    by_cases hc : c.Final
    · rw [tree_final hc, path_done] at h; exact h.1 ▸ h.2 ▸ final _ c hc
    · simp only [tree_succ hc, path_bind, path_map] at h
      obtain ⟨es₁, r, es₂, h₁, ⟨l, h₂, rfl⟩, rfl⟩ := h
      exact step f c es₁ r es₂ l hc h₁ h₂ (ih h₂)

/-- A path is one of the run on any fuel that is larger, or that covers its steps. -/
public theorem path_tree_of_le {f f' : ℕ} {es : Trace Θ} {l : Store × Cost} (h : (tree Θ base f c).Path es l)
    (hf : f ≤ f' ∨ l.2.steps ≤ f') : (tree Θ base f' c).Path es l := by
  revert f'
  refine path_tree_induction (motive := fun f c es l => ∀ {f'}, f ≤ f' ∨ l.2.steps ≤ f' → (tree Θ base f' c).Path es l)
    (fun _ c hc _ _ => tree_final hc _ ▸ .done _) (fun f c es₁ r es₂ l hc h₁ _ ih f' hf => ?_) h
  have := ((steps_next hc).path h₁).1
  simp only [Cost.add_steps] at hf
  obtain ⟨f', rfl⟩ : ∃ n, f' = n + 1 := ⟨f' - 1, by omega⟩
  exact tree_succ hc _ ▸ path_bind.2 ⟨_, r, _, h₁, path_map.2 ⟨l, ih (by omega), rfl⟩, rfl⟩

public theorem tree_eq_of_le {f f' : ℕ} (h : (tree Θ base f c).All fun _ l => f ≤ f' ∨ l.2.steps ≤ f') :
    tree Θ base f' c = tree Θ base f c :=
  (eq_of_path h.total fun _ _ p => path_tree_of_le p (h.path p)).symm

public theorem fp_le_space {f : ℕ} {es : Trace Θ} {l : Store × Cost} (h : (tree Θ base f c).Path es l) :
    c.fp ≤ l.2.space ∧ l.1.fp ≤ l.2.space :=
  path_tree_induction (motive := fun _ c _ l => c.fp ≤ l.2.space ∧ l.1.fp ≤ l.2.space)
    (fun _ c _ => ⟨le_rfl, c.fp_C_le⟩)
    (fun _ _ _ _ _ _ _ _ _ ih => ⟨le_max_left .., ih.2.trans (le_max_right ..)⟩) h

/-- A transition has at most one effect and takes a step. -/
public theorem length_le_steps {f es l} (path : (c.tree Θ base f).Path es l) : es.length ≤ l.2.steps := by
  refine path_tree_induction (motive := fun _ _ es l => es.length ≤ l.2.steps) (fun _ _ _ => le_rfl)
    (fun _ c first _ _ _ live next _ ih => ?_) path
  have one : first.length ≤ 1 := by
    obtain ⟨_, e⟩ | ⟨_, _, _, -, e⟩ := c.next_shape (Θ := Θ) (base := base) <;> rw [e] at next <;> cases next
    · exact Nat.zero_le 1
    · cases ‹Path (.done _) _ _›; rfl
  exact List.length_append ▸ Nat.add_le_add (one.trans ((steps_next live).path next).1) ih

/-- On every path, ended or not, weights of at most one per effect add up to at most the fuel. -/
public theorem within_tree {p : Eff Ω Ξ → ℕ} (hp : ∀ e, p e ≤ 1) (ha : p .abort = 0) {f b : ℕ} (hb : f ≤ b) :
    (tree Θ base f c).Within (fun e _ => p e) b := by
  induction f generalizing c b with
  | zero => by_cases hc : c.Final; exacts [tree_final hc _ ▸ trivial, tree_zero hc ▸ ⟨ha.le.trans hb, nofun⟩]
  | succ f ih =>
    by_cases hc : c.Final
    · exact tree_final hc _ ▸ trivial
    · rw [tree_succ hc]
      rcases next_shape (Θ := Θ) (base := base) c with ⟨r, h⟩ | ⟨e, q, r, -, h⟩ <;> rw [h]
      · exact within_map.2 (ih (by omega))
      · have := hp e
        exact ⟨by beta_reduce; omega, fun x => within_map.2 (ih (by beta_reduce; omega))⟩

end Control

/-! ## Runs of a program -/

variable {P : Prog Ω Ξ} {w pc f : ℕ} {C : Store} {es : Trace Θ} {l : Store × Cost}

/-- More fuel does not change a run that has halted on every path. -/
public theorem tree_eq_of_total {f' : ℕ} (h : (P.tree Θ w pc C f).Total) (hf : f ≤ f') :
    P.tree Θ w pc C f' = P.tree Θ w pc C f :=
  Control.tree_eq_of_le (h.mono fun _ _ _ => .inl hf)

public theorem path_tree_mono {f' : ℕ} (h : (P.tree Θ w pc C f).Path es l) (hf : f ≤ f') :
    (P.tree Θ w pc C f').Path es l :=
  Control.path_tree_of_le h (.inl hf)

/-- Once every path has ended, other fuel shows no other path. -/
public theorem path_tree_of_total {f' : ℕ} (total : (P.tree Θ w pc C f).Total) (h : (P.tree Θ w pc C f').Path es l) :
    (P.tree Θ w pc C f).Path es l :=
  tree_eq_of_total total (le_max_left f f') ▸ path_tree_mono h (le_max_right f f')

/-- A run that halts within `T` steps on every path does so on fuel `T`. -/
public theorem tree_eq_of_steps_le {T : ℕ} (h : (P.tree Θ w pc C f).All fun _ l => l.2.steps ≤ T) :
    P.tree Θ w pc C T = P.tree Θ w pc C f :=
  Control.tree_eq_of_le (h.mono fun _ _ => .inr)

/-- No path, finished or not, makes more calls than there is fuel. -/
public theorem within_tree : (P.tree Θ w pc C f).CallsWithin (fun _ => 1) f :=
  Control.within_tree (fun e => by cases e <;> simp [Eff.count]) rfl le_rfl

/-- The steps include those of the calls. -/
public theorem weight_callSteps_le (h : (P.tree Θ w pc C f).Path es l) :
    Trace.weight (Eff.charge Θ.callSteps) es ≤ l.2.steps :=
  Control.path_tree_induction (motive := fun _ _ es l => Trace.weight (Eff.charge Θ.callSteps) es ≤ l.2.steps)
    (fun _ _ _ => le_rfl)
    (fun _ _ _ _ _ _ hc h _ ih => Trace.weight_append .. ▸ Nat.add_le_add ((Control.steps_next hc).path h).2 ih) h

/-- A program makes at most as many calls as it takes steps. -/
public theorem weight_le_steps {f es l} (p : (P.tree Θ w pc C f).Path es l) {c : Prices Ω Ξ} {b : ℕ}
    (h : ∀ o, c o ≤ b) : Trace.weight (Eff.charge c) es ≤ b * l.2.steps := by
  refine (Trace.weight_le_mul (fun e => ?_) es).trans (Nat.mul_le_mul_left b (weight_callSteps_le p))
  cases e
  case call | qcall | idle => exact (h _).trans (Nat.le_mul_of_pos_right b (Nat.succ_pos _))
  all_goals exact Nat.zero_le _

/-- The peak space is at least the footprint of the first and of the last store. -/
public theorem fp_le_of_path_tree (h : (P.tree Θ w pc C f).Path es l) : C.fp ≤ l.2.space ∧ l.1.fp ≤ l.2.space :=
  Control.fp_le_space h

end Crypto.Prog
