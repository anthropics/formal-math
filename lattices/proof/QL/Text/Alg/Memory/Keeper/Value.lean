/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Value.Always
public import QL.Text.Alg.Memory.Structures

/-! # Texts over a data structure

Their value, with the state of the structure beside that of the oracles. -/

public section

open scoped ENNReal

namespace QL

variable {S D : Interface} {σ ω α : Type}

namespace Keeper

open Alg

/-- The value of the calls; nothing is claimed of an operation `q` in a state `s` without `pre q s`. -/
@[expose] noncomputable def fnOn (δ : Keeper D σ) (pre : D.Query → σ → Prop) (E : FnT S ω) : FnT (S ⊞ D) (σ × ω)
  | .inl q, f, μ => E q (fun a ν => f a (μ.1, ν)) μ.2
  | .inr q, f, μ => ⨅ _ : pre q μ.1, f (δ q μ.1).1 ((δ q μ.1).2, μ.2)

/-- The value of the calls. -/
noncomputable abbrev fn (δ : Keeper D σ) (E : FnT S ω) : FnT (S ⊞ D) (σ × ω) := δ.fnOn ⊤ E

/-- The value of the calls, an operation costing `x`. -/
@[expose] def paid (δ : Keeper D σ) (E : FnT S ω) (x : ℝ≥0∞) : FnT (S ⊞ D) (σ × ω)
  | .inl q, f, μ => E q (fun a ν => f a (μ.1, ν)) μ.2
  | .inr q, f, μ => x + f (δ q μ.1).1 ((δ q μ.1).2, μ.2)

variable {δ : Keeper D σ} {pre : D.Query → σ → Prop} {E : FnT S ω} {ans : AllowedAnswers S} {x : ℝ≥0∞}

/-- The answers of the structure that are given where `pre` holds lie in `ans'`. -/
theorem good_fnOn {ans' : AllowedAnswers D} (hE : E.Good ans) (h : ∀ q s, pre q s → ans' q (δ q s).1) :
    (δ.fnOn pre E).Good (ans.add ans') := .of_apply fun
  | .inl q, _, _, c, le, μ => hE.le_apply q _ _ c (fun a ha _ => le a ha _) μ.2
  | .inr q, _, _, _, le, μ => by
    simp only [fnOn, ENNReal.add_iInf]
    exact iInf_mono fun p => le _ (h q _ p) _

theorem good_top (hE : E.Good ⊤) : (δ.fnOn pre E).Good ⊤ := (good_fnOn (ans' := ⊤) hE fun _ _ _ => trivial).top

theorem good_paid (hE : E.Good ⊤) : (δ.paid E x).Good ⊤ := .of_apply fun
  | .inl q, _, _, c, le, μ => hE.le_apply q _ _ c (fun a ha _ => le a ha _) μ.2
  | .inr _, _, _, _, le, _ => (add_le_add_right (le _ trivial _) x).trans_eq (add_left_comm ..)

theorem fn_inr (q f s) (μ : ω) : δ.fn E (.inr q) f (s, μ) = f (δ q s).1 ((δ q s).2, μ) := iInf_pos trivial

theorem price_fn : (δ.fn E).price x = δ.paid (E.price x) x := by
  funext q f μ
  cases q
  exacts [rfl, congrArg (x + ·) (fn_inr ..)]

/-- A round of the loop that passes the state on. -/
abbrev round (δ : Keeper D σ) {γ : Type} (b : γ → Alg (S ⊞ D) (γ ⊕ α)) (p : γ × σ) : Alg S ((γ × σ) ⊕ (α × σ)) :=
  ((b p.1).withState δ p.2).bind fun r => .pure (r.1.elim (fun y => .inl (y, r.2)) fun a => .inr (a, r.2))

section
attribute [local instance] Marking.beside

/-- The value of a text over the structure is that of the text that passes the state on. -/
theorem wp_withState {_ : Marking (ω → ℝ≥0∞)} (E : FnT S ω) (x) (t : Alg (S ⊞ D) α) (f : α → σ × ω → ℝ≥0∞) (s μ) :
    (t.withState δ s).wp E x (fun r ν => f r.1 (r.2, ν)) μ = t.wp (δ.paid E x) x f (s, μ) := by
  induction t generalizing s μ with
  | pure | note => rfl
  | ask q => cases q; exacts [rfl, wp_tick_apply ..]
  | bind t k ih ih' => simp only [withState, wp_bind, ← ih, ← ih']
  | @loop γ _ b y ih =>
    have round (X : γ → σ × ω → ℝ≥0∞) (y s μ) : (((b y).withState δ s).bind fun r =>
        .pure (r.1.elim (fun y => .inl (y, r.2)) fun a => .inr (a, r.2))).wp E x
          (Sum.elim (fun p ν => X p.1 (p.2, ν)) fun r ν => f r.1 (r.2, ν)) μ =
        (b y).wp (δ.paid E x) x (Sum.elim X f) (s, μ) := by
      rw [← ih, wp_bind]
      refine congrArg (fun g => wp E x _ g μ) (funext ?_)
      rintro ⟨_ | _, _⟩ <;> rfl
    rw [withState, wp_loop_apply, wp_loop_apply]
    refine le_antisymm (le_iInf₂ fun X hX => iInf₂_le_of_le (fun p ν => X p.1 (p.2, ν)) (fun p ν => ?_) le_rfl)
      (le_iInf₂ fun X hX => iInf₂_le_of_le (fun y μ => X (y, μ.1) μ.2) (fun y μ => ?_) le_rfl)
    · exact (congrArg (x + ·) (round X p.1 p.2 ν)).trans_le (hX p.1 (p.2, ν))
    · exact (congrArg (x + ·) (round _ y μ.1 μ.2)).ge.trans (hX (y, μ.1) μ.2)

variable {m : Marking (ω → ℝ≥0∞)} {t : Alg (S ⊞ D) α} {s : σ}

theorem wp_keeping (f : α → ω → ℝ≥0∞) (μ) :
    (t.keeping δ s).wp (E.price x) x f μ = t.wp ((δ.fn E).price x) x (fun a ν => f a ν.2) (s, μ) :=
  price_fn (δ := δ) ▸ wp_withState _ x t (fun a ν => f a ν.2) s μ

/-- A condition on the operations raises the value. -/
theorem fn_le_fnOn (hE : E.Good ⊤) {u : Alg (S ⊞ D) α} (f μ) :
    u.wp ((δ.fn E).price x) x f μ ≤ u.wp ((δ.fnOn pre E).price x) x f μ :=
  wp_mono_fn_apply ((good_top hE).price x) le_rfl (fun q _ _ _ => by
    cases q
    exacts [le_rfl, add_le_add_right (le_iInf fun _ => iInf_le _ trivial) x]) μ

end

end Keeper

end QL
