/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp

/-! # Texts that end with probability one -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α γ V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [One V]

/-- No probability is lost, if the calls are valued as `E` says. -/
@[expose] def Ends (E : Fn S V) (t : Alg S α) : Prop := 1 ≤ t.wp E 0 fun _ => 1

namespace Ends

variable {E : Fn S V} {t : Alg S α}

theorem pure {a : α} : Ends E (.pure a) := le_rfl

theorem step [Enc α] {l} {a : α} : Ends E (.step l a) := le_rfl

theorem step_bind [Enc α] {l} {a : α} {k : α → Alg S γ} (h : Ends E (k a)) :
    Ends E ((Alg.step l a).bind k) := h

variable [good : E.Good ⊤] [Payoff V]
include good

theorem bind {k : α → Alg S γ} (h : Ends E t) (hk : ∀ a, t.Out ⊤ a → Ends E (k a)) :
    Ends E (t.bind k) := h.trans (wp_mono good hk)

/-- A loop whose rounds end and decrease `size`. -/
theorem loop {σ : Type} {b : σ → Alg S (σ ⊕ α)} (size : σ → ℕ) (h : ∀ s, Ends E (b s))
    (less : ∀ s s', (b s).Out ⊤ (.inl s') → size s' < size s) (s : σ) : Ends E (.loop b s) := by
  induction s using (measure size).wf.induction with | _ s ih
  refine ((h s).trans (wp_mono good ?_)).trans ((Payoff.le_add_self ..).trans (le_wp_loop good b _ s))
  rintro (s' | a) out
  exacts [ih s' (less s s' out), le_rfl]

theorem forEach {β σ : Type} {l : List β} {s : σ} {k : β → σ → Alg S σ} (h : ∀ y s, Ends E (k y s)) :
    Ends E (forEach l s k) := by
  refine loop (·.1.length) ?_ ?_ _
  · rintro ⟨_ | ⟨y, l⟩, s⟩
    exacts [pure, (h y s).bind fun _ _ => pure]
  · rintro ⟨_ | ⟨y, l⟩, s⟩ _
    · nofun
    · rintro ⟨_, -, ⟨⟩⟩
      exact Nat.lt_succ_self _

theorem collect {n : ℕ} {f : ℕ → Alg S α} (h : ∀ j, Ends E (f j)) : Ends E (collect n f) := by
  refine loop (n - ·.1) (fun p => ?_) (fun p _ out => ?_) _
  · split_ifs
    exacts [(h _).bind fun _ _ => pure, pure]
  · split_ifs at out with lt
    · obtain ⟨_, -, ⟨⟩⟩ := out
      exact Nat.sub_succ_lt_self _ _ lt
    · cases out

end Ends

end QL.Alg
