/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Spaced
public import QL.Text.Alg.Value.Always

/-! # Texts without calls and without loops -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type}

/-- The text `t` returns `a` and costs nothing: it makes no call and no round of a loop. -/
structure Plain (t : Alg S α) (a : α) : Prop extends Always t a where
  wp {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] (E : Fn S V) (τ f) : t.wp E τ f = f a

namespace Plain

variable {t : Alg S α} {k : α → Alg S β} {a a' : α} {b : β} {ans : AllowedAnswers S}

theorem pure : Plain (.pure a : Alg S α) a := ⟨.pure, fun _ _ _ => rfl⟩

theorem step [Enc α] {line} : Plain (.step line a : Alg S α) a := ⟨.step, fun _ _ _ => rfl⟩

theorem bind (h : Plain t a) (h' : Plain (k a) b) : Plain (t.bind k) b :=
  ⟨h.toAlways.bind h'.toAlways, fun E τ f => (h.wp E τ _).trans (h'.wp E τ f)⟩

theorem step_bind [Enc α] {line} (h : Plain (k a) b) : Plain ((Alg.step line a).bind k) b := step.bind h

theorem congr (h : Plain t a) (e : a = a') : Plain t a' := e ▸ h

theorem spends {B : Type} [CommSemiring B] {ok L} {p : S.Query → B} {τ r} (h : Plain t a) :
    t.Spends ans ok L p τ r (· = a) := ⟨h.abides, (h.wp ..).trans_le zero_le⟩

theorem spends_bind {B : Type} [CommSemiring B] {ok L} {p : S.Query → B} {τ r R} (h : Plain t a)
    (h' : (k a).Spends ans ok L p τ r R) : (t.bind k).Spends ans ok L p τ r R := h.spends.first fun _ e => e ▸ h'

theorem spaced {cnt} (h : Plain t a) : Spaced ans cnt 0 t := .of_events ((h.wp ..).trans_le zero_le)

theorem spaced_bind {cnt R} (h : Plain t a) (h' : Spaced ans cnt R (k a)) : Spaced ans cnt R (t.bind k) :=
  (h.spaced.bind fun _ out => h.sure ans _ out ▸ h').mono (Nat.zero_add R).le

end Plain

end QL.Alg
