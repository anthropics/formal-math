/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Basic

/-! # Texts that stand for oracles -/

public section

namespace QL

open Alg

variable {S S' S₁ S₂ : Interface} {α : Type}

/-- The algorithms `t q`, whose oracles have answers in `ans'` and laws in `L'`, return answers in `ans`, and on queries
in `ok` they are among the oracles with laws in `L`. -/
structure StandsFor (ans' : AllowedAnswers S') (L' : Laws S') (t : ∀ q, Alg S' (S.Answer q)) (ans : AllowedAnswers S)
    (L : Laws S) (ok : S.Query → Prop) : Prop where
  laws : ∀ q a, L.ans q a → ans q a
  sure : ∀ q, (t q).Sure ans' (ans q)
  wp : ∀ q, ok q → ∀ f, (t q).wp (L'.fn 0) 0 f ≤ L.fn 0 q f

namespace StandsFor

variable {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {ans₁ : AllowedAnswers S₁} {ans₂ : AllowedAnswers S₂}
  {L : Laws S} {L' : Laws S'} {L₁ : Laws S₁} {L₂ : Laws S₂} {ok : S.Query → Prop} {ok' : S'.Query → Prop}
  {ok₁ : S₁.Query → Prop} {ok₂ : S₂.Query → Prop} {t : ∀ q, Alg S' (S.Answer q)} {u : Alg S α}

theorem mono {ok₀ : S.Query → Prop} (h : StandsFor ans' L' t ans L ok) (e : ∀ q, ok₀ q → ok q) :
    StandsFor ans' L' t ans L ok₀ :=
  ⟨h.laws, h.sure, fun q o => h.wp q (e q o)⟩

theorem add {t₁ t₂} (h₁ : StandsFor ans' L' t₁ ans₁ L₁ ok₁) (h₂ : StandsFor ans' L' t₂ ans₂ L₂ ok₂) :
    StandsFor ans' L' (either t₁ t₂) (ans₁.add ans₂) (L₁.add L₂) (Sum.elim ok₁ ok₂) :=
  ⟨Laws.ans_add h₁.laws h₂.laws, fun | .inl q => h₁.sure q | .inr q => h₂.sure q,
    fun | .inl q => h₁.wp q | .inr q => h₂.wp q⟩

variable (h : StandsFor ans' L' t ans L ok)
include h

theorem sure_subst {P} (hu : u.Sure ans P) : (u.subst t).Sure ans' P := .subst h.sure hu

theorem asks_subst (hu : u.Asks ans ok) (h' : ∀ q, ok q → (t q).Asks ans' ok') : (u.subst t).Asks ans' ok' :=
  .subst h.sure hu h'

theorem wp_subst (hu : u.Asks ans ok) (f) : (u.subst t).wp (L'.fn 0) 0 f ≤ u.wp (L.fn 0) 0 f :=
  (Alg.wp_subst ..).trans_le <| wp_mono_fn ((L.good 0).mono h.laws) le_rfl fun q o => h.wp q (hu q o)

theorem prob_subst (hu : u.Asks ans ok) (P) : (u.subst t).prob L' P ≤ u.prob L P := h.wp_subst hu _

theorem trans {s : ∀ q, Alg S (S₁.Answer q)} (h₁ : StandsFor ans L s ans₁ L₁ ok₁)
    (hs : ∀ q, ok₁ q → (s q).Asks ans ok) :
    StandsFor ans' L' (fun q => (s q).subst t) ans₁ L₁ ok₁ :=
  ⟨h₁.laws, fun q => h.sure_subst (h₁.sure q), fun q o f => (h.wp_subst (hs q o) f).trans (h₁.wp q o f)⟩

end StandsFor

end QL
