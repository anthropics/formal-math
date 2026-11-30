/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic

/-! # Texts whose output has a distribution -/

public section

namespace QL.Alg

variable {S : Interface} {α β σ : Type} {L : Laws S}

/-- The output of `t` has a distribution. -/
@[expose] def Lawful (L : Laws S) (t : Alg S α) : Prop := ∃ μ, t.Dist L μ

namespace Lawful

variable {t : Alg S α}

theorem pure (a : α) : Lawful L (.pure a) := ⟨_, .pure a⟩

theorem ask {O : ∀ q, PMF (S.Answer q)} (q) : Lawful (.one O) (.ask q) := ⟨_, .ask rfl⟩

theorem bind {k : α → Alg S β} (h : Lawful L t) (hk : ∀ a, t.Out L.ans a → Lawful L (k a)) : Lawful L (t.bind k) := by
  obtain ⟨μ, hμ⟩ := h
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have : Nonempty (PMF β) := ⟨(hk a (hμ.out ha)).choose⟩
  choose! κ hκ using hk
  exact ⟨_, hμ.bind fun a ha => hκ a (hμ.out ha)⟩

theorem step_bind [Enc α] {l a} {k : α → Alg S β} (h : Lawful L (k a)) : Lawful L ((Alg.step l a).bind k) := h

theorem loop {b : σ → Alg S (σ ⊕ α)} {s : σ} (I : σ → Prop) (m : σ → ℕ) (h₀ : I s)
    (hI : ∀ s s', I s → (b s).Out L.ans (.inl s') → I s' ∧ m s' < m s) (hb : ∀ s, I s → Lawful L (b s)) :
    Lawful L (.loop b s) := by
  induction hn : m s using Nat.strong_induction_on generalizing s with | _ n ih
  obtain ⟨ν, hν⟩ := (hb s h₀).bind (k := Sum.elim (Alg.loop b) .pure) fun
    | .inl s', o => ih _ (hn ▸ (hI s s' h₀ o).2) (hI s s' h₀ o).1 rfl
    | .inr a, _ => pure a
  exact ⟨ν, hν.round⟩

/-- The calls that can occur are answered by texts whose outputs have distributions. -/
theorem subst {S' : Interface} {L' : Laws S'} [∀ q, Nonempty (S.Answer q)] {h : ∀ q : S.Query, Alg S' (S.Answer q)}
    (ht : ∀ O, Lawful (.one O) t) (hh : ∀ q, t.Asked ⊤ q → Lawful L' (h q)) : Lawful L' (t.subst h) := by
  have : ∀ q, Nonempty (PMF (S.Answer q)) := fun _ => ⟨.pure Classical.ofNonempty⟩
  choose! O hO using hh
  exact (ht O).imp fun _ hμ => hμ.subst fun q o => hO q (o.mono fun _ _ _ => trivial)

/-- A bound for the probability of failure. -/
theorem exists_le_pr (h : Lawful L t) {P : α → Prop} {e : ℝ} (he : 0 ≤ e) (bad : t.prob L (¬P ·) ≤ .ofReal e) :
    ∃ μ, t.Dist L μ ∧ 1 - e ≤ μ.prob {a | P a} :=
  h.imp fun _ hμ => ⟨hμ, hμ.below.le_pr (sub_le_self 1 he) (by rwa [sub_sub_cancel])⟩

end Lawful

open Classical in
/-- The distribution of the output of `t`, if it has one. -/
@[expose] noncomputable def law [Nonempty α] (L : Laws S) (t : Alg S α) : PMF α :=
  if h : Lawful L t then h.choose else .pure ofNonempty

variable [Nonempty α] {t : Alg S α} {μ : PMF α}

theorem Lawful.dist (h : Lawful L t) : t.Dist L (t.law L) := by
  rw [law, dite_eq_left h]
  exact h.choose_spec

theorem Law.law_eq (h : t.Dist L μ) : t.law L = μ := (Lawful.dist ⟨μ, h⟩).unique h

end QL.Alg
