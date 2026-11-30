/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Beside

/-! # A text over a data structure that does what a text on values does

The two texts are compared step by step: they make the same calls and records, and their outputs are related. -/

public section

open scoped ENNReal

namespace QL.Keeper

open Alg

variable {S D : Interface} {σ α β γ γ' α' β' : Type} {δ : Keeper D σ} {pre : D.Query → σ → Prop}
  {ans : AllowedAnswers S} {t : Alg (S ⊞ D) α} {s s' : σ} {u : Alg S β} {a : α} {b : β} {n : ℕ}
  {P P' : α → σ → β → Prop} {Post : α' → σ → β' → Prop} {leWhen geWhen : Prop → ℝ≥0∞ → Prop}

variable (leWhen geWhen δ pre ans t s u P) in
/-- From the state `s`, each operation of `t` finds `pre`, and `t` makes the calls and records of `u`; its output `a`,
its last state `s'` and the output `b` of `u` satisfy `P a s' b`. If a round costs `x` and `unseen` says that records
are not seen, then `t` costs no more than `u` for `leWhen unseen x` and no less for `geWhen unseen x`. -/
structure Simulates : Prop where
  safe : δ.Safe pre ans t s
  out : ∀ r, (t.withState δ s).Out ans r → ∃ b, u.Out ans b ∧ P r.1 r.2 b
  le : ∀ (ω : Type) (m : Marking (ω → ℝ≥0∞)) (E : FnT S ω) x f' f μ, leWhen (m = .unseen) x → E.Good ans →
    (∀ a s' b, u.Out ans b → P a s' b → ∀ ν, f' (a, s') ν ≤ f b ν) → (t.withState δ s).wp E x f' μ ≤ u.wp E x f μ
  ge : ∀ (ω : Type) (m : Marking (ω → ℝ≥0∞)) (E : FnT S ω) x f' f μ, geWhen (m = .unseen) x → E.Good ans →
    (∀ a s' b, u.Out ans b → P a s' b → ∀ ν, f b ν ≤ f' (a, s') ν) → u.wp E x f μ ≤ (t.withState δ s).wp E x f' μ

variable (δ pre ans t s u P) in
/-- `t` costs no more than `u` if rounds are free, and no less at every price of a round. -/
abbrev Sim : Prop := Simulates δ pre ans t s u P (fun _ x => x = 0) ⊤

namespace Simulates

local notation "Sim[" t ", " s ", " u "] " P:max => Simulates δ pre ans t s u P leWhen geWhen

theorem pure (h : P a s b) : Sim[(.pure a), s, (.pure b)] P :=
  ⟨trivial, fun _ o => ⟨b, rfl, o ▸ h⟩, fun _ _ _ _ _ _ μ _ _ le => le a s b rfl h μ,
    fun _ _ _ _ _ _ μ _ _ le => le a s b rfl h μ⟩

theorem mono (h : Sim[t, s, u] P) (e : ∀ a s' b, u.Out ans b → P a s' b → P' a s' b) :
    Sim[t, s, u] P' :=
  ⟨h.safe, fun r o => (h.out r o).imp fun b p => ⟨p.1, e _ _ b p.1 p.2⟩,
    fun ω m E x f' f μ hx hE le => h.le ω m E x f' f μ hx hE fun a s' b o p => le a s' b o (e a s' b o p),
    fun ω m E x f' f μ hx hE le => h.ge ω m E x f' f μ hx hE fun a s' b o p => le a s' b o (e a s' b o p)⟩

theorem bind {k : α → Alg (S ⊞ D) α'} {k' : β → Alg S β'} (h : Sim[t, s, u] P)
    (next : ∀ a s' b, u.Out ans b → P a s' b → Sim[(k a), s', (k' b)] Post) :
    Sim[(t.bind k), s, (u.bind k')] Post where
  safe := ⟨h.safe, fun r o => have ⟨b, o', p⟩ := h.out r o; (next _ _ b o' p).safe⟩
  out := fun r ⟨x, first, last⟩ =>
    have ⟨b, o, p⟩ := h.out x first
    ((next _ _ b o p).out r last).imp fun _ q => ⟨⟨b, o, q.1⟩, q.2⟩
  le ω m E x f' f μ hx hE le := h.le ω m E x _ _ μ hx hE fun a s' b o p ν =>
    (next a s' b o p).le ω m E x f' f ν hx hE fun _ _ _ o' => le _ _ _ ⟨b, o, o'⟩
  ge ω m E x f' f μ hx hE le := h.ge ω m E x _ _ μ hx hE fun a s' b o p ν =>
    (next a s' b o p).ge ω m E x f' f ν hx hE fun _ _ _ o' => le _ _ _ ⟨b, o, o'⟩

/-- The outputs are passed on in another form. -/
theorem map {g : α → α'} {g' : β → β'} (h : Sim[t, s, u] P)
    (e : ∀ a s' b, u.Out ans b → P a s' b → Post (g a) s' (g' b)) :
    Sim[(t.bind fun a => .pure (g a)), s, (u.bind fun b => .pure (g' b))] Post :=
  h.bind fun a s' b o p => pure (e a s' b o p)

/-- Operations on the structure come first. -/
theorem run {k : α → Alg (S ⊞ D) α'} {u : Alg S β'} (first : δ.Runs pre t s a s' n) (plain : t.Unmarked)
    (h : δ.Sim pre ans (k a) s' u Post) : δ.Sim pre ans (t.bind k) s u Post where
  safe := ⟨first.safe, fun r o => first.always_withState.sure _ r o ▸ h.safe⟩
  out := fun r ⟨x, o, last⟩ => h.out r (by rwa [first.always_withState.sure _ x o] at last)
  le ω m E _ f' f μ hx hE le := hx ▸ (first.wp_withState_le (.inl plain) hE ..).trans
    (by simpa using h.le ω m E 0 f' f μ rfl hE le)
  ge ω m E x f' f μ hx hE le := (h.ge ω m E x f' f μ hx hE le).trans
    (first.le_wp_withState (.inl plain) hE x (fun r => ((k r.1).withState δ r.2).wp E x f') μ)

/-- Operations on the structure do what the other text does on values. -/
theorem of_runs (first : δ.Runs pre t s a s' n) (plain : t.Unmarked) (h : P a s' b) :
    δ.Sim pre ans t s (.pure b) P :=
  have both := run (k := .pure) first plain (pure h)
  ⟨first.safe, fun r o => both.out r ⟨r, o, rfl⟩, both.le, both.ge⟩

/-- One operation comes first. -/
theorem op {q : D.Query} {k : D.Answer q → Alg (S ⊞ D) α'} {u : Alg S β'} (allowed : pre q s)
    (h : δ.Sim pre ans (k (δ q s).1) (δ q s).2 u Post) : δ.Sim pre ans ((op q).bind k) s u Post :=
  run (.ask (n := 0) allowed) trivial h

/-- Operations on the structure come last. -/
theorem after {k : α → Alg (S ⊞ D) α'} {P' : α' → σ → β → Prop} (h : Sim[t, s, u] P)
    (next : ∀ a s' b, u.Out ans b → P a s' b → Sim[(k a), s', (.pure b)] P') :
    Sim[(t.bind k), s, u] P' :=
  have both := h.bind (k' := .pure) next
  ⟨both.safe, fun r o => have ⟨_, ⟨b, o', e⟩, p⟩ := both.out r o; ⟨b, o', e ▸ p⟩,
    fun ω m E x f' f μ hx hE le => both.le ω m E x f' f μ hx hE fun a s' _ ⟨b, o, e⟩ p => e ▸ le a s' b o (e ▸ p),
    fun ω m E x f' f μ hx hE le => both.ge ω m E x f' f μ hx hE fun a s' _ ⟨b, o, e⟩ p => e ▸ le a s' b o (e ▸ p)⟩

/-- A text that does not use the structure. -/
theorem inl : Sim[u.inl, s, u] (fun a s' b => a = b ∧ s' = s) where
  safe := .inl u
  out _ o := have ⟨b, o', e⟩ := (kept_inl u).out.1 o; ⟨b, o', e ▸ ⟨rfl, rfl⟩⟩
  le ω m E x _ _ μ _ hE le := (kept_inl u x ω m E _ μ hE).trans_le
    (wp_mono_apply hE (fun b o => le b s b o ⟨rfl, rfl⟩) μ)
  ge ω m E x f' _ μ _ hE le := (wp_mono_apply hE (fun b o => le b s b o ⟨rfl, rfl⟩) μ).trans_eq
    (kept_inl (s := s) u x ω m E f' μ hE).symm

/-- Such a text comes first. -/
theorem inl_bind {k : β → Alg (S ⊞ D) α'} {k' : β → Alg S β'}
    (next : ∀ b, u.Out ans b → Sim[(k b), s, (k' b)] Post) : Sim[(u.inl.bind k), s, (u.bind k')] Post :=
  inl.bind <| by
    rintro _ _ b o ⟨rfl, rfl⟩
    exact next _ o

/-- The same line records the same value. -/
theorem step [Enc α] {line : List ℕ} {k : α → Alg (S ⊞ D) α'} {k' : α → Alg S β'}
    (h : Sim[(k a), s, (k' a)] Post) :
    Sim[((Alg.step line a).bind k), s, ((Alg.step line a).bind k')] Post :=
  inl_bind (u := .step line a) fun _ o => out_step.1 o ▸ h

/-- Round by round; `I` relates the states of the two loops and of the structure. -/
theorem loop {body : γ → Alg (S ⊞ D) (γ ⊕ α)} {body' : γ' → Alg S (γ' ⊕ β)} (I : γ → σ → γ' → Prop)
    (round : ∀ y s y', I y s y' → Sim[body y, s, body' y'] (fun r s' r' =>
      Sum.LiftRel (I · s' ·) (P · s' ·) r r')) {y y'} (start : I y s y') :
    Sim[(.loop body y), s, (.loop body' y')] P := by
  have way (p : γ × σ) (reach : Reach ans (δ.round body) (y, s) p) : ∃ z, Reach ans body' y' z ∧ I p.1 p.2 z := by
    induction reach with
    | refl => exact ⟨y', .refl, start⟩
    | tail _ next ih =>
      obtain ⟨z, reach, inv⟩ := ih
      obtain ⟨⟨_ | _, _⟩, o, ⟨⟩⟩ := next
      obtain ⟨_, o', ⟨inv'⟩⟩ := (round _ _ z inv).out _ o
      exact ⟨_, reach.tail o', inv'⟩
  refine ⟨fun p reach => ?_, ?_, fun ω m E x f' f μ hx hE le => ?_, fun ω m E x f' f μ hx hE le => ?_⟩
  · obtain ⟨z, -, inv⟩ := way p reach
    exact (round _ _ z inv).safe
  · rintro r ⟨p, reach, ⟨_ | _, _⟩, o, ⟨⟩⟩
    obtain ⟨z, reach', inv⟩ := way p reach
    obtain ⟨_, o', _ | post⟩ := (round _ _ z inv).out _ o
    exact ⟨_, ⟨z, reach', o'⟩, post⟩
  · refine wp_loop_le_loop (b := δ.round body) hE le_rfl
      (fun p ν z ν' => Reach ans body' y' z ∧ I p.1 p.2 z ∧ ν = ν') ?_ ⟨.refl, start, rfl⟩
    rintro p ν z _ g g' ⟨reach, inv, rfl⟩ more
    refine (round _ _ z inv).le ω m E x _ _ ν hx hE ?_
    rintro _ s' _ o (inv' | post) ξ
    exacts [more _ _ _ _ ⟨reach.tail o, inv', rfl⟩, le _ s' _ ⟨z, reach, o⟩ post ξ]
  · refine wp_loop_le_loop (b' := δ.round body) hE le_rfl
      (fun z ν p ν' => Reach ans body' y' z ∧ I p.1 p.2 z ∧ ν = ν') ?_ ⟨.refl, start, rfl⟩
    rintro z ν p _ g g' ⟨reach, inv, rfl⟩ more
    refine (round _ _ z inv).ge ω m E x _ _ ν hx hE ?_
    rintro _ s' _ o (inv' | post) ξ
    exacts [more _ _ (_, s') _ ⟨reach.tail o, inv', rfl⟩, le _ s' _ ⟨z, reach, o⟩ post ξ]

/-- Both loops run over the list `l`; `I done` holds after the members `done`. -/
theorem forEach {l : List α} {f : α → γ → Alg (S ⊞ D) γ} {f' : α → γ' → Alg S γ'} (I : List α → γ → σ → γ' → Prop)
    (round : ∀ done x rest y s y', l = done ++ x :: rest → I done y s y' →
      Sim[(f x y), s, (f' x y')] (I (done ++ [x]))) {y y'} (start : I [] y s y') :
    Sim[(.forEach l y f), s, (.forEach l y' f')] (I l) := by
  refine loop (fun p s p' => p.1 = p'.1 ∧ ∃ done, l = done ++ p.1 ∧ I done p.2 s p'.2) ?_ ⟨rfl, [], rfl, start⟩
  rintro ⟨_ | ⟨x, rest⟩, z⟩ s ⟨_, z'⟩ ⟨rfl, done, e, inv⟩
  · exact pure (.inr (by simpa [e] using inv))
  · exact (round done x rest z s z' e inv).map fun _ _ _ _ inv' => .inl ⟨rfl, _, by simp [e], inv'⟩

/-- Equal outputs: the text over the structure means the same. -/
theorem mimics {u : Alg S α} (h : δ.Sim pre ans t s u fun a _ b => a = b) : Mimics ans (t.keeping δ s) u :=
  fun ω m E _ μ hE => le_antisymm (h.le ω m E 0 _ _ μ rfl hE fun _ _ _ _ e _ => e ▸ le_rfl)
    (h.ge ω m E 0 _ _ μ trivial hE fun _ _ _ _ e _ => e ▸ le_rfl)

theorem events_le (h : δ.Sim pre ans t s u P) : u.events (.on ans) ≤ (t.keeping δ s).events (.on ans) :=
  (wp_toT _ fun _ _ => 0).symm.trans_le
    ((h.ge _ .unseen _ 1 _ _ () trivial (good_on ans 1).toT fun _ _ _ _ _ _ => le_rfl).trans_eq
    (wp_toT (t := t.keeping δ s) _ fun _ _ => 0))

end Simulates

end QL.Keeper
