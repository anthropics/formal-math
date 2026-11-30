/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp

/-! # From one kind of values to another -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α ω ω' V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] {ans : AllowedAnswers S} {E : Fn S V}
  {τ τ' : ℝ≥0∞} {t : Alg S α} {g : α → V}

theorem wp_toT_marked (m : Marking V) (E : Fn S V) (f : α → Unit → V) :
    @wp _ _ _ _ (m.pi Unit) E.toT τ _ t f () = t.wp E τ fun a => f a () := by
  induction t with
  | pure | ask | note => rfl
  | bind t k ih ih' => simp only [wp_bind, ih, ih']
  | @loop σ _ b s ih =>
    have e (X : σ → Unit → V) : (fun a => Sum.elim X f a ()) = Sum.elim (X · ()) (f · ()) := by
      funext a; cases a <;> rfl
    refine le_antisymm (le_iInf₂ fun X hX => wp_loop_le (fun s _ => X s) (fun s _ => ?_) s ())
      ((wp_loop_apply ()).ge.trans' (le_iInf₂ fun X hX => wp_loop_le (X · ()) (fun s => ?_) s))
    · rw [Payoff.add_apply, ih, e]; exact hX s
    · rw [← e, ← ih]; exact hX s ()

theorem wp_toT (E : Fn S V) (f : α → Unit → V) : t.wp E.toT τ f () = t.wp E τ fun a => f a () :=
  wp_toT_marked .unseen E f

section
variable [Payoff V] {U W : Type} [CompleteLattice U] [HAdd ℝ≥0∞ U U] [Payoff U] [CompleteLattice W] [HAdd ℝ≥0∞ W W]
  [Payoff W] {F : Fn S U} {f : α → U}

/-- A bound `φ` for values in terms of two other values: if the oracles, the prices and the records respect it, so does
every algorithm. -/
theorem wp_le_map₂ {_ : Marking U} {_ : Marking V} {m : Marking W} {E' : Fn S W} {g' : α → W} {τ'' : ℝ≥0∞}
    {φ : V → W → U} (hE : E.Good ⊤) (hE' : E'.Good ⊤) (mono : ∀ {v v' w w'}, v ≤ v' → w ≤ w' → φ v w ≤ φ v' w')
    (hτ : ∀ v w, τ'' + φ v w ≤ φ (τ + v) (τ' + w))
    (marks : ∀ x u v w, u ≤ φ v w → Marking.mark x u ≤ φ (Marking.mark x v) (Marking.mark x w))
    (hq : ∀ q, t.Asked ans q → ∀ f g g', (∀ a, ans q a → f a ≤ φ (g a) (g' a)) → F q f ≤ φ (E q g) (E' q g'))
    (h : ∀ a, t.Out ans a → f a ≤ φ (g a) (g' a)) : t.wp F τ'' f ≤ φ (t.wp E τ g) (t.wp E' τ' g') := by
  induction t with
  | pure a => exact h a rfl
  | note => exact marks _ _ _ _ (h () rfl)
  | ask q => exact hq q rfl _ _ _ h
  | bind t k ih ih' =>
    exact ih (fun q o => hq q (.inl o)) fun a o => ih' a (fun q o' => hq q (.inr ⟨a, o, o'⟩)) fun y o' => h y ⟨a, o, o'⟩
  | loop b s ih =>
    let X s' := φ ((loop b s').wp E τ g) ((loop b s').wp E' τ' g')
    refine (wp_loop_le (fun s' => ⨅ _ : Reach ans b s s', X s') (fun s' => le_iInf fun r => ?_) s).trans
      (iInf_le _ .refl)
    refine le_trans (Payoff.add_le_add_right (ih s' (fun q o => hq q ⟨s', r, o⟩) ?_) _)
      ((hτ ..).trans (mono (le_wp_loop hE b g s') (le_wp_loop hE' b g' s')))
    rintro (s'' | a) o
    exacts [iInf_le _ (r.tail o), h a ⟨s', r, o⟩]

/-- The same for one value. -/
theorem wp_le_map_marked {m' : Marking U} {m : Marking V} {φ : V → U} (hE : E.Good ⊤) (mono : Monotone φ)
    (hτ : ∀ v, τ' + φ v ≤ φ (τ + v)) (marks : ∀ x u v, u ≤ φ v → Marking.mark x u ≤ φ (Marking.mark x v))
    (hq : ∀ q, t.Asked ans q → ∀ f g, (∀ a, ans q a → f a ≤ φ (g a)) → F q f ≤ φ (E q g))
    (h : ∀ a, t.Out ans a → f a ≤ φ (g a)) : t.wp F τ' f ≤ φ (t.wp E τ g) :=
  wp_le_map₂ (m := m) (φ := fun v _ => φ v) (g' := g) (τ' := τ) hE hE (fun le _ => mono le) (fun v _ => hτ v)
    (fun x u v _ => marks x u v) (fun q o f g _ => hq q o f g) h

/-- The same, if records are not seen. -/
theorem wp_le_map {φ : V → U} (hE : E.Good ans) (mono : Monotone φ) (hτ : ∀ v, τ' + φ v ≤ φ (τ + v))
    (hq : ∀ q, t.Asked ans q → ∀ f g, (∀ a, ans q a → f a ≤ φ (g a)) → F q f ≤ φ (E q g))
    (h : ∀ a, t.Out ans a → f a ≤ φ (g a)) : t.wp F τ' f ≤ φ (t.wp E τ g) :=
  wp_le_map_marked hE.top mono hτ (fun _ _ _ => id) hq h

end

/-- Values that depend on a state, which stays in `I`, against values that do not. -/
theorem wp_le_of_states [Payoff V] {m : Marking V} {F : Fn S (ω → V)} {f : α → ω → V} (I : ω → Prop) (hE : E.Good ⊤)
    (hq : ∀ q, t.Asked ans q → ∀ u v, (∀ a, ans q a → ∀ s, I s → u a s ≤ v a) → ∀ s, I s → F q u s ≤ E q v)
    (h : ∀ a, t.Out ans a → ∀ s, I s → f a s ≤ g a) {s} (hs : I s) :
    @wp _ _ _ _ (m.pi ω) F τ _ t f s ≤ t.wp E τ g :=
  (wp_le_map_marked (m' := m.pi ω) (φ := fun x s => ⨅ _ : I s, x) hE (fun _ _ le _ => iInf_mono fun _ => le)
    (fun _ _ => (Payoff.add_iInf ..).le)
    (fun v _ _ le s => le_iInf fun hs => Marking.mono v ((le s).trans (iInf_le _ hs)))
    (fun q o u v le s => le_iInf (hq q o u v (fun a ha s hs => (le a ha s).trans (iInf_le _ hs)) s))
    (fun a o s => le_iInf (h a o s)) s).trans (iInf_le _ hs)

/-- Calls are replaced by texts that are worth no more, from related states to related states. -/
theorem wp_subst_marked {E' : FnT S' ω'} {E : FnT S ω} {R : ω' → ω → Prop}
    {h : ∀ q : S.Query, Alg S' (S.Answer q)} {f' : α → ω' → ℝ≥0∞} {f : α → ω → ℝ≥0∞} {μ' : ω'} {μ : ω}
    {m' : Marking (ω' → ℝ≥0∞)} {m : Marking (ω → ℝ≥0∞)} (marks : m'.Rel m R) (hE : E.Good ans)
    (hτ : τ' ≤ τ) (hq : ∀ q, t.Asked ans q → ∀ f' f, (∀ a, ans q a → ∀ μ' μ, R μ' μ → f' a μ' ≤ f a μ) →
      ∀ μ' μ, R μ' μ → (h q).wp E' τ' f' μ' ≤ E q f μ)
    (hf : ∀ a, t.Out ans a → ∀ μ' μ, R μ' μ → f' a μ' ≤ f a μ) (rel : R μ' μ) :
    (t.subst h).wp E' τ' f' μ' ≤ t.wp E τ f μ := by
  rw [wp_subst]
  exact (wp_le_map_marked (φ := fun (x : ω → ℝ≥0∞) μ' => ⨅ (μ) (_ : R μ' μ), x μ) hE.top
    (fun _ _ le _ => iInf₂_mono fun μ _ => le μ) (fun _ _ => le_iInf₂ fun μ rel => add_le_add hτ (iInf₂_le μ rel))
    (fun v _ _ le _ => le_iInf₂ (marks v _ _ (fun μ' μ rel => (le μ').trans (iInf₂_le μ rel)) _))
    (fun q o _ _ le _ => le_iInf₂ (hq q o _ _ (fun a ha μ' μ rel => (le a ha μ').trans (iInf₂_le μ rel)) _))
    (fun a o _ => le_iInf₂ (hf a o _)) μ').trans (iInf₂_le μ rel)

/-- Two loops are compared round by round; `I` relates their states and those of the oracles. -/
theorem wp_loop_le_loop {α' σ σ' : Type} {_ : Marking (ω → ℝ≥0∞)} {_ : Marking (ω' → ℝ≥0∞)} {E : FnT S ω}
    {E' : FnT S' ω'} {ans'}
    {b : σ → Alg S (σ ⊕ α)} {b' : σ' → Alg S' (σ' ⊕ α')} {f f'} (hE : E'.Good ans') (hτ : τ ≤ τ')
    (I : σ → ω → σ' → ω' → Prop)
    (round : ∀ y μ y' μ' g g', I y μ y' μ' → (∀ z ν z' ν', I z ν z' ν' → g z ν ≤ g' z' ν') →
      (b y).wp E τ (Sum.elim g f) μ ≤ (b' y').wp E' τ' (Sum.elim g' f') μ') {y μ y' μ'} (start : I y μ y' μ') :
    (loop b y).wp E τ f μ ≤ (loop b' y').wp E' τ' f' μ' := by
  refine (wp_loop_le_apply (fun z ν => ⨅ (z') (ν') (_ : I z ν z' ν'), (loop b' z').wp E' τ' f' ν')
    (fun z ν => le_iInf₂ fun z' ν' => le_iInf fun i => ?_) y μ).trans (iInf₂_le_of_le y' μ' (iInf_le _ start))
  refine (add_le_add hτ (round z ν z' ν' _ _ i fun _ _ a c j => ?_)).trans (le_wp_loop_apply hE b' f' z' ν')
  exact iInf₂_le_of_le a c (iInf_le _ j)

/-! ## Oracles with a state against oracles without -/

section
variable {E : FnT S ω} {E' : Fn S}

/-- The states stay in `I`. -/
theorem wp_le_of_inv (I : ω → Prop) (hE : E'.Good ans)
    (hq : ∀ q, t.Asked ans q → ∀ f m, I m → E q f m ≤ E' q fun a => ⨆ (m') (_ : I m'), f a m') {f : α → ω → ℝ≥0∞}
    {g : α → ℝ≥0∞} (h : ∀ a, t.Out ans a → ∀ m, I m → f a m ≤ g a) {m} (hm : I m) : t.wp E τ f m ≤ t.wp E' τ g :=
  wp_le_of_states I hE.top (fun q o f _ le m hm => (hq q o f m hm).trans
    (hE.le_of_le q fun a ha => iSup₂_le (le a ha))) h hm

/-- In every state, the text that answers a call has a law of `L`. -/
theorem wp_subst_le_laws {E : FnT S' ω} {L : Laws S} {h : ∀ q, Alg S' (S.Answer q)}
    (law : ∀ q, t.Asked L.ans q → ∀ m, ∃ ν ∈ L q, ∀ g, (h q).wp E 0 g m ≤ ∑' a, ν a * ⨆ m', g a m') (f : α → ℝ≥0∞) (m) :
    (t.subst h).wp E 0 (fun a _ => f a) m ≤ t.wp (L.fn 0) 0 f := by
  rw [wp_subst]
  refine wp_le_of_inv ⊤ (L.good 0) (fun q o g m _ => ?_) (g := f) (fun _ _ _ _ => le_rfl) trivial
  obtain ⟨ν, hν, le⟩ := law q o m
  exact (le g).trans (le_trans (by simp) (Laws.le_fn hν))

/-- Values are at most one. -/
theorem wp_le_one (good : E.Good ⊤) (small : ∀ q μ, E q 1 μ ≤ 1) {f : α → ω → ℝ≥0∞}
    (le : f ≤ 1) : t.wp E 0 f ≤ 1 :=
  wp_le_map (φ := fun _ => 1) (g := f) (τ := 0) good monotone_const (fun _ => (Payoff.zero_add _).le)
    (fun q _ _ _ h => (good.le_of_le q h).trans (small q)) fun a _ => le a

end

end QL.Alg
