/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Basic
public import QL.Text.Alg.Semantics.Valuation
public import QL.Text.Alg.Semantics.Pointwise

/-! # The worth of a text (P01 Definition 9.7)

`t.wp E τ f` bounds the expectation of (the prices of the calls) + `τ` · (the rounds of loops) + `f` (output), where an
execution that does not terminate contributes its cost only. -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {α β σ ω V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V]

/-- `Alg.mean` for valuations that see the records, as the proofs that a program executes a text need it. -/
@[expose] noncomputable def Alg.wp [Marking V] (E : Fn S V) (τ : ℝ≥0∞) : {α : Type} → Alg S α → (α → V) → V
  | _, pure a, f => f a
  | _, note v, f => Marking.mark v (f ())
  | _, ask q, f => E q f
  | _, bind t k, f => t.wp E τ fun a => (k a).wp E τ f
  | _, loop b s, f => ⨅ (X : _ → V) (_ : ∀ s, τ + (b s).wp E τ (Sum.elim X f) ≤ X s), X s

/-- If records are not seen, it is the mean of the trusted statements. -/
@[simp] theorem Alg.mean_eq_wp (E : Fn S V) (τ : ℝ≥0∞) (t : Alg S α) : t.mean E τ = t.wp E τ := by
  induction t with
  | pure | note | ask => rfl
  | bind t k ih ih' => funext f; simp only [mean, wp, ih, ih']
  | loop b s ih => funext f; simp only [mean, wp, ih]

namespace Alg

variable {ans : AllowedAnswers S} {E E' : Fn S V} {τ τ' c x y : ℝ≥0∞} {t : Alg S α} {f g : α → V}
  {b : σ → Alg S (σ ⊕ α)} {s : σ}

@[simp] theorem wp_note {v f} : (note v : Alg S Unit).wp E τ f = f () := rfl
@[simp] theorem wp_step [Enc α] {l a} : (Alg.step l a : Alg S α).wp E τ f = f a := rfl

open Classical in
theorem wp_whether {line} {c : Prop} {t' : Alg S α} :
    (whether line c t t').wp E τ f = (if c then t else t').wp E τ f := by
  by_cases c <;> simp [whether, wp, *]

variable {_ : Marking V}

@[simp] theorem wp_pure (a : α) : (pure a).wp E τ f = f a := rfl
@[simp] theorem wp_ask (q : S.Query) (f) : (ask q).wp E τ f = E q f := rfl
@[simp] theorem wp_bind (k : α → Alg S β) (f) : (bind t k).wp E τ f = t.wp E τ fun a => (k a).wp E τ f := rfl
@[simp] theorem wp_ite {P : Prop} [Decidable P] {t' : Alg S α} :
    (if P then t else t').wp E τ f = if P then t.wp E τ f else t'.wp E τ f := by split <;> rfl

theorem wp_subst (E : Fn S' V) (τ) (h : ∀ q : S.Query, Alg S' (S.Answer q)) (t : Alg S α) (f) :
    (t.subst h).wp E τ f = t.wp (fun q => (h q).wp E τ) τ f := by
  induction t <;> simp [subst, wp, *]

@[simp] theorem wp_inl (E : Fn (S ⊞ S') V) : t.inl.wp E τ f = t.wp (fun q => E (.inl q)) τ f := wp_subst ..
@[simp] theorem wp_inr (E : Fn (S' ⊞ S) V) : t.inr.wp E τ f = t.wp (fun q => E (.inr q)) τ f := wp_subst ..

theorem wp_loop_le (X : σ → V) (h : ∀ s, τ + (b s).wp E τ (Sum.elim X f) ≤ X s) (s) :
    (loop b s).wp E τ f ≤ X s := iInf₂_le X h

theorem wp_tick_le {f : Unit → V} : (tick : Alg S Unit).wp E τ f ≤ τ + f () :=
  wp_loop_le (fun _ => τ + f ()) (fun _ => le_rfl) ()

theorem le_wp_tick {f : Unit → V} : τ + f () ≤ (tick : Alg S Unit).wp E τ f := le_iInf₂ fun _ h => h ()

theorem wp_tick (f : Unit → V) : (tick : Alg S Unit).wp E τ f = τ + f () := wp_tick_le.antisymm le_wp_tick

theorem wp_loop_apply {_ : Marking (ω → V)} {E : Fn S (ω → V)} {f : α → ω → V} (m) : (loop b s).wp E τ f m =
    ⨅ (X : σ → ω → V) (_ : ∀ s m, τ + (b s).wp E τ (Sum.elim X f) m ≤ X s m), X s m := by
  simp only [wp, iInf_apply]; rfl

theorem wp_retry_le {t : Alg S (Option α)} {X : V} (h : τ + t.wp E τ (fun o => o.elim X f) ≤ X) :
    (retry t).wp E τ f ≤ X :=
  wp_loop_le (fun _ => X) (fun _ => h.trans_eq' (by rw [wp_bind]; congr 2; funext o; cases o <;> rfl)) ()

variable [Payoff V]

/-- Monotonicity in everything; only the calls that are made and the outputs that occur matter. -/
theorem wp_le (hE : E'.Good ans) (hτ : τ ≤ τ') (hq : ∀ q, t.Asked ans q → ∀ f, E q f ≤ E' q f)
    (h : ∀ a, t.Out ans a → f a ≤ c + g a) : t.wp E τ f ≤ c + t.wp E' τ' g := by
  induction t generalizing c with
  | pure a => exact h a rfl
  | note => exact Marking.le _ _ _ _ (h () rfl)
  | ask q => exact (hq q rfl _).trans (hE.le q _ _ _ h)
  | bind t k ih ih' =>
    exact ih (fun q o => hq q (.inl o)) fun a o => ih' a (fun q o' => hq q (.inr ⟨a, o, o'⟩)) fun y o' => h y ⟨a, o, o'⟩
  | loop b s ih =>
    conv_rhs => simp only [wp, Payoff.add_iInf]
    refine le_iInf₂ fun X hX => ?_
    refine (wp_loop_le (fun s' => ⨅ _ : Reach ans b s s', c + X s') (fun s' => le_iInf fun r => ?_) s).trans
      (iInf_le _ .refl)
    refine le_trans ?_ (Payoff.add_le_add_right (hX s') c)
    rw [Payoff.add_left_comm]
    refine Payoff.add_le_add hτ (ih s' (fun q o => hq q ⟨s', r, o⟩) ?_)
    rintro (s'' | a) o
    exacts [iInf_le _ (r.tail o), h a ⟨s', r, o⟩]

theorem wp_le_add (hE : E.Good ans) (h : ∀ a, t.Out ans a → f a ≤ c + g a) : t.wp E τ f ≤ c + t.wp E τ g :=
  wp_le hE le_rfl (fun _ _ _ => le_rfl) h

theorem wp_mono (hE : E.Good ans) (h : ∀ a, t.Out ans a → f a ≤ g a) : t.wp E τ f ≤ t.wp E τ g := by
  simpa [Payoff.zero_add] using wp_le_add (c := 0) hE (by simpa [Payoff.zero_add] using h)

theorem wp_mono_fn (hE : E'.Good ans) (hτ : τ ≤ τ') (hq : ∀ q, t.Asked ans q → ∀ f, E q f ≤ E' q f) :
    t.wp E τ f ≤ t.wp E' τ' f := by
  simpa [Payoff.zero_add] using wp_le (c := 0) (f := f) (g := f) hE hτ hq (by simp [Payoff.zero_add])

theorem wp_price_mono (hE : E.Good ans) (h : x ≤ y) : t.wp (E.price x) x f ≤ t.wp (E.price y) y f :=
  wp_mono_fn (hE.price _) h fun _ _ _ => Payoff.add_le_add h le_rfl

theorem wp_restrict {ok} (hE : E.Good ans) (h : t.Asks ans ok) : t.wp (E.restrict ok) τ f ≤ t.wp E τ f :=
  wp_mono_fn hE le_rfl fun q o _ => iInf_le _ (h q o)

theorem wp_congr (hE : E.Good ans) (h : ∀ a, t.Out ans a → f a = g a) : t.wp E τ f = t.wp E τ g :=
  (wp_mono hE fun a o => (h a o).le).antisymm (wp_mono hE fun a o => (h a o).ge)

/-- The least solution of the inequalities for a loop whose rounds have the price `c` is a solution. -/
theorem add_wp_le_iInf (hE : E.Good ans) (b : σ → Alg S (σ ⊕ α)) (f) (s) :
    let least s := ⨅ (X : σ → V) (_ : ∀ s, c + (b s).wp E τ (Sum.elim X f) ≤ X s), X s
    c + (b s).wp E τ (Sum.elim least f) ≤ least s :=
  le_iInf₂ fun X hX => le_trans (Payoff.add_le_add_right (wp_mono hE fun
    | .inl _, _ => iInf₂_le X hX
    | .inr _, _ => le_rfl) _) (hX s)

/-- It lies below every solution on an invariant. -/
theorem iInf_le_of_inv (hE : E.Good ans) (I : σ → Prop) (X : σ → V) (h₀ : I s)
    (hI : ∀ s s', I s → (b s).Out ans (.inl s') → I s') (h : ∀ s, I s → c + (b s).wp E τ (Sum.elim X f) ≤ X s) :
    ⨅ (X : σ → V) (_ : ∀ s, c + (b s).wp E τ (Sum.elim X f) ≤ X s), X s ≤ X s := by
  refine (iInf₂_le (fun s => ⨅ _ : I s, X s) fun s => le_iInf fun hs => ?_).trans (iInf_le _ h₀)
  refine le_trans (Payoff.add_le_add_right (wp_mono hE ?_) _) (h s hs)
  rintro (s' | a) o
  exacts [iInf_le _ (hI s s' hs o), le_rfl]

theorem le_wp_loop (hE : E.Good ans) (b : σ → Alg S (σ ⊕ α)) (f) (s) :
    τ + (b s).wp E τ (Sum.elim (fun s => (loop b s).wp E τ f) f) ≤ (loop b s).wp E τ f := add_wp_le_iInf hE b f s

theorem _root_.QL.Fn.Good.subst (hE : E.Good ans) (h : ∀ q : S'.Query, Alg S (S'.Answer q)) :
    Fn.Good (fun q => (h q).wp E τ) fun q => (h q).Out ans := ⟨fun _ _ _ _ => wp_le_add hE⟩

/-- A loop with an invariant `I` and a potential `X`. -/
theorem wp_loop_le_of_inv (hE : E.Good ans) (I : σ → Prop) (X : σ → V) (h₀ : I s)
    (hI : ∀ s s', I s → (b s).Out ans (.inl s') → I s') (h : ∀ s, I s → τ + (b s).wp E τ (Sum.elim X f) ≤ X s) :
    (loop b s).wp E τ f ≤ X s := iInf_le_of_inv hE I X h₀ hI h

theorem wp_loop_eq (hE : E.Good ans) (b : σ → Alg S (σ ⊕ α)) (f) (s) :
    (loop b s).wp E τ f = τ + (b s).wp E τ (Sum.elim (fun s => (loop b s).wp E τ f) f) :=
  (wp_loop_le _ (fun s => Payoff.add_le_add_right (wp_mono hE (by
    rintro (s | a) _; exacts [le_wp_loop hE b f s, le_rfl])) _) s).antisymm (le_wp_loop hE b f s)

/-- One round, then the rest of the loop. -/
theorem wp_round (hE : E.Good ans) : (loop b s).wp E τ f = τ + ((b s).bind (Sum.elim (loop b) .pure)).wp E τ f := by
  rw [wp_loop_eq hE, wp_bind]
  congr with (_ | _) <;> rfl

/-- Only the calls that are made matter. -/
theorem wp_congr_fn (hE : E.Good ans) (h : ∀ q, t.Asked ans q → E' q = E q) (f) : t.wp E' τ f = t.wp E τ f := by
  induction t with
  | pure | note => rfl
  | ask q => exact congrFun (h q rfl) f
  | bind t k ih ih' =>
    exact (ih (fun q o => h q o.left) _).trans (wp_congr hE fun a o => ih' a (fun q o' => h q (o'.right o)) f)
  | loop b s ih =>
    refine (wp_mono_fn hE le_rfl fun q o g => (congrFun (h q o) g).le).antisymm (le_iInf₂ fun X hX => ?_)
    exact wp_loop_le_of_inv hE (Reach ans b s) X .refl (fun _ _ r o => r.tail o) fun s' r =>
      ih s' (fun q o => h q (o.body r)) _ ▸ hX s'

theorem wp_forEach_nil (hE : E.Good ans) {k : β → σ → Alg S σ} (f) : (forEach [] s k).wp E τ f = τ + f s :=
  wp_loop_eq hE ..

theorem wp_forEach_cons (hE : E.Good ans) {k : β → σ → Alg S σ} (y l f) :
    (forEach (y :: l) s k).wp E τ f = τ + (k y s).wp E τ fun s => (forEach l s k).wp E τ f := wp_loop_eq hE ..

theorem wp_forEachUntil_nil (hE : E.Good ans) {k : β → σ → Alg S (σ ⊕ α)} (f) :
    (forEachUntil [] s k).wp E τ f = τ + f (.inl s) := wp_loop_eq hE ..

theorem wp_forEachUntil_cons (hE : E.Good ans) {k : β → σ → Alg S (σ ⊕ α)} (y l f) :
    (forEachUntil (y :: l) s k).wp E τ f =
      τ + (k y s).wp E τ (Sum.elim (fun s => (forEachUntil l s k).wp E τ f) fun a => f (.inr a)) :=
  (wp_loop_eq hE ..).trans (by rw [wp_bind]; congr 2; funext o; cases o <;> rfl)

/-- The potential `Φ v s` pays for the members `v` that remain. -/
theorem wp_forEachUntil_le_potential (hE : E.Good ans) {l : List β} {k : β → σ → Alg S (σ ⊕ α)} {g : σ ⊕ α → V}
    (I : List β → σ → Prop) (Φ : List β → σ → V) (h₀ : I [] s)
    (hI : ∀ u x v s s', l = u ++ x :: v → I u s → (k x s).Out ans (.inl s') → I (u ++ [x]) s')
    (last : ∀ s, τ + g (.inl s) ≤ Φ [] s) (round : ∀ u x v s, l = u ++ x :: v → I u s →
      τ + (k x s).wp E τ (Sum.elim (Φ v) fun a => g (.inr a)) ≤ Φ (x :: v) s) :
    (forEachUntil l s k).wp E τ g ≤ Φ l s := by
  refine wp_loop_le_of_inv hE (fun p : List β × σ => ∃ u, l = u ++ p.1 ∧ I u p.2) (fun p => Φ p.1 p.2) ⟨[], rfl, h₀⟩
    ?_ ?_
  · rintro ⟨_ | ⟨x, v⟩, s⟩ _ ⟨u, e, hs⟩ o
    · cases o
    · obtain ⟨s' | a, o, ⟨⟩⟩ := o
      exact ⟨_, by simp [e], hI u x v s s' e hs o⟩
  · rintro ⟨_ | ⟨x, v⟩, s⟩ ⟨u, e, hs⟩
    · exact last s
    · refine le_of_eq_of_le (congrArg (τ + (k x s).wp E τ ·) (funext ?_)) (round u x v s e hs)
      rintro (_ | _) <;> rfl

/-- A loop over a list is one that is never left early. -/
theorem wp_forEach_eq (hE : E.Good ans) {k : β → σ → Alg S σ} (l f) : (forEach l s k).wp E τ f =
    (forEachUntil l s fun y s => (k y s).bind fun s => pure (.inl s)).wp E τ (Sum.elim f f) := by
  induction l generalizing s with
  | nil => rw [wp_forEach_nil hE, wp_forEachUntil_nil hE, Sum.elim_inl]
  | cons y l ih => simp only [wp_forEach_cons hE, wp_forEachUntil_cons hE, wp_bind, wp_pure, Sum.elim_inl, ih]

/-! ## The same rules in a given state of the oracles -/

attribute [pointwise] wp_loop_le wp_le wp_le_add wp_mono wp_mono_fn wp_price_mono le_wp_loop wp_loop_eq
  wp_loop_le_of_inv wp_tick le_wp_tick

theorem wp_answer {_ : Marking (ω → ℝ≥0∞)} {E : FnT S ω} {t : Alg (S ⊞ S') α}
    {h : ∀ q : S'.Query, Alg S (S'.Answer q)} (f) :
    (t.answer h).wp E τ f = t.wp (E.both fun q g m => τ + (h q).wp E τ g m) τ f := by
  rw [answer, wp_subst]
  congr
  funext q
  cases q with
  | inl => rfl
  | inr => funext g m; exact wp_tick_apply ..

end Alg

end QL
