/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Linear
public import QL.Text.Alg.Semantics.Rules

/-! # Lower bounds for the worth of a text: the outputs and the calls count -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {L : Laws S} {t : Alg S α}

/-- Every output is seen, if every possible answer is. -/
theorem Out.le_wp {a f τ} {E : Fn S} (h : t.Out ans a) (hE : ∀ q, t.Asked ans q → ∀ y g, ans q y → g y ≤ E q g) :
    f a ≤ t.wp E τ f := by
  induction t with
  | pure | note => exact h ▸ le_rfl
  | ask q => exact hE q rfl _ _ h
  | bind t k ih ih' =>
    obtain ⟨x, first, second⟩ := h
    exact (ih' x second fun q o => hE q (.inr ⟨x, first, o⟩)).trans
      (ih (f := fun a => (k a).wp E τ f) first fun q o => hE q (.inl o))
  | loop b s ih =>
    obtain ⟨s', rounds, last⟩ := h
    refine le_iInf₂ fun X hX => ?_
    have round {s₁ y} (r : Reach ans b s s₁) (o : (b s₁).Out ans y) : Sum.elim X f y ≤ X s₁ :=
      ((ih _ o fun q o' => hE q ⟨s₁, r, o'⟩).trans le_add_self).trans (hX s₁)
    refine (round rounds last).trans ?_
    clear last
    induction rounds with
    | refl => rfl
    | tail r o ih' => exact (round r o).trans ih'

/-- A lower bound for a call that is made is a lower bound for the whole. -/
theorem Asked.le_wp {q x f τ} {E : Fn S} (h : t.Asked ans q)
    (hE : ∀ q, t.Asked ans q → ∀ y g, ans q y → g y ≤ E q g) (hq : ∀ g, x ≤ E q g) : x ≤ t.wp E τ f := by
  induction t with
  | pure | note => exact h.elim
  | ask q' =>
    obtain rfl : q = q' := h
    exact hq _
  | bind t k ih ih' =>
    obtain first | ⟨y, first, second⟩ := h
    · exact ih first fun q o => hE q (.inl o)
    · exact (ih' y second fun q o => hE q (.inr ⟨y, first, o⟩)).trans
        (Out.le_wp (f := fun a => (k a).wp E τ f) first fun q o => hE q (.inl o))
  | loop b s ih =>
    obtain ⟨s', rounds, last⟩ := h
    refine le_iInf₂ fun X hX => ?_
    refine ((ih _ last fun q o => hE q ⟨s', rounds, o⟩).trans (le_add_self.trans (hX s'))).trans ?_
    clear last
    induction rounds with
    | refl => rfl
    | tail r o ih' =>
      exact ((Out.le_wp (f := Sum.elim X f) o fun q o' => hE q ⟨_, r, o'⟩).trans (le_add_self.trans (hX _))).trans ih'

/-- Every output is seen by the supremum over all oracles. -/
theorem Out.le_wp_on {a f p τ} (h : t.Out ans a) : f a ≤ t.wp ((Laws.on ans).fn p) τ f :=
  h.le_wp fun _ _ _ _ o => le_add_self.trans (Laws.le_fn_on o)

/-- The price of a call that is made is part of the cost. -/
theorem Asked.le_wp_on {q f p τ} (h : t.Asked ans q) : p q ≤ t.wp ((Laws.on ans).fn p) τ f :=
  h.le_wp (fun _ _ _ _ o => le_add_self.trans (Laws.le_fn_on o)) fun _ => le_self_add

/-- A possible output with a positive value gives a positive bound. -/
theorem Out.wp_ne_zero {a f p τ} (h : t.Out L.ans a) (hf : f a ≠ 0) :
    t.wp (L.fn p) τ f ≠ 0 := by
  induction t with
  | pure => exact h ▸ hf
  | note => exact hf
  | ask q =>
    obtain ⟨μ, hμ, possible⟩ := h
    have term : μ a * f a ≤ L.fn p q f := (ENNReal.le_tsum a).trans (le_add_self.trans (Laws.le_fn hμ))
    exact ((pos_iff_ne_zero.2 (mul_ne_zero possible hf)).trans_le term).ne'
  | bind t k ih ih' =>
    obtain ⟨x, first, second⟩ := h
    exact ih first (ih' x second hf)
  | loop b s ih =>
    have round {s y} (o : (b s).Out L.ans y) (hy : Sum.elim (fun s => (loop b s).wp (L.fn p) τ f) f y ≠ 0) :
        (loop b s).wp (L.fn p) τ f ≠ 0 :=
      ((pos_iff_ne_zero.2 (ih _ o hy)).trans_le (le_add_self.trans (le_wp_loop (L.good p) b f _))).ne'
    exact h.loop_rec (fun _ last => round last hf) fun _ _ o _ => round o

/-- If rounds have a price and calls have answers, the bound is at least the least value at an output. -/
theorem le_wp_of_out {p τ x f} (hτ : τ ≠ 0) (hL : ∀ q, t.Asked L.ans q → (L q).Nonempty)
    (h : ∀ a, t.Out L.ans a → x ≤ f a) : x ≤ t.wp (L.fn p) τ f := by
  induction t generalizing x with
  | pure a => exact h a rfl
  | note => exact h () rfl
  | ask q =>
    obtain ⟨μ, hμ⟩ := hL q rfl
    refine le_trans ?_ (le_add_self.trans (Laws.le_fn hμ))
    rw [← one_mul x, ← μ.tsum_coe, ← ENNReal.tsum_mul_right]
    exact PMF.tsum_mul_mono fun a possible => h a ⟨μ, hμ, possible⟩
  | bind t k ih ih' =>
    exact ih (fun q o => hL q (.inl o)) fun a o => ih' a (fun q o' => hL q (.inr ⟨a, o, o'⟩)) fun y o' => h y ⟨a, o, o'⟩
  | loop b s ih =>
    refine le_iInf₂ fun X hX => ?_
    obtain ⟨y, least⟩ : ∃ y, y = ⨅ (s') (_ : Reach L.ans b s s'), X s' := ⟨_, rfl⟩
    have below {s'} (r : Reach L.ans b s s') : y ≤ X s' := least ▸ iInf₂_le s' r
    have round s' (r : Reach L.ans b s s') : min y x ≤ (b s').wp (L.fn p) τ (Sum.elim X f) :=
      ih s' (fun q o => hL q ⟨s', r, o⟩) fun
        | .inl _, o => (min_le_left ..).trans (below (r.tail o))
        | .inr a, o => (min_le_right ..).trans (h a ⟨s', r, o⟩)
    have gain : τ + min y x ≤ y :=
      least.ge.trans' (le_iInf₂ fun s' r => (add_le_add_right (round s' r) τ).trans (hX s'))
    refine le_trans (not_lt.1 fun lt => ?_) (below .refl)
    rw [min_eq_left lt.le, add_comm] at gain
    exact gain.not_gt (ENNReal.lt_add_right lt.ne_top hτ)

/-- The outputs that must not occur are worth nothing. -/
theorem sure_iff_wp {P} : t.Sure ans P ↔ t.wp ((Laws.on ans).fn 0) 0 ({a | ¬P a}.indicator 1) ≤ 0 :=
  ⟨fun h => (wp_mono (g := 0) (good_on ..) fun a o => by simpa using h a o).trans_eq wp_zero,
    fun h a o => by simpa using o.le_wp_on.trans h⟩

/-- The calls that must not be made cost nothing. -/
theorem asks_iff_wp {ok} : t.Asks ans ok ↔ t.wp ((Laws.on ans).fn ({q | ¬ok q}.indicator 1)) 0 0 ≤ 0 :=
  ⟨fun h => (wp_mono_fn (good_on ans 0) le_rfl fun q o f => by simp [Laws.fn, h q o]).trans_eq wp_zero,
    fun h q o => by simpa using o.le_wp_on.trans h⟩

/-- A text that is worth no more than `t` has no other outputs. -/
theorem Sure.of_wp_le {u : Alg S α} {P} (h : t.Sure ans P)
    (le : ∀ f, u.wp ((Laws.on ans).fn 0) 0 f ≤ t.wp ((Laws.on ans).fn 0) 0 f) : u.Sure ans P :=
  sure_iff_wp.2 ((le _).trans (sure_iff_wp.1 h))

/-- A text that costs no more than `t` makes no other calls. -/
theorem Asks.of_wp_le {u : Alg S β} {ok} (h : t.Asks ans ok)
    (le : ∀ p, u.wp ((Laws.on ans).fn p) 0 0 ≤ t.wp ((Laws.on ans).fn p) 0 0) : u.Asks ans ok :=
  asks_iff_wp.2 ((le _).trans (asks_iff_wp.1 h))

end QL.Alg
