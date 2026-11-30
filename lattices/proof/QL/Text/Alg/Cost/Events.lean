/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Basic

/-! # The number of calls and rounds -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α : Type} {ans : AllowedAnswers S} {L : Laws S} {p p' : S.Query → ℝ≥0∞} {τ' c r : ℝ≥0∞}
  {t : Alg S α} {a : α}

/-- The expected number of events (calls and rounds of loops), for the oracles with laws in `L`. -/
noncomputable abbrev events (L : Laws S) (t : Alg S α) : ℝ≥0∞ := t.wp (L.fn 1) 1 0

theorem events_ask (L : Laws S) (q : S.Query) : (ask q).events L ≤ 1 := wp_ask_le ..

theorem events_mono (h : ∀ q a, L.ans q a → ans q a) : t.events L ≤ t.events (.on ans) := wp_le_wp_on h

/-- Fewer answers on the queries that are asked give fewer calls and rounds. -/
theorem events_le_of_asked {ans' : AllowedAnswers S} (le : ∀ q, t.Asked ans q → ∀ x, ans' q x → ans q x) :
    t.events (.on ans') ≤ t.events (.on ans) :=
  wp_mono_fn (good_on ..) le_rfl fun q o _ => Laws.fn_mono (fun _ hμ x hx => le q o x (hμ x hx)) le_rfl

theorem events_stuck : (stuck : Alg S α).events (.on ans) = ⊤ := by
  have round : (stuck : Alg S α).events (.on ans) = 1 + _ := wp_loop_eq (good_on ans 1) ..
  by_contra fin
  exact (ENNReal.lt_add_right fin one_ne_zero).ne (round.trans (add_comm ..))

/-- No call and no round costs more than `c`. -/
theorem wp_le_mul_events (hτ : τ' ≤ c) (hp : ∀ q, t.Asked L.ans q → p' q ≤ c) : t.wp (L.fn p') τ' 0 ≤ c * t.events L :=
  wp_price_le_mul (by simpa using hτ) (by simpa using hp)

/-- The same, if every call is charged `y` more. -/
theorem wp_charged_le {y : ℝ≥0∞} (hτ : τ' ≤ c) (hp : ∀ q, y + p q ≤ c) :
    t.wp ((L.fn p).price y) τ' 0 ≤ c * t.events L := Laws.price_fn ▸ wp_le_mul_events hτ fun q _ => hp q

theorem events_subst_le {h : ∀ q : S.Query, Alg S' (S.Answer q)} {ans' : AllowedAnswers S'}
    (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q))
    (hT : ∀ q, t.Asked ans q → (h q).events (.on ans') ≤ r) :
    (t.subst h).events (.on ans') ≤ (r + 1) * t.events (.on ans) :=
  (wp_subst_le_on (good_on ans' 1) sure hT 0).trans (wp_le_mul_events le_add_self fun _ _ => le_self_add)

/-- The round from `y` makes at most `c y` events; the potential `X` pays for the rounds to come. -/
theorem events_loop {σ : Type} {s : σ} {b : σ → Alg S (σ ⊕ α)} (I : σ → Prop) (c X : σ → ℕ) (h₀ : I s)
    (round : ∀ y, I y → (b y).events (.on ans) ≤ c y)
    (more : ∀ y y', I y → (b y).Out ans (.inl y') → I y' ∧ X y' + c y < X y) (last : ∀ y, I y → c y < X y) :
    (loop b s).events (.on ans) ≤ X s := by
  refine wp_loop_le_of_inv (good_on ..) I (fun y => X y) h₀ (fun y y' h o => (more y y' h o).1) fun y h => ?_
  have paid : X y = 1 + (X y - c y - 1 + c y) := by have := last y h; omega
  refine (add_le_add_right ((wp_le_add (c := (X y - c y - 1 : ℕ)) (g := 0) (good_on ..) ?_).trans
    (add_le_add_right (round y h) _)) 1).trans (by exact_mod_cast paid.ge)
  rintro (y' | r) o
  · have := (more y y' h o).2
    exact (Nat.cast_le.2 (by omega : X y' ≤ X y - c y - 1)).trans le_self_add
  · simp

/-- The same for rounds without calls, whose results `step x` are known. -/
theorem loop_of_steps {σ : Type} {s : σ} {b : σ → Alg noInterface (σ ⊕ α)} {step : σ → σ ⊕ α} (I : σ → Prop)
    (c X : σ → ℕ) (h₀ : I s) (out : ∀ x, (b x).Sure ⊤ (· = step x))
    (round : ∀ x, (b x).events (.on ⊤) ≤ (c x + 1 : ℕ))
    (more : ∀ x y, I x → step x = .inl y → I y ∧ c x + X y < X x)
    (stop : ∀ x r, I x → step x = .inr r → r = a ∧ c x ≤ X x) :
    (loop b s).Sure ⊤ (· = a) ∧ (loop b s).events (.on ⊤) ≤ (2 * X s + 2 : ℕ) := by
  refine ⟨Sure.loop I h₀ fun x h y o => ?_, events_loop I (c · + 1) (2 * X · + 2) h₀ (fun x _ => round x)
    (fun x y h o => (more x y h (out x _ o).symm).imp_right (by omega)) fun x h => ?_⟩
  · cases y
    exacts [(more x _ h (out x _ o).symm).1, (stop x _ h (out x _ o).symm).1]
  · cases e : step x
    exacts [by have := (more x _ h e).2; omega, by have := (stop x _ h e).2; omega]

/-- Induction for texts with a bounded number of events: a loop is unrolled. -/
theorem events_induction {ok : S.Query → Prop} {P : ∀ {α : Type}, Alg S α → Prop}
    (pure : ∀ {α} (a : α), P (.pure a)) (note : ∀ v, P (.note v)) (ask : ∀ q, ok q → P (.ask q))
    (bind : ∀ {α β} {t : Alg S α} {k : α → Alg S β}, P t → (∀ a, t.Out ans a → P (k a)) → P (t.bind k))
    (round : ∀ {σ α} {b : σ → Alg S (σ ⊕ α)} {s}, P ((b s).bind (Sum.elim (loop b) .pure)) → P (loop b s))
    (asks : t.Asks ans ok) (fin : t.events (.on ans) ≠ ⊤) : P t := by
  have first {α : Type} {t : Alg S α} {f} (h : t.wp ((Laws.on ans).fn 1) 1 f ≠ ⊤) : t.events (.on ans) ≠ ⊤ :=
    ne_top_of_le_ne_top h (wp_mono (good_on ..) fun _ _ => zero_le)
  induction t with
  | pure a => exact pure a
  | note v => exact note v
  | ask q => exact ask q (asks q rfl)
  | bind t k ih ih' =>
    exact bind (ih (fun q o => asks q o.left) (first fin)) fun a o => ih' a (fun q o' => asks q (o'.right o))
      (ne_top_of_le_ne_top fin (o.le_wp_on (f := fun a => (k a).events _)))
  | loop b s ih =>
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt fin
    induction n generalizing s with
    | zero => simp at hn
    | succ n ih' =>
      have paid : _ ≤ (loop b s).events (.on ans) := le_wp_loop (τ := 1) (good_on ans 1) b 0 s
      refine round (bind (ih s (fun q o => asks q (o.body .refl))
        (first (ne_top_of_le_ne_top fin (le_add_self.trans paid)))) ?_)
      rintro (s' | a) o
      · have fewer := ((add_le_add_right o.le_wp_on 1).trans paid).trans_lt hn
        rw [Nat.cast_succ, add_comm, ENNReal.add_lt_add_iff_right ENNReal.one_ne_top] at fewer
        exact ih' s' (fun q o' => asks q (asked_round.1 (.inr ⟨_, o, o'⟩))) fewer.ne_top fewer
      · exact pure a

/-! ## The price of events is paid apart -/

section
variable {ω : Type} {_ : Marking (ω → ℝ≥0∞)} {E : FnT S ω} {x y : ℝ≥0∞} {n : ℕ}

/-- The price `x` of the events is paid in the worst case, apart from the rest. -/
theorem wp_price_apart {u : Alg S α} (hE : E.Good ans) (g : α → ℝ≥0∞) (f μ) :
    u.wp (E.price x) (x + y) (fun a μ => g a + f a μ) μ ≤
      u.wp ((Laws.on ans).fn fun _ => x) x g + u.wp E y f μ := by
  refine wp_le_map₂ (ans := ans) (φ := fun (c : ℝ≥0∞) f μ => c + f μ) (good_on ..).top hE.top
    (fun le le' μ => add_le_add le (le' μ)) (fun _ _ _ => (add_add_add_comm ..).le)
    (fun v u c f le => Marking.le v u f c le) (fun q _ u g f le μ => ?_) (fun _ _ => le_rfl) μ
  have := hE.le q u f ((Laws.on ans).fn 0 q g)
    (fun a o μ => (le a o μ).trans (add_le_add_left (le_add_self.trans (Laws.le_fn_on o)) _)) μ
  simpa [Fn.price, Laws.fn, add_assoc] using add_le_add_right this x

/-- The events are paid in the worst case, apart from the rest. -/
theorem wp_price_split {u : Alg S α} (hE : E.Good ans) (g : α → ℝ≥0∞) (f μ) :
    u.wp (E.price x) x (fun a μ => g a + f a μ) μ ≤
      u.wp ((Laws.on ans).fn fun _ => x) x g + u.wp E 0 f μ :=
  (congrArg (fun z => u.wp (E.price x) z _ μ) (add_zero x)).ge.trans (wp_price_apart hE g f μ)

/-- The price `x` of at most `n` events is paid apart from the rest. -/
theorem wp_price_events (hE : E.Good ans) (events : t.events (.on ans) ≤ n) (f μ) :
    t.wp (E.price (x + y)) (x + y) f μ ≤ x * n + t.wp (E.price y) y f μ := by
  have split : t.wp ((E.price y).price x) (x + y) _ μ ≤ _ := wp_price_apart (hE.price y) 0 f μ
  have same : (E.price y).price x = E.price (x + y) := funext₂ fun _ _ => funext fun _ => (add_assoc ..).symm
  simp only [Pi.zero_apply, zero_add, same] at split
  exact split.trans (add_le_add_left ((wp_le_mul_events le_rfl fun _ _ => le_rfl).trans (mul_le_mul_right events x)) _)

theorem wp_price_le_add (hE : E.Good ans) (events : t.events (.on ans) ≤ n) (x : ℝ≥0∞) (f μ) :
    t.wp (E.price x) x f μ ≤ x * n + t.wp (E.price 0) 0 f μ :=
  (congrArg (fun z => t.wp (E.price z) z f μ) (add_zero x)).ge.trans (wp_price_events hE events f μ)

end

end QL.Alg
