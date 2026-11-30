/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Comb.Iterate
public import QL.Text.Alg.Cost.Unpaid

/-! # Few rounds between two calls

`Spaced ans cnt R t`: the rounds of loops and the calls that are not counted are at most about `R` times as many as the
calls that are counted, in every execution. The rules follow Step 1 of the proof of P01 Lemma D.5, whose bound `T` is
`R` here. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β σ ω : Type} {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {cnt : S.Query → Prop}
  {cnt' : S'.Query → Prop} {R R' : ℕ} {t : Alg S α}

/-- The answers to the calls that are not counted. -/
@[expose] def uncounted (ans : AllowedAnswers S) (cnt : S.Query → Prop) : AllowedAnswers S :=
  fun q a => ans q a ∧ ¬cnt q

variable (ans cnt) in
/-- The calls cost at most `u` beyond the potential `Φ`, and those that are counted release `c`. -/
structure Releases (E : FnT S ω) (Φ : ω → ℝ≥0∞) (u c : ℝ≥0∞) : Prop where
  good : E.Good ans
  cost : ∀ q, E q (fun _ => Φ) ≤ u + Φ
  gain : ∀ q, cnt q → E q (fun _ => c + Φ) ≤ u + Φ

variable (ans cnt R t) in
/-- If events cost `u` and counted calls release `R u`, then `t` costs at most `R u`. -/
@[expose] def Spaced : Prop := ∀ (ω : Type) (E : FnT S ω) (Φ : ω → ℝ≥0∞) (τ u : ℝ≥0∞), τ ≤ u →
  Releases ans cnt E Φ u (R * u) → t.wp E τ (fun _ => Φ) ≤ (R * u : ℝ≥0∞) + Φ

variable {E : FnT S ω} {Φ : ω → ℝ≥0∞} {τ u c c' : ℝ≥0∞}

/-- A smaller gain, a larger potential. -/
theorem Releases.add (h : Releases ans cnt E Φ u c) (le : c' ≤ c) (x : ℝ≥0∞) : Releases ans cnt E (x + Φ) u c' where
  good := h.good
  cost q m := (h.good.le q _ (fun _ => Φ) x (fun _ _ => le_rfl) m).trans
    ((add_le_add_right (h.cost q m) _).trans_eq (add_left_comm ..))
  gain q counted m := (h.good.le q _ (fun _ => c + Φ) x
    (fun _ _ _ => (add_left_comm ..).trans_le (add_le_add_right (add_le_add_left le _) _)) m).trans
    ((add_le_add_right (h.gain q counted m) _).trans_eq (add_left_comm ..))

theorem Releases.mono (h : Releases ans cnt E Φ u c) (le : c' ≤ c) : Releases ans cnt E Φ u c' := by
  simpa [Payoff.zero_add] using h.add le 0

/-- The oracle that also remembers whether a call was counted. -/
private def flagged (cnt : S.Query → Prop) (E : FnT S ω) : FnT S (ω × Prop) := fun q g p =>
  E q (fun a m => g a (m, p.2 ∨ cnt q)) p.1

private theorem wp_le_flagged (hE : E.Good ans) {f : α → ω → ℝ≥0∞} {g : α → ω × Prop → ℝ≥0∞} (b : Prop)
    (all : ∀ a, t.Out ans a → ∀ m, f a m ≤ g a (m, True))
    (none : ¬b → ∀ a, t.Out (uncounted ans cnt) a → ∀ m, f a m ≤ g a (m, False)) (m) :
    t.wp E τ f m ≤ t.wp (flagged cnt E) τ g (m, b) := by
  induction t generalizing b m with
  | pure a | note =>
    by_cases hb : b
    exacts [eq_true hb ▸ all _ rfl m, eq_false hb ▸ none hb _ rfl m]
  | ask q =>
    refine hE.mono_apply q (fun a ha m => ?_) m
    by_cases hb : b ∨ cnt q
    exacts [eq_true hb ▸ all a ha m, eq_false hb ▸ none (not_or.1 hb).1 a ⟨ha, (not_or.1 hb).2⟩ m]
  | bind t k ih ih' =>
    refine ih b (fun a o m => ih' a True (fun y o' => all y ⟨a, o, o'⟩) (absurd trivial) m)
      (fun hb a o m => ih' a False (fun y o' => all y ⟨a, o.mono fun _ _ => And.left, o'⟩)
        (fun _ y o' => none hb y ⟨a, o, o'⟩) m) m
  | loop body s ih =>
    refine le_trans (le_iInf₂ fun X hX => ?_) (wp_loop_apply (m, b)).ge
    let Y x m := (⨅ _ : Reach ans body s x, X x (m, True)) ⊓
      ⨅ _ : ¬b ∧ Reach (uncounted ans cnt) body s x, X x (m, False)
    refine (wp_loop_le_apply Y (fun x m => le_inf (le_iInf fun r => ?_) (le_iInf fun ⟨hb, r⟩ => ?_)) s m).trans ?_
    · refine (add_le_add_right (ih x True ?_ (absurd trivial) m) _).trans (hX x _)
      rintro (y | a) o m
      exacts [inf_le_left.trans (iInf_le _ (r.tail o)), all a ⟨x, r, o⟩ m]
    · have r' : Reach ans body s x :=
        r.inv (I := Reach ans body s) .refl fun _ _ r o => r.tail (o.mono fun _ _ => And.left)
      refine (add_le_add_right (ih x False ?_ (fun _ => ?_) m) _).trans (hX x _) <;> rintro (y | a) o m
      exacts [inf_le_left.trans (iInf_le _ (r'.tail o)), all a ⟨x, r', o⟩ m,
        inf_le_right.trans (iInf_le _ ⟨hb, r.tail o⟩), none hb a ⟨x, r, o⟩ m]
    · by_cases hb : b
      exacts [eq_true hb ▸ inf_le_left.trans (iInf_le _ .refl),
        eq_false hb ▸ inf_le_right.trans (iInf_le _ ⟨hb, .refl⟩)]

/-- What is returned without a call is returned with certainty. -/
theorem not_out_of_prob {L : Laws S} {P : α → Prop} {a} (h : t.prob L P < 1) (ha : P a) :
    ¬t.Out (uncounted ans ⊤) a := fun o => by
  have sure := (o.mono (ans' := ⊥) fun _ _ h => h.2 trivial).le_wp_on (p := 0) (τ := 0)
    (f := fun a => open Classical in if P a then 1 else 0)
  rw [ite_eq_left ha] at sure
  exact h.not_ge (sure.trans (wp_mono_laws (fun q μ silent => (μ.support_nonempty.elim silent).elim) le_rfl le_rfl))

namespace Spaced

theorem mono (h : Spaced ans cnt R t) (le : R ≤ R') : Spaced ans cnt R' t := fun _ _ Φ _ u hτ rel =>
  have le' : R * u ≤ R' * u := mul_le_mul_left (Nat.cast_le.2 le) u
  (h _ _ Φ _ u hτ (rel.mono le')).trans fun _ => add_le_add_left le' _

theorem of_top (h : Spaced ⊤ cnt R t) : Spaced ans cnt R t := fun _ E Φ τ u hτ rel =>
  h _ E Φ τ u hτ ⟨rel.good.mono fun _ _ _ => trivial, rel.cost, rel.gain⟩

/-- Few events in every execution. -/
theorem of_events (h : t.events (.on ans) ≤ R) : Spaced ans cnt R t := fun _ E Φ τ u hτ rel => by
  have scaled := wp_le_mul_events (t := t) (L := .on ans) (p' := u • 1) (c := u) le_rfl (by simp)
  refine (wp_le_map (φ := fun x : ℝ≥0∞ => x + Φ) (g := 0) (τ := u) (good_on ans (u • 1))
    (fun _ _ e m => add_le_add_left e _) (fun x m => (add_assoc ..).ge.trans (add_le_add_left (add_le_add_left hτ x) _))
    (fun q _ f g e m => ?_) fun _ _ m => (zero_add _).ge).trans fun m => add_le_add_left (scaled.trans ?_) _
  · refine (rel.good.le q f (fun _ => Φ) ((Laws.on ans).fn 0 q g) (fun a ha m => (e a ha m).trans
      (add_le_add_left (le_add_self.trans (Laws.le_fn_on ha)) _)) m).trans
      ((add_le_add_right (rel.cost q m) _).trans_eq ?_)
    simp [Laws.fn, add_assoc, add_left_comm]
  · exact (mul_le_mul_right h u).trans_eq (mul_comm ..)

theorem pure {a : α} : Spaced ans cnt R (.pure a) := of_events zero_le

theorem step {line} [Enc α] {a : α} : Spaced ans cnt R (Alg.step line a) := of_events zero_le

theorem ask {q} : Spaced ans cnt 1 (.ask q) := of_events ((events_ask ..).trans_eq Nat.cast_one.symm)

/-- The bounds of texts that follow one another add up (Step 1 (i)). -/
theorem bind {k : α → Alg S β} (h : Spaced ans cnt R t) (hk : ∀ a, t.Out ans a → Spaced ans cnt R' (k a)) :
    Spaced ans cnt (R + R') (t.bind k) := fun _ E Φ τ u hτ rel => by
  rw [Nat.cast_add, add_mul] at rel ⊢
  exact (wp_mono rel.good fun a o => hk a o _ E Φ τ u hτ (rel.mono le_add_self)).trans
    ((h _ E _ τ u hτ (rel.add le_self_add _)).trans fun m => (add_assoc ..).ge)

/-- What follows a counted call may cost `c` more. -/
theorem wp_le (h : Spaced ans cnt R t) (hτ : τ ≤ u) (rel : Releases ans cnt E Φ u (R * u + c)) {f : α → ω → ℝ≥0∞}
    (all : ∀ a, t.Out ans a → f a ≤ c + Φ) (none : ∀ a, t.Out (uncounted ans cnt) a → f a ≤ Φ) :
    t.wp E τ f ≤ (R * u : ℝ≥0∞) + Φ := fun m => by
  let Ψ (p : ω × Prop) := (⨆ _ : p.2, c) + Φ p.1
  refine (wp_le_flagged (cnt := cnt) (g := fun _ => Ψ) rel.good False (fun a o m => (all a o m).trans_eq (by simp [Ψ]))
    (fun _ a o m => (none a o m).trans_eq (by simp [Ψ])) m).trans ((h _ (flagged cnt E) Ψ τ u hτ
      ⟨⟨fun q _ _ x e p => rel.good.le q _ _ x (fun a ha m => e a ha (m, _)) p.1⟩, ?_, ?_⟩ (m, False)).trans_eq ?_)
  · rintro q ⟨m, b⟩
    by_cases hb : b
    · simp only [flagged, Ψ, hb, true_or, iSup_true, Payoff.add_apply]
      exact (rel.add le_rfl c).cost q m
    · by_cases counted : cnt q
      · simp only [flagged, Ψ, hb, counted, or_true, iSup_true, iSup_false, Payoff.add_apply, bot_eq_zero, zero_add]
        exact (rel.mono le_add_self).gain q counted m
      · simpa [flagged, Ψ, hb, counted] using rel.cost q m
  · rintro q counted ⟨m, b⟩
    refine le_trans ?_ ((rel.gain q counted m).trans (add_le_add_right le_add_self _))
    simp only [flagged, Ψ, counted, or_true, iSup_true, Payoff.add_apply, ← add_assoc]
    rfl
  · simp [Ψ]

variable {b : σ → Alg S (σ ⊕ α)} {s : σ} (I : σ → Prop) (h₀ : I s) (body : ∀ x, I x → Spaced ans cnt R (b x))

include h₀ body in
/-- A loop with a decreasing measure. -/
theorem loop_measure (m : σ → ℕ) (hI : ∀ x y, I x → (b x).Out ans (.inl y) → I y ∧ m y < m x) :
    Spaced ans cnt ((m s + 1) * (R + 1)) (.loop b s) := fun _ E Φ τ u hτ rel => by
  refine wp_loop_le_of_inv rel.good I (fun x => (((m x + 1) * (R + 1) : ℕ) * u : ℝ≥0∞) + Φ) h₀
    (fun x y hx o => (hI x y hx o).1) fun x hx w => ?_
  have round := body x hx _ E _ τ u hτ
    (rel.add (mul_le_mul_left (Nat.cast_le.2 (by nlinarith)) u) ((m x * (R + 1) : ℕ) * u))
  refine (add_le_add hτ ((wp_mono rel.good ?_ w).trans (round w))).trans_eq ?_
  · rintro (y | a) o w
    exacts [add_le_add_left (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_right _ (hI x y hx o).2)) u) _, le_add_self]
  · simp only [Payoff.add_apply]
    push_cast
    ring

include h₀ body in
/-- A loop that goes on only after a counted call has twice the bound of its body, and one round (Step 1 (ii)). -/
theorem loop (hI : ∀ x y, I x → (b x).Out ans (.inl y) → I y)
    (calls : ∀ x y, I x → ¬(b x).Out (uncounted ans cnt) (.inl y)) : Spaced ans cnt (2 * R + 1) (.loop b s) :=
  fun _ E Φ τ u hτ rel => by
  have e : ((2 * R + 1 : ℕ) : ℝ≥0∞) * u = R * u + (u + R * u) := by push_cast; ring
  refine (wp_loop_le_of_inv rel.good I (fun _ => (u + R * u : ℝ≥0∞) + Φ) h₀ hI fun x hx w => ?_).trans
    fun w => add_le_add_left (e ▸ le_add_self) _
  refine (add_le_add hτ ((body x hx).wp_le hτ (e ▸ rel) ?_ ?_ w)).trans_eq (add_assoc ..).symm
  · rintro (y | a) -
    exacts [le_rfl, fun _ => le_add_self]
  · rintro (y | a) o
    exacts [(calls x y hx o).elim, le_rfl]

/-- The calls are answered by texts, which make a counted call if the call is counted. -/
theorem subst {h : ∀ q : S.Query, Alg S' (S.Answer q)} (ht : Spaced ans cnt R t)
    (sure : ∀ q, t.Asked ans q → (h q).Sure ans' (ans q)) (hh : ∀ q, t.Asked ans q → Spaced ans' cnt' R' (h q))
    (calls : ∀ q, t.Asked ans q → cnt q → ∀ a, ¬(h q).Out (uncounted ans' cnt') a) :
    Spaced ans' cnt' (R * (R' + 1) + R') (t.subst h) := fun _ E Φ τ u hτ rel => by
  have e : ((R * (R' + 1) + R' : ℕ) : ℝ≥0∞) * u = R' * u + R * (u + R' * u) := by push_cast; ring
  let E' : FnT S _ := fun q f w => ⨆ _ : t.Asked ans q, (h q).wp E τ f w
  have le q (o : t.Asked ans q) f w : (h q).wp E τ f w ≤ E' q f w := le_iSup_of_le o le_rfl
  have good : E'.Good ans := ⟨fun q f g c hfg w => iSup_le fun o =>
    (wp_le_add rel.good (fun a out => hfg a (sure q o a out)) w).trans (add_le_add_right (le q o g w) c)⟩
  have paid q (o : t.Asked ans q) {f} (all) (none) w : (h q).wp E τ f w ≤ u + R' * u + Φ w :=
    ((hh q o).wp_le hτ (e ▸ rel) all none w).trans (add_le_add_left le_add_self _)
  rw [wp_subst]
  refine (wp_mono_fn good le_rfl le).trans
    ((ht _ E' Φ τ (u + R' * u) (hτ.trans le_self_add) ⟨good, fun q w => iSup_le fun o => ?_,
      fun q counted w => iSup_le fun o => ?_⟩).trans fun w => add_le_add_left (e ▸ le_add_self) _)
  · exact paid q o (fun _ _ _ => le_add_self) (fun _ _ => le_rfl) w
  · exact paid q o (fun _ _ => le_rfl) (fun a out => (calls q o counted a out).elim) w

/-- A loop that goes on at most `N` times has at most `N + 1` rounds (Step 1 (i)). -/
theorem loop_of_chains {N : ℕ} (body : ∀ x, Spaced ans cnt R (b x))
    (short : ∀ n (c : ℕ → σ), c 0 = s → (∀ i < n, (b (c i)).Out ans (.inl (c (i + 1)))) → n ≤ N) :
    Spaced ans cnt ((N + 1) * (R + 1)) (.loop b s) := by
  obtain ⟨I, m, start, ⟨c, first, chain⟩, less⟩ :=
    exists_measure_of_chains (r := fun x y => (b x).Out ans (.inl y)) short
  exact (loop_measure I start (fun x _ => body x) m less).mono (by gcongr; exact short _ c first chain)

theorem bind_pure {f : α → β} (h : Spaced ans cnt R t) : Spaced ans cnt R (t.bind fun a => .pure (f a)) :=
  h.bind (R' := 0) fun _ _ => pure

theorem step_bind {line} [Enc α] {a : α} {k : α → Alg S β} (h : Spaced ans cnt R (k a)) :
    Spaced ans cnt R ((Alg.step line a).bind k) := h

theorem tick : Spaced ans cnt 1 Alg.tick := of_events (wp_tick_le.trans_eq (by simp))

/-- A loop over a list (Step 1 (i)). -/
theorem forEach {γ : Type} {l : List γ} {f : γ → σ → Alg S σ} (h : ∀ x ∈ l, ∀ s, Spaced ans cnt R (f x s)) :
    Spaced ans cnt ((l.length + 1) * (R + 1)) (Alg.forEach l s f) := by
  refine loop_measure (s := (l, s)) (fun p => p.1 ⊆ l) (List.Subset.refl l) ?_ (·.1.length) ?_
  · rintro ⟨_ | ⟨x, u⟩, s⟩ sub
    exacts [pure, (h x (sub List.mem_cons_self) s).bind_pure]
  · rintro ⟨_ | ⟨x, u⟩, s⟩ y sub o
    · cases o
    · obtain ⟨_, -, ⟨⟩⟩ := o
      exact ⟨List.Subset.trans (List.subset_cons_self ..) sub, Nat.lt_succ_self _⟩

/-- A text that fails only after a counted call is repeated (Step 1 (ii)). -/
theorem retry {t : Alg S (Option α)} (h : Spaced ans cnt R t) (calls : ¬t.Out (uncounted ans cnt) none) :
    Spaced ans cnt (2 * R + 1) (Alg.retry t) :=
  loop ⊤ trivial (fun _ _ => h.bind_pure) (fun _ _ _ _ => trivial) (by rintro _ _ - ⟨_ | _, o, ⟨⟩⟩; exact calls o)

theorem inl {ans : AllowedAnswers (S ⊞ S')} {cnt : (S ⊞ S').Query → Prop}
    (h : Spaced (fun q => ans (.inl q)) (fun q => cnt (.inl q)) R t) : Spaced ans cnt R t.inl := fun _ E Φ τ u hτ rel =>
  (wp_inl E).trans_le (h _ _ Φ τ u hτ ⟨⟨fun q => rel.good.le (.inl q)⟩, fun _ => rel.cost _, fun _ => rel.gain _⟩)

/-- The calls of the second kind, which are not counted, are answered by texts (Step 1 (iii)); the bound is at most
`(2 R + 1) (1 + R')`. -/
theorem answer {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (ht : Spaced (ans.add ans') (Sum.elim cnt ⊥) R t)
    (sure : ∀ q, t.Asked (ans.add ans') (.inr q) → (h q).Sure ans (ans' q))
    (hh : ∀ q, t.Asked (ans.add ans') (.inr q) → Spaced ans cnt R' (h q)) :
    Spaced ans cnt (R * (R' + 2) + (R' + 1)) (t.answer h) := by
  refine ht.subst (sure_answer sure) ?_ ?_
  · rintro (q | q) o
    exacts [ask.mono (Nat.le_add_left ..), (tick.bind fun _ _ => hh q o).mono (Nat.add_comm ..).le]
  · rintro (q | q) - counted a o
    exacts [o.2 counted, counted]

end Spaced

attribute [irreducible] Spaced

end QL.Alg
