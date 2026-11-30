/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Lower

/-! # Probabilities of failure: they add along a text and multiply along repetitions -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α β σ : Type}

/-- The bound for the probability that `t` returns an output with the property `P`, if `E` values the calls. -/
noncomputable abbrev pr (E : Fn S) (t : Alg S α) (P : α → Prop) : ℝ≥0∞ := Expect.pr (t.wp E 0) P

/-- The case of oracles whose answers have laws in `L`. -/
noncomputable abbrev prob (L : Laws S) (t : Alg S α) (P : α → Prop) : ℝ≥0∞ := pr (L.fn 0) t P

open Classical in
theorem pr_def (E : Fn S) (t : Alg S α) (P : α → Prop) : pr E t P = t.wp E 0 fun a => if P a then 1 else 0 := rfl

open Classical in
theorem prob_def (L : Laws S) (t : Alg S α) (P : α → Prop) :
    t.prob L P = t.wp (L.fn 0) 0 fun a => if P a then 1 else 0 := rfl

variable {ans : AllowedAnswers S} {E : Fn S} {r r' : ℝ≥0∞} {t : Alg S α} {k : α → Alg S β} {b : σ → Alg S (σ ⊕ α)}
  {s : σ} {L : Laws S} {P Q : α → Prop} {R : β → Prop}

/-! ## One algorithm -/

section
variable [hE : Upper E ans]
include hE

/-- A function that is at most `x + y` on `P` and at most `y` elsewhere. -/
theorem wp_le_prob {f : α → ℝ≥0∞} {x y : ℝ≥0∞} (hx : ∀ a, t.Out ans a → P a → f a ≤ x + y)
    (hy : ∀ a, t.Out ans a → ¬P a → f a ≤ y) : t.wp E 0 f ≤ pr E t P * x + y := by
  rw [add_comm, mul_comm]
  refine (wp_le_add hE.good fun a o => ?_).trans (add_le_add_right (hE.wp_mul x _) y)
  by_cases h : P a <;> simp [h, add_comm y, hx a o, hy a o]

theorem prob_le_one : pr E t P ≤ 1 := wp_le_const fun a _ => by split <;> simp

theorem prob_mono (h : ∀ a, t.Out ans a → P a → Q a) : pr E t P ≤ pr E t Q := wp_mono hE.good fun a o => by
  split <;> simp_all

theorem prob_eq_zero (h : t.Sure ans fun a => ¬P a) : pr E t P = 0 :=
  nonpos_iff_eq_zero.1 (wp_le_const fun a o => by simp [h a o])

/-- Markov's inequality. -/
theorem prob_le_div {f : α → ℝ≥0∞} {c : ℕ} (hc : 1 ≤ c) (h : ∀ a, t.Out ans a → P a → c ≤ f a) :
    pr E t P ≤ t.wp E 0 f / c := by
  rw [ENNReal.div_eq_inv_mul]
  refine le_trans (wp_mono hE.good fun a o => ?_) (hE.wp_mul _ f)
  split
  · exact (ENNReal.inv_mul_cancel (by simpa using Nat.ne_of_gt hc) (by simp)).ge.trans (mul_le_mul_right (h a o ‹_›) _)
  · exact zero_le

/-- A count that exceeds twice the bound for its mean does so with probability at most `1/2`. -/
theorem prob_le_half {count : α → ℝ≥0∞} {M T : ℕ} (mean : t.wp E 0 count ≤ M) (twice : 2 * M ≤ T)
    (h : ∀ a, t.Out ans a → P a → T + 1 ≤ count a) : pr E t P ≤ 1 / 2 := by
  refine (prob_le_div (c := T + 1) T.succ_pos (by exact_mod_cast h)).trans (ENNReal.div_le_of_le_mul (mean.trans ?_))
  rw [mul_comm, mul_one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast (by omega : M * 2 ≤ T + 1)

/-- The union bound. -/
theorem prob_or_le : (pr E t fun a => P a ∨ Q a) ≤ pr E t P + pr E t Q := by
  refine le_trans (wp_mono hE.good fun a _ => ?_) (hE.wp_add _ _)
  by_cases P a <;> by_cases Q a <;> simp [*]

end

theorem prob_mono_laws {L' : Laws S} (h : ∀ q, L q ⊆ L' q) : t.prob L P ≤ t.prob L' P := wp_mono_laws h le_rfl le_rfl

open Classical in
@[simp] theorem prob_pure (a : α) : (pure a : Alg S α).prob L P = if P a then 1 else 0 := rfl

theorem prob_step_bind [Enc α] {line} {a : α} : ((Alg.step line a).bind k).prob L R = (k a).prob L R := rfl

theorem prob_bind_step [Enc β] {line} (g : α → β) :
    (t.bind fun a => .step line (g a)).prob L R = t.prob L fun a => R (g a) := rfl

theorem prob_bind_step_pure {γ : Type} [Enc γ] {line} {f : α → γ} {g : γ → β} :
    (t.bind fun x => (Alg.step line (f x)).bind fun a => .pure (g a)).prob L R = t.prob L fun x => R (g (f x)) := rfl

theorem prob_ask_le {q : S.Query} {P : S.Answer q → Prop} {r : ℝ} (h : ∀ μ ∈ L q, μ.prob {a | P a} ≤ r) :
    (ask q).prob L P ≤ .ofReal r := by
  simpa [prob_def] using Laws.fn_le_of_pr (p := 0) (x := 1) (y := 0) h (by simp +contextual) (by simp +contextual)

open Classical in
theorem pr_whether {line} {c : Prop} {t' : Alg S α} : pr E (whether line c t t') P = pr E (if c then t else t') P :=
  wp_whether

/-! ## One step after another -/

theorem prob_bind : (bind t k).prob L R = t.wp (L.fn 0) 0 fun a => (k a).prob L R := rfl

@[simp] theorem prob_bind_pure (g : α → β) : (bind t fun a => pure (g a)).prob L R = t.prob L fun a => R (g a) := rfl

variable [hE : Upper E ans]
include hE

theorem prob_bind_le_of_forall (h : ∀ a, t.Out ans a → pr E (k a) R ≤ r) : pr E (t.bind k) R ≤ r :=
  wp_le_const (t := t) h

/-- The first step fails with probability at most `r`; if it does not, the second fails with probability at most
`r'`. -/
theorem prob_bind_le (h : pr E t P ≤ r) (h' : ∀ a, t.Out ans a → ¬P a → pr E (k a) R ≤ r') :
    pr E (t.bind k) R ≤ r + r' :=
  (wp_le_prob (x := 1) (fun _ _ _ => prob_le_one.trans le_self_add) h').trans (by rw [mul_one]; gcongr)

/-- Both steps must fail. -/
theorem prob_bind_le_mul (h : pr E t P ≤ r) (h' : ∀ a, t.Out ans a → P a → pr E (k a) R ≤ r')
    (h₀ : ∀ a, t.Out ans a → ¬P a → Sure ans (k a) fun y => ¬R y) : pr E (bind t k) R ≤ r * r' :=
  (wp_le_prob (x := r') (y := 0) (by simpa using h') fun a o n => (prob_eq_zero (h₀ a o n)).le).trans
    (by rw [add_zero]; gcongr)

/-! ## Loops -/

/-- From a state in `I`, a round fails with probability at most `r` to return an output in `P` or a state in `I` with a
smaller `μ`. -/
theorem prob_loop_le (I : σ → Prop) (μ : σ → ℕ) (h₀ : I s)
    (h : ∀ s, I s → (pr E (b s) fun y => ¬Sum.elim (fun s' => I s' ∧ μ s' < μ s) P y) ≤ r) :
    (pr E (loop b s) fun a => ¬P a) ≤ (μ s + 1) * r := by
  induction hn : μ s using Nat.strong_induction_on generalizing s with | _ n ih
  rw [pr_def, wp_loop_eq hE.good, zero_add, add_mul, one_mul, add_comm, ← mul_one r]
  refine (wp_le_prob (x := 1) (y := n * r) ?_ ?_).trans (by gcongr; exacts [h s h₀, (mul_one _).ge])
  · rintro (s' | a) _ _
    exacts [prob_le_one.trans le_self_add, by simp only [Sum.elim_inr]; split <;> simp]
  · rintro (s' | a) _ h' <;> rw [not_not] at h'
    · exact (ih _ (hn ▸ h'.2) h'.1 rfl).trans (by gcongr; exact_mod_cast hn ▸ h'.2)
    · simp [show P a from h']

variable {l : List β}

/-- The probabilities that a round breaks the invariant add up. -/
theorem prob_forEachUntil_le {k : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (r : β → ℝ≥0∞) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → (pr E (k x s) fun y => ¬Sum.elim (I (u ++ [x])) P y) ≤ r x) :
    (pr E (forEachUntil l s k) fun y => ¬Sum.elim (I l) P y) ≤ (l.map r).sum := by
  suffices ∀ v u s, l = u ++ v → I u s →
    (pr E (forEachUntil v s k) fun y => ¬Sum.elim (I l) P y) ≤ (v.map r).sum from this l [] s rfl h₀
  intro v
  induction v with
  | nil => intro u s e hs; simp_all [pr_def, wp_forEachUntil_nil hE.good]
  | cons x v ih =>
    intro u s e hs
    rw [pr_def, wp_forEachUntil_cons hE.good, zero_add, List.map_cons, List.sum_cons, ← mul_one (r x)]
    refine (wp_le_prob (x := 1) ?_ ?_).trans (by gcongr; exact h u x v s e hs)
    · rintro (s' | a) _ _
      exacts [prob_le_one.trans le_self_add, by by_cases P a <;> simp [*]]
    · rintro (s' | a) _ h' <;> rw [not_not] at h'
      exacts [ih _ _ (by simp [e]) h', by simp [show P a from h']]

@[inherit_doc prob_forEachUntil_le]
theorem prob_forEach_le {k : β → σ → Alg S σ} (I : List β → σ → Prop) (r : β → ℝ≥0∞) (h₀ : I [] s)
    (h : ∀ u x v s, l = u ++ x :: v → I u s → (pr E (k x s) fun y => ¬I (u ++ [x]) y) ≤ r x) :
    (pr E (forEach l s k) fun y => ¬I l y) ≤ (l.map r).sum := by
  refine le_trans (le_of_eq ?_) (prob_forEachUntil_le (P := I l) I r h₀
    (k := fun y s => (k y s).bind fun s => pure (.inl s)) h)
  exact (wp_forEach_eq hE.good ..).trans (congrArg _ (funext fun | .inl _ => rfl | .inr _ => rfl))

/-- Every round fails to stop the loop with probability at most `r`. -/
theorem prob_forEachUntil_le_pow {k : β → σ → Alg S (σ ⊕ α)} (I : List β → σ → Prop) (h₀ : I [] s)
    (hI : ∀ u x v s s', l = u ++ x :: v → I u s → (k x s).Out ans (.inl s') → I (u ++ [x]) s')
    (h : ∀ u x v s, l = u ++ x :: v → I u s → pr E (k x s) (·.isLeft) ≤ r) :
    pr E (forEachUntil l s k) (·.isLeft) ≤ r ^ l.length := by
  refine wp_forEachUntil_le_potential hE.good I (fun v _ => r ^ v.length) h₀ hI (by simp) fun u x v s e hs => ?_
  rw [zero_add, List.length_cons, pow_succ', ← add_zero (r * _)]
  refine (wp_le_prob ?_ ?_).trans (by gcongr; exact h u x v s e hs) <;> rintro (_ | _) <;> simp

/-- Every round leaves the state in `B` with probability at most `r`, and no round leads back into `B`. -/
theorem prob_forEach_le_pow {k : β → σ → Alg S σ} (I : List β → σ → Prop) (B : σ → Prop) (h₀ : I [] s)
    (hI : ∀ u x v s, l = u ++ x :: v → I u s → Sure ans (k x s) fun s' => I (u ++ [x]) s' ∧ (B s' → B s))
    (h : ∀ u x v s, l = u ++ x :: v → I u s → B s → pr E (k x s) B ≤ r) :
    pr E (forEach l s k) B ≤ r ^ l.length := by
  refine (wp_forEach_eq hE.good ..).trans_le ((wp_forEachUntil_le_potential hE.good I
    (fun v s => ⨆ _ : B s, r ^ v.length) h₀ ?_ (fun s => by by_cases B s <;> simp [*]) fun u x v s e hs => ?_).trans
      (iSup_le fun _ => le_rfl))
  · rintro u x v s _ e hs ⟨_, o, ⟨⟩⟩
    exact (hI u x v s e hs _ o).1
  rw [zero_add, wp_bind]
  by_cases hB : B s
  · rw [iSup_pos hB, List.length_cons, pow_succ', ← add_zero (r * _)]
    exact (wp_le_prob (P := B) (x := r ^ v.length) (y := 0) (fun _ _ _ => by simp) fun _ _ h' => by simp [h']).trans
      (by gcongr; exact h u x v s e hs hB)
  · exact wp_le_const fun s' o => by simp [mt (hI u x v s e hs s' o).2 hB]

omit hE

/-! ## Further oracles -/

@[simp] theorem prob_inl {L' : Laws S'} : t.inl.prob (L.add L') P = t.prob L P := wp_inl ..
@[simp] theorem prob_inr {L' : Laws S'} : t.inr.prob (L'.add L) P = t.prob L P := wp_inr ..

variable {L' : Laws S'} {h : ∀ q : S.Query, Alg S' (S.Answer q)}
  (hh : ∀ q, t.Asked L.ans q → ∀ f, (h q).wp (L'.fn 0) 0 f ≤ L.fn 0 q f)
include hh

/-- The calls are replaced by algorithms whose outputs are distributed as `L` allows. -/
theorem wp_subst_le_fn (f) : (t.subst h).wp (L'.fn 0) 0 f ≤ t.wp (L.fn 0) 0 f :=
  (wp_subst ..).le.trans (wp_mono_fn (L.good 0) le_rfl hh)

theorem prob_subst_le : (t.subst h).prob L' P ≤ t.prob L P := wp_subst_le_fn hh _

end QL.Alg
