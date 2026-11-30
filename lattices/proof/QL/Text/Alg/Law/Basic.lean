/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Basic
public import QL.Prob.Pmf.Uniform
public import QL.Text.Alg.Law.Ends

/-! # The law of the output of an algorithm

`Law E t μ`: the output has the law `μ` if `E` values the calls. With oracles whose answers have laws in `L`:
`t.Dist L μ`, the case `E = L.fn 0`; `Below t L μ`, the output may have the law `μ`. -/

public section

open scoped ENNReal

namespace QL

variable {S S' : Interface} {α β σ : Type}

namespace Alg

/-- The bound for every function of the output of `t` is its mean under `μ`. If every query has one law for its answer,
this says that `t` terminates with probability one and its output has the distribution `μ`. -/
@[expose] def Law (E : Fn S) (t : Alg S α) (μ : PMF α) : Prop := ∀ f, t.wp E 0 f = ∑' a, μ a * f a

/-- The case of oracles whose answers have laws in `L`. -/
abbrev Dist (L : Laws S) (t : Alg S α) (μ : PMF α) : Prop := Law (L.fn 0) t μ

/-- The law `μ` is possible for the output of `t`. -/
@[expose] def Below (t : Alg S α) (L : Laws S) (μ : PMF α) : Prop := ∀ f, ∑' a, μ a * f a ≤ t.wp (L.fn 0) 0 f

variable {L : Laws S} {L' : Laws S'} {ans : AllowedAnswers S} {t t' : Alg S α} {μ ν : PMF α} {M M' : Set (PMF α)}
  {P : α → Prop} {p : ℝ}

/-! ## Possible laws -/

namespace Below

theorem le_prob (h : Below t L μ) (P : α → Prop) : μ.toOuterMeasure {a | P a} ≤ t.prob L P := by
  classical
  rw [← PMF.ofReal_pr, ← PMF.tsum_mul_ite]
  exact h _

theorem pr_le (h : Below t L μ) (hp : 0 ≤ p) (hP : t.prob L P ≤ .ofReal p) : μ.prob {o | P o} ≤ p :=
  ENNReal.toReal_le_of_le_ofReal hp ((h.le_prob P).trans hP)

theorem le_pr (h : Below t L μ) (hp : p ≤ 1) (hP : (t.prob L fun a => ¬P a) ≤ .ofReal (1 - p)) :
    p ≤ μ.prob {o | P o} := by
  have fail := h.pr_le (by linarith) hP
  have compl : μ.prob {a | ¬P a} = 1 - μ.prob {o | P o} := μ.pr_compl {a | P a}
  linarith

theorem out (h : Below t L μ) {a : α} (ha : μ a ≠ 0) : t.Out L.ans a := by
  by_contra never
  have zero := (h.le_prob (· = a)).trans (prob_eq_zero fun b ob (e : b = a) => never (e ▸ ob)).le
  exact ha (by simpa [PMF.toOuterMeasure_apply_singleton] using zero)

theorem sure (h : Below t L μ) (hP : t.Sure L.ans P) : μ.prob {o | P o} = 1 :=
  le_antisymm (μ.pr_le_one _) (h.le_pr le_rfl (by simp [prob_eq_zero (P := fun a => ¬P a) (by simpa using hP)]))

theorem of_wp_le {t' : Alg S' α} (h : Below t L μ) (e : ∀ f, t.wp (L.fn 0) 0 f ≤ t'.wp (L'.fn 0) 0 f) :
    Below t' L' μ := fun f => (h f).trans (e f)

/-- If the text is no worse than a sample from `ν`, no other law is possible. -/
theorem eq (h : Below t L μ) (hν : ∀ f, t.wp (L.fn 0) 0 f ≤ ∑' a, ν a * f a) : μ = ν := by
  classical
  refine (PMF.eq_of_le fun a => ?_).symm
  simpa using (h fun b => if b = a then 1 else 0).trans (hν _)

theorem eq_of_dist (h : Below t L μ) (h' : t.Dist L ν) : μ = ν := h.eq fun f => (h' f).le

theorem eq_pure {a : α} (h : Below t L μ) (h' : t.Sure L.ans (· = a)) : μ = .pure a :=
  h.eq fun f => (wp_le_const fun b o => (congrArg f (h' b o)).le).trans_eq (PMF.tsum_pure_mul a f).symm

theorem pure (a : α) : Below (.pure a : Alg S α) L (.pure a) := fun f => (PMF.tsum_pure_mul a f).le

theorem ask {q : S.Query} {μ} (h : μ ∈ L q) : Below (.ask q) L μ := fun _ => le_add_self.trans (Laws.le_fn h)

theorem bind {k : α → Alg S β} {κ : α → PMF β} (h : Below t L μ) (hk : ∀ a, μ a ≠ 0 → Below (k a) L (κ a)) :
    Below (t.bind k) L (μ.bind κ) := fun f =>
  (PMF.tsum_bind_mul ..).trans_le ((PMF.tsum_mul_mono fun a ha => hk a ha f).trans (h _))

end Below

/-! ## The law -/

namespace Law

section
variable {E : Fn S}

theorem wp_eq (h : Law E t μ) : t.wp E 0 = μ.lex := funext h

theorem congr (h : Law E t μ) (e : μ = ν) : Law E t ν := e ▸ h

theorem pr (h : Law E t μ) (P : α → Prop) : pr E t P = .ofReal (μ.prob {a | P a}) :=
  open Classical in (h _).trans (μ.tsum_mul_ite P)

theorem ends (h : Law E t μ) : Ends E t := (h _).ge.trans' (by simp)

theorem pure (a : α) : Law E (.pure a) (.pure a) := fun f => (PMF.tsum_pure_mul a f).symm

theorem note {v} : Law E (.note v) (.pure ()) := pure (E := E) ()

theorem step [Enc α] {l} (a : α) : Law E (.step l a) (.pure a) := pure (E := E) a

theorem bind {k : α → Alg S β} {κ : α → PMF β} (h : Law E t μ) (hk : ∀ a ∈ μ.support, Law E (k a) (κ a)) :
    Law E (t.bind k) (μ.bind κ) := fun f => by
  rw [wp_bind, h, PMF.tsum_bind_mul]
  exact PMF.tsum_mul_congr fun a ha => hk a ha f

theorem map (h : Law E t μ) (g : α → β) : Law E (t.bind fun a => .pure (g a)) (μ.map g) := h.bind fun a _ => pure (g a)

theorem map_step [Enc β] {l} (h : Law E t μ) (g : α → β) : Law E (t.bind fun a => .step l (g a)) (μ.map g) := h.map g

theorem step_bind [Enc α] {l a} {k : α → Alg S β} {μ} (h : Law E (k a) μ) : Law E ((Alg.step l a).bind k) μ := h

theorem ite {c : Prop} [Decidable c] (h : c → Law E t μ) (h' : ¬c → Law E t' ν) :
    Law E (if c then t else t') (if c then μ else ν) := by
  split <;> simp_all

/-- A discrete choice that is made last may be made first. -/
theorem _root_.QL.Alg.Upper.wp_swap (hE : Upper E ans) {u : Alg S β} (h : Law E t μ) (g : β → α → ℝ≥0∞) :
    u.wp E 0 (fun b => t.wp E 0 (g b)) ≤ t.wp E 0 fun a => u.wp E 0 (g · a) := by
  simp only [h.wp_eq]
  exact hE.wp_tsum μ _

end

/-- The calls are answered by algorithms. -/
theorem subst {E : Fn S'} {O : ∀ q, PMF (S.Answer q)} {r : ∀ q : S.Query, Alg S' (S.Answer q)} (h : t.Dist (.one O) μ)
    (hr : ∀ q, t.Asked (Laws.one O).ans q → Law E (r q) (O q)) : Law E (t.subst r) μ := by
  intro f
  rw [wp_subst, ← h]
  exact wp_congr_fn (Laws.good _ _)
    (fun q o => funext fun g => (hr q o g).trans (Laws.fn_one.trans (zero_add _)).symm) f

theorem below (h : t.Dist L μ) : Below t L μ := fun f => (h f).ge

theorem le_pr_of_prob (law : t.Dist L μ) {Q : α → Prop} {n : ℕ} (fails : (t.prob L fun y => ¬Q y) ≤ 2⁻¹ ^ n) :
    1 - 2⁻¹ ^ n ≤ μ.prob {y | Q y} :=
  law.below.le_pr (by simp) (fails.trans_eq (by simp [ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow]))

theorem unique (h : t.Dist L μ) (h' : t.Dist L ν) : μ = ν := h.below.eq_of_dist h'

theorem prob (h : t.Dist L μ) (P : α → Prop) : t.prob L P = .ofReal (μ.prob {a | P a}) := h.pr P

theorem out (h : t.Dist L μ) {a} (ha : a ∈ μ.support) : t.Out L.ans a := h.below.out ha

theorem ask {q : S.Query} {μ : PMF (S.Answer q)} (h : L q = {μ}) : (Alg.ask q).Dist L μ := fun f => by simp [Laws.fn, h]

theorem inl (h : t.Dist L μ) : t.inl.Dist (L.add L') μ := fun f => (wp_inl _).trans (h f)

theorem inr (h : t.Dist L μ) : t.inr.Dist (L'.add L) μ := fun f => (wp_inr _).trans (h f)

/-- One round, then the rest of the loop. -/
theorem round {b : σ → Alg S (σ ⊕ α)} {s} (h : ((b s).bind (Sum.elim (Alg.loop b) .pure)).Dist L μ) :
    (Alg.loop b s).Dist L μ := fun f => (wp_round (L.good 0)).trans ((zero_add _).trans (h f))

theorem unroll {b : σ → Alg S (σ ⊕ α)} {s : σ} {κ : PMF (σ ⊕ α)} {X : σ → PMF α} (hb : (b s).Dist L κ)
    (hX : ∀ s', .inl s' ∈ κ.support → (Alg.loop b s').Dist L (X s')) :
    (Alg.loop b s).Dist L (κ.bind (Sum.elim X .pure)) :=
  round (hb.bind fun | .inl s', hy => hX s' hy | .inr a, _ => pure a)

/-- A loop that ends after at most `m s + 1` rounds. -/
theorem loop {b : σ → Alg S (σ ⊕ α)} {κ : σ → PMF (σ ⊕ α)} {X : σ → PMF α} (I : σ → Prop) (m : σ → ℕ) {s : σ} (h₀ : I s)
    (hb : ∀ s, I s → (b s).Dist L (κ s)) (hI : ∀ s s', I s → .inl s' ∈ (κ s).support → I s' ∧ m s' < m s)
    (hX : ∀ s, I s → X s = (κ s).bind (Sum.elim X .pure)) : (Alg.loop b s).Dist L (X s) := by
  induction hn : m s using Nat.strong_induction_on generalizing s with | _ n ih
  rw [hX s h₀]
  exact (hb s h₀).unroll fun s' hy => ih _ (hn ▸ (hI s s' h₀ hy).2) (hI s s' h₀ hy).1 rfl

theorem forEach {l : List β} {s : σ} {k : β → σ → Alg S σ} {κ : β → σ → PMF σ}
    (h : ∀ x ∈ l, ∀ s, (k x s).Dist L (κ x s)) :
    (Alg.forEach l s k).Dist L (l.foldlM (fun s x => κ x s) s) := by
  intro f
  induction l generalizing s with
  | nil => rw [wp_forEach_nil (L.good 0), zero_add, PMF.foldlM_nil, PMF.tsum_pure_mul]
  | cons x l ih =>
    simp only [wp_forEach_cons (L.good 0), zero_add, h x List.mem_cons_self _ _, PMF.foldlM_cons, PMF.tsum_bind_mul,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

end Law

/-- Probabilities when the calls are answered by algorithms with known distributions. -/
theorem prob_subst_dist {O : ∀ q, PMF (S.Answer q)} {r : ∀ q : S.Query, Alg S' (S.Answer q)}
    (hr : ∀ q, t.Asked (Laws.one O).ans q → (r q).Dist L' (O q)) (P) : (t.subst r).prob L' P ≤ t.prob (.one O) P :=
  prob_subst_le fun q o f => (hr q o f).trans_le (le_add_self.trans Laws.fn_one.ge)

/-- A call of a stateless oracle whose answer is read by `out`. -/
theorem wp_ask_map {O : ∀ q, PMF (S.Answer q)} (q : S.Query) (out : S.Answer q → α) (p τ) (f : α → ℝ≥0∞) :
    ((Alg.ask q).bind fun a => .pure (out a)).wp ((Laws.one O).fn p) τ f = p q + ∑' y, (O q).map out y * f y := by
  rw [PMF.tsum_map_mul]
  exact Laws.fn_one

end Alg

end QL
