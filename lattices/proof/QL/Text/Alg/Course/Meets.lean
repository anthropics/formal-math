/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Union
public import QL.Text.Alg.Loops.Counter
public import QL.Text.Alg.Loops.Close
public import QL.Text.Alg.Loops.Intervals
public import QL.Text.Alg.Course.Plain
public import QL.Text.Alg.Course.Counted
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Sub.Prod
import QL.Text.Alg.Law.Weights
import QL.Text.Alg.Law.Logged

/-! # Outputs, queries, calls and rounds of a text, in one judgment -/

public section

open scoped ENNReal

namespace QL.Alg

/-- With answers in `ans`, the outputs of `t` satisfy `P`, its queries satisfy `ok`, and there are at most `c` calls and
`e` rounds of loops. More generally the call `q` counts as `p q` calls and `p' q` rounds. -/
@[expose] def Meets {S : Interface} {α : Type} (ans : AllowedAnswers S) (ok : S.Query → Prop) (t : Alg S α) (c e : ℕ)
    (P : α → Prop) (p : S.Query → ℕ := 1) (p' : S.Query → ℕ := 0) : Prop :=
  Spends ans ok (.on ans) (fun q => (p q, p' q)) (0, 1) t (c, e) P

variable {S S' : Interface} {α β σ ι : Type} {ans : AllowedAnswers S} {ok : S.Query → Prop} {t : Alg S α}
  {k : α → Alg S β} {c e c' e' : ℕ} {P P' : α → Prop} {R : β → Prop} {p p' : S.Query → ℕ}

theorem spends_pair :
    Spends ans ok (.on ans) (fun q => (p q, p' q)) (0, 1) t (c, e) P ↔ Meets ans ok t c e P p p' := .rfl

theorem natCast_pair (n : ℕ) : (n : ℕ × ℕ) = (n, n) := rfl

attribute [counted] Spends.mono Spends.imp Spends.le Spends.and Spends.pure Spends.step
  Spends.step_bind Spends.pure_bind Spends.assoc Spends.bind Spends.map Spends.ite Spends.whether
  Spends.loop_measure Spends.forEachUntil Spends.forEach Spends.mapA Spends.collect Spends.tab
  Spends.tries

namespace Meets

theorem toAbides (h : Meets ans ok t c e P p p') : Abides ans ok t P := Spends.toAbides h

theorem sure (h : Meets ans ok t c e P p p') : Sure ans t P := h.toAbides.sure

theorem asks (h : Meets ans ok t c e P p p') : Asks ans t ok := h.toAbides.asks

theorem calls (h : Meets ans ok t c e P p p') : Costs ans ok p 0 t c P := Spends.along h (.fst ℕ ℕ)

theorem rounds (h : Meets ans ok t c e P p p') : Costs ans ok p' 1 t e P := Spends.along h (.snd ℕ ℕ)

/-- A pair of counts is read as its first or as its second member. -/
theorem of_costs (calls : Costs ans ok p 0 t c P) (rounds : Costs ans ok p' 1 t e P) : Meets ans ok t c e P p p' := by
  refine ⟨calls.toAbides, @fun _ ι => ?_⟩
  have split (x y : ℕ) : ι (x, y) = x * ι (1, 0) + y * ι (0, 1) := by
    rw [← map_natCast ι, ← map_natCast ι, ← map_mul, ← map_mul, ← map_add]
    simp [natCast_pair]
  have one : ι (1, 0) + ι (0, 1) = 1 := (map_add ..).symm.trans (map_one ι)
  obtain none | none := mul_eq_zero.1 ((map_mul ι (1, 0) (0, 1)).symm.trans (map_zero ι)) <;> rw [none] at split one
  · rw [zero_add] at one
    rw [one] at split
    simpa [split] using rounds.cost
  · rw [add_zero] at one
    rw [one] at split
    simpa [split] using calls.cost

/-- Fewer answers. -/
theorem anti {ans' : AllowedAnswers S} (h : Meets ans ok t c e P p p') (le : ∀ q a, ans' q a → ans q a) :
    Meets ans' ok t c e P p p' := Spends.of_worst h le

theorem of_top (h : Meets ⊤ ok t c e P p p') : Meets ans ok t c e P p p' := h.anti fun _ _ _ => trivial

theorem query {q : S.Query} (hq : ok q) (hc : p q ≤ c := by exact le_rfl) (he : p' q ≤ e := by exact le_rfl) :
    Meets ans ok (.ask q) c e (ans q) p p' := (Spends.call hq).le (Prod.mk_le_mk.2 ⟨hc, he⟩)

theorem call {q : S.Query} (hq : ok q) : Meets ans ok (.ask q) 1 0 (ans q) := query hq

/-- A text and a last line. -/
theorem bind_step [Enc α] {line} {t : Alg S β} {f : β → α} (h : Meets ans ok t c e R p p')
    (h' : ∀ b, R b → P (f b)) : Meets ans ok (t.bind fun b => Alg.step line (f b)) c e P p p' :=
  h.bind (c' := 0) (e' := 0) fun b p => .step (h' b p)

theorem ask {q : S.Query} {k : S.Answer q → Alg S β} (hq : ok q) (h : ∀ a, ans q a → Meets ans ok (k a) c e R) :
    Meets ans ok (.bind (.ask q) k) (c + 1) e R := ((call hq).bind h).le (by omega) (by omega)

theorem inl {ans : AllowedAnswers (S ⊞ S')} {ok : (S ⊞ S').Query → Prop} {p p' : (S ⊞ S').Query → ℕ}
    (h : Meets (fun q => ans (.inl q)) (fun q => ok (.inl q)) t c e P (fun q => p (.inl q)) fun q => p' (.inl q)) :
    Meets ans ok t.inl c e P p p' := Spends.inl h

theorem inr {ans : AllowedAnswers (S' ⊞ S)} {ok : (S' ⊞ S).Query → Prop} {p p' : (S' ⊞ S).Query → ℕ}
    (h : Meets (fun q => ans (.inr q)) (fun q => ok (.inr q)) t c e P (fun q => p (.inr q)) fun q => p' (.inr q)) :
    Meets ans ok t.inr c e P p p' := Spends.inr h

/-! ## What the judgment gives -/

/-- The total of the prices `π`, if what counts as a call costs at most `x`, and what counts as a round at most `τ`. -/
theorem wp_le_of_counts (h : Meets ans ok t c e P p p') {L : Laws S} [within : L.Within ans]
    {π : S.Query → ℝ≥0∞} {x τ : ℝ≥0∞} (hπ : ∀ q, ok q → π q ≤ p q * x + p' q * τ) :
    t.wp (L.fn π) τ 0 ≤ c * x + e * τ :=
  calc t.wp (L.fn π) τ 0 ≤ t.wp (L.fn ((fun q => p q * x) + fun q => p' q * τ)) τ (0 + 0) := by
        rw [add_zero]
        exact wp_mono_fn (L.good _) le_rfl fun q asked _ => Laws.fn_mono le_rfl (hπ q (h.asks q (asked.mono within.le)))
    _ ≤ t.wp (L.fn fun q => p q * x) 0 0 + t.wp (L.fn fun q => p' q * τ) τ 0 :=
        wp_add (L.good _) (zero_add _).ge fun _ _ _ => Laws.fn_add
    _ ≤ c * x + e * τ :=
        add_le_add (h.calls.of_worst.wp_le (Nat.castRingHom _) (fun _ _ => le_rfl) zero_le)
          (h.rounds.of_worst.wp_le (Nat.castRingHom _) (fun _ _ => le_rfl) (by simp))

/-- The total of the prices, if an admissible query costs at most `x`. -/
theorem wp_le (h : Meets ans ok t c e P) {L : Laws S} [L.Within ans] {p : S.Query → ℝ≥0∞} {x : ℝ≥0∞}
    (hp : ∀ q, ok q → p q ≤ x) (τ) : t.wp (L.fn p) τ 0 ≤ c * x + e * τ := h.wp_le_of_counts (by simpa using hp)

/-- With oracles that draw their answers, the output has a law. -/
theorem exists_dist (h : Meets ans ok t c e P p p') {O : ∀ q, PMF (S.Answer q)} [(Laws.one O).Within ans] :
    ∃ μ, t.Dist (.one O) μ :=
  Alg.exists_dist (ne_top_of_le_ne_top (by finiteness) (h.wp_le_of_counts (x := 0) fun _ _ => zero_le))

/-- A call has the price `x` and a round the price `τ`. -/
theorem cost (h : Meets ans ok t c e P) (x τ) : t.wp ((Laws.on ans).fn fun _ => x) τ 0 ≤ c * x + e * τ :=
  h.wp_le (fun _ _ => le_rfl) τ

/-- The cost in whole numbers. -/
theorem costs (h : Meets ans ok t c e P) (x τ : ℕ) : Costs ans ok (fun _ => x) τ t (c * x + e * τ) P :=
  .of_wp h.toAbides ((h.cost x τ).trans_eq (by push_cast; rfl))

theorem events_of_counts (h : Meets ans ok t c e P p p') (counted : ∀ q, 1 ≤ p q + p' q) :
    t.events (.on ans) ≤ (c + e : ℕ) :=
  (h.wp_le_of_counts (x := 1) fun q _ => by simpa using mod_cast counted q).trans_eq (by simp)

theorem events (h : Meets ans ok t c e P) : t.events (.on ans) ≤ (c + e : ℕ) := h.events_of_counts fun _ => le_rfl

/-- The union bound over the calls: a call has a bad answer with probability at most `δ`. -/
theorem prob_le (h : Meets ans ok t c e P) {L : Laws S} {good : AllowedAnswers S} {δ : ℝ≥0∞}
    (le : ∀ q a, good q a → ans q a) (hL : ∀ q, (Alg.ask q).prob L (¬good q ·) ≤ δ) (hg : t.Sure good P') :
    t.prob L (¬P' ·) ≤ c * δ := by
  have := prob_subst_le_on le hL hg
  rw [subst_ask] at this
  simpa using this.trans (h.cost δ 0)

/-- Exact draws with the laws `O` are replaced by texts with the laws `O'`: the errors add up, by P02 Fact A.1 (c). -/
theorem close_subst {O O' : ∀ q, PMF (S.Answer q)} {L' : Laws S'} {μ : PMF α} {h : ∀ q, Alg S' (S.Answer q)} {x : ℝ}
    (meets : Meets ans ok t c e P p p') (exact : t.Dist (.one O) μ)
    (run : ∀ q, (h q).Dist L' (O' q)) (sound : ∀ q a, O' q a ≠ 0 → ans q a) (hx : 0 ≤ x)
    (near : ∀ q, ok q → (O' q).totalVariation (O q) ≤ p q * x) :
    Close L' (t.subst h) μ (c * x) := by
  have : (Laws.one O').Within ans := ⟨fun q a ⟨_, e, ha⟩ => sound q a (e ▸ ha)⟩
  obtain ⟨ν, approximate⟩ := meets.exists_dist (O := O')
  refine ⟨ν, approximate.subst fun q _ => run q, approximate.tv_le_of_coupling exact (by positivity)
    ((meets.wp_le_of_counts (x := .ofReal x) fun q hq => ?_).trans_eq ?_)⟩
  · grw [near q hq, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_zero, add_zero]
  · rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_zero, add_zero]

theorem always {a} (h : t.Meets ans ⊥ c e (· = a)) : t.Always a :=
  h.toAbides.always (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h.events)

end Meets

end QL.Alg
