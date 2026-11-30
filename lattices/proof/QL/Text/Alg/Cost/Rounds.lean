/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Cost.Basic
import QL.Comb.Iterate

/-! # The expected number of rounds of a loop: Wald's and Markov's inequalities -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α σ : Type}

/-- The bound for the expected number of rounds of `loop b s`. -/
@[expose] noncomputable def rounds (L : Laws S) (b : σ → Alg S (σ ⊕ α)) (s : σ) : ℝ≥0∞ :=
  ⨅ (X : σ → ℝ≥0∞) (_ : ∀ s, 1 + (b s).wp (L.fn 0) 0 (Sum.elim X 0) ≤ X s), X s

variable {L : Laws S} {p : S.Query → ℝ≥0∞} {τ : ℝ≥0∞} {b : σ → Alg S (σ ⊕ α)} {s : σ} {m : ℕ}

theorem rounds_le (I : σ → Prop) (X : σ → ℝ≥0∞) (h₀ : I s) (hI : ∀ s s', I s → (b s).Out L.ans (.inl s') → I s')
    (h : ∀ s, I s → 1 + (b s).wp (L.fn 0) 0 (Sum.elim X 0) ≤ X s) : rounds L b s ≤ X s :=
  iInf_le_of_inv (L.good 0) I X h₀ hI h

/-- (Wald): rounds that cost at most `T` each. -/
theorem wp_loop_wald {T : ℝ≥0∞} (I : σ → Prop) (h₀ : I s) (hI : ∀ s s', I s → (b s).Out L.ans (.inl s') → I s')
    (hT : ∀ s, I s → (b s).wp (L.fn p) τ 0 ≤ T) : (loop b s).wp (L.fn p) τ 0 ≤ (τ + T) * rounds L b s := by
  refine wp_loop_le_of_inv (L.good p) I ((τ + T) • rounds L b) h₀ hI fun s hs => ?_
  rw [show Sum.elim ((τ + T) • rounds L b) 0 = fun x => (τ + T) * Sum.elim (rounds L b) (0 : α → ℝ≥0∞) x
    from funext fun x => by cases x <;> simp]
  grw [wp_le_cost_add, hT s hs, (upper_laws L).wp_mul, ← add_assoc]
  exact le_trans (by rw [mul_add, mul_one]; rfl) (mul_le_mul_right (add_wp_le_iInf (L.good 0) b 0 s) _)

/-- An attempt costs at most `T` and fails with probability at most `r`. -/
theorem wp_retry_le_of_prob {t : Alg S (Option α)} {f : α → ℝ≥0∞} {T r X y : ℝ≥0∞} (hT : t.wp (L.fn p) τ 0 ≤ T)
    (hr : t.prob L (· = none) ≤ r) (hX : τ + T + r * X ≤ X) (hy : ∀ a, t.Out L.ans (some a) → f a ≤ y) :
    (retry t).wp (L.fn p) τ f ≤ X + y := by
  refine wp_retry_le ?_
  grw [wp_le_cost_add, hT, wp_le_prob (P := (· = none)) (x := X) (y := y),
    show pr _ t _ ≤ r from hr, ← add_assoc, ← add_assoc, hX]
  · rintro _ _ rfl; rfl
  · rintro (_ | a) o h; exacts [(h rfl).elim, hy a o]

/-- A bound for the number of rounds in every execution bounds the expected number of rounds. -/
theorem rounds_le_of_chains {s₀ : σ} {B : ℝ≥0∞}
    (h : ∀ (n : ℕ) (s : ℕ → σ), s 0 = s₀ → (∀ i < n, (b (s i)).Out ⊤ (.inl (s (i + 1)))) → n + 1 ≤ B) :
    rounds L b s₀ ≤ B := by
  obtain rfl | finite := eq_or_ne B ⊤
  · exact le_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt finite
  obtain ⟨I, m, start, ⟨c, first, chain⟩, less⟩ := exists_measure_of_chains (N := N)
    (r := fun x y => (b x).Out ⊤ (.inl y)) fun n c first chain => Nat.cast_le.1
      (le_self_add.trans ((h n c first chain).trans hN.le))
  replace less x y hx (o : (b x).Out L.ans (.inl y)) := less x y hx (o.mono fun _ _ _ => trivial)
  refine (rounds_le I (m · + 1) start (fun x y hx o => (less x y hx o).1) fun x hx => ?_).trans (h _ c first chain)
  refine (add_le_add_right (wp_le_const ?_) 1).trans_eq (add_comm ..)
  rintro (y | _) o
  exacts [(Nat.cast_succ _).ge.trans (Nat.cast_le.2 (less x y hx o).2), zero_le]

variable (f : σ → Alg S (σ ⊕ α)) (s : σ)

/-- If a further round is needed after `m` rounds, the number of rounds is at least `m`. -/
private theorem wp_further_le :
    (forEachUntil (List.replicate m ()) s fun _ => f).wp (L.fn 0) 0 (Sum.elim (fun _ => m) 0) ≤ rounds L f s := by
  refine le_iInf₂ fun X hX => ?_
  induction m generalizing s with
  | zero => simp [wp_forEachUntil_nil (L.good 0)]
  | succ m ih =>
    rw [List.replicate_succ, wp_forEachUntil_cons (L.good 0), zero_add]
    refine (wp_le_add (L.good 0) ?_).trans (hX s)
    rintro (s | _) -
    · refine (wp_le_add (L.good 0) ?_).trans (add_le_add_right (ih s) 1)
      rintro (_ | _) - <;> simp [add_comm]
    · simp

/-- Markov's inequality: a further round is needed after `m` rounds with probability at most the expected number of
rounds divided by `m`. -/
theorem prob_further_le (hm : 1 ≤ m) :
    ((forEachUntil (List.replicate m ()) s fun _ => f).prob L (·.getRight? = none)) ≤ rounds L f s / m :=
  (prob_le_div (f := Sum.elim (fun _ => m) 0) hm (by rintro (_ | _) - <;> simp)).trans
    (ENNReal.div_le_div_right (wp_further_le f s) _)

end QL.Alg
