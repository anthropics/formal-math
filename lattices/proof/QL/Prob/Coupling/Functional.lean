/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Pmf.ToMeasure
public import QL.Prob.Pmf.FoldlM

/-! # Expectations of functions with values in `[0, ∞]`, as functionals

The instances are the integral for a measure, `lex` for a discrete law, and `Alg.wp` for an algorithm. -/

public section

open MeasureTheory
open scoped ENNReal

namespace QL

variable {α β : Type} {N : ℕ}

/-- An expectation for functions with values in `[0, ∞]`. -/
abbrev Expect (α : Type) : Type := (α → ℝ≥0∞) → ℝ≥0∞

/-- The total mass is at most one. -/
@[expose] def Expect.Sub (A : Expect α) : Prop := ∀ f, (∀ a, f a ≤ 1) → A f ≤ 1

/-- Independent variables, drawn in turn. -/
@[expose] noncomputable def Expect.seq : {N : ℕ} → (Fin N → Expect α) → Expect (Fin N → α)
  | 0, _, f => f Fin.elim0
  | _ + 1, A, f => A 0 fun a => seq (Fin.tail A) fun x => f (Fin.cons a x)

theorem Expect.Sub.seq {A : Fin N → Expect α} (h : ∀ j, (A j).Sub) : (seq A).Sub := by
  induction N with
  | zero => exact fun f hf => hf _
  | succ N ih => exact fun f hf => h 0 _ fun a => ih (fun j => h j.succ) _ fun _ => hf _

theorem Expect.seq_comap (A : Fin N → Expect α) (φ : α → β) (f : (Fin N → β) → ℝ≥0∞) :
    seq A (fun x => f (φ ∘ x)) = seq (fun j g => A j (g ∘ φ)) f := by
  induction N with
  | zero => exact congrArg f (Subsingleton.elim ..)
  | succ N ih =>
    simp only [seq, Fin.comp_cons]
    exact congrArg (A 0) (funext fun a => ih (Fin.tail A) fun y => f (Fin.cons (φ a) y))

/-- The rounds `k x` for the members `x` of a list in turn, passing on a state. -/
@[expose] def Expect.rounds {σ : Type} (k : β → σ → Expect σ) : List β → σ → Expect σ
  | [], s, f => f s
  | x :: l, s, f => k x s fun s' => rounds k l s' f

theorem Expect.rounds_append {σ : Type} {k : β → σ → Expect σ} {s : σ} (u v : List β) (f) :
    rounds k (u ++ v) s f = rounds k u s fun s' => rounds k v s' f := by
  induction u generalizing s <;> simp [rounds, *]

open Classical in
/-- The probability of an event. -/
@[expose] noncomputable def Expect.pr (A : Expect α) (P : α → Prop) : ℝ≥0∞ := A fun a => if P a then 1 else 0

/-- What upper and lower expectations have of monotonicity and linearity. -/
@[expose] def Expect.Affine (A : Expect α) : Prop :=
  ∀ f g (x y : ℝ≥0∞), x ≠ ∞ → (∀ a, f a ≤ x * g a + y) → A f ≤ x * A g + y

theorem Expect.Affine.sub {A : Expect α} (h : A.Affine) : A.Sub := fun f hf => by
  simpa using h f f 0 1 ENNReal.zero_ne_top (by simpa using hf)

theorem Expect.Affine.mono {A : Expect α} (h : A.Affine) {f g : α → ℝ≥0∞} (le : ∀ a, f a ≤ g a) : A f ≤ A g := by
  simpa using h f g 1 0 ENNReal.one_ne_top (by simpa using le)

theorem Expect.Affine.pr_mono {A : Expect α} (h : A.Affine) {P Q : α → Prop} (le : ∀ a, P a → Q a) : A.pr P ≤ A.pr Q :=
  h.mono fun a => by by_cases hP : P a <;> simp [hP, le a]

theorem Expect.Affine.comap {A : Expect α} (h : A.Affine) (φ : α → β) : Affine fun f => A (f ∘ φ) :=
  fun _ _ x y hx le => h _ _ x y hx fun _ => le _

theorem Expect.affine_lintegral [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] :
    Affine (lintegral μ) := fun f g x y hx le => (lintegral_mono le).trans_eq (by
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ hx, lintegral_const, measure_univ, mul_one])

theorem Expect.pr_lintegral [MeasurableSpace α] (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    pr (lintegral μ) (· ∈ s) = μ s := by
  rw [← lintegral_indicator_one hs]
  exact lintegral_congr fun a => by by_cases h : a ∈ s <;> simp [h]

theorem Expect.lintegral_pi_le_seq [MeasurableSpace α] (μ : Fin N → Measure α) [∀ j, SigmaFinite (μ j)] (f) :
    ∫⁻ x, f x ∂Measure.pi μ ≤ seq (fun j => lintegral (μ j)) f := by
  induction N with
  | zero => exact (lintegral_congr fun x => congrArg f (Subsingleton.elim x Fin.elim0)).trans_le (by simp [seq])
  | succ N ih =>
    rw [(measurePreserving_piFinSuccAbove μ 0).symm.lintegral_map_equiv]
    refine (lintegral_prod_le _).trans (lintegral_mono fun a => le_trans (le_of_eq ?_) (ih _ _))
    simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

end QL

namespace PMF

open QL Expect

variable {α β : Type} (μ : PMF α)

/-- The expectation for a discrete law, as a functional. -/
noncomputable abbrev lex : Expect α := fun f => ∑' a, μ a * f a

theorem lex_map (φ : α → β) : (μ.map φ).lex = fun f => μ.lex (f ∘ φ) := funext (μ.tsum_map_mul φ)

theorem lex_foldlM {σ : Type} (f : σ → β → PMF σ) (l : List β) (s : σ) :
    (l.foldlM f s).lex = rounds (fun x s => (f s x).lex) l s := by
  funext g
  induction l generalizing s with
  | nil => exact tsum_pure_mul s g
  | cons x l ih => simp only [rounds, foldlM_cons, lex, tsum_bind_mul, ← ih]

theorem lex_eq_lintegral [MeasurableSpace α] [MeasurableSingletonClass α] : μ.lex = lintegral μ.toMeasure :=
  funext fun f => (μ.lintegral_toMeasure f).symm

theorem affine_lex : Affine μ.lex := fun f g x y _ le =>
  (tsum_mul_mono fun a _ => le a).trans_eq (by rw [tsum_mul_add, tsum_mul_const_mul, tsum_mul_const])

theorem pr_lex (P : α → Prop) : Expect.pr μ.lex P = .ofReal (μ.prob {a | P a}) := by
  classical exact μ.tsum_mul_ite P

end PMF
