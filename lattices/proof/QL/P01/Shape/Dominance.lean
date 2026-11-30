/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Shape
import QL.P01.Shape.Basic
public import QL.Tactic.Num.Sign
public import QL.Analysis.Polygon.Concave

/-! # Shapes with a_δ = 0, the dominance order and the function f (Section 16.1: Definition 16.1, Lemma 16.2) -/

public section

open Finset

namespace QL

variable {δ : ℕ}

section Dom
variable {R : Type*} [AddCommMonoid R]

@[simp] theorem psum_at_zero (x : Fin δ → R) : psum x 0 = 0 := by simp [psum]

theorem psum_of_le (x : Fin δ → R) {g : ℕ} (h : δ ≤ g) : psum x g = ∑ a, x a := by
  rw [psum, filter_true_of_mem fun a _ => a.2.trans_le h]

theorem psum_add (x y : Fin δ → R) (g : ℕ) : psum (x + y) g = psum x g + psum y g := by
  simp [psum, sum_add_distrib]

variable [PartialOrder R]

theorem Dom.add [IsOrderedAddMonoid R] {x y x' y' : Fin δ → R} (h : Dom x x') (h' : Dom y y') :
    Dom (x + y) (x' + y') :=
  ⟨fun g => by simpa [psum_add] using add_le_add (h.1 g) (h'.1 g), by simp [psum_add, h.2, h'.2]⟩

theorem Dom.sum_eq {x y : Fin δ → R} (h : Dom x y) : ∑ a, x a = ∑ a, y a := by
  simpa [psum_of_le] using h.2

theorem dom_natCast {x y : Fin δ → ℕ} : Dom (fun a => (x a : ℝ)) (fun a => (y a : ℝ)) ↔ Dom x y := by
  simp only [Dom, psum, ← Nat.cast_sum, Nat.cast_le, Nat.cast_inj]

end Dom

private theorem abel (u y : ℕ → ℝ) (n : ℕ) :
    ∑ g ∈ range n, (y g - y (g + 1)) * u (g + 1) =
      ∑ g ∈ range n, (2 * u (g + 1) - u g - u (g + 2)) * ∑ a ∈ range (g + 1), y a +
        (u (n + 1) - u n) * ∑ a ∈ range n, y a - y n * u n + y 0 * u 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ _ n, sum_range_succ y n]; ring

/-- Summation by parts, twice (proof of Lemma 16.2). -/
theorem extend_sub {u : ℕ → ℝ} (h0 : u 0 = 0) {x x' : Fin δ → ℝ} (h : psum x δ = psum x' δ) :
    extend u x' - extend u x =
      ∑ g ∈ range δ, (2 * u (g + 1) - u g - u (g + 2)) * (psum x' (g + 1) - psum x (g + 1)) := by
  have e (x : Fin δ → ℝ) : extend u x = ∑ g ∈ range δ, (extendByZero x g - extendByZero x (g + 1)) * u (g + 1) := by
    rw [extend, ← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]; simp [add_comm]
  simp only [e, abel, ← psum_eq_sum_range, h, h0, extendByZero_of_le _ le_rfl, mul_sub (_ - _ - _), sum_sub_distrib]
  ring

private theorem term_nonneg {u : ℕ → ℝ} (hu : ConcaveUpTo δ u) {x x' : Fin δ → ℝ} (h : Dom x x') :
    ∀ g ∈ range δ, 0 ≤ (2 * u (g + 1) - u g - u (g + 2)) * (psum x' (g + 1) - psum x (g + 1)) := by
  intro g hg
  rcases (show g + 1 = δ ∨ g + 2 ≤ δ by have := mem_range.1 hg; omega) with e | e
  · simp [e, h.2]
  · exact mul_nonneg (by linarith [hu g e]) (sub_nonneg.2 (h.1 _))

/-- PAPER. P01 Lemma 16.2, part (a). -/
theorem extend_mono {u : ℕ → ℝ} (hu : ConcaveUpTo δ u) (h0 : u 0 = 0) {x x' : Fin δ → ℝ}
    (h : Dom x x') : extend u x ≤ extend u x' := by
  rw [← sub_nonneg, extend_sub h0 h.2]; exact sum_nonneg (term_nonneg hu h)

/-- t_{g-1} + t_{g+1} = 2 t_g - 2 (proof of Lemma 16.2). -/
theorem tg_second_diff {g : ℕ} (hg : g + 2 ≤ δ) : (2 * tg δ (g + 1) - tg δ g - tg δ (g + 2) : ℝ) = 2 := by
  have pair : (tg δ g + tg δ (g + 2) + 2 : ℝ) = 2 * tg δ (g + 1) :=
    mod_cast tg_pair (δ := δ) (g := g + 1) (c := 1) (by omega) hg
  linarith

theorem concave_tg : ConcaveUpTo δ fun g => (tg δ g : ℝ) := fun g hg => by linarith [tg_second_diff hg]

namespace Shape

theorem le_def {ν ν' : Shape δ} : ν ≤ ν' ↔ Dom ⇑ν ⇑ν' := Iff.rfl

theorem size_eq_of_le {ν ν' : Shape δ} (h : ν ≤ ν') : ν.size = ν'.size := Dom.sum_eq h

theorem cols_le_of_le {ν ν' : Shape δ} (h : ν ≤ ν') : ν.cols ≤ ν'.cols := by
  simpa [psum_succ, cols, row] using h.1 1

/-- PAPER. For P01 Proposition 16.6 (Square-root bound): there are finitely many shapes λ ≤ ν; with 2ν in the place of
ν, the printed maximum over λ ≤ 2ν exists. -/
theorem finite_Iic (ν : Shape δ) : (Set.Iic ν).Finite :=
  (upTo δ ν.cols).finite_toSet.subset fun _ h => mem_upTo.2 (cols_le_of_le h)

instance (ν : Shape δ) : Finite (Set.Iic ν) := ν.finite_Iic.to_subtype

/-- PAPER. P01 Definition 16.1, part (a): a shape is reduced if and only if it has at most δ - 1 parts. -/
theorem isReduced_iff {ν : Shape δ} : ν.IsReduced ↔ ν.row (δ - 1) = 0 := by rw [IsReduced, mult_top]

theorem isReduced_reduced (ν : Shape δ) : ν.reduced.IsReduced := by
  rcases δ.eq_zero_or_pos with rfl | h
  · exact mult_at_zero _
  · have := congrArg (·.mult δ) ν.reduced_add
    simpa [mult_ω h le_rfl, IsReduced] using this

theorem IsReduced.reduced_eq {ν : Shape δ} (h : ν.IsReduced) : ν.reduced = ν := by
  have := ν.reduced_add; rwa [h, zero_smul, add_zero] at this

theorem isReduced_zero : (0 : Shape δ).IsReduced := mult_zero _

theorem IsReduced.add {ν ν' : Shape δ} (h : ν.IsReduced) (h' : ν'.IsReduced) : (ν + ν').IsReduced := by
  simp_all [IsReduced]

theorem IsReduced.smul {ν : Shape δ} (h : ν.IsReduced) (k : ℕ) : (k • ν).IsReduced := by
  simp_all [IsReduced]

theorem isReduced_ω {g : ℕ} (hg : g < δ) : (ω δ g).IsReduced := by
  simp [IsReduced, mult_top, row_ω hg.le]; omega

theorem cols_reduced_add (h : 0 < δ) (ν : Shape δ) : ν.reduced.cols + ν.mult δ = ν.cols := by
  simpa [cols_ω h le_rfl] using congrArg cols ν.reduced_add

theorem cols_reduced_le (ν : Shape δ) : ν.reduced.cols ≤ ν.cols := by
  have := congrArg cols ν.reduced_add
  rw [cols_add] at this
  omega

/-- PAPER. After P01 Definition 16.1: u(ν) = Σ_g a_g u(g). -/
theorem eval_eq (ν : Shape δ) (u : ℕ → ℝ) : ν.eval u = ∑ g ∈ Icc 1 δ, ν.mult g * u g := by
  have e (a : ℕ) : extendByZero (fun a => (ν a : ℝ)) a = ν.row a := by unfold row extendByZero; split <;> simp
  rw [eval, extend]
  refine sum_congr rfl fun g _ => ?_
  rw [e, e, mult, Nat.cast_sub (ν.row_antitone (Nat.sub_le g 1))]

variable {u : ℕ → ℝ}

@[simp] theorem eval_zero : (0 : Shape δ).eval u = 0 := by simp [eval_eq]

@[simp] theorem eval_add (ν ν' : Shape δ) : (ν + ν').eval u = ν.eval u + ν'.eval u := by
  simp [eval_eq, add_mul, sum_add_distrib]

@[simp] theorem eval_smul (k : ℕ) (ν : Shape δ) : (k • ν).eval u = k * ν.eval u := by
  simp [eval_eq, mul_sum, mul_assoc]

@[simp] theorem eval_sum {ι : Type*} (s : Finset ι) (ν : ι → Shape δ) :
    (∑ i ∈ s, ν i).eval u = ∑ i ∈ s, (ν i).eval u :=
  map_sum (⟨⟨(eval · u), eval_zero⟩, eval_add⟩ : Shape δ →+ ℝ) ν s

theorem eval_ω_of_pos {g : ℕ} (h0 : 0 < g) (hg : g ≤ δ) : (ω δ g).eval u = u g := by
  simp [eval_eq, mult_ω h0 hg, hg, Nat.one_le_iff_ne_zero, h0.ne']

theorem eval_ω (hu : u 0 = 0) {g : ℕ} (hg : g ≤ δ) : (ω δ g).eval u = u g := by
  rcases g.eq_zero_or_pos with rfl | h0
  · simp [hu]
  · exact eval_ω_of_pos h0 hg

theorem eval_le_eval {u' : ℕ → ℝ} (h : ∀ g ≤ δ, u g ≤ u' g) (ν : Shape δ) : ν.eval u ≤ ν.eval u' := by
  rw [eval_eq, eval_eq]
  exact sum_le_sum fun g hg => mul_le_mul_of_nonneg_left (h g (mem_Icc.1 hg).2) (Nat.cast_nonneg _)

/-- `extend_mono` for shapes. -/
theorem eval_mono (hu : ConcaveUpTo δ u) (h0 : u 0 = 0) {ν ν' : Shape δ} (h : ν ≤ ν') :
    ν.eval u ≤ ν'.eval u := extend_mono hu h0 (dom_natCast.2 h)

@[simp] theorem f_zero : (0 : Shape δ).f = 0 := eval_zero
@[simp] theorem f_add (ν ν' : Shape δ) : (ν + ν').f = ν.f + ν'.f := eval_add _ _
@[simp] theorem f_smul (k : ℕ) (ν : Shape δ) : (k • ν).f = k * ν.f := eval_smul _ _
@[simp] theorem f_sum {ι : Type*} (s : Finset ι) (ν : ι → Shape δ) :
    (∑ i ∈ s, ν i).f = ∑ i ∈ s, (ν i).f := eval_sum _ _

theorem f_ω {g : ℕ} (hg : g ≤ δ) : (ω δ g).f = tg δ g := eval_ω (by simp) hg

/-- PAPER. After P01 Definition 16.1: f(ν) = Σ_g a_g t_g. -/
theorem f_eq (ν : Shape δ) : ν.f = ∑ g ∈ Icc 1 δ, (ν.mult g : ℝ) * tg δ g := eval_eq _ _

theorem f_nonneg (ν : Shape δ) : 0 ≤ ν.f := by rw [f_eq]; positivity

theorem f_reduced (ν : Shape δ) : ν.reduced.f = ν.f := by
  simpa [f_ω] using congrArg f ν.reduced_add

theorem f_le (ν : Shape δ) : ν.f ≤ tau δ * ν.cols := by
  rw [f_eq, cols_eq_sum_mult, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun g _ => by
    rw [mul_comm]
    gcongr
    exact tg_le_tau

/-- Every column of a shape with a_δ = 0 contributes at least δ - 1 to f(ν). -/
theorem IsReduced.le_f {ν : Shape δ} (h : ν.IsReduced) : ((δ - 1 : ℕ) : ℝ) * ν.cols ≤ ν.f := by
  rw [f_eq, cols_eq_sum_mult, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun g hg => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 hg
  rcases h2.eq_or_lt with rfl | h2
  · rw [show ν.mult g = 0 from h]; simp
  · rw [mul_comm]
    gcongr
    exact pred_le_tg h1 h2

theorem IsReduced.f_pos {ν : Shape δ} (h : ν.IsReduced) (hδ : 2 ≤ δ) (h0 : ν ≠ 0) : 0 < ν.f :=
  have := cols_pos.2 h0
  have : 0 < δ - 1 := by omega
  lt_of_lt_of_le (by positivity) h.le_f

/-- Proof of Lemma 16.2: 2 f(ν) - f(λ) = 2 Σ_{g < δ} d_g, where d_g is the sum of the first g coordinates of 2ν - λ. -/
private theorem two_mul_f_sub {ν μ : Shape δ} (h : μ ≤ 2 • ν) :
    2 * ν.f - μ.f = 2 * ∑ g ∈ range (δ - 1), ((psum ⇑(2 • ν) (g + 1) : ℕ) - (psum μ (g + 1) : ℕ) : ℝ) := by
  have hd := dom_natCast.2 h
  have e := extend_sub (u := fun g => tg δ g) (by simp) hd.2
  rw [← sum_subset (range_subset_range.2 (Nat.sub_le δ 1)) fun g hg hg' => by
    rw [show g + 1 = δ by have := mem_range.1 hg; have := mem_range.not.1 hg'; omega, hd.2, sub_self, mul_zero],
    sum_congr rfl fun g hg => by rw [tg_second_diff (by have := mem_range.1 hg; omega)], ← mul_sum] at e
  rw [show 2 * ν.f = (2 • ν).f by simp]
  simpa only [psum, Nat.cast_sum, f, eval] using e

private theorem psum_sub_nonneg {ν μ : Shape δ} (h : μ ≤ ν) (g : ℕ) : (0 : ℝ) ≤ (psum ν g : ℕ) - (psum μ g : ℕ) :=
  sub_nonneg.2 (Nat.cast_le.2 (h.1 g))

private theorem psum_add_mult (hδ : 2 ≤ δ) (μ : Shape δ) : psum μ (δ - 2 + 1) + μ.mult δ = μ.size := by
  have last := psum_succ μ (δ - 2 + 1)
  rw [psum_of_le _ (by omega)] at last
  rw [mult_top, show δ - 1 = δ - 2 + 1 by omega, size, last, row]

/-- PAPER. P01 Lemma 16.2, part (b). -/
theorem f_le_of_le (hδ : 2 ≤ δ) {ν μ : Shape δ} (hν : ν.IsReduced) (h : μ ≤ 2 • ν) :
    μ.f ≤ 2 * ν.f ∧ (μ.reduced.cols ≤ ν.cols → μ.f ≤ 2 * (1 - 1 / (2 * tau δ)) * ν.f) := by
  set d : ℕ → ℝ := fun g => (psum ⇑(2 • ν) g : ℕ) - (psum μ g : ℕ)
  have d_nonneg (g : ℕ) : 0 ≤ d g := psum_sub_nonneg h g
  have ends_le : d (0 + 1) + d (δ - 2 + 1) ≤ 2 * ν.f - μ.f := by
    have term_le (g : ℕ) (hg : g < δ - 1) :=
      single_le_sum (f := fun g => d (g + 1)) (fun g _ => d_nonneg (g + 1)) (mem_range.2 hg)
    linarith [two_mul_f_sub h, term_le 0 (by omega), term_le (δ - 2) (by omega)]
  refine ⟨by linarith [d_nonneg (0 + 1), d_nonneg (δ - 2 + 1)], fun few => ?_⟩
  have first_eq : d (0 + 1) = 2 * ν.cols - μ.cols := by
    have psum_one (μ : Shape δ) : psum μ (0 + 1) = μ.cols := by simp [psum_succ, cols, row]
    simp only [d, psum_one, cols_smul]
    push_cast
    rfl
  have last_eq : d (δ - 2 + 1) = μ.mult δ := by
    have whole := psum_add_mult hδ (2 • ν)
    rw [show (2 • ν).mult δ = 0 from hν.smul 2, ← size_eq_of_le h, ← psum_add_mult hδ μ, add_zero] at whole
    simp only [d, whole, Nat.cast_add, add_sub_cancel_left]
  have cols_reduced : (μ.reduced.cols : ℝ) = 2 * ν.cols - d (0 + 1) - d (δ - 2 + 1) := by
    have split : (μ.reduced.cols + μ.mult δ : ℝ) = μ.cols := mod_cast cols_reduced_add (by omega) μ
    linarith
  have τ_pos : (0 : ℝ) < tau δ := mod_cast tau_pos hδ
  have gap : ν.f / tau δ ≤ 2 * ν.f - μ.f :=
    calc ν.f / tau δ ≤ ν.cols := (div_le_iff₀' τ_pos).2 ν.f_le
      _ ≤ _ := by linarith [show (μ.reduced.cols : ℝ) ≤ ν.cols from mod_cast few]
  rw [show 2 * (1 - 1 / (2 * tau δ)) * ν.f = 2 * ν.f - ν.f / tau δ by field]
  linarith

end Shape

end QL
