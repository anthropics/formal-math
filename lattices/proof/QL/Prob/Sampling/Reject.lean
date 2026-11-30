/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Laws.Given
public import QL.Prob.Sampling.Retry
import QL.Prob.Uniform.Range
import QL.Num.Nat.Pow
import QL.Prob.Pmf.Bits

/-! # Rejection sampling: the laws of an attempt, with the value `none` for "rejected", and of its repetition -/

public section

open scoped ENNReal

namespace QL

variable {α β : Type} {κ κ' ν : PMF α} {μ : PMF (Option α)} {θ : α → ℝ} {a e e' : ℝ}

/-! ## One attempt -/

/-- Draw `y` from `κ` and accept it if the bit from `acc y` is one. -/
@[expose] noncomputable def attempt (κ : PMF α) (acc : α → PMF Bool) : PMF (Option α) :=
  κ.bind fun y => (acc y).map fun b => if b then some y else none

/-- A sample from `ν` with probability `a`, and nothing otherwise. -/
noncomputable abbrev thinned (ν : PMF α) (a : ℝ) : PMF (Option α) := attempt ν fun _ => PMF.bernoulliReal a

/-- Draw `y` from `κ` and accept it if it passes the test `P`. -/
noncomputable abbrev kept (κ : PMF α) (P : α → Prop) [DecidablePred P] : PMF (Option α) :=
  κ.map fun y => if P y then some y else none

theorem pr_attempt (κ : PMF α) (acc : α → PMF Bool) {A : Set (Option α)} (hA : none ∉ A) :
    (attempt κ acc).prob A = κ.expectation ((some ⁻¹' A).indicator fun y => (acc y).real true) := by
  rw [attempt, PMF.pr_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [PMF.pr_map, PMF.pr_eq_tsum, tsum_bool]
  by_cases hy : some y ∈ A <;> simp [hy, hA]

theorem real_attempt (κ : PMF α) (acc : α → PMF Bool) (y : α) :
    (attempt κ acc).real (some y) = κ.real y * (acc y).real true := by
  rw [← PMF.pr_singleton, pr_attempt κ acc (by simp), PMF.expectation, tsum_eq_single y fun x hx => by simp [hx]]
  simp

/-- A value is produced and accepted with probability `a ν(y)`. -/
private theorem real_attempt_of_mul (hθ : ∀ y, θ y ∈ Set.Icc 0 1) (h : ∀ y, κ.real y * θ y = a * ν.real y) (y : α) :
    (attempt κ fun y => PMF.bernoulliReal (θ y)).real (some y) = a * ν.real y := by
  rw [real_attempt, (PMF.real_bernoulliReal (hθ y)).1, h]

/-- The probability of acceptance. -/
theorem pr_attempt_compl (κ : PMF α) (acc : α → PMF Bool) :
    (attempt κ acc).prob {none}ᶜ = κ.expectation fun y => (acc y).real true := by
  rw [pr_attempt κ acc (by simp), show some ⁻¹' ({none}ᶜ : Set (Option α)) = .univ by ext; simp, Set.indicator_univ]

/-- The probability of acceptance is at least the least of the probabilities `θ y`, and at most one. -/
theorem accept_mem (h : ∀ y, κ.real y * θ y = a * ν.real y) (h₀ : ∀ y, e ≤ θ y) (h₁ : ∀ y, |θ y| ≤ 1) :
    e ≤ a ∧ a ≤ 1 := by
  have : a = κ.expectation θ := by simp only [PMF.expectation, h, tsum_mul_left, ν.hasSum_real.tsum_eq, mul_one]
  exact this ▸ ⟨PMF.le_ex fun y _ => h₀ y, (le_abs_self _).trans (κ.abs_ex_le h₁)⟩

theorem tv_attempt {acc acc' : α → PMF Bool} (h : κ.totalVariation κ' ≤ e)
    (h' : ∀ y ∈ κ.support, (acc y).totalVariation (acc' y) ≤ e') :
    (attempt κ acc).totalVariation (attempt κ' acc') ≤ e + e' :=
  PMF.tv_bind_bind_le h fun y hy => (PMF.tv_map_le ..).trans (h' y hy)

section Thinned

variable (ha : a ∈ Set.Icc 0 1)
include ha

theorem real_thinned (y : α) : (thinned ν a).real (some y) = a * ν.real y :=
  real_attempt_of_mul (fun _ => ha) (fun _ => mul_comm ..) y

theorem real_thinned_none : (thinned ν a).real none = 1 - a := PMF.real_none_eq (real_thinned ha)

theorem thinned_apply (y : α) : thinned ν a (some y) = .ofReal a * ν y := by
  rw [← PMF.ofReal_real _ (some y), real_thinned ha, ENNReal.ofReal_mul ha.1, PMF.ofReal_real]

theorem eq_thinned (h : ∀ y, μ.real (some y) = a * ν.real y) : μ = thinned ν a :=
  PMF.ext_real_some fun y => (h y).trans (real_thinned ha y).symm

theorem attempt_eq_thinned (hθ : ∀ y, θ y ∈ Set.Icc 0 1) (h : ∀ y, κ.real y * θ y = a * ν.real y) :
    (attempt κ fun y => PMF.bernoulliReal (θ y)) = thinned ν a :=
  eq_thinned ha (real_attempt_of_mul hθ h)

theorem tsum_thinned (g : Option α → ℝ≥0∞) :
    ∑' o, thinned ν a o * g o = .ofReal (1 - a) * g none + .ofReal a * ∑' y, ν y * g (some y) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none, ← (Option.some_injective α).tsum_eq (by rintro (_ | y) h <;> simp at h ⊢),
    ← real_thinned_none (ν := ν) ha, PMF.ofReal_real]
  simp [thinned_apply ha, mul_assoc, ENNReal.tsum_mul_left]

end Thinned

/-- First the bit, then the sample. -/
theorem thinned_eq_bind (ν : PMF α) (a : ℝ) :
    thinned ν a = (PMF.bernoulliReal a).bind fun b => if b then ν.map some else .pure none := by
  simp only [attempt, PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun b => by cases b <;> simp)

theorem map_thinned (φ : α → β) : (thinned ν a).map (Option.map φ) = thinned (ν.map φ) a := by
  simp only [thinned_eq_bind, PMF.map_bind, PMF.map_comp]
  exact congrArg _ (funext fun b => by cases b <;> simp [PMF.pure_map, PMF.map_comp, Function.comp_def])

section Kept

variable {P : α → Prop} [DecidablePred P]

theorem kept_eq_attempt : kept κ P = attempt κ fun y => .pure (decide (P y)) := by
  simp only [attempt, PMF.pure_map, decide_eq_true_eq]
  rfl

theorem real_kept (y : α) : (kept κ P).real (some y) = if P y then κ.real y else 0 := by
  simp [kept_eq_attempt, real_attempt, PMF.real_pure]

theorem real_kept_none : (kept κ P).real none = κ.prob {y | P y}ᶜ := by
  rw [PMF.real_map]
  simp [Set.compl_def]

/-- The accepted value has the conditional law. -/
theorem real_kept_eq_mul (y : α) : (kept κ P).real (some y) = κ.prob {y | P y} * (κ.given {y | P y}).real y := by
  classical
  rw [real_kept, PMF.pr_mul_real_given]
  congr

theorem kept_eq_thinned : kept κ P = thinned (κ.given {y | P y}) (κ.prob {y | P y}) :=
  eq_thinned (κ.pr_mem_Icc _) real_kept_eq_mul

/-- A uniform element of `t` is accepted if it lies in `s`; the accepted value is uniform there. -/
theorem kept_uniformOnSet [Nonempty α] {s t : Finset α} (hs : s.Nonempty) (sub : s ⊆ t) (h : ∀ y, P y ↔ y ∈ s) :
    kept (.uniformOnSet t) P = thinned (.uniformOnSet s) (s.card / t.card) := by
  have same : t.filter P = s := by ext y; simpa [h] using @sub y
  rw [kept_eq_thinned, PMF.pr_uniformOnSet (hs.mono sub), PMF.uniformOnSet_eq (hs.mono sub),
    PMF.given_uniformOfFinset _ (same ▸ hs), PMF.uniformOnSet_eq hs]
  simp only [Set.mem_ofPred_eq, same]

end Kept

/-! ## The first accepted value -/

/-- The first accepted value among `r` attempts, or `d`. -/
@[expose] noncomputable def _root_.PMF.firstOf (μ : PMF (Option α)) (r : ℕ) (d : α) : PMF α :=
  (μ.tries r).map (·.getD d)

theorem mem_support_firstOf {r : ℕ} {d y : α} (h : y ∈ (μ.firstOf r d).support) : some y ∈ μ.support ∨ y = d := by
  obtain ⟨_ | x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exacts [.inr rfl, .inl (PMF.mem_support_tries hx)]

theorem tv_firstOf_le {μ' : PMF (Option α)} (h : μ.totalVariation μ' ≤ e) (r : ℕ) (d : α) :
    (μ.firstOf r d).totalVariation (μ'.firstOf r d) ≤ r * e :=
  (PMF.tv_map_le ..).trans ((PMF.tv_tries_le ..).trans (by gcongr))

/-- Rejection sampling: a value is produced and accepted with probability `a ν(y)`. -/
theorem tv_firstOf (hθ : ∀ y, θ y ∈ Set.Icc 0 1) (h : ∀ y, κ.real y * θ y = a * ν.real y) (r : ℕ) (d : α) :
    (PMF.firstOf (attempt κ fun y => PMF.bernoulliReal (θ y)) r d).totalVariation ν ≤ (1 - a) ^ r :=
  PMF.real_none_eq (real_attempt_of_mul hθ h) ▸ PMF.tv_tries_getD_le r (real_attempt_of_mul hθ h) d

theorem tv_firstOf_thinned (h : μ = thinned ν a) (r : ℕ) (d : α) : (μ.firstOf r d).totalVariation ν ≤ μ.real none ^ r :=
  PMF.tv_tries_getD_le r (fun y => by rw [h, real_attempt, mul_comm]) d

end QL
