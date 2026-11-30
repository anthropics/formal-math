/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import QL.Prob.Distance.Proportional
import QL.Num.Series.Basic
public import QL.Prob.Pmf.Weighted
public import Mathlib.Analysis.InnerProductSpace.Positive
public import PaperDetails.Common.DiscreteGaussian

/-! # Gaussian masses and discrete Gaussians on a set with a squared norm (P01 A.2, notation)

The mass is `gaussianSum q` and the law is `gaussianLaw q`, where `q x` is the squared norm of `x - c` divided by the
squared width. -/

public section

namespace QL

open Real

variable {α β : Type*}

/-- The Gaussian series of `q` converges. -/
abbrev GaussSummable (q : α → ℝ) : Prop := Summable fun x => exp (-π * q x)

theorem gaussianSum_nonneg (q : α → ℝ) : 0 ≤ gaussianSum q := tsum_nonneg fun _ => (exp_pos _).le

@[sign] theorem gaussianSum_pos [Nonempty α] {q : α → ℝ} (h : GaussSummable q) : 0 < gaussianSum q :=
  h.tsum_pos (fun _ => (exp_pos _).le) (Classical.arbitrary α) (exp_pos _)

theorem gaussianSum_equiv (e : α ≃ β) (q : β → ℝ) : gaussianSum (fun x => q (e x)) = gaussianSum q :=
  e.tsum_eq fun y => exp (-π * q y)

theorem gaussSummable_equiv (e : α ≃ β) {q : β → ℝ} : GaussSummable (fun x => q (e x)) ↔ GaussSummable q :=
  e.summable_iff (f := fun y => exp (-π * q y))

theorem GaussSummable.of_le {q q' : α → ℝ} (h : GaussSummable q) (hle : ∀ x, q x ≤ q' x) : GaussSummable q' :=
  .of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun x => exp_le_exp.2 (by nlinarith [hle x, pi_pos])) h

/-- A larger norm has a smaller mass. -/
theorem gaussianSum_anti {q q' : α → ℝ} (h : GaussSummable q) (hle : ∀ x, q x ≤ q' x) :
    gaussianSum q' ≤ gaussianSum q :=
  (h.of_le hle).tsum_le_tsum (fun x => exp_le_exp.2 (by nlinarith [hle x, pi_pos])) h

/-- The mass of a part is at most the mass of the whole. -/
theorem gaussianSum_comp_le {q : β → ℝ} (h : GaussSummable q) {f : α → β} (hf : Function.Injective f) :
    gaussianSum (fun x => q (f x)) ≤ gaussianSum q :=
  tsum_comp_le_tsum_of_inj h (fun _ => (exp_pos _).le) hf

/-- The mass without the point `o` of norm zero. -/
theorem gaussianSum_sub_one {q : α → ℝ} (h : GaussSummable q) {o : α} (ho : q o = 0) :
    gaussianSum q - 1 = gaussianSum fun x : {x // x ≠ o} => q x := by
  rw [gaussianSum, ← h.sum_add_tsum_subtype_compl {o},
    ← gaussianSum_equiv (Equiv.subtypeEquivRight fun _ => Finset.notMem_singleton)]
  simp [ho, gaussianSum]

/-- The same for a subset `Z` of the points. -/
theorem gaussianSum_diff {q : α → ℝ} {Z : Set α} (h : GaussSummable fun x : Z => q x) {o : α} (mem : o ∈ Z)
    (ho : q o = 0) : (gaussianSum fun x : ↥(Z \ {o}) => q x) = (gaussianSum fun x : Z => q x) - 1 := by
  rw [gaussianSum, gaussianSum, ← h.tsum_add_tsum_sdiff (f := fun x => exp (-π * q x)) (Set.singleton_subset_iff.2 mem)]
  simp [ho]

theorem one_le_gaussianSum {q : α → ℝ} (h : GaussSummable q) {o : α} (ho : q o = 0) : 1 ≤ gaussianSum q :=
  sub_nonneg.1 (gaussianSum_sub_one h ho ▸ gaussianSum_nonneg _)

variable [Nonempty α] {q q' : α → ℝ}

theorem gaussianLaw_real (h : GaussSummable q) (x : α) :
    (gaussianLaw q).real x = exp (-π * q x) / gaussianSum q := by
  unfold gaussianLaw
  exact PMF.real_weighted_ofReal (fun _ => (exp_pos _).le) h (gaussianSum_pos h) x

theorem pr_gaussianLaw (h : GaussSummable q) (A : Set α) :
    (gaussianLaw q).prob A = gaussianSum (fun x : A => q x) / gaussianSum q := by
  simp only [PMF.pr_eq_tsum_subtype, gaussianLaw_real h, tsum_div_const, gaussianSum]

/-- The probability of missing the point `o` of norm zero. -/
theorem pr_gaussianLaw_compl (h : GaussSummable q) {o : α} (ho : q o = 0) :
    (gaussianLaw q).prob {o}ᶜ = (gaussianSum q - 1) / gaussianSum q := by
  rw [PMF.pr_compl, PMF.pr_singleton, gaussianLaw_real h, ho, mul_zero, exp_zero, one_sub_div (gaussianSum_pos h).ne']

theorem ex_gaussianLaw (h : GaussSummable q) (f : α → ℝ) :
    (gaussianLaw q).expectation f = (∑' x, exp (-π * q x) * f x) / gaussianSum q := by
  simp only [PMF.expectation, gaussianLaw_real h, div_mul_eq_mul_div, tsum_div_const]

theorem proportional_gaussianLaw (h : GaussSummable q) :
    Proportional 1 (gaussianLaw q) fun x => .ofReal (exp (-π * q x)) :=
  .of_real_eq (inv_pos.2 (gaussianSum_pos h)) fun x => (gaussianLaw_real h x).trans (div_eq_inv_mul ..)

/-- A discrete Gaussian is carried along a bijection. -/
theorem gaussianLaw_map_equiv [Nonempty β] (e : α ≃ β) {q : β → ℝ} (h : GaussSummable q) :
    (gaussianLaw fun x => q (e x)).map e = gaussianLaw q := by
  refine PMF.ext_real fun y => ?_
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [PMF.real_map_of_injective _ e.injective, gaussianLaw_real ((gaussSummable_equiv e).2 h), gaussianLaw_real h,
    gaussianSum_equiv]

/-- Probabilities for a discrete Gaussian, read along a bijection. -/
theorem pr_gaussianLaw_equiv [Nonempty β] (e : α ≃ β) {q : β → ℝ} (h : GaussSummable q) (B : Set β) :
    (gaussianLaw q).prob B = (gaussianLaw fun x => q (e x)).prob (e ⁻¹' B) := by
  rw [← gaussianLaw_map_equiv e h, PMF.pr_map]

/-- A factor `exp (π (q - q'))` turns the Gaussian series of `q` into that of `q'`. -/
theorem gaussianLaw_real_mul_exp (h : GaussSummable q) (x : α) :
    (gaussianLaw q).real x * exp (π * (q x - q' x)) = exp (-π * q' x) / gaussianSum q := by
  rw [gaussianLaw_real h, div_mul_eq_mul_div, ← exp_add]
  ring_nf

/-- The expectation of `e^(π (q - q'))` is a quotient of masses (P01, proofs of A.2 (b) and A.7). -/
theorem hasSum_gaussianLaw_mul_exp (h : GaussSummable q) (h' : GaussSummable q') :
    HasSum (fun x => (gaussianLaw q).real x * exp (π * (q x - q' x))) (gaussianSum q' / gaussianSum q) := by
  simpa only [gaussianLaw_real_mul_exp h] using! h'.hasSum.div_const (gaussianSum q)

/-- Markov's inequality for this expectation, on an event on which `q' + t ≤ q`. -/
theorem pr_gaussianLaw_le (h : GaussSummable q) (h' : GaussSummable q') {A : Set α} {t : ℝ}
    (hA : ∀ x ∈ A, q' x + t ≤ q x) : (gaussianLaw q).prob A ≤ exp (-π * t) * gaussianSum q' / gaussianSum q := by
  have moment := (hasSum_gaussianLaw_mul_exp h h').mul_left (exp (-π * t))
  simp only [mul_left_comm (exp (-π * t))] at moment
  refine ((gaussianLaw q).pr_le_ex moment.summable (fun _ => by positivity) fun x hx => ?_).trans_eq ?_
  · rw [← exp_add, one_le_exp_iff]
    nlinarith [hA x hx, pi_pos]
  · exact moment.tsum_eq.trans (mul_div_assoc ..).symm

/-- Independent coordinates: the Gaussian of a sum of squared norms is a product. -/
theorem gaussianLaw_sum {α ι : Type} [Fintype ι] [Nonempty α] {q : ι → α → ℝ} (h : ∀ i, GaussSummable (q i)) :
    GaussSummable (fun z : ι → α => ∑ i, q i (z i)) ∧
      (gaussianSum fun z : ι → α => ∑ i, q i (z i)) = ∏ i, gaussianSum (q i) ∧
      (gaussianLaw fun z : ι → α => ∑ i, q i (z i)) = PMF.pi fun i => gaussianLaw (q i) := by
  have e (z : ι → α) : (PMF.pi fun i => gaussianLaw (q i)).real z =
      exp (-π * ∑ i, q i (z i)) / ∏ i, gaussianSum (q i) := by
    simp only [PMF.real_pi, gaussianLaw_real (h _), Finset.prod_div_distrib, Finset.mul_sum, exp_sum]
  have pos : 0 < ∏ i, gaussianSum (q i) := Finset.prod_pos fun i _ => gaussianSum_pos (h i)
  have H := (PMF.pi fun i => gaussianLaw (q i)).hasSum_real.mul_right (∏ i, gaussianSum (q i))
  simp only [e, div_mul_cancel₀ _ pos.ne', one_mul] at H
  exact ⟨H.summable, H.tsum_eq, PMF.ext_real fun z => by rw [e, gaussianLaw_real H.summable, gaussianSum, H.tsum_eq]⟩

end QL
