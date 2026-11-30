/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Runs.Attained
public import QL.Text.Alg.Law.Basic
public import QL.Text.Alg.Runs.History
import QL.Text.Alg.Law.Weights

/-! # The trusted probability `chance` against the bounds `prob` and the laws `Dist` -/

public section

open scoped ENNReal

namespace QL

variable {S : Interface} {α : Type}

namespace Alg

variable {L : Laws S} {O : S.Oracle} {K : ∀ q, PMF (S.Answer q)} {t : Alg S α} {A : Set α} {μ : PMF α}

open Classical in
private theorem measure_eq (n) : (t.run O n [] 0).toOuterMeasure {x | ∃ a ∈ A, x.out = some a} =
    ∑' x, t.run O n [] 0 x * x.cost 0 0 fun a => if a ∈ A then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun ⟨o, _, _⟩ => ?_
  cases o <;> simp [Run.cost, Set.indicator_apply]

private theorem iSup_le_prob_of_calls (hO : ∀ n, Run.CallsIn (t.run O n [] 0) fun h q => O h q ∈ L q) :
    ⨆ n, (t.run O n [] 0).toOuterMeasure {x | ∃ a ∈ A, x.out = some a} ≤ t.prob L (· ∈ A) :=
  iSup_le fun n => (measure_eq n).trans_le ((expectation_le_wp_of_calls (hO n) ..).trans_eq (by simp [prob_def]))

private theorem iSup_le_prob (hO : ∀ h q, O h q ∈ L q) :
    ⨆ n, (t.run O n [] 0).toOuterMeasure {x | ∃ a ∈ A, x.out = some a} ≤ t.prob L (· ∈ A) :=
  iSup_le_prob_of_calls fun _ _ _ _ _ _ => hO ..

private theorem ofReal_chance :
    .ofReal (t.chance O A) = ⨆ n, (t.run O n [] 0).toOuterMeasure {x | ∃ a ∈ A, x.out = some a} :=
  ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((iSup_le_prob (L := fun _ => Set.univ) fun _ _ => trivial).trans prob_le_one))

theorem chance_nonneg : 0 ≤ t.chance O A := ENNReal.toReal_nonneg

/-- The probability for one oracle is below the bound for its class. -/
theorem ofReal_chance_le (hO : ∀ h q, O h q ∈ L q) : .ofReal (t.chance O A) ≤ t.prob L (· ∈ A) :=
  ENNReal.ofReal_toReal_le.trans (iSup_le_prob hO)

theorem chance_le (hO : ∀ h q, O h q ∈ L q) {r : ℝ} (hr : 0 ≤ r) (h : t.prob L (· ∈ A) ≤ .ofReal r) :
    t.chance O A ≤ r := (ENNReal.ofReal_le_ofReal_iff hr).1 ((ofReal_chance_le hO).trans h)

/-- The same if only the calls that are made are answered with laws in `L`. -/
theorem chance_le_of_calls (hO : ∀ n, Run.CallsIn (t.run O n [] 0) fun h q => O h q ∈ L q) {r : ℝ} (hr : 0 ≤ r)
    (h : t.prob L (· ∈ A) ≤ .ofReal r) : t.chance O A ≤ r :=
  ENNReal.toReal_le_of_le_ofReal hr ((iSup_le_prob_of_calls hO).trans h)

theorem chance_le_one : t.chance O A ≤ 1 :=
  chance_le (L := fun _ => Set.univ) (fun _ _ => trivial) zero_le_one (prob_le_one.trans_eq ENNReal.ofReal_one.symm)

/-- If the expected price of the rounds is finite, the output is in `A` unless it is outside. -/
theorem one_le_chance_add_of_stopped {τ c y : ℝ≥0∞} (pos : τ ≠ 0) (fin : c ≠ ⊤)
    (stopped : ∀ n, (t.run O n [] 0).toOuterMeasure {x | x.out = none} * (n * τ) ≤ c)
    (outside : ∀ n, (t.run O n [] 0).toOuterMeasure {x | ∃ a ∈ Aᶜ, x.out = some a} ≤ y) :
    1 ≤ .ofReal (t.chance O A) + y := by
  rw [ofReal_chance]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ε * τ) (by simp [hε.ne', pos]) fin
  have rare : (t.run O n [] 0).toOuterMeasure {x | x.out = none} ≤ ε := by
    by_contra! more
    refine hn.not_ge (le_trans ?_ (stopped n))
    grw [← more]
    exact le_of_eq (by ring)
  have cover : Set.univ ⊆ {x : Run S α | ∃ a ∈ A, x.out = some a} ∪ {x | ∃ a ∈ Aᶜ, x.out = some a} ∪
      {x | x.out = none} := fun ⟨o, _, _⟩ _ => by cases o <;> simp [em]
  refine (((t.run O n [] 0).toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)).ge.trans
    ((MeasureTheory.measure_mono cover).trans ((MeasureTheory.measure_union_le ..).trans ?_))
  exact add_le_add ((MeasureTheory.measure_union_le ..).trans (add_le_add (le_iSup_of_le n le_rfl) (outside n))) rare

/-- An algorithm with a finite expected number of rounds returns an output in `A` unless it returns one outside. -/
theorem one_le_chance_add (hO : ∀ h q, O h q ∈ L q) (halts : t.wp (L.fn 0) 1 0 ≠ ⊤) :
    1 ≤ .ofReal (t.chance O A) + t.prob L (· ∉ A) :=
  one_le_chance_add_of_stopped one_ne_zero halts (fun _ => by simpa using stopped_mul_le (h := []) (r := 0) hO)
    fun n => (le_iSup_of_le n le_rfl).trans (iSup_le_prob (A := Aᶜ) hO)

theorem le_chance (hO : ∀ h q, O h q ∈ L q) (halts : t.wp (L.fn 0) 1 0 ≠ ⊤) {r : ℝ} (hr : 0 ≤ r)
    (h : t.prob L (· ∉ A) ≤ .ofReal r) : 1 - r ≤ t.chance O A := by
  have := (one_le_chance_add hO halts).trans (add_le_add_right h _)
  rw [← ENNReal.ofReal_add chance_nonneg hr, ← ENNReal.ofReal_one,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg chance_nonneg hr)] at this
  linarith

/-- A lower bound for what each call of `O` yields gives one for the probability. -/
theorem wp_le_chance {E : Fn S} (hE : ∀ h q g, E q g ≤ ∑' a, O h q a * g a) :
    t.wp E 0 (A.indicator 1) ≤ .ofReal (t.chance O A) := by
  rw [ofReal_chance]
  refine (wp_le_run (p := 0) (by simpa using hE) ..).trans_eq (iSup_congr fun n => ?_)
  exact (measure_eq n).symm

/-- If the algorithm terminates with probability one, the output is in `A` unless it is outside. -/
theorem le_chance_of_ends (ends : t.chance O .univ = 1) : 1 - t.chance O Aᶜ ≤ t.chance O A := by
  rw [sub_le_iff_le_add, ← ends, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg chance_nonneg chance_nonneg),
    ENNReal.ofReal_add chance_nonneg chance_nonneg, ofReal_chance, ofReal_chance, ofReal_chance]
  have cover : {x : Run S α | ∃ a ∈ Set.univ, x.out = some a} ⊆
      {x | ∃ a ∈ A, x.out = some a} ∪ {x | ∃ a ∈ Aᶜ, x.out = some a} := fun ⟨o, _, _⟩ => by cases o <;> simp [em]
  exact iSup_le fun n => (MeasureTheory.measure_mono cover).trans ((MeasureTheory.measure_union_le ..).trans
    (add_le_add (le_iSup_of_le n le_rfl) (le_iSup_of_le n le_rfl)))

/-- For an oracle without memory the bound is the probability. -/
theorem chance_fresh : t.chance (.fresh K) A = (t.prob (.one K) (· ∈ A)).toReal := by
  refine congrArg ENNReal.toReal (le_antisymm (iSup_le_prob (L := .one K) fun _ _ => rfl) ?_)
  refine wp_le_of_run (L := .one K) (fun q => ⟨_, rfl⟩) fun O hO n => ?_
  obtain rfl : O = .fresh K := funext₂ hO
  exact le_iSup_of_le n (measure_eq n).ge

theorem Law.chance (h : t.Dist (.one K) μ) : t.chance (.fresh K) A = μ.prob A := by
  rw [chance_fresh, h.prob, ENNReal.toReal_ofReal (PMF.pr_nonneg ..)]; rfl

theorem Law.distributed (h : t.Dist (.one K) μ) : t.Distributed (.fresh K) μ := fun a => by
  rw [h.chance, PMF.prob, PMF.toOuterMeasure_apply_singleton, PMF.real]

/-- For an oracle without memory, the trusted law is the law. -/
theorem Distributed.dist (h : t.Distributed (.fresh K) μ) : t.Dist (.one K) μ := by
  obtain ⟨w, hw⟩ := exists_weights (O := K) t
  have weight (a) : t.prob (.one K) (· ∈ ({a} : Set α)) = w a := by
    rw [prob_def, hw, tsum_eq_single a fun b ne => by simp [ne]]
    simp
  have same (a) : w a = μ a := by
    have real := (h a).symm.trans chance_fresh
    rw [weight, PMF.real] at real
    exact (ENNReal.toReal_eq_toReal_iff' (weight a ▸ ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)
      (μ.apply_ne_top a)).1 real.symm
  exact fun f => (hw f).trans (tsum_congr fun a => by rw [same])

end Alg

end QL
