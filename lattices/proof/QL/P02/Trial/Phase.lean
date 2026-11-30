/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.Trial.Perturb
public import QL.Algo.Lattice.Basis.Lists
import QL.Run.Short.Lists
import QL.Num.Special.Exp
import QL.Prob.Tail.Hoeffding
import QL.Prob.Tail.Growth
import QL.Analysis.Matrix.OpNorm
public import QLStatement.P02.Lemmas.Notions
public import QL.Text.Alg.Law.Basic
import QL.Prob.Measure.Bounded
import QL.Lattice.Euclid.Flag.Basic
import QL.Prob.Pmf.Bits

/-! # Paper 2: repeated runs of a trial (Proposition 6.3, Lemma 8.2, Remark 8.6)

Independent runs: Hoeffding's inequality, comparison with independent events, the Chernoff bound. Runs whose laws
depend on what precedes (`Rare`): the martingale forms. The deterministic part (`cover`) is common. -/

public section

open scoped ENNReal

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory Matrix

attribute [sign] TrialParams

variable {n : ℕ}

/-- The conclusion of Proposition 6.3 for the procedures with laws in `L`. -/
@[expose] def PhaseBound (ε : ℝ) (P : ℚ) (κ l : ℝ) (J : ℕ) (L : Laws (trialSig n)) (B : List (QVec n)) (s : ℚ) : Prop :=
  (runTrials J B s).prob L (fun o => ¬PhaseGood ε P κ B s (matR (meanQ o)) (Set.range (fam (listQ o)))) ≤
    .ofReal (exp (-l))

/-- The conclusion of Lemma 8.2 for the procedures with laws in `L`. -/
@[expose]
def StepBound (ε : ℝ) (b P : ℚ) (κ l : ℝ) (J : ℕ) (L : Laws (trialSig n)) (B : List (QVec n)) (s : ℚ) : Prop :=
  ∀ f ∈ dual (latL B), ∀ v ∈ latL B, ⟪f, v⟫_ℝ = 1 → P * integerSmoothing ε * ‖v‖ ≤ s →
    stepC * (b * s * ‖f‖ + l) / κ ≤ J →
    (runTrials J B s).prob L (fun o => ¬(PhaseGood ε P κ B s (matR (meanQ o)) (Set.range (fam (listQ o))) ∧
      StepGood κ f (matR (meanQ o)) (Set.range (fam (listQ o))))) ≤ .ofReal (2 * exp (-l))

private theorem lintegral_realLaw (μ : PMF (QOut n)) (f : TrialOut n → ℝ≥0∞) :
    ∫⁻ o, f o ∂realLaw μ = ∑' a, μ a * f (matR a.1, a.2) := by
  rw [realLaw, PMF.lintegral_toMeasure, PMF.tsum_map_mul]
  rfl

theorem of_ae_realLaw {μ : PMF (QOut n)} {P : TrialOut n → Prop} (h : ∀ᵐ o ∂realLaw μ, P o) {a} (ha : μ a ≠ 0) :
    P (matR a.1, a.2) := by
  by_contra hP
  refine ha (nonpos_iff_eq_zero.1 ?_)
  calc μ a = μ.toOuterMeasure {a} := (PMF.toOuterMeasure_apply_singleton ..).symm
    _ ≤ μ.toOuterMeasure ((fun o => ((matR o.1, o.2) : TrialOut n)) ⁻¹' {o | ¬P o}) := measure_mono (by simpa using hP)
    _ = (μ.map fun o => ((matR o.1, o.2) : TrialOut n)).toOuterMeasure {o | ¬P o} :=
      (PMF.toOuterMeasure_map_apply ..).symm
    _ ≤ realLaw μ {o | ¬P o} := PMF.toOuterMeasure_apply_le_toMeasure_apply ..
    _ = 0 := ae_iff.1 h

theorem mem_listQ {o : List (QOut n)} {u} : u ∈ listQ o ↔ ∃ x ∈ o, x.2 = some u := List.mem_filterMap

variable {ε κ K l : ℝ} {b P s : ℚ} {B : List (QVec n)} {J : ℕ} {f v : Vec (Fin n)} {L : Set (Measure (TrialOut n))}

/-! ## A quantity that grows with each run -/

/-- Until the goal `done` is reached, `φ` grows when a vector outside `X` is returned. -/
private structure Grows (done : Set (Vec (Fin n)) → Prop) (φ : Set (Vec (Fin n)) → ℕ)
    (X : Set (Vec (Fin n)) → Set (Vec (Fin n))) : Prop where
  done : Monotone done
  le : ∀ {S S'}, S ⊆ S' → S'.Finite → φ S ≤ φ S'
  lt : ∀ {S S'}, S ⊆ S' → S'.Finite → ∀ u ∈ S', u ∉ X S → φ S < φ S'

/-- The span of the vectors returned so far. -/
private theorem grows_span (N : Submodule ℤ (Vec (Fin n))) :
    Grows (fun S => ∀ y ∈ N, y ∈ span ℝ S) (fun S => finrank ℝ (span ℝ S)) fun S => span ℝ S where
  done _ _ le h y hy := span_mono le (h y hy)
  le le _ := finrank_mono (span_mono le)
  lt le _ _ hu fresh := finrank_lt_finrank_of_lt ((span_mono le).lt_of_ne fun e => fresh (e ▸ subset_span hu))

/-- Two of the values of `⟨f, ·⟩` on `S` differ by `1`. -/
private abbrev HasStep (f : Vec (Fin n)) (S : Set (Vec (Fin n))) : Prop := ∃ u ∈ S, ∃ u' ∈ S, ⟪f, u⟫_ℝ - ⟪f, u'⟫_ℝ = 1

/-- The values of `⟨f, ·⟩` at the vectors returned so far. -/
private theorem grows_values (f : Vec (Fin n)) :
    Grows (HasStep f) (fun S => ((⟪f, ·⟫_ℝ) '' S).ncard) fun S => {y | ⟪f, y⟫_ℝ ∈ (⟪f, ·⟫_ℝ) '' S} where
  done _ _ le := fun ⟨u, hu, u', hu', e⟩ => ⟨u, le hu, u', le hu', e⟩
  le le fin := Set.ncard_le_ncard (Set.image_mono le) (fin.image _)
  lt le fin u hu fresh :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (Set.image_mono le)).2 ⟨_, ⟨u, hu, rfl⟩, fresh⟩) (fin.image _)

private theorem setOut_subset_cons (ω : Fin J → TrialOut n) (a) : setOut ω ⊆ setOut (Fin.cons a ω) :=
  fun _ ⟨j, h⟩ => ⟨j.succ, h⟩

private theorem finite_setOut (ω : Fin J → TrialOut n) : (setOut ω).Finite := by
  have returned : {u | some u ∈ Set.range fun j => (ω j).2}.Finite :=
    (Set.finite_range _).preimage (Option.some_injective _).injOn
  exact (returned.image toSpace).subset fun _ ⟨j, u, e, e'⟩ => ⟨u, ⟨j, e⟩, e'⟩

private theorem measurable_setOut {β : Type} [MeasurableSpace β] (G : Set (Vec (Fin n)) → β) :
    Measurable fun ω : Fin J → TrialOut n => G (setOut ω) :=
  (Measurable.of_discrete (f := fun r : Fin J → Ret n => G {v | ∃ j u, r j = some u ∧ toSpace u = v})).comp
    (measurable_pi_iff.2 fun j => (measurable_pi_apply j).snd)

/-- The vector that a run returns, if any. -/
private def returned (a : TrialOut n) : Set (Vec (Fin n)) := toSpace '' {u | a.2 = some u}

private theorem finite_union_returned {S : Set (Vec (Fin n))} (fin : S.Finite) (a) : (S ∪ returned a).Finite :=
  fin.union (.image _ (Set.Subsingleton.finite fun _ _ _ _ => by grind))

/-- One run, as a step on the set of the vectors returned so far. -/
private noncomputable def oneRun (μ : Measure (TrialOut n)) (_ : Unit) (S : Set (Vec (Fin n))) :
    Expect (Set (Vec (Fin n))) := fun g => ∫⁻ a, g (S ∪ returned a) ∂μ

/-- The runs, one after the other. -/
private theorem seq_eq_rounds (μ : Measure (TrialOut n)) (J S g) :
    Expect.seq (fun _ : Fin J => lintegral μ) (fun ω => g (S ∪ setOut ω)) =
      Expect.rounds (oneRun μ) (List.replicate J ()) S g := by
  induction J generalizing S with
  | zero => simp [Expect.seq, Expect.rounds, setOut]
  | succ J ih =>
    have cons (a) (ω : Fin J → TrialOut n) : setOut (Fin.cons a ω) = returned a ∪ setOut ω := by
      ext
      simp [setOut, returned, Fin.exists_fin_succ]
    simp only [Expect.seq, Expect.rounds, List.replicate_succ, cons, ← Set.union_assoc, ← ih]
    rfl

open Classical in
/-- The quantity `φ`, cut off at `m`; it is `m` when the goal is reached. -/
private noncomputable def progress (done : Set (Vec (Fin n)) → Prop) (φ : Set (Vec (Fin n)) → ℕ) (m : ℕ)
    (S : Set (Vec (Fin n))) : ℕ :=
  if done S then m else min (φ S) m

/-- Until the goal is reached, the next run increases `φ` with probability at least `p`. -/
private theorem Grows.oneRun {done φ X} (hg : Grows done φ X) {μ : Measure (TrialOut n)} [IsProbabilityMeasure μ]
    {p : ℝ} (likely : ∀ S, ¬done S → p ≤ μ.real (Outside (X S))) (m : ℕ) {S} (fin : S.Finite) :
    Expect.Grows Set.Finite (progress done φ m) (Set.Iio m) (.ofReal (1 - p)) S (oneRun μ () S) := by
  have finite := finite_union_returned fin
  have mono (a) : progress done φ m S ≤ progress done φ m (S ∪ returned a) := by
    have stays : done S → done (S ∪ returned a) := hg.done Set.subset_union_left
    grind [progress, hg.le Set.subset_union_left (finite a)]
  refine ⟨(Expect.affine_lintegral μ).comap _, fun _ _ le => lintegral_mono fun a => le _ (finite a) (mono a),
    fun lt => ?_⟩
  have open_ : ¬done S := by grind [progress]
  refine ((Expect.affine_lintegral μ).pr_mono (Q := (· ∈ (Outside (X S))ᶜ)) ?_).trans ?_
  · rintro a same ⟨u, e, hu⟩
    have grows : φ S < φ (S ∪ returned a) := hg.lt Set.subset_union_left (finite a) _ (.inr ⟨u, e, rfl⟩) hu
    grind [progress]
  · grw [Expect.pr_lintegral μ (measurableSet_outside _).compl, likely S open_, ← ofReal_measureReal,
      probReal_compl_eq_one_sub (measurableSet_outside _)]

/-- The comparison with `J` independent events of law `ν`, of which fewer than `m` occur. -/
private theorem Grows.measure_le {done φ X} (hg : Grows done φ X) {μ : Measure (TrialOut n)} [IsProbabilityMeasure μ]
    {ν : PMF Bool} (likely : ∀ S, ¬done S → ν.real true ≤ μ.real (Outside (X S))) (m : ℕ) :
    (Measure.pi fun _ : Fin J => μ) {ω | ¬done (setOut ω) ∧ φ (setOut ω) < m} ≤
      .ofReal ((ν.successes J).prob {j | j < m}) := by
  let few (S) : Prop := progress done φ m S ∈ Set.Iio m
  have measurable : MeasurableSet {ω : Fin J → TrialOut n | few (∅ ∪ setOut ω)} :=
    (measurable_setOut fun S => few (∅ ∪ S)).setOf
  calc _ ≤ (Measure.pi fun _ : Fin J => μ) {ω | few (∅ ∪ setOut ω)} :=
        measure_mono fun ω hω => by simp [few, progress, hω.1, hω.2]
    _ ≤ (Expect.rounds (P02.oneRun μ) (List.replicate J ()) ∅).pr few := by
        refine (Expect.pr_lintegral _ measurable).ge.trans ((Expect.lintegral_pi_le_seq ..).trans_eq ?_)
        rw [Expect.pr, ← seq_eq_rounds]
        rfl
    _ ≤ _ := by
        refine (Expect.pr_rounds_le (isLowerSet_Iio m) (fun _ _ _ => hg.oneRun likely m) Set.finite_empty).trans ?_
        rw [List.length_replicate]
        exact ENNReal.ofReal_le_ofReal (PMF.pr_mono _ fun _ => (Nat.le_add_left ..).trans_lt)

/-- The traces of the conditional means are small on average. -/
private def SmallTraces (κ : ℝ) (μ : Fin J → Measure (TrialOut n)) : Prop :=
  ∑ j, (meanMat (μ j) (·.1)).trace ≤ J * (0.26 * κ)

/-- If `tr E[R] ≤ 0.26 κ`, then a run increases `φ` with probability at least `κ / 14`; the Chernoff bound. -/
private theorem Grows.measure_le_exp {done φ X} (hg : Grows done φ X) {μ : Measure (TrialOut n)}
    [IsProbabilityMeasure μ] (hκ : κ ∈ Set.Ioc 0 1) (hJ : 0 < J)
    (h : ∀ S, ¬done S → κ ≤ (meanMat μ (·.1)).trace + 10 * μ.real (Outside (X S))) (m : ℕ) :
    (Measure.pi fun _ : Fin J => μ) {ω | SmallTraces κ (fun _ : Fin J => μ) ∧ ¬done (setOut ω) ∧ φ (setOut ω) < m} ≤
      .ofReal (exp (m - J * (κ / 14) / 2)) := by
  by_cases small : SmallTraces κ fun _ : Fin J => μ
  swap
  · simp [small]
  have trace_le : (meanMat μ (·.1)).trace ≤ 0.26 * κ := by simpa [SmallTraces, hJ] using small
  have chance : (PMF.bernoulliReal (κ / 14)).real true = κ / 14 :=
    (PMF.real_bernoulliReal ⟨by linarith [hκ.1], by linarith [hκ.2]⟩).1
  have likely (S) (hS : ¬done S) : κ / 14 ≤ μ.real (Outside (X S)) := by linarith [h S hS, hκ.1]
  have chernoff : ((PMF.bernoulliReal (κ / 14)).successes J).prob {j | j < m} ≤ exp (m - J * (κ / 14) / 2) :=
    (PMF.pr_successes_lt _ J m).trans_eq (by rw [chance])
  simp only [small, true_and]
  exact (hg.measure_le (fun S hS => chance.trans_le (likely S hS)) m).trans (ENNReal.ofReal_le_ofReal chernoff)

/-- If the traces are small on average, the lower bounds that (Subspace avoidance) gives for the probabilities of a
vector outside a set add up to at least `J κ / 14`. -/
private theorem SmallTraces.le_sum {μ : Fin J → Measure (TrialOut n)} (small : SmallTraces κ μ) (hκ : 0 < κ) :
    J * κ / 14 ≤ ∑ j, (κ - (meanMat (μ j) (·.1)).trace) / 10 := by
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  unfold SmallTraces at small
  linarith [mul_nonneg J.cast_nonneg hκ.le]

/-- The vectors that the runs before the run `j` have returned; the latest run has the index `0`. -/
@[expose] def earlier (ω : Fin J → TrialOut n) (j : Fin J) : Set (Vec (Fin n)) :=
  {v | ∃ i, j < i ∧ ∃ u, (ω i).2 = some u ∧ toSpace u = v}

open Classical in
/-- The number of runs that return a vector outside `X S`, where `S` is the set of the vectors returned before. -/
@[expose] noncomputable def escapes (X : Set (Vec (Fin n)) → Set (Vec (Fin n))) (ω : Fin J → TrialOut n) : ℕ :=
  ∑ j, if ω j ∈ Outside (X (earlier ω j)) then 1 else 0

private theorem earlier_cons_zero (a) (ω : Fin J → TrialOut n) : earlier (Fin.cons a ω) 0 = setOut ω := by
  ext
  simp [earlier, setOut, Fin.exists_fin_succ]

private theorem earlier_cons_succ (a) (ω : Fin J → TrialOut n) (j) : earlier (Fin.cons a ω) j.succ = earlier ω j := by
  ext
  simp [earlier, Fin.exists_fin_succ]

open Classical in
private theorem escapes_cons (X a) (ω : Fin J → TrialOut n) :
    escapes X (Fin.cons a ω) = (if a ∈ Outside (X (setOut ω)) then 1 else 0) + escapes X ω := by
  simp only [escapes, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, earlier_cons_zero, earlier_cons_succ]

open Classical in
/-- An event `E` that halves a quantity makes up for the factor `e^(Pr[E] / 2)`. -/
private theorem lintegral_half_le {ν : Measure (TrialOut n)} [IsProbabilityMeasure ν] {E : Set (TrialOut n)}
    (hE : MeasurableSet E) (x : ℝ) (e : ℕ) :
    ∫⁻ a, .ofReal (exp (x + ν.real E / 2) * 2⁻¹ ^ ((if a ∈ E then 1 else 0) + e)) ∂ν ≤ .ofReal (exp x * 2⁻¹ ^ e) := by
  set p := ν.real E
  set C := exp (x + p / 2) * 2⁻¹ ^ e with hC
  have nonneg : 0 ≤ C := by positivity
  have mean : p * (C / 2) + (1 - p) * C ≤ exp x * 2⁻¹ ^ e :=
    calc _ = (1 - p / 2) * C := by ring
      _ ≤ exp (-(p / 2)) * C := by gcongr; exact one_sub_le_exp_neg _
      _ = _ := by rw [hC, ← mul_assoc, ← exp_add, neg_add_cancel_comm_assoc]
  refine le_trans (lintegral_le_of_two hE (by positivity) (half_le_self nonneg) le_rfl
    (fun a ha => ENNReal.ofReal_le_ofReal ?_) fun a => ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal mean)
  · rw [ite_eq_left ha, hC]
    exact le_of_eq (by ring)
  · grw [half_pow_le (Nat.le_add_left e _)]

/-- The martingale form of the Chernoff bound: the conditional probabilities of an escape add up to at least `A`, and
at most `m` runs escape. -/
private theorem rare_escapes (X) (A m : ℝ) (h : ∀ μ ∈ L, IsProbabilityMeasure μ) :
    Rare L J (fun μ ω => A ≤ ∑ j, (μ j).real (Outside (X (earlier ω j))) ∧ escapes X ω ≤ m)
      (.ofReal (exp (m - A / 2))) := by
  let F {k} (μ : Fin k → Measure (TrialOut n)) (ω : Fin k → TrialOut n) : ℝ≥0∞ :=
    .ofReal (exp (m - A / 2 + ∑ j, (μ j).real (Outside (X (earlier ω j))) / 2) * 2⁻¹ ^ escapes X ω)
  refine ⟨fun _ => F, fun k μ => ?_, fun k μ ω ν hν => ?_, fun μ ω => by simp [F, escapes], fun μ ω ⟨sum, few⟩ => ?_⟩
  · exact (Measurable.of_discrete (f := fun r : Fin k → Ret n => F μ fun j => (0, r j))).comp
      (measurable_pi_iff.2 fun j => (measurable_pi_apply j).snd)
  · have := h ν hν
    simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, earlier_cons_zero, earlier_cons_succ, escapes_cons,
      add_comm (ν.real _ / 2), ← add_assoc]
    exact lintegral_half_le (measurableSet_outside _) ..
  · simp only [F, ENNReal.one_le_ofReal, ← Finset.sum_div]
    grw [← exp_neg_le_half_pow le_rfl, ← exp_add]
    exact one_le_exp (by linarith)

/-- If the goal is not reached, then the probabilities of an escape add up to at least `J κ / 14`, and each escape
increases `φ`. -/
private theorem Grows.escapes {done φ X} (hg : Grows done φ X) (hκ : 0 < κ) {μ : Fin J → Measure (TrialOut n)}
    (h : ∀ j S, ¬done S → κ ≤ (meanMat (μ j) (·.1)).trace + 10 * (μ j).real (Outside (X S))) (small : SmallTraces κ μ)
    {ω : Fin J → TrialOut n} (open_ : ¬done (setOut ω)) :
    J * (κ / 14) ≤ ∑ j, (μ j).real (Outside (X (earlier ω j))) ∧ escapes X ω ≤ φ (setOut ω) := by
  constructor
  · refine (mul_div_assoc ..).ge.trans ((small.le_sum hκ).trans (Finset.sum_le_sum fun j _ => ?_))
    have subset : earlier ω j ⊆ setOut ω := fun _ ⟨i, _, returned⟩ => ⟨i, returned⟩
    linarith [h j (earlier ω j) fun reached => open_ (hg.done subset reached)]
  clear h small open_ μ
  induction ω using Fin.consInduction with
  | elim0 => simp [P02.escapes]
  | cons a ω ih =>
    rw [escapes_cons]
    split_ifs with outside
    · obtain ⟨u, e, hu⟩ := outside
      have grows := hg.lt (setOut_subset_cons ω a) (finite_setOut _) _ ⟨0, u, e, rfl⟩ hu
      omega
    · exact (zero_add _).trans_le (ih.trans (hg.le (setOut_subset_cons ω a) (finite_setOut _)))

open Classical in
/-- PAPER. P02 Remark 8.6, fourth sentence; `μ j` is the conditional law of the run `j` and `ω j` its output, the latest
run having the index `0`. If the mean of the traces is at most `0.26 κ` and `N ⊄ span 𝒮`, then the probabilities of a
vector outside the span of the earlier ones add up to at least `J κ / 14`, whereas fewer than `n` runs return such a
vector. -/
theorem escapes_of_small_traces {μ : Fin J → Measure (TrialOut n)} (h : ∀ j, IsTrial ε b P κ K B s (μ j)) (hκ : 0 < κ)
    (small : ∑ j, (meanMat (μ j) (·.1)).trace ≤ J * (0.26 * κ)) {ω : Fin J → TrialOut n}
    (missing : ¬∀ y ∈ smoothTerm ε (latL B) (s / P), y ∈ span ℝ (setOut ω)) :
    let outside (j : Fin J) := Outside (span ℝ {v | ∃ i, j < i ∧ ∃ u, (ω i).2 = some u ∧ toSpace u = v})
    J * (κ / 14) ≤ ∑ j, (μ j).real (outside j) ∧ ∑ j, (if ω j ∈ outside j then 1 else 0) < n := by
  have proper : span ℝ (setOut ω) < ⊤ := lt_top_iff_ne_top.2 fun top => missing fun y _ => top ▸ mem_top
  refine ((grows_span _).escapes hκ (fun j _ => (h j).dich _) small missing).imp_right (·.trans_lt ?_)
  simpa using finrank_lt_finrank_of_lt proper

/-- Integers of absolute value at most `x`, no two of which are consecutive. -/
private theorem ncard_le_of_not_consecutive {V : Set ℝ} {x : ℝ} (hx : 0 ≤ x) (h : ∀ v ∈ V, (∃ z : ℤ, v = z) ∧ |v| ≤ x)
    (h' : ∀ v ∈ V, ∀ v' ∈ V, v - v' ≠ 1) : V.ncard ≤ x + 1 := by
  have floor (v) (hv : v ∈ V) : (⌊v⌋ : ℝ) = v ∧ -(⌊x⌋₊ : ℤ) ≤ ⌊v⌋ ∧ ⌊v⌋ ≤ ⌊x⌋₊ := by
    obtain ⟨⟨z, rfl⟩, le⟩ := h v hv
    have abs_le : z.natAbs ≤ ⌊x⌋₊ := Nat.le_floor (by rwa [Nat.cast_natAbs, Int.cast_abs])
    rw [Int.floor_intCast]
    exact ⟨rfl, by omega, by omega⟩
  have ne {v v'} (hv : v ∈ V) (hv' : v' ∈ V) : ⌊v⌋ - ⌊v'⌋ ≠ 1 := by
    refine fun e => h' v hv v' hv' ?_
    rw [← (floor v hv).1, ← (floor v' hv').1]
    exact_mod_cast e
  let half (v : ℝ) : ℕ := ((⌊v⌋ + ⌊x⌋₊) / 2).toNat
  have maps : ∀ v ∈ V, half v ∈ (Finset.range (⌊x⌋₊ + 1) : Set ℕ) := fun v hv => by
    obtain ⟨-, lo, hi⟩ := floor v hv
    simp only [half, Finset.coe_range, Set.mem_Iio]
    omega
  have inj : V.InjOn half := fun v hv v' hv' e => by
    obtain ⟨eq, lo, -⟩ := floor v hv
    obtain ⟨eq', lo', -⟩ := floor v' hv'
    have same : ⌊v⌋ = ⌊v'⌋ := by
      have ne₁ : ⌊v⌋ - ⌊v'⌋ ≠ 1 := ne hv hv'
      have ne₂ : ⌊v'⌋ - ⌊v⌋ ≠ 1 := ne hv' hv
      simp only [half] at e
      omega
    rw [← eq, ← eq', same]
  have card : V.ncard ≤ ⌊x⌋₊ + 1 := by
    rw [← Finset.card_range (⌊x⌋₊ + 1), ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn half maps inj
  calc (V.ncard : ℝ) ≤ ⌊x⌋₊ + 1 := by exact_mod_cast card
    _ ≤ x + 1 := by gcongr; exact Nat.floor_le hx

/-- (Differences) for the vectors at which `⟨f, ·⟩` has one of the values that have occurred. -/
private theorem spread_values {μ : Measure (TrialOut n)} (h : IsTrial ε b P κ K B s μ) (hs : Spread ε P κ B s μ)
    (hv : v ∈ latL B) (e : ⟪f, v⟫_ℝ = 1) (le : P * integerSmoothing ε * ‖v‖ ≤ s) {S : Set (Vec (Fin n))}
    (hS : ¬HasStep f S) :
    κ ≤ (meanMat μ (·.1)).trace + 10 * μ.real (Outside {y | ⟪f, y⟫_ℝ ∈ (⟪f, ·⟫_ℝ) '' S}) := by
  have := h.prob
  set X := {y | ⟪f, y⟫_ℝ ∈ (⟪f, ·⟫_ℝ) '' S}
  have v0 : v ≠ 0 := by
    rintro rfl
    simp at e
  have free : ∀ x ∈ X ∩ latL B, x + v ∉ X ∩ latL B := by
    rintro x ⟨⟨u', hu', e' : ⟪f, u'⟫_ℝ = _⟩, -⟩ ⟨⟨u, hu, e'' : ⟪f, u⟫_ℝ = _⟩, -⟩
    exact hS ⟨u, hu, u', hu', by rw [e', e'', inner_add_right, e, add_sub_cancel_left]⟩
  have outside : μ.real (Outside (X ∩ latL B)) ≤ μ.real (Outside X) := by
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
    filter_upwards [h.vec] with o ho
    rintro ⟨u, eu, hu⟩
    exact ⟨u, eu, fun h => hu ⟨h, (ho u eu).1⟩⟩
  linarith [hs v hv v0 le _ Set.inter_subset_right free]

/-- Proof of Lemma 8.2: while no two of the integers `⟨f, u⟩` differ by `1`, they take at most `r ‖f‖ + 1` values. -/
private theorem ncard_values_le (hf : f ∈ dual (latL B)) {r : ℝ} (hr : 0 ≤ r) {S : Set (Vec (Fin n))}
    (mem : ∀ u ∈ S, u ∈ latL B ∧ ‖u‖ ≤ r) (hS : ¬HasStep f S) : ((⟪f, ·⟫_ℝ) '' S).ncard ≤ r * ‖f‖ + 1 := by
  refine ncard_le_of_not_consecutive (by positivity) ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨(mem_dual.1 hf).2 u (mem u hu).1, (abs_real_inner_le_norm ..).trans ?_⟩
    grw [(mem u hu).2, mul_comm]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩ e
    exact hS ⟨u, hu, u', hu', e⟩

theorem TrialPair.nonneg (hb : 0 < b) (hB : TrialPair b B s) : (0 : ℝ) ≤ b * s := by
  have width : (0 : ℝ) ≤ s := le_trans (by positivity [maxGramSchmidtNorm_nonneg (fam B)]) hB.le
  positivity

/-! ## The proofs -/

/-- The number `t = κ / (60 n^(5/2))`. -/
private noncomputable def tol (n : ℕ) (κ : ℝ) : ℝ := κ / (60 * n ^ 2 * √n)

section
variable (hp : TrialParams n ε b P κ K)
include hp

private theorem tol_pos : 0 < tol n κ := by
  unfold tol
  positivity [hp.kappa_pos, hp.two_le]

variable {E R : Matrix (Fin n) (Fin n) ℝ}

/-- Case (a): the column with the largest diagonal entry; `E` is the expectation. -/
private theorem nearOrth_col (close : ∀ i j, |R i j - E i j| ≤ tol n κ) {W : Submodule ℝ (Vec (Fin n))}
    (blind : ∀ w ∈ W, ‖lin Eᵀ w‖ ≤ κ * ‖w‖ / (100 * n ^ 2)) (large : κ / 4 ≤ R.trace) {j}
    (top : ∀ i, R i i ≤ R j j) :
    (WithLp.toLp 2 (R.col j) : Vec (Fin n)) ≠ 0 ∧ NearOrth (WithLp.toLp 2 (R.col j)) W := by
  have hκ : 0 < κ := hp.kappa_pos
  set a : Vec (Fin n) := WithLp.toLp 2 (R.col j)
  have dim : (0 : ℝ) < n := mod_cast two_pos.trans_le hp.two_le
  have diagonal : κ / (4 * n) ≤ R j j := by
    rw [← div_div, div_le_iff₀' dim]
    simpa using large.trans (Finset.sum_le_sum fun i _ => top i)
  have long : κ / (4 * n) ≤ ‖a‖ := diagonal.trans ((le_abs_self _).trans (PiLp.norm_apply_le a j))
  refine ⟨norm_pos_iff.1 (long.trans_lt' (by positivity)), fun w hw => ?_⟩
  set d : Vec (Fin n) := WithLp.toLp 2 fun i => R i j - E i j
  have split : ⟪a, w⟫_ℝ = lin Eᵀ w j + ⟪d, w⟫_ℝ := by
    simp only [a, d, act_coord, PiLp.inner_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring
  have short : ‖d‖ ≤ √n * tol n κ := by
    rw [EuclideanSpace.norm_eq, ← sqrt_sq (tol_pos hp).le, ← sqrt_mul (by positivity)]
    gcongr
    simpa using Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) =>
      pow_le_pow_left₀ (abs_nonneg _) (close i j) 2
  have mean : |lin Eᵀ w j| ≤ κ * ‖w‖ / (100 * n ^ 2) := (PiLp.norm_apply_le (lin Eᵀ w) j).trans (blind w hw)
  have error : |⟪d, w⟫_ℝ| ≤ κ * ‖w‖ / (60 * n ^ 2) :=
    calc _ ≤ ‖d‖ * ‖w‖ := abs_real_inner_le_norm ..
      _ ≤ √n * tol n κ * ‖w‖ := by gcongr
      _ = _ := by
          unfold tol
          field
  calc |⟪a, w⟫_ℝ| ≤ κ * ‖w‖ / (100 * n ^ 2) + κ * ‖w‖ / (60 * n ^ 2) := by grw [split, abs_add_le, mean, error]
    _ = (1 / 100 + 1 / 60) * (κ * ‖w‖ / n ^ 2) := by ring
    _ ≤ 1 / 32 * (κ * ‖w‖ / n ^ 2) := by gcongr; norm_num
    _ = 1 / (8 * n) * (κ / (4 * n)) * ‖w‖ := by field
    _ ≤ 1 / (8 * n) * ‖a‖ * ‖w‖ := by gcongr

/-- Case (b): the trace of the expectation is small. -/
private theorem trace_le (close : ∀ i j, |R i j - E i j| ≤ tol n κ) (small : R.trace < κ / 4) :
    E.trace ≤ 0.26 * κ := by
  have diff : E.trace - R.trace ≤ n * tol n κ := by
    simpa [trace] using Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => (abs_sub_le_iff.1 (close i i)).2
  have error : n * tol n κ ≤ 0.01 * κ := by logs [tol]
  calc E.trace ≤ κ / 4 + n * tol n κ := by linarith
    _ ≤ 0.26 * κ := by linarith

variable (hl : 1 ≤ l) (hJ : phaseC * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
include hl hJ

/-- `2 n² exp (-J t² / 2 K²) ≤ e^(-l) / 2` -/
private theorem hoeffding_le : n ^ 2 * (2 * exp (-(J * tol n κ ^ 2 / (2 * K ^ 2)))) ≤ 1 / 2 * exp (-l) := by
  have exponent : 2 * (n + l) ≤ J * tol n κ ^ 2 / (2 * K ^ 2) := by logs [tol, phaseC]
  have entries : 4 * n ^ 2 ≤ exp (2 * n) := by logs [2 * n ≤ exp n]
  calc _ ≤ n ^ 2 * (2 * exp (-(2 * (n + l)))) := by gcongr
    _ = 1 / 2 * (4 * n ^ 2) * exp (-(2 * n)) * exp (-l) * exp (-l) := by
        rw [show -(2 * (n + l)) = -(2 * n) + -l + -l by ring, exp_add, exp_add]
        ring
    _ ≤ 1 / 2 * exp (2 * n) * exp (-(2 * n)) * 1 * exp (-l) := by gcongr; exact exp_le_one_iff.2 (by linarith)
    _ = _ := by rw [mul_assoc (1 / 2), ← exp_add, add_neg_cancel, exp_zero, mul_one, mul_one]

private theorem le_mul_kappa : 100 * (n + l) ≤ J * κ := by logs [phaseC, hp.kappa_le]

end

/-- The laws of the runs lie in `L`, and the outputs have the properties that hold almost surely. -/
private def Regular (L : Set (Measure (TrialOut n))) (b : ℚ) (B : List (QVec n)) (s : ℚ)
    (μ : Fin J → Measure (TrialOut n)) (ω : Fin J → TrialOut n) : Prop :=
  ∀ j, μ j ∈ L ∧ (∀ i, WithLp.toLp 2 ((ω j).1.col i) ∈ spanL B) ∧
    ∀ u, (ω j).2 = some u → toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ b * s

private theorem col_meanOut_mem {μ : Fin J → Measure (TrialOut n)} {ω : Fin J → TrialOut n} (ok : Regular L b B s μ ω)
    (j) : WithLp.toLp 2 ((meanOut ω).col j) ∈ spanL B := by
  have mean : (WithLp.toLp 2 ((meanOut ω).col j) : Vec (Fin n)) = (J : ℝ)⁻¹ • ∑ i, WithLp.toLp 2 ((ω i).1.col j) := by
    ext
    simp [meanOut, Matrix.sum_apply]
  exact mean ▸ smul_mem _ _ (sum_mem fun i _ => (ok i).2.1 j)

/-- If `R̂` is close to its conditional mean, then (a) holds, and in case (b) the traces are small. -/
private theorem of_close (hp : TrialParams n ε b P κ K) (hJ : 0 < J) (h : ∀ μ ∈ L, IsTrial ε b P κ K B s μ)
    {μ : Fin J → Measure (TrialOut n)} {ω : Fin J → TrialOut n} (ok : Regular L b B s μ ω)
    (close : ∀ i i', |∑ j, ((ω j).1 i i' - ∫ o, o.1 i i' ∂μ j)| ≤ J * tol n κ) :
    (κ / 4 ≤ (meanOut ω).trace → ∀ j, (∀ i, meanOut ω i i ≤ meanOut ω j j) →
      (WithLp.toLp 2 ((meanOut ω).col j) : Vec (Fin n)) ≠ 0 ∧ WithLp.toLp 2 ((meanOut ω).col j) ∈ spanL B ∧
        NearOrth (WithLp.toLp 2 ((meanOut ω).col j)) (linearSpan (smoothTerm ε (latL B) (s / P)))) ∧
    ((meanOut ω).trace < κ / 4 → SmallTraces κ μ) := by
  have pos : (0 : ℝ) < J := mod_cast hJ
  set E := (J : ℝ)⁻¹ • ∑ j, meanMat (μ j) (·.1) with hE
  have blind (w) (hw : w ∈ linearSpan (smoothTerm ε (latL B) (s / P))) : ‖lin Eᵀ w‖ ≤ κ * ‖w‖ / (100 * n ^ 2) := by
    rw [hE, transpose_smul, transpose_sum, lin, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, norm_smul,
      norm_inv, Real.norm_natCast, inv_mul_le_iff₀ pos]
    simpa using norm_sum_le_of_le Finset.univ fun j _ => (h _ (ok j).1).blind w hw
  have entries (i i') : |meanOut ω i i' - E i i'| ≤ tol n κ := by
    simpa [hE, meanOut, meanMat, ← mul_sub, abs_mul, inv_mul_le_iff₀ pos, Matrix.sum_apply] using close i i'
  refine ⟨fun large j top => ?_, fun small => ?_⟩
  · obtain ⟨ne, orth⟩ := nearOrth_col hp entries blind large top
    exact ⟨ne, col_meanOut_mem ok j, orth⟩
  · simpa [hE, SmallTraces, inv_mul_le_iff₀ pos] using trace_le hp entries small

/-- The three ways in which Proposition 6.3, with a further conclusion `G` in case (b), can fail. -/
private theorem cover (hp : TrialParams n ε b P κ K) (hJ : 0 < J) (h : ∀ μ ∈ L, IsTrial ε b P κ K B s μ)
    {μ : Fin J → Measure (TrialOut n)} {ω : Fin J → TrialOut n} (ok : Regular L b B s μ ω)
    {G : Set (Vec (Fin n)) → Prop}
    (bad : ¬(PhaseGood ε P κ B s (meanOut ω) (setOut ω) ∧ ((meanOut ω).trace < κ / 4 → G (setOut ω)))) :
    ((∃ p : Fin n × Fin n, J * tol n κ < |∑ j, ((ω j).1 p.1 p.2 - ∫ o, o.1 p.1 p.2 ∂μ j)|) ∨
      SmallTraces κ μ ∧ (¬∀ y ∈ smoothTerm ε (latL B) (s / P), y ∈ span ℝ (setOut ω)) ∧
        finrank ℝ (span ℝ (setOut ω)) < n) ∨
      SmallTraces κ μ ∧ ¬G (setOut ω) ∧ ∀ u ∈ setOut ω, u ∈ latL B ∧ ‖u‖ ≤ b * s := by
  by_contra good
  simp only [not_or, not_exists, not_and, not_lt, Prod.forall] at good
  obtain ⟨⟨close, spans⟩, further⟩ := good
  obtain ⟨dir, small⟩ := of_close hp hJ h ok close
  have short : ∀ u ∈ setOut ω, u ∈ latL B ∧ ‖u‖ ≤ b * s := by
    rintro _ ⟨j, u, e, rfl⟩
    exact (ok j).2.2 u e
  refine bad ⟨⟨dir, fun tr => by_contra fun missing => missing fun y _ => ?_⟩,
    fun tr => by_contra fun h' => further (small tr) h' short⟩
  have top : span ℝ (setOut ω) = ⊤ :=
    eq_top_of_finrank_eq ((finrank_le _).antisymm (finrank_euclideanSpace_fin.trans_le (spans (small tr) missing)))
  exact top ▸ mem_top

private theorem ae_regular {μ : Measure (TrialOut n)} (h : IsTrial ε b P κ K B s μ) :
    ∀ᵐ ω ∂Measure.pi fun _ : Fin J => μ, Regular {μ} b B s (fun _ => μ) ω := by
  have := h.prob
  refine ae_all_iff.2 fun j => ?_
  filter_upwards [(measurePreserving_eval (fun _ => μ) j).quasiMeasurePreserving.ae (h.cols.and h.vec)] with ω ok
  exact ⟨rfl, ok⟩

private theorem matR_meanQ_ofFn (x : Fin J → QOut n) :
    matR (meanQ (List.ofFn x)) = meanOut fun j => (matR (x j).1, (x j).2) := by
  ext
  simp [meanQ, meanOut, List.map_ofFn, List.sum_ofFn, Matrix.sum_apply]

private theorem range_listQ_ofFn (x : Fin J → QOut n) :
    Set.range (fam (listQ (List.ofFn x))) = setOut fun j => (matR (x j).1, (x j).2) := by
  ext
  simp only [range_fam, setOut, mem_listQ, Set.mem_image, Set.mem_ofPred_eq, List.mem_ofFn]
  constructor
  · rintro ⟨u, ⟨_, ⟨j, rfl⟩, h⟩, e⟩
    exact ⟨j, u, h, e⟩
  · rintro ⟨j, u, h, e⟩
    exact ⟨u, ⟨_, ⟨j, rfl⟩, h⟩, e⟩

/-- Without a state, the law of the runs is the product measure. -/
private theorem prob_runTrials_one_le (T : ∀ q, PMF ((trialSig n).Answer q))
    (A : Matrix (Fin n) (Fin n) ℝ → Set (Vec (Fin n)) → Prop) :
    (runTrials J B s).prob (.one T) (fun o => A (matR (meanQ o)) (Set.range (fam (listQ o)))) ≤
      (Measure.pi fun _ : Fin J => realLaw (T (B, s))) {ω | A (meanOut ω) (setOut ω)} := by
  have runs : (runTrials J B s).Dist (.one T) ((T (B, s)).samples J) := .samples (.ask rfl)
  simp only [realLaw]
  rw [runs.prob, PMF.ofReal_pr, PMF.samples, PMF.toOuterMeasure_map_apply, ← PMF.toMeasure_pi, ← PMF.map_pi]
  refine le_trans (le_of_eq ?_) (PMF.toOuterMeasure_apply_le_toMeasure_apply ..)
  simp only [PMF.toOuterMeasure_map_apply, Set.preimage_ofPred_eq, matR_meanQ_ofFn, range_listQ_ofFn]
  rfl

private theorem prob_runTrials_le {L : Laws (trialSig n)} (h : ∀ μ ∈ L (B, s), IsTrial ε b P κ K B s (realLaw μ)) {r}
    {A : Matrix (Fin n) (Fin n) ℝ → Set (Vec (Fin n)) → Prop}
    (rare : Rare (realLaw '' L (B, s)) J
      (fun μ ω => Regular (realLaw '' L (B, s)) b B s μ ω ∧ A (meanOut ω) (setOut ω)) r) :
    (runTrials J B s).prob L (fun o => A (matR (meanQ o)) (Set.range (fam (listQ o)))) ≤ r := by
  refine Alg.prob_collect_le_of_rare (S := trialSig n) (q := (B, s)) (fun ν f _ => lintegral_realLaw ν f) rare
    fun ν x ok bad => ⟨fun j => ?_, ?_⟩
  · obtain ⟨mem, pos⟩ := ok j
    exact ⟨⟨_, mem, rfl⟩, of_ae_realLaw ((h _ mem).cols.and (h _ mem).vec) pos⟩
  have mean : meanQ (List.ofFn x).reverse = meanQ (List.ofFn x) := by simp [meanQ]
  have list : Set.range (fam (listQ (List.ofFn x).reverse)) = Set.range (fam (listQ (List.ofFn x))) := by
    simp [range_fam, mem_listQ]
  rwa [mean, list, matR_meanQ_ofFn, range_listQ_ofFn] at bad

section
variable (hp : TrialParams n ε b P κ K) (hl : 1 ≤ l) (hJ : phaseC * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
include hp hl hJ

/-- The two bad events of Proposition 6.3 together have probability at most `e^(-l)`. -/
private theorem sum_le : ∑ _p : Fin n × Fin n, ENNReal.ofReal (2 * exp (-(J * tol n κ ^ 2 / (2 * K ^ 2)))) +
    .ofReal (exp (n - J * (κ / 14) / 2)) ≤ .ofReal (exp (-l)) := by
  have span : exp (n - J * (κ / 14) / 2) ≤ 1 / 2 * exp (-l) := by logs [le_mul_kappa hp hl hJ]
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, ← sq]
  exact ENNReal.ofReal_le_ofReal (by linarith [hoeffding_le hp hl hJ])

private theorem pos_runs : 0 < J := by logs [le_mul_kappa hp hl hJ]

/-- Hoeffding's inequality for an entry of `R̂`. -/
private theorem measure_far_le {μ : Measure (TrialOut n)} (h : IsTrial ε b P κ K B s μ) (i i' : Fin n) :
    (Measure.pi fun _ : Fin J => μ) {ω | J * tol n κ < |∑ j, ((ω j).1 i i' - ∫ o, o.1 i i' ∂μ)|} ≤
      .ofReal (2 * exp (-(J * tol n κ ^ 2 / (2 * K ^ 2)))) := by
  have := h.prob
  have pos : (0 : ℝ) < J := mod_cast pos_runs hp hl hJ
  have exponent : -2 * (J * tol n κ) ^ 2 / ∑ _j : Fin J, (K - -K) ^ 2 = -(J * tol n κ ^ 2 / (2 * K ^ 2)) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field
  rw [← ofReal_measureReal, ← exponent]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Measure.real_pi_le_abs_sum _ (fun _ => measurable_outEntry i i')
    (fun _ => h.mom.mono fun _ le => abs_le.1 (le i i')) (mul_pos pos (tol_pos hp)).le))
  exact measureReal_mono fun _ (lt : _ < _) => lt.le

/-- The proof of Proposition 6.3, with a further conclusion `G` in case (b). -/
private theorem measure_le_of_further {μ : Measure (TrialOut n)} (h : IsTrial ε b P κ K B s μ)
    {G : Set (Vec (Fin n)) → Prop} {r : ℝ≥0∞} (hG : (Measure.pi fun _ : Fin J => μ) {ω |
      SmallTraces κ (fun _ : Fin J => μ) ∧ ¬G (setOut ω) ∧ ∀ u ∈ setOut ω, u ∈ latL B ∧ ‖u‖ ≤ b * s} ≤ r) :
    (Measure.pi fun _ : Fin J => μ) {ω | ¬(PhaseGood ε P κ B s (meanOut ω) (setOut ω) ∧
      ((meanOut ω).trace < κ / 4 → G (setOut ω)))} ≤ .ofReal (exp (-l)) + r := by
  have := h.prob
  have entries := (measure_iUnion_fintype_le _ _).trans
    (Finset.sum_le_sum fun (p : Fin n × Fin n) (_ : p ∈ Finset.univ) => measure_far_le hp hl hJ h p.1 p.2)
  have span := (grows_span (smoothTerm ε (latL B) (s / P))).measure_le_exp ⟨hp.kappa_pos, hp.kappa_le⟩
    (pos_runs hp hl hJ) (fun _ => h.dich _) n
  refine le_trans (measure_mono_ae ?_) ((measure_union_le ..).trans (add_le_add ((measure_union_le ..).trans
    ((add_le_add entries span).trans (sum_le hp hl hJ))) hG))
  filter_upwards [ae_regular h] with ω ok bad
  exact (cover hp (pos_runs hp hl hJ) (by simpa) ok bad).imp_left (Or.imp_left Set.mem_iUnion.2)

end

/-- PAPER. P02 Proposition 6.3; (a), (b) are the fields of `PhaseGood`. -/
theorem measure_not_phaseGood_le (hp : TrialParams n ε b P κ K) (hl : 1 ≤ l)
    (hJ : phaseC * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J) {μ : Measure (TrialOut n)} (h : IsTrial ε b P κ K B s μ) :
    (Measure.pi fun _ : Fin J => μ) {ω | ¬PhaseGood ε P κ B s (meanOut ω) (setOut ω)} ≤ .ofReal (exp (-l)) := by
  simpa using measure_le_of_further hp hl hJ h (G := fun _ => True) (r := 0) (by simp)

/-- The Chernoff bound for at most `x + 2` new integers is at most `e^(-l)`. -/
private theorem add_exp_le (hp : TrialParams n ε b P κ K) (hl : 1 ≤ l) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ x + 2)
    (hJ' : stepC * (x + l) / κ ≤ J) :
    ENNReal.ofReal (exp (-l)) + .ofReal (exp (y - J * (κ / 14) / 2)) ≤ .ofReal (2 * exp (-l)) := by
  rw [div_le_iff₀ hp.kappa_pos, stepC] at hJ'
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  gcongr
  push_cast at hJ'
  linarith

/-- PAPER. P02 Lemma 8.2. -/
theorem measure_not_stepGood_le (hp : TrialParams n ε b P κ K) (hl : 1 ≤ l)
    (hJ : phaseC * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
    {μ : Measure (TrialOut n)} (hB : TrialPair b B s) (h : IsTrial ε b P κ K B s μ)
    (hs : Spread ε P κ B s μ) (hf : f ∈ dual (latL B)) (hv : v ∈ latL B) (e : ⟪f, v⟫_ℝ = 1)
    (le : P * integerSmoothing ε * ‖v‖ ≤ s) (hJ' : stepC * (b * s * ‖f‖ + l) / κ ≤ J) :
    (Measure.pi fun _ : Fin J => μ) {ω | ¬(PhaseGood ε P κ B s (meanOut ω) (setOut ω) ∧
      StepGood κ f (meanOut ω) (setOut ω))} ≤ .ofReal (2 * exp (-l)) := by
  have := h.prob
  have hr : (0 : ℝ) ≤ b * s := hB.nonneg hp.b_pos
  have nonneg : 0 ≤ b * s * ‖f‖ := mul_nonneg hr (norm_nonneg f)
  have values := (grows_values f).measure_le_exp ⟨hp.kappa_pos, hp.kappa_le⟩ (pos_runs hp hl hJ)
    (fun _ => spread_values h hs hv e le) (⌊b * s * ‖f‖ + 1⌋₊ + 1)
  have count : (⌊b * s * ‖f‖ + 1⌋₊ + 1 : ℕ) ≤ b * s * ‖f‖ + 2 := by
    push_cast
    linarith [Nat.floor_le (add_nonneg nonneg zero_le_one)]
  refine (measure_le_of_further hp hl hJ h (G := HasStep f) (le_trans (measure_mono ?_) values)).trans
    (add_exp_le hp hl nonneg count hJ')
  rintro ω ⟨small, open_, short⟩
  exact ⟨small, open_, Nat.lt_succ_of_le (Nat.le_floor (ncard_values_le hf hr short open_))⟩

variable (hp : TrialParams n ε b P κ K) (hl : 1 ≤ l) (hJ : phaseC * n ^ 5 * (n + l) * K ^ 2 / κ ^ 2 ≤ J)
include hp hl hJ

/-- Proposition 6.3 for a trial with rational matrices. -/
theorem phaseBound_one {T : ∀ q, PMF ((trialSig n).Answer q)} (h : IsTrial ε b P κ K B s (realLaw (T (B, s)))) :
    PhaseBound ε P κ l J (.one T) B s :=
  (prob_runTrials_one_le T fun R S => ¬PhaseGood ε P κ B s R S).trans (measure_not_phaseGood_le hp hl hJ h)

/-- Lemma 8.2 for a trial with rational matrices. -/
theorem stepBound_one {T : ∀ q, PMF ((trialSig n).Answer q)} (hB : TrialPair b B s)
    (h : IsTrial ε b P κ K B s (realLaw (T (B, s)))) (hs : Spread ε P κ B s (realLaw (T (B, s)))) :
    StepBound ε b P κ l J (.one T) B s := fun f hf _ hv e le hJ' =>
  (prob_runTrials_one_le T fun R S => ¬(PhaseGood ε P κ B s R S ∧ StepGood κ f R S)).trans
    (measure_not_stepGood_le hp hl hJ hB h hs hf hv e le hJ')

/-! ## Runs whose laws depend on what precedes -/

/-- The proof of Proposition 6.3 in the form of Remark 8.6, with a further conclusion `G`. -/
private theorem rare_of_further (h : ∀ μ ∈ L, IsTrial ε b P κ K B s μ) {G : Set (Vec (Fin n)) → Prop} {r : ℝ≥0∞}
    (hG : Rare L J (fun μ ω => (∀ j, μ j ∈ L) ∧
      SmallTraces κ μ ∧ ¬G (setOut ω) ∧ ∀ u ∈ setOut ω, u ∈ latL B ∧ ‖u‖ ≤ b * s) r) :
    Rare L J (fun μ ω => Regular L b B s μ ω ∧ ¬(PhaseGood ε P κ B s (meanOut ω) (setOut ω) ∧
      ((meanOut ω).trace < κ / 4 → G (setOut ω)))) (.ofReal (exp (-l)) + r) := by
  have entries := Rare.exists_fintype fun p : Fin n × Fin n => Rare.azuma (J := J) (measurable_outEntry p.1 p.2)
    (one_pos.trans_le hp.one_le_K) (tol_pos hp) fun μ hμ => ⟨(h μ hμ).prob, (h μ hμ).mom.mono fun _ h => h p.1 p.2⟩
  have spans := rare_escapes (J := J) (fun S => span ℝ S) (J * (κ / 14)) n fun μ hμ => (h μ hμ).prob
  refine ((entries.or spans).or hG).mono ?_ (add_le_add_left (sum_le hp hl hJ) _)
  rintro μ ω ⟨ok, bad⟩
  refine (cover hp (pos_runs hp hl hJ) h ok bad).imp (Or.imp_right fun ⟨small, missing, _⟩ => ?_)
    (.intro fun j => (ok j).1)
  exact (escapes_of_small_traces (fun j => h _ (ok j).1) hp.kappa_pos small missing).imp_right (mod_cast ·.le)

/-- P02 Proposition 6.3 in the form of Remark 8.6. -/
private theorem rare_not_phaseGood (h : ∀ μ ∈ L, IsTrial ε b P κ K B s μ) :
    Rare L J (fun μ ω => Regular L b B s μ ω ∧ ¬PhaseGood ε P κ B s (meanOut ω) (setOut ω)) (.ofReal (exp (-l))) := by
  simpa using rare_of_further hp hl hJ h (G := fun _ => True) (r := 0) (.never (by simp))

/-- P02 Lemma 8.2 in the form of Remark 8.6. -/
private theorem rare_not_stepGood (hB : TrialPair b B s) (h : ∀ μ ∈ L, IsTrial ε b P κ K B s μ ∧ Spread ε P κ B s μ)
    (hf : f ∈ dual (latL B)) (hv : v ∈ latL B) (e : ⟪f, v⟫_ℝ = 1) (le : P * integerSmoothing ε * ‖v‖ ≤ s)
    (hJ' : stepC * (b * s * ‖f‖ + l) / κ ≤ J) :
    Rare L J (fun μ ω => Regular L b B s μ ω ∧ ¬(PhaseGood ε P κ B s (meanOut ω) (setOut ω) ∧
      StepGood κ f (meanOut ω) (setOut ω))) (.ofReal (2 * exp (-l))) := by
  have hr : (0 : ℝ) ≤ b * s := hB.nonneg hp.b_pos
  have values : Rare L J (fun μ ω => (∀ j, μ j ∈ L) ∧ SmallTraces κ μ ∧ ¬HasStep f (setOut ω) ∧
      ∀ u ∈ setOut ω, u ∈ latL B ∧ ‖u‖ ≤ b * s) (.ofReal (exp (b * s * ‖f‖ + 1 - J * (κ / 14) / 2))) := by
    refine (rare_escapes (fun S => {y | ⟪f, y⟫_ℝ ∈ (⟪f, ·⟫_ℝ) '' S}) _ _ fun μ hμ => (h μ hμ).1.prob).mono
      (fun μ ω ⟨mem, small, open_, short⟩ => ?_) le_rfl
    refine ((grows_values f).escapes hp.kappa_pos (fun j _ => ?_) small open_).imp_right fun few => ?_
    · exact spread_values (h _ (mem j)).1 (h _ (mem j)).2 hv e le
    · exact (Nat.cast_le.2 few).trans (ncard_values_le hf hr short open_)
  exact (rare_of_further hp hl hJ (fun μ hμ => (h μ hμ).1) values).mono (fun _ _ => id)
    (add_exp_le hp hl (mul_nonneg hr (norm_nonneg f)) (by linarith) hJ')

variable {L : Laws (trialSig n)}

/-- P02 Proposition 6.3, in the form of P02 Remark 8.6. -/
theorem phaseBound (h : ∀ μ ∈ L (B, s), IsTrial ε b P κ K B s (realLaw μ)) : PhaseBound ε P κ l J L B s :=
  prob_runTrials_le h (A := fun R S => ¬PhaseGood ε P κ B s R S)
    (rare_not_phaseGood hp hl hJ (Set.forall_mem_image.2 h))

/-- P02 Lemma 8.2, in the form of P02 Remark 8.6. -/
theorem stepBound (hB : TrialPair b B s)
    (h : ∀ μ ∈ L (B, s), IsTrial ε b P κ K B s (realLaw μ) ∧ Spread ε P κ B s (realLaw μ)) :
    StepBound ε b P κ l J L B s := fun f hf _ hv e le hJ' =>
  prob_runTrials_le (fun μ hμ => (h μ hμ).1) (A := fun R S => ¬(PhaseGood ε P κ B s R S ∧ StepGood κ f R S))
    (rare_not_stepGood hp hl hJ hB (Set.forall_mem_image.2 h) hf hv e le hJ')

end QL.P02
