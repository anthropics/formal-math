/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Measure.Seeds
public import QL.Text.Alg.Vegas.Exec

/-! # Executions as functions of random elements (for the proof of P01 Lemma 23.3)

The answer to a call is realized as a function of its history and of a uniform random element of `[0, 1]`. An execution
is then a function `exec` of these elements; it has the law `run`, also conditionally on the history at its start. -/

public section

open scoped ENNReal unitInterval
open MeasureTheory ProbabilityTheory

namespace QL.Counting

open Alg

variable {S : Interface} {α β γ : Type}

/-- The answers of `O` as functions of the history and of a sequence `s` of random elements, one for each call. -/
@[expose] noncomputable def seeded (O : S.Oracle) (s : ℕ → I) : Replies S := fun h q => draw (O h q) (s h.length)

variable {Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- The random answers `D` have, conditionally on what is known after the history `h` (`F h`), the laws `O h q`. -/
structure Realizes (μ : Measure Ω) (F : History S → MeasurableSpace Ω) (D : Ω → Replies S) (O : S.Oracle) : Prop where
  le : ∀ h, F h ≤ m
  mono : ∀ h k, h <:+ k → F h ≤ F k
  supp : ∀ ω h q, O h q (D ω h q) ≠ 0
  meas : ∀ h q a, MeasurableSet[F (⟨q, a⟩ :: h)] {ω | D ω h q = a}
  law : ∀ h q a B, MeasurableSet[F h] B → μ (B ∩ {ω | D ω h q = a}) = μ B * O h q a

/-- Each answer is either determined by the history or drawn with a fresh random element. -/
theorem realizes_of_fresh {𝓕 : ℕ → MeasurableSpace Ω} (le : ∀ n, 𝓕 n ≤ m) (mono : Monotone 𝓕) (time : History S → ℕ)
    (ht : ∀ h e, time h ≤ time (e :: h)) {D : Ω → Replies S} {O : S.Oracle}
    (hD : ∀ h q, (∃ a, O h q = .pure a ∧ ∀ ω, D ω h q = a) ∨ ∃ Y, Fresh μ 𝓕 Y ∧
      (∀ ω, D ω h q = draw (O h q) (Y ω (time h))) ∧ ∀ a, time h < time (⟨q, a⟩ :: h)) :
    Realizes μ (fun h => 𝓕 (time h)) D O := by
  refine ⟨fun _ => le _, ?_, fun ω h q => ?_, fun h q a => ?_, fun h q a B hB => ?_⟩
  · rintro h _ ⟨l, rfl⟩
    induction l with
    | nil => rfl
    | cons e l ih => exact ih.trans (mono (ht _ e))
  all_goals obtain ⟨b, e, e'⟩ | ⟨Y, hY, e, lt⟩ := hD h q
  · simp [e, e']
  · exact e ω ▸ draw_ne_zero _ _
  · simp [e']
  · simpa only [e, Set.mem_ofPred_eq] using mono (lt a) _ (hY.meas _ _ (draw_law _ a).1)
  · by_cases h : a = b <;> simp [e, e', h, eq_comm]
  · simpa only [e, Set.mem_ofPred_eq, (draw_law _ a).2] using hY.law _ _ B (draw_law (O h q) a).1 hB

theorem Fresh.realizes {𝓕 : ℕ → MeasurableSpace Ω} {Y} (hY : Fresh μ 𝓕 Y) (le : ∀ n, 𝓕 n ≤ m) (mono : Monotone 𝓕)
    (O : S.Oracle) : Realizes μ (fun h => 𝓕 h.length) (fun ω => seeded O (Y ω)) O :=
  realizes_of_fresh le mono List.length (by simp) fun _ _ => .inr ⟨Y, hY, fun _ => rfl, by simp⟩

/-- The random end `X` of an execution that starts after the history `h` has the law `ν` conditionally on `F h`; whether
the execution ends at `x`, or passes through the history `k`, is known then. -/
structure CondLaw (μ : Measure Ω) (F : History S → MeasurableSpace Ω) (h : History S) (X : Ω → Run S α)
    (ν : PMF (Run S α)) : Prop where
  supp : ∀ ω, ν (X ω) ≠ 0
  suffix : ∀ ω, h <:+ (X ω).history
  meas : ∀ B x, MeasurableSet[F h] B → MeasurableSet[F x.history] (B ∩ {ω | X ω = x})
  law : ∀ B x, MeasurableSet[F h] B → μ (B ∩ {ω | X ω = x}) = μ B * ν x
  pass : ∀ B k, MeasurableSet[F h] B → h <:+ k → MeasurableSet[F k] (B ∩ {ω | k <:+ (X ω).history})

variable {F : History S → MeasurableSpace Ω} {D : Ω → Replies S} {O : S.Oracle} {h : History S} {X : Ω → Run S α}
  {ν : PMF (Run S α)}

private theorem Realizes.pure (R : Realizes μ F D O) (x : Run S α) : CondLaw μ F x.history (fun _ => x) (.pure x) := by
  refine ⟨by simp, by simp, fun B y hB => ?_, fun B y hB => ?_, fun B k hB hk => ?_⟩
  · by_cases e : x = y <;> simp [e]
    exact e ▸ hB
  · by_cases e : y = x <;> simp [e, eq_comm (a := x)]
  · by_cases e : k <:+ x.history <;> simp [e, R.mono _ _ hk _ hB]

private theorem Realizes.ask (R : Realizes μ F D O) (q h r) :
    CondLaw μ F h (fun ω => exec (D ω) 0 (.ask q) h r) ((O h q).map fun a => ⟨some a, ⟨q, a⟩ :: h, r⟩) := by
  have inj : Function.Injective fun a : S.Answer q => (⟨some a, ⟨q, a⟩ :: h, r⟩ : Run S (S.Answer q)) := fun _ _ e => by
    simpa using congrArg Run.out e
  have e (a) : {ω | exec (D ω) 0 (.ask q) h r = ⟨some a, ⟨q, a⟩ :: h, r⟩} = {ω | D ω h q = a} :=
    Set.ext fun _ => inj.eq_iff
  have e' {x} (hx : ¬∃ a, (⟨some a, ⟨q, a⟩ :: h, r⟩ : Run S (S.Answer q)) = x) :
      {ω | exec (D ω) 0 (.ask q) h r = x} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω e => hx ⟨_, e⟩
  have hm (a B) (hB : MeasurableSet[F h] B) := (R.mono _ _ (List.suffix_cons _ _) _ hB).inter (R.meas h q a)
  refine ⟨fun ω => (PMF.mem_support_map_iff ..).2 ⟨_, R.supp ω h q, rfl⟩, fun _ => List.suffix_cons ..,
    fun B x hB => ?_, fun B x hB => ?_, fun B k hB hk => ?_⟩
  · by_cases hx : ∃ a, (⟨some a, ⟨q, a⟩ :: h, r⟩ : Run S (S.Answer q)) = x
    · obtain ⟨a, rfl⟩ := hx; exact e a ▸ hm a B hB
    · simp [e' hx]
  · by_cases hx : ∃ a, (⟨some a, ⟨q, a⟩ :: h, r⟩ : Run S (S.Answer q)) = x
    · obtain ⟨a, rfl⟩ := hx
      rw [e, R.law h q a B hB, PMF.map_apply, tsum_eq_single a fun b hb => ite_eq_right (inj.ne hb.symm),
        ite_eq_left rfl]
    · rw [e' hx, PMF.map_apply]
      simp [show ∀ a, x ≠ ⟨some a, ⟨q, a⟩ :: h, r⟩ from fun a e => hx ⟨a, e.symm⟩]
  · obtain rfl | hne := eq_or_ne h k
    · simpa [exec] using hB
    by_cases hx : ∃ a, ⟨q, a⟩ :: h = k
    · obtain ⟨a, rfl⟩ := hx
      simpa [exec, List.suffix_cons_iff, show ¬(⟨q, a⟩ :: h <:+ h) from fun e => by simpa using e.length_le,
        eq_comm] using hm a B hB
    · convert @MeasurableSet.empty _ (F k)
      refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
      exact (List.suffix_cons_iff.1 hω.2).elim (fun e => hx ⟨_, e.symm⟩) fun e => hne (hk.eq_of_length_le e.length_le)

private theorem CondLaw.bind (le : ∀ h, F h ≤ m) (hX : CondLaw μ F h X ν) {Y : Run S α → Ω → Run S β} {κ}
    (hY : ∀ y, CondLaw μ F y.history (Y y) (κ y)) : CondLaw μ F h (fun ω => Y (X ω) ω) (ν.bind κ) := by
  have := ν.support_countable.to_subtype
  have e (B) (P : Run S β → Prop) : B ∩ {ω | P (Y (X ω) ω)} = ⋃ y : ν.support, B ∩ {ω | X ω = y} ∩ {ω | P (Y y ω)} := by
    ext ω; simp [hX.supp ω]
  refine ⟨fun ω => (PMF.mem_support_bind_iff ..).2 ⟨_, hX.supp ω, (hY _).supp ω⟩,
    fun ω => (hX.suffix ω).trans ((hY _).suffix ω), fun B x hB => ?_, fun B x hB => ?_, fun B k hB hk => ?_⟩
  · exact e B (· = x) ▸ .iUnion fun y => (hY y).meas _ x (hX.meas B y hB)
  · rw [e B (· = x),
      measure_iUnion (ι := ν.support) (fun y z hne => ?_) fun y => le _ _ ((hY y).meas _ x (hX.meas B y hB)),
      PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_subtype_eq_of_support_subset (s := ν.support) fun y hy e => ?_]
    · exact tsum_congr fun y => by rw [(hY y).law _ x (hX.meas B y hB), hX.law B y hB, mul_assoc]
    · simp [e] at hy
    · exact Set.disjoint_left.2 fun ω a b => hne (Subtype.ext (a.1.2.symm.trans b.1.2))
  · have : B ∩ {ω | k <:+ (Y (X ω) ω).history} = B ∩ {ω | k <:+ (X ω).history} ∪
        ⋃ y : ν.support, ⋃ _ : y.1.history <:+ k, B ∩ {ω | X ω = y} ∩ {ω | k <:+ (Y y ω).history} := by
      ext ω
      have := (hY (X ω)).suffix ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion]
      refine ⟨fun ⟨b, e⟩ => (List.suffix_or_suffix_of_suffix e this).imp (⟨b, ·⟩) (⟨⟨_, hX.supp ω⟩, ·, ⟨b, rfl⟩, e⟩),
        ?_⟩
      rintro (⟨b, e⟩ | ⟨y, -, ⟨b, e'⟩, e⟩)
      exacts [⟨b, e.trans this⟩, ⟨b, e' ▸ e⟩]
    exact this ▸ (hX.pass B k hB hk).union (.iUnion fun y => .iUnion fun hy => (hY y).pass _ k (hX.meas B y hB) hy)

private theorem Realizes.resume (R : Realizes μ F D O) (hX : CondLaw μ F h X ν) {Y : α → Ω → History S → ℕ → Run S β}
    {κ : Run S α → PMF (Run S β)} (h₀ : ∀ h r, κ ⟨none, h, r⟩ = .pure ⟨none, h, r⟩)
    (hY : ∀ a h r, CondLaw μ F h (Y a · h r) (κ ⟨some a, h, r⟩)) :
    CondLaw μ F h (fun ω => resume (X ω) (Y · ω)) (ν.bind κ) :=
  hX.bind R.le (Y := fun y ω => Counting.resume y (Y · ω)) fun
    | ⟨none, h, r⟩ => h₀ h r ▸ R.pure ⟨none, h, r⟩
    | ⟨some a, h, r⟩ => hY a h r

/-- The execution with the random answers `D` has the law of the execution with the oracle `O`. -/
theorem Realizes.exec (R : Realizes μ F D O) (n) (t : Alg S α) (h r) :
    CondLaw μ F h (fun ω => exec (D ω) n t h r) (t.run O n h r) := by
  induction t generalizing h r with
  | pure a => exact R.pure ⟨some a, h, r⟩
  | note => exact R.pure ⟨some (), h, r⟩
  | ask q => exact R.ask q h r
  | bind t k ih ih' =>
    rw [run]
    exact R.resume (ih h r) (Y := fun a ω => Counting.exec (D ω) n (k a)) (fun _ _ => rfl) ih'
  | loop b s ih =>
    suffices ∀ m s h r, CondLaw μ F h (fun ω => execLoop (fun s => Counting.exec (D ω) n (b s)) m s h r)
      (runLoop (fun s => (b s).run O n) m s h r) from this n s h r
    intro m
    induction m with
    | zero => exact fun _ h r => R.pure ⟨none, h, r⟩
    | succ m ihm =>
      exact fun s h r =>
        R.resume (ih s h (r + 1)) (Y := fun x ω => Sum.elim (execLoop (fun s => Counting.exec (D ω) n (b s)) m)
        (fun a h r => ⟨some a, h, r⟩) x) (fun _ _ => rfl) fun
          | .inl s => ihm s
          | .inr a => fun h r => R.pure ⟨some a, h, r⟩

/-- A function of the random element and of the end of the execution is measurable if it is so for each end. -/
theorem CondLaw.measurable (hX : CondLaw μ F h X ν) (le : ∀ h, F h ≤ m) [MeasurableSpace γ] {g : Run S α → Ω → γ}
    (hg : ∀ x, Measurable (g x)) :
    Measurable fun ω => g (X ω) ω := fun s hs => by
  have := ν.support_countable.to_subtype
  have : (fun ω => g (X ω) ω) ⁻¹' s = ⋃ y : ν.support, .univ ∩ {ω | X ω = y} ∩ g y ⁻¹' s := by
    ext ω; simp [hX.supp ω]
  exact this ▸ .iUnion fun y => (le _ _ (hX.meas _ y .univ)).inter (hg y hs)

/-- The expectation on an event that is known at the start. -/
theorem CondLaw.lintegral (hX : CondLaw μ F h X ν) (le : ∀ h, F h ≤ m) (c : Run S α → ℝ≥0∞) {B}
    (hB : MeasurableSet[F h] B) :
    ∫⁻ ω in B, c (X ω) ∂μ = μ B * ∑' x, ν x * c x := by
  have := ν.support_countable.to_subtype
  have hm (y) := le _ _ (hX.meas B y hB)
  have e : B = ⋃ y : ν.support, B ∩ {ω | X ω = y} := by ext ω; simp [hX.supp ω]
  conv_lhs => rw [e]
  rw [lintegral_iUnion (β := ν.support) (fun y => hm y) fun y z hne => ?_, ← ENNReal.tsum_mul_left,
    ← tsum_subtype_eq_of_support_subset (s := ν.support) fun y hy e => ?_]
  · refine tsum_congr fun y => ?_
    rw [setLIntegral_congr_fun (hm y) (g := fun _ => c y) fun ω hω => congrArg c hω.2, setLIntegral_const,
      hX.law B y hB, mul_comm, mul_assoc]
  · simp [e] at hy
  · exact Set.disjoint_left.2 fun ω a b => hne (Subtype.ext (a.2.symm.trans b.2))

variable [IsProbabilityMeasure μ]

theorem CondLaw.expectation (hX : CondLaw μ F h X ν) (le : ∀ h, F h ≤ m) (c : Run S α → ℝ≥0∞) :
    ∫⁻ ω, c (X ω) ∂μ = ∑' x, ν x * c x := by
  simpa using hX.lintegral le c .univ

/-- Every end that has positive probability occurs. -/
theorem CondLaw.exists_eq (hX : CondLaw μ F h X ν) {x} (hx : ν x ≠ 0) : ∃ ω, X ω = x := by
  have := hX.law _ x .univ
  simp only [Set.univ_inter, measure_univ, one_mul] at this
  exact nonempty_of_measure_ne_zero (this ▸ hx)

theorem realizes_seq (O : S.Oracle) :
    Realizes seq (fun h => past (fun (_ : Unit) v => v) h.length) (seeded O) O :=
  fresh_seq.realizes (past_le fun _ n => measurable_pi_apply n) (past_mono _) O

theorem run_exec_seeded_ne_zero (O : S.Oracle) (s n) (t : Alg S α) (h r) :
    t.run O n h r (exec (seeded O s) n t h r) ≠ 0 :=
  ((realizes_seq O).exec n t h r).supp s

end QL.Counting
