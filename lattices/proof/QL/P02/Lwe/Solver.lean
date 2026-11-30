/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Reg09
public import QLStatement.P02.Text.Three.Decoder
public import QL.P02.Lwe.Over
import QL.Run.Texts.Ask
public import QL.Data.Real.Trig
import QL.Prob.Tail.Hoeffding
import QL.Prob.Test.Solvers
import QL.Lattice.Lwe.Cosine
import QL.Num.Logs.Basic
import QL.Data.Matrix.Basic
import QL.Prob.Measure.Mixture

/-! # Paper 2, Lemma 20.3: from solvers to distinguishers -/

public section

namespace QL.P02

open Real MeasureTheory ProbabilityTheory Matrix Alg Common

variable {k m q p p' N : ℕ}

/-! ## The numbers of the proof -/

/-- The numbers of the proof of Lemma 20.3: `1/2 ≤ l α ≤ 1` and `κ ≥ e^(-π)`. -/
theorem solver_numbers {α κ : ℝ} {l : ℕ} (hα : 0 < α) (hα' : α < 1) (hl : l = ⌈1 / (2 * α)⌉₊)
    (hκ : κ = exp (-π * l ^ 2 * α ^ 2)) : l * α ∈ Set.Icc (1 / 2 : ℝ) 1 ∧ exp (-π) ≤ κ := by
  have lower : 1 / 2 ≤ l * α := by logs
  have upper : l * α ≤ 1 := by
    rcases le_total α (1 / 2) with small | large
    · logs
    · have le_one : l ≤ 1 := hl ▸ Nat.ceil_le.2 (by logs)
      logs
  exact ⟨⟨lower, upper⟩, hκ ▸ exp_le_exp.2 (by logs [(l * α) ^ 2 ≤ 1])⟩

/-- The parameters of Lemma 20.3 and of its proof. -/
@[sign] structure SolverNumbers (α δ κ : ℝ) (l N : ℕ) : Prop where
  α_pos : 0 < α
  α_lt : α < 1
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  le_N : solverC * log (2 / δ) ≤ N
  l_eq : l = ⌈1 / (2 * α)⌉₊
  κ_eq : κ = exp (-π * l ^ 2 * α ^ 2)

namespace SolverNumbers

variable {α δ κ : ℝ} {l : ℕ} (h : SolverNumbers α δ κ l N)
include h

private theorem le_κ : 1 / 24 ≤ κ := by
  logs [(solver_numbers h.α_pos h.α_lt h.l_eq h.κ_eq).2]

private theorem N_pos : (0 : ℝ) < N := lt_of_lt_of_le (by logs [solverC, h.δ_le]) h.le_N

private theorem l_ne_zero : l ≠ 0 := h.l_eq ▸ (Nat.ceil_pos.2 (by have := h.α_pos; positivity)).ne'

/-- `C` is sufficiently large. -/
private theorem tail_le : exp (-N * κ ^ 2 / 9) ≤ δ / 10 := by
  have κ_sq : 0.00018 * 9 ≤ κ ^ 2 := by nlinarith [h.le_κ]
  have exponent : log (10 / δ) ≤ N * κ ^ 2 / 9 := by
    grw [← κ_sq, ← h.le_N]
    logs [solverC, h.δ_le]
  logs

end SolverNumbers

/-! ## The cosines -/

section
variable [NeZero q]

/-- The mean of the cosines in the proof of Lemma 20.3. -/
@[expose] noncomputable def cosMean (l : ℕ) (y : Fin N → Pair k q) (s : Fin k → ZMod q) : ℝ :=
  1 / N * ∑ i, (fourier l ((y i).2 - ZMod.toAddCircle ((y i).1 ⬝ᵥ s))).re

private theorem mul_cosMean (hN : (0 : ℝ) < N) (l : ℕ) (y : Fin N → Pair k q) (s) :
    N * cosMean l y s = ∑ i, cosAt l s (y i) := by
  rw [cosMean, ← mul_assoc, mul_one_div_cancel hN.ne', one_mul]
  rfl

/-- On uniform samples the terms have mean `0`. -/
private theorem mean_unif {l : ℕ} (hl : l ≠ 0) (s : Fin k → ZMod q) : ∫ y, cosAt l s y ∂unifPair k q = 0 := by
  rw [← unifPair_map_shiftPair s, Common.unifPair, ← noisySample, integral_cosAt,
    integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index (by exact_mod_cast hl) one_pos), Complex.zero_re]

/-- Hoeffding's inequality for the mean of the cosines, or of their negatives. -/
private theorem real_le_cosMean (hN : (0 : ℝ) < N) (μ : Measure (Pair k q)) [IsProbabilityMeasure μ] (l : ℕ) (s)
    {c t : ℝ} (hc : |c| ≤ 1) (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin N => μ).real {y | t ≤ c * (cosMean l y s - ∫ y, cosAt l s y ∂μ)} ≤
      exp (-(N * t ^ 2 / 2)) := by
  have bounded (y) : c * cosAt l s y ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 ((abs_mul ..).trans_le ((mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_le.2 (cosAt_mem l s y))))
  have hoeffding := Measure.real_pi_le_sum (μ := fun _ : Fin N => μ) (t := N * t)
    (fun _ => (measurable_cosAt l s).const_mul c) (fun _ => .of_forall bounded) (by positivity)
  refine (measureReal_mono fun y hy => ?_).trans (hoeffding.trans_eq (congrArg _ ?_))
  · simp only [Set.mem_ofPred, integral_const_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← mul_cosMean hN,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hy ⊢
    linarith [mul_le_mul_of_nonneg_left hy hN.le]
  · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field

/-! ## The distinguisher with exact samples -/

/-- A `δ`-solver: `End.Lwe.Solves` (Definition 20.1 (b)) for real numbers `α` and `δ`. -/
@[expose] def IsSolver (W : Reg09.Solver k m q p) (α δ : ℝ) : Prop := δ ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)

/-- An instance with the secret `s`, before the truncation. -/
noncomputable abbrev lweMeasure (m : ℕ) (α : ℝ) (s : Fin k → ZMod q) : Measure (Fin m → Pair k q) :=
  Measure.pi fun _ => torusSample α s

/-- The probability that the distinguisher accepts the samples `y`, if it decides by `ok`. -/
@[expose] noncomputable def verified (W : Reg09.Solver k m q p) (ok : (Fin N → Pair k q) → (Fin k → ZMod q) → Prop)
    (y : Fin (m + N) → Pair k q) : ℝ :=
  (W (truncAll p fun i => y (.castAdd N i))).prob {o | ∃ s ∈ o, ok (fun i => y (.natAdd m i)) s}

section
variable (W : Reg09.Solver k m q p) {ok : (Fin N → Pair k q) → (Fin k → ZMod q) → Prop}

/-- The probability that the solver returns `s` on the samples `x`. -/
private noncomputable def returns (s : Fin k → ZMod q) (x : Fin m → Pair k q) : ℝ := (W (truncAll p x)).real (some s)

private theorem isAccept_returns (s) : IsAcceptanceFunction (returns W s) :=
  (IsAcceptanceFunction.of_countable (f := fun y => (W y).real (some s)) fun _ =>
    ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩).comp
    (measurable_readAll (measurable_trunc p))

private theorem sum_integral_returns_le (μ : Measure (Fin m → Pair k q)) [IsProbabilityMeasure μ] :
    ∑ s, ∫ x, returns W s x ∂μ ≤ 1 := by
  have total (x) : ∑ s, returns W s x ≤ 1 := by
    have := (W (truncAll p x)).sum_real
    rw [Fintype.sum_option] at this
    exact (le_add_of_nonneg_left (PMF.real_nonneg ..)).trans_eq this
  have int (s) : Integrable (returns W s) μ := (isAccept_returns W s).integrable
  rw [← integral_finsetSum _ fun s _ => int s]
  simpa using integral_mono (integrable_finsetSum _ fun s _ => int s) (integrable_const 1) total

private theorem finds_eq (α : ℝ) :
    W.finds (uniformLaw _) (lweTorusAt m q p α) =
      (uniformLaw _).expectation fun s => ∫ x, returns W s x ∂lweMeasure m α s := by
  rw [RandomFunction.finds_eq_ex]
  congr with s
  rw [← PMF.pr_singleton, PMF.pr_bind,
    ← PMF.integral_comp_eq_ex (measurable_readAll (measurable_trunc p)) (pi_torusSample_map_truncAll s m p α)]
  simp only [PMF.pr_singleton, returns]

variable (meas : ∀ s, MeasurableSet {y | ok y s})
include meas

/-- The last `N` samples are independent of the output of the solver. -/
private theorem integral_verified (μ : Measure (Pair k q)) [IsProbabilityMeasure μ] :
    ∫ y, verified W ok y ∂(Measure.pi fun _ => μ) =
      ∑ s, (∫ x, returns W s x ∂Measure.pi fun _ => μ) * (Measure.pi fun _ => μ).real {y | ok y s} := by
  classical
  let term (s) (z : (Fin m → Pair k q) × (Fin N → Pair k q)) : ℝ := returns W s z.1 * {y | ok y s}.indicator 1 z.2
  have expand (y) : verified W ok y = ∑ s, term s (fun i => y (.castAdd N i), fun i => y (.natAdd m i)) := by
    rw [verified, PMF.pr_eq_tsum, tsum_fintype, Fintype.sum_option]
    simp [term, returns, Set.indicator_apply]
  have int (s) : Integrable (term s) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
    (isAccept_returns W s).integrable.mul_prod ((integrable_const 1).indicator (meas s))
  have split := measurePreserving_split μ m N
  simp only [expand]
  refine (integral_finsetSum _ fun s _ => split.integrable_comp_of_integrable (int s)).trans
    (Finset.sum_congr rfl fun s _ => ?_)
  rw [← integral_indicator_one (meas s), ← integral_prod_mul]
  exact split.hasLaw.integral_comp (int s).aestronglyMeasurable

variable {W} {α δ κ t : ℝ} {l : ℕ} (h : SolverNumbers α δ κ l N) (ht : 0 ≤ t) (tail : exp (-(N * t ^ 2 / 2)) ≤ δ / 10)
include h ht tail

/-- On an instance: a rule that accepts above `κ - t` fails for the secret with probability at most `δ/10`. -/
private theorem le_verified (hW : IsSolver W α δ) (yes : ∀ y s, κ - t ≤ cosMean l y s → ok y s) :
    0.9 * δ ≤ (uniformLaw (Fin k → ZMod q)).expectation fun s => ∫ y, verified W ok y ∂lweMeasure (m + N) α s := by
  have accept (s) : 1 - δ / 10 ≤ (lweMeasure N α s).real {y | ok y s} := by
    have reject : (lweMeasure N α s).real {y | ok y s}ᶜ ≤ δ / 10 := by
      refine (measureReal_mono fun y hy => ?_).trans
        ((real_le_cosMean h.N_pos _ l s (c := -1) (by simp) ht).trans tail)
      rw [Set.mem_ofPred, integral_cosAt_torusSample, ← h.κ_eq]
      linarith [not_le.1 (mt (yes y s) hy)]
    linarith [probReal_compl_eq_one_sub (μ := lweMeasure N α s) (meas s)]
  have one (s) : ∫ x, returns W s x ∂lweMeasure m α s - δ / 10 ≤ ∫ y, verified W ok y ∂lweMeasure (m + N) α s := by
    have mem := fun s' => (isAccept_returns W s').integral_mem (lweMeasure m α s)
    rw [integral_verified W meas]
    refine le_trans ?_ (Finset.single_le_sum (fun s' _ => mul_nonneg (mem s').1 measureReal_nonneg)
      (Finset.mem_univ s))
    nlinarith [accept s, (mem s).1, (mem s).2, h.δ_pos]
  rw [IsSolver, finds_eq] at hW
  linarith [PMF.ex_le_ex_add (μ := uniformLaw (Fin k → ZMod q)) fun s _ => sub_le_iff_le_add.1 (one s)]

/-- On uniform samples: a rule that rejects below `t` accepts with probability at most `δ/10`. -/
private theorem verified_le (no : ∀ y s, ok y s → t ≤ cosMean l y s) :
    ∫ y, verified W ok y ∂(Measure.pi fun _ => unifPair k q) ≤ 0.1 * δ := by
  have accept (s) : (Measure.pi fun _ => unifPair k q).real {y | ok y s} ≤ δ / 10 := by
    refine (measureReal_mono fun y hy => ?_).trans ((real_le_cosMean h.N_pos _ l s (c := 1) (by simp) ht).trans tail)
    simpa [mean_unif h.l_ne_zero] using no y s hy
  rw [integral_verified W meas]
  calc _ ≤ ∑ s, (∫ x, returns W s x ∂Measure.pi fun _ => unifPair k q) * (δ / 10) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (accept s) ((isAccept_returns W s).integral_mem _).1
    _ ≤ 1 * (δ / 10) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_integral_returns_le W _) (by linarith [h.δ_pos])
    _ = _ := by ring

end

variable {W : Reg09.Solver k m q p} {α δ κ : ℝ} {l : ℕ} (h : SolverNumbers α δ κ l N) (hW : IsSolver W α δ)
include h hW

/-- The proof of Lemma 20.3 with exact real numbers; the error probabilities are at most `exp (-N κ²/8) ≤ δ/10`. The
lemma: `exists_solverWith_unit`. -/
theorem verified_exact :
    let a := (uniformLaw (Fin k → ZMod q)).expectation fun s =>
      ∫ y, verified W (N := N) (κ / 2 ≤ cosMean l · ·) y ∂lweMeasure (m + N) α s
    let b := ∫ y, verified W (N := N) (κ / 2 ≤ cosMean l · ·) y ∂(Measure.pi fun _ => unifPair k q)
    0.9 * δ ≤ a ∧ b ≤ 0.1 * δ ∧ 0.8 * δ ≤ |a - b| := by
  have half : 0 ≤ κ / 2 := by linarith [h.le_κ]
  have tail : exp (-N * κ ^ 2 / 8) ≤ δ / 10 :=
    le_trans (exp_le_exp.2 (by nlinarith [show 0 ≤ N * κ ^ 2 by positivity])) h.tail_le
  have tail' : exp (-(N * (κ / 2) ^ 2 / 2)) ≤ δ / 10 := tail.trans_eq' (congrArg _ (by ring))
  have meas (s : Fin k → ZMod q) : MeasurableSet {y : Fin N → Pair k q | κ / 2 ≤ cosMean l y s} :=
    measurableSet_le measurable_const (measurable_const.mul
      (Finset.measurable_sum _ fun i _ => (measurable_cosAt l s).comp (measurable_pi_apply i)))
  have onInstance := le_verified meas h half tail' hW fun _ _ le => by linarith
  have onUniform := verified_le (W := W) meas h half tail' fun _ _ => id
  exact ⟨onInstance, onUniform, le_trans (by linarith) (le_abs_self _)⟩

omit h hW in
/-- PAPER. P02 Lemma 20.3; P03 Lemma 3.3, with exact real numbers: the advantage of the test of the proof, which accepts
the samples `y` with probability `accepts y`. -/
theorem advantage_exact {q : ℕ} [NeZero q] {W : Reg09.Solver k m q p} {α δ : ℝ} (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hN : solverC * log (2 / δ) ≤ N) (hW : δ ≤ W.finds (uniformLaw _) (lweTorusAt m q p α)) :
    let l := ⌈1 / (2 * α)⌉₊
    let κ := exp (-π * l ^ 2 * α ^ 2)
    let accepts (y : Fin (m + N) → Pair k q) : ℝ := (W (truncAll p fun i => y (.castAdd N i))).prob {o | ∃ s ∈ o,
      κ / 2 ≤ 1 / N * ∑ i, (fourier l ((y (.natAdd m i)).2 - ZMod.toAddCircle ((y (.natAdd m i)).1 ⬝ᵥ s))).re}
    0.8 * δ ≤ |((uniformLaw (Fin k → ZMod q)).expectation fun s => ∫ y, accepts y ∂Measure.pi fun _ => torusSample α s)
    -
      ∫ y, accepts y ∂Measure.pi fun _ => unifPair k q| :=
  (verified_exact ⟨hα, hα', hδ, hδ', hN, rfl, rfl⟩ hW).2.2

/-- Lemma 20.3 for every rule `ok` that agrees with the displayed inequality up to an error `κ/200` (proof of
Proposition B.2); the bound `exp (-N κ²/8)` is replaced by `exp (-N κ²/9)`. -/
theorem verified_bounds {ok : (Fin N → Pair k q) → (Fin k → ZMod q) → Prop} (meas : ∀ s, MeasurableSet {y | ok y s})
    (yes : ∀ y s, κ / 2 + κ / 200 ≤ cosMean l y s → ok y s) (no : ∀ y s, ok y s → κ / 2 - κ / 200 ≤ cosMean l y s) :
    0.9 * δ ≤ (uniformLaw (Fin k → ZMod q)).expectation (fun s => ∫ y, verified W ok y ∂lweMeasure (m + N) α s) ∧
      ∫ y, verified W ok y ∂(Measure.pi fun _ => unifPair k q) ≤ 0.1 * δ := by
  have nonneg : 0 ≤ 0.495 * κ := by linarith [h.le_κ]
  have tail : exp (-(N * (0.495 * κ) ^ 2 / 2)) ≤ δ / 10 :=
    le_trans (exp_le_exp.2 (by nlinarith [show 0 ≤ N * κ ^ 2 by positivity])) h.tail_le
  exact ⟨le_verified meas h nonneg tail hW fun y s le => yes y s (by linarith),
    verified_le meas h nonneg tail fun y s acc => by linarith [no y s acc]⟩

end

/-! ## The distinguisher with finite precision (Appendix B.2, (v)) -/

/-- The distinguisher of Lemma 20.3 that decides by `test` on the last `N` samples. -/
@[expose] noncomputable def solverWith (W : Reg09.Solver k m q p)
    (test : Samples (ZMod q) (ZMod (2 ^ p')) N k → (Fin k → ZMod q) → Bool) : Test k (m + N) q p' := fun y =>
  (W (.of fun i => y.1 (.castAdd N i), fun i => dropTo p (y.2 (.castAdd N i)))).map fun o =>
    some (o.any (test (.of fun i => y.1 (.natAdd m i), fun i => y.2 (.natAdd m i))))

/-- The comparison of Appendix B.2, (v), as a function of the last `N` samples, for the number `l` and the threshold
`κ`. -/
@[expose] noncomputable def cosWith (l : ℕ) (κ : ℚ) (y : Samples (ZMod q) (ZMod (2 ^ p')) N k) (s : Fin k → ZMod q) :
    Bool :=
  decide (κ ≤ 1 / N * ∑ i : Fin N,
    cosQ 14 (Int.fract (l * (((y.2 i).val : ℚ) / 2 ^ p' - ((y.1 i ⬝ᵥ s).val : ℚ) / q))))

/-- For rational `α` these numbers are computed. -/
@[expose] noncomputable def cosNumbers (α : ℚ) : ℕ × ℚ :=
  let l := ⌈1 / (2 * α)⌉₊
  (l, gaussQ 14 (l ^ 2 * α ^ 2) / 2)

/-- The comparison with the computed numbers. -/
@[expose] noncomputable def cosLast (α : ℚ) : Samples (ZMod q) (ZMod (2 ^ p')) N k → (Fin k → ZMod q) → Bool :=
  cosWith (cosNumbers α).1 (cosNumbers α).2

theorem changeCos_cosWith {α : ℝ} {l : ℕ} {κ : ℚ} (hl : l = ⌈1 / (2 * α)⌉₊)
    (hκ : |κ - exp (-π * l ^ 2 * α ^ 2) / 2| ≤ 1 / 10 ^ 4) :
    ChangeCos (q := q) (k := k) (p' := p') (N := N) α (cosWith l κ) := fun y s => by
  subst hl
  have cosine (x : ℚ) : |cosQ 14 (Int.fract x) - cos (2 * π * x)| ≤ 1 / 10 ^ 4 := by
    have period : 2 * π * ((Int.fract x : ℚ) : ℝ) = 2 * π * x - ⌊x⌋ * (2 * π) := by
      rw [Int.fract]
      push_cast
      ring
    have := (abs_cosQ_sub_le 14 (Int.fract x)).trans (by norm_num : _ ≤ (1 / 10 ^ 4 : ℝ))
    rwa [period, cos_sub_int_mul_two_pi] at this
  refine ⟨_, _, hκ, fun i => ?_, decide_eq_true_iff⟩
  convert cosine _ using 4
  push_cast
  ring

theorem changeCos_cosLast (α : ℚ) : ChangeCos (q := q) (k := k) (p' := p') (N := N) α (cosLast α) := by
  refine changeCos_cosWith (by rw [cosNumbers, ← Nat.map_ceil (Rat.castHom ℝ) Rat.cast_strictMono]; simp) ?_
  simp only [cosNumbers]
  have := abs_gaussQ_sub_le 14 (⌈1 / (2 * α)⌉₊ ^ 2 * α ^ 2)
  push_cast at this ⊢
  rw [← sub_div, abs_div, mul_assoc, abs_two]
  linarith

/-- A permitted test compares a number near the mean of the cosines with a number near `κ/2`. -/
private theorem ChangeCos.exists_near [NeZero q] {α : ℝ}
    {test : Samples (ZMod q) (ZMod (2 ^ p')) N k → (Fin k → ZMod q) → Bool} (near : ChangeCos α test)
    (hN : (0 : ℝ) < N) {l : ℕ} (hl : l = ⌈1 / (2 * α)⌉₊) {e : ℝ}
    (digits : 2 * π * l / 2 ^ p' ≤ e) (y s) : ∃ c κ : ℝ, |κ - exp (-π * l ^ 2 * α ^ 2) / 2| ≤ 1 / 10 ^ 4 ∧
      |c - cosMean l y s| ≤ 1 / 10 ^ 4 + e ∧ (test (truncAll p' y) s ↔ κ ≤ c) := by
  subst hl
  obtain ⟨c, κ, threshold, terms, compare⟩ := near (truncAll p' y) s
  refine ⟨1 / N * ∑ i, (c i : ℝ), κ, threshold, ?_, compare.trans (by rw [← Rat.cast_le (K := ℝ)]; push_cast; rfl)⟩
  have term (i) : |c i - cosAt _ s (y i)| ≤ 1 / 10 ^ 4 + e :=
    (abs_sub_le ..).trans (add_le_add (terms i) ((abs_cos_trunc_sub_le _ s (y i)).trans digits))
  rw [cosMean, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity), one_div,
    inv_mul_le_iff₀ hN]
  exact (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => term i).trans_eq (by simp [mul_add]))

private theorem acc_solverWith (hp : p ≤ p') (W : Reg09.Solver k m q p)
    (test : Samples (ZMod q) (ZMod (2 ^ p')) N k → (Fin k → ZMod q) → Bool) (y) :
    (solverWith W test (truncAll p' y)).real (some true) = verified W (fun y s => test (truncAll p' y) s) y := by
  rw [solverWith, verified, ← PMF.pr_singleton, PMF.pr_map]
  refine congrArg₂ (fun a b => (W a).prob b) (Prod.ext rfl (funext fun i => dropTo_trunc hp _)) (Set.ext ?_)
  rintro (_ | s)
  · simp
  · simp only [Set.mem_preimage, Option.any_some, Set.mem_singleton_iff, Option.some.injEq, Set.mem_ofPred,
      Option.mem_def, exists_eq_left']
    rfl

/-- P02 Lemma 20.3; P03 Lemma 3.3; P02 Proposition B.2 for this lemma: the advantage, with every change that Appendix
B.2, (v), allows. -/
theorem isDist_solverWith [NeZero q] {W : Reg09.Solver k m q p} {δ : ℝ} {α : ℝ} (α_pos : 0 < α) (α_lt : α < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hW : IsSolver W α δ)
    (hN : solverC * log (2 / δ) ≤ N) (hp : p ≤ p') (hp' : 10 ^ 6 / α ≤ 2 ^ p')
    {test : Samples (ZMod q) (ZMod (2 ^ p')) N k → (Fin k → ZMod q) → Bool} (near : ChangeCos α test) :
    IsDist (solverWith W test) α (0.8 * δ) := by
  set l := ⌈1 / (2 * α)⌉₊ with hl
  have h : SolverNumbers α δ _ l N := ⟨α_pos, α_lt, hδ, hδ', hN, hl, rfl⟩
  have digits : 2 * π * l / 2 ^ p' ≤ 2 * π / 10 ^ 6 := by logs [(solver_numbers α_pos α_lt hl rfl).1]
  have close := near.exists_near h.N_pos hl digits
  have change : 2 * π / 10 ^ 6 + 2 / 10 ^ 4 < exp (-π * l ^ 2 * α ^ 2) / 200 := by linarith [h.le_κ, pi_lt_d2]
  obtain ⟨onInstance, onUniform⟩ := verified_bounds h hW (ok := fun y s => test (truncAll p' y) s)
    (fun s => measurable_readAll (measurable_trunc p') (.of_discrete (s := {y | test y s})))
    (fun y s le => by
      obtain ⟨_, _, threshold, mean, compare⟩ := close y s
      exact compare.2 (by linarith [abs_le.1 threshold, abs_le.1 mean]))
    fun y s acc => by
      obtain ⟨_, _, threshold, mean, compare⟩ := close y s
      linarith [compare.1 acc, abs_le.1 threshold, abs_le.1 mean]
  rw [IsDist, aT, aTop, lweTorus, RandomFunction.accepts_bind, RandomFunction.accepts_uniformLaw]
  simp only [RandomFunction.accepts_lweTorusAt, acc_solverWith hp]
  exact le_trans (by linarith) (le_abs_self _)

variable {Γ : Ctx} {k q p' N : Γ.ι → ℕ} [∀ i, NeZero (q i)]
  {y : ∀ i, Samples (ZMod (q i)) (ZMod (2 ^ p' i)) (N i) (k i)} {s : ∀ i, Fin (k i) → ZMod (q i)}
  (hN : PolyU Γ N) (hq : Poly Γ q) (hp : PolyU Γ p')
include hN hq hp

omit [∀ i, NeZero (q i)] in
theorem poly_cosWith {l : Γ.ι → ℕ} {κ : Γ.ι → ℚ} (hl : Poly Γ l) (hκ : Poly Γ κ) (hy : Poly Γ y) (hs : Poly Γ s) :
    Poly Γ fun i => cosWith (l i) (κ i) (y i) (s i) := by
  poly [cosWith]

omit hN hq hp in
theorem poly_cosNumbers {α : Γ.ι → ℚ} (hα : Poly Γ α) : Poly Γ fun i => cosNumbers (α i) := by
  poly [cosNumbers]
  exact fun _ => by positivity

omit [∀ i, NeZero (q i)] in
theorem poly_cosLast {α : Γ.ι → ℚ} (hα : Poly Γ α) (hy : Poly Γ y) (hs : Poly Γ s) :
    Poly Γ fun i => cosLast (α i) (y i) (s i) :=
  poly_cosWith hN hq hp (poly_cosNumbers hα).fst (poly_cosNumbers hα).snd hy hs

end QL.P02
