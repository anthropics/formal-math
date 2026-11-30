/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.Algo.Draw.Gaussian.Real.Model
public import QL.P04.Machine.Sampling
public import QLStatement.P04.Main
import QL.Text.Alg.Course.Meets
import QL.Gauss.Int.Center
import QL.Run.Texts.Repeat
import QL.Num.Logs.Basic
import QL.Prob.Measure.Interval
import QL.Data.Ring.Sum
import QL.Prob.Measure.Rounding
import QL.Gauss.Int.Dominate
import QL.Gauss.Continuous.Line
import QL.Prob.Measure.PiCompare
public import QL.Num.Interval.Ball

/-! # Paper 4, Lemma A.5: rational approximation of random maps -/

public section

namespace QL.Common

open MeasureTheory ProbabilityTheory Real P04
open scoped ENNReal

/-! ## Lemma A.5: the estimate along lines -/

/-- The probability that the integer parts of the first `n` registers lie in `B`. -/
@[expose] noncomputable def RProg.val (P : RProg) {n : ℕ} (B : Set (Fin n → ℤ)) (s : ℕ → ℝ) : ℝ≥0∞ :=
  P.run s {s' | (fun i : Fin n => ⌊s' i⌋) ∈ B}

/-- Layers have at most `N` cells; sums of the absolute values of the coefficients, and parameters, are at most `A`. -/
@[expose] def RProg.Bd (P : RProg) (N : ℕ) (A : ℝ) : Prop :=
  ∀ l ∈ P, l.length ≤ N ∧ ∀ c ∈ l, ∑ j : Fin c.1.length, |(c.1[j] : ℝ)| ≤ A ∧ c.2.2.code.2 ≤ A

/-- The map `τ` (the printed `ψ`) moves every point by at most `h ≤ 1`; the integrals are over `[-R, R]`. -/
@[sign] structure Jitter (τ : ℝ → ℝ) (h R : ℝ) : Prop where
  measurable : Measurable τ
  near : ∀ t, |τ t - t| ≤ h
  le_one : h ≤ 1
  radius : 0 ≤ R

variable {n : ℕ} {B : Set (Fin n → ℤ)}

theorem measurableSet_floor_mem (B : Set (Fin n → ℤ)) :
    MeasurableSet {s : ℕ → ℝ | (fun i : Fin n => ⌊s i⌋) ∈ B} :=
  (show Measurable fun (s : ℕ → ℝ) (i : Fin n) => ⌊s i⌋ by fun_prop) .of_discrete

theorem RProg.measurable_val (P : RProg) (B : Set (Fin n → ℤ)) : Measurable (P.val B) :=
  (Measure.measurable_coe (measurableSet_floor_mem B)).comp P.measurable_run

theorem RProg.measurable_val_ext0 (P : RProg) (B : Set (Fin n → ℤ)) (m : ℕ) :
    Measurable fun y : Fin m → ℝ => P.val B (extendByZero y) := (P.measurable_val B).comp (measurable_extend m)

theorem RProg.val_le_one (P : RProg) (B : Set (Fin n → ℤ)) (s) : P.val B s ≤ 1 := prob_le_one

theorem RProg.val_nil (B : Set (Fin n → ℤ)) (s) : RProg.val [] B s = B.indicator 1 fun i : Fin n => ⌊s i⌋ :=
  Measure.dirac_apply' _ (measurableSet_floor_mem B)

theorem RProg.val_cons (l : List RCell) (P : RProg) (B : Set (Fin n → ℤ)) (s) :
    RProg.val (l :: P) B s = ∫⁻ y, P.val B (extendByZero y) ∂.pi fun i : Fin l.length => l[i].law s :=
  (Measure.bind_apply (measurableSet_floor_mem B) P.measurable_run.aemeasurable).trans
    (lintegral_map (P.measurable_val B) (measurable_extend _))

/-- The parts of a cell: coefficients, constant term, kind of the operation and its parameter. -/
private theorem RCell.parts_le {c : RCell} {b : ℕ} (h : leafCount c ≤ b) :
    leafCount c.1 ≤ b ∧ leafCount c.2.1 ≤ b ∧ leafCount c.2.2.code.2 ≤ b := by
  have parts : leafCount c.1 + (leafCount c.2.1 + (leafCount c.2.2.code.1 + leafCount c.2.2.code.2)) ≤ b := h
  omega

theorem RProg.bd_leafCount (P : RProg) : P.Bd (leafCount P) (4 ^ leafCount P) := by
  intro l hl
  have layer : leafCount l ≤ leafCount P := leafCount_le_of_mem hl
  refine ⟨(length_lt_leafCount l).le.trans layer, fun c hc => ?_⟩
  obtain ⟨coefficients, -, parameter⟩ := RCell.parts_le ((leafCount_le_of_mem hc).trans layer)
  have four : (4 : ℝ) ^ leafCount P = 2 ^ leafCount P * 2 ^ leafCount P := by
    rw [← mul_pow]
    norm_num
  have one_le : (1 : ℝ) ≤ 2 ^ leafCount P := one_le_pow₀ one_le_two
  have length_lt : c.1.length < leafCount c.1 := length_lt_leafCount c.1
  have terms : (c.1.length : ℝ) ≤ 2 ^ leafCount P :=
    mod_cast (show c.1.length ≤ leafCount P by omega).trans Nat.lt_two_pow_self.le
  have coef (j : Fin c.1.length) : |(c.1[j] : ℝ)| ≤ 2 ^ leafCount P :=
    cast_abs_le_of_leafCount ((leafCount_le_of_mem (List.getElem_mem _)).trans coefficients)
  have param := le_of_abs_le (cast_abs_le_of_leafCount (K := ℝ) parameter)
  refine ⟨(Finset.sum_le_card_nsmul _ _ _ fun j _ => coef j).trans ?_, by nlinarith⟩
  rw [four, Finset.card_fin, nsmul_eq_mul]
  gcongr

theorem RProg.length_le_leafCount (P : RProg) : P.length ≤ leafCount P := (length_lt_leafCount P).le

variable {h R Y Z a : ℝ} {τ : ℝ → ℝ}

@[sign] theorem Jitter.nonneg (J : Jitter τ h R) : 0 ≤ h := (abs_nonneg _).trans (J.near 0)

/-! ### One operation -/

/-- The points `t` at which the integer part of `c + a t` changes. -/
private noncomputable def jump (τ : ℝ → ℝ) (c a : ℝ) : ℝ → ℝ≥0∞ := {t | ⌊c + a * t⌋ ≠ ⌊c + a * τ t⌋}.indicator 1

private theorem Jitter.measurable_jump (J : Jitter τ h R) (c a : ℝ) : Measurable (jump τ c a) :=
  have := J.measurable
  measurable_one.indicator (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl

private theorem Jitter.lintegral_jump (J : Jitter τ h R) (ha : |a| ≤ Z) (hZ : 1 ≤ Z) (hY : 200 * (R + 1) * Z ≤ Y)
    (c : ℝ) : ∫⁻ t in Set.Icc (-R) R, jump τ c a t ≤ .ofReal (Y * h) := by
  refine (lintegral_indicator_one_le _).trans ?_
  rw [Measure.restrict_apply' measurableSet_Icc]
  refine (volume_floor_ne_le J.near J.le_one J.radius a c).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ J.nonneg
  nlinarith [mul_le_mul_of_nonneg_right ha J.radius, mul_nonneg J.radius (zero_le_one.trans hZ), J.radius]

/-- The law `κ t` is a shift of a law `ν t` that is dominated by a fixed measure and changes little with `t`. -/
private structure Shift (κ : ℝ → Measure ℝ) (τ : ℝ → ℝ) (a h R Y : ℝ) where
  slope : ℝ
  ν : ℝ → Measure ℝ
  bound : Measure ℝ
  δ : ℝ → ℝ≥0∞
  slope_le : |slope| ≤ |a|
  prob : ∀ t, IsProbabilityMeasure (ν t)
  law : ∀ t, κ t = (ν t).map (· + t * slope)
  mass : bound .univ ≤ .ofReal Y
  le : ∀ t ∈ Set.Icc (-R) R, ν t ≤ bound
  measurable : Measurable δ
  tv_le : ∀ t, .ofReal ((ν t).totalVariation (ν (τ t))) ≤ δ t
  lintegral_le : ∫⁻ t in Set.Icc (-R) R, δ t ≤ .ofReal (Y * h)

section
variable (J : Jitter τ h R) (ha : |a| ≤ Z) (hZ : 1 ≤ Z) (hY : 200 * (R + 1) * Z ≤ Y) (x : ℝ)

include ha in
private theorem abs_mul_le {t : ℝ} (ht : t ∈ Set.Icc (-R) R) : |a * t| ≤ Z * R := by
  rw [abs_mul]
  exact mul_le_mul ha (abs_le.2 ht) (abs_nonneg _) ((abs_nonneg _).trans ha)

include J ha hZ hY

/-- The integer part. -/
private theorem shift_floor : Nonempty (Shift (fun t => .dirac (⌊x + a * t⌋ : ℤ)) τ a h R Y) := by
  have reach : 0 ≤ Z * R := by positivity
  refine ⟨⟨0, fun t => .dirac (⌊x + a * t⌋ : ℤ), ∑ z ∈ Finset.Icc ⌊x - Z * R⌋ ⌊x + Z * R⌋, .dirac (z : ℝ),
    jump τ x a, by simp, fun _ => inferInstance, by simp, ?_, fun t ht => ?_, J.measurable_jump x a, fun t => ?_,
    J.lintegral_jump ha hZ hY x⟩⟩
  · have ends : ⌊x - Z * R⌋ ≤ ⌊x + Z * R⌋ := Int.floor_mono (by linarith)
    simp only [Measure.finsetSum_apply, measure_univ, Finset.sum_const, nsmul_one, Int.card_Icc]
    rw [← ENNReal.ofReal_natCast, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [Int.floor_le (x + Z * R), Int.lt_floor_add_one (x - Z * R)]
  · obtain ⟨lo, hi⟩ := abs_le.1 (abs_mul_le ha ht)
    exact Finset.single_le_sum (f := fun z : ℤ => Measure.dirac (z : ℝ)) (fun _ _ => Measure.zero_le _)
      (Finset.mem_Icc.2 ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩)
  · by_cases same : ⌊x + a * t⌋ = ⌊x + a * τ t⌋
    · simp [same]
    · simpa [jump, same] using Measure.tv_le_one _ _

/-- The discrete Gaussian. -/
private theorem shift_integerGaussianAt {ρ : ℝ} (wide : 1 ≤ ρ) (hρ : ρ ≤ Z) :
    Nonempty (Shift (fun t => (integerGaussianAt √ρ (x + a * t)).toMeasure.map (↑)) τ a h R Y) := by
  have hR := J.radius
  have h₀ := J.nonneg
  have pos : 0 < ρ := one_pos.trans_le wide
  obtain ⟨w, mass, le⟩ := exists_integerGaussianAt_le pos (show 0 ≤ Z * R by positivity) x
  refine ⟨⟨0, fun t => (integerGaussianAt √ρ (x + a * t)).toMeasure.map (↑), .sum fun z : ℤ => w z • .dirac (z : ℝ),
    fun _ => .ofReal (10 * Z * h), by simp, fun _ => inferInstance, by simp, ?_,
    fun t ht => Measure.le_iff.2 fun S hS => ?_, measurable_const, fun t => ?_, ?_⟩⟩
  · simpa using mass.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  · rw [← PMF.mix_dirac, PMF.map_mix _ _ (measurable_of_countable _), PMF.mix_apply _ _ hS, Measure.sum_apply _ hS]
    refine ENNReal.tsum_le_tsum fun z => ?_
    rw [Measure.map_dirac' (measurable_of_countable _), Measure.smul_apply, smul_eq_mul]
    gcongr
    exact le _ (by simpa using abs_mul_le ha ht) z
  · refine ENNReal.ofReal_le_ofReal ((Measure.tv_map_le _ _ (measurable_of_countable _)).trans ?_)
    rw [PMF.tv_toMeasure]
    refine (tv_integerGaussianAt_center_le (one_le_sqrt.2 wide) _ _).trans ?_
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_sub_comm, mul_assoc]
    gcongr
    exact J.near t
  · rw [setLIntegral_const, volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right hY h₀, mul_nonneg h₀ (zero_le_one.trans hZ)]

/-- Along a line, the law of an operation is a shift. -/
private theorem ROp.shift {o : ROp} (wide : ∀ ρ, o = .disc ρ → (1 : ℝ) ≤ ρ) (hρ : o.code.2 ≤ Z) :
    Nonempty (Shift (fun t => o.law (x + a * t)) τ a h R Y) := by
  have one_le : 1 ≤ Y := by nlinarith [J.radius]
  have moved (e : ∀ t, o.law (x + a * t) = (o.law x).map (· + t * a)) :
      Nonempty (Shift (fun t => o.law (x + a * t)) τ a h R Y) :=
    ⟨⟨a, fun _ => o.law x, o.law x, 0, le_rfl, fun _ => inferInstance, e, by simpa using one_le,
      fun _ _ => le_rfl, measurable_const, by simp, by simp⟩⟩
  have shift (t) : (fun u => x + a * t + u) = (· + t * a) ∘ fun u => x + u := by
    funext u
    simp only [Function.comp]
    ring
  cases o with
  | keep => exact moved fun t => by rw [law, law, Measure.map_dirac' (by fun_prop), mul_comm]
  | floor => exact shift_floor J ha hZ hY x
  | gauss | unif => exact moved fun t => by rw [law, law, Measure.map_map (by fun_prop) (by fun_prop), shift]
  | disc ρ => exact shift_integerGaussianAt J ha hZ hY x (wide ρ rfl) hρ

end

/-! ### One layer -/

private theorem lintegral_sum_le {m : ℕ} {μ : Measure ℝ} {δ : Fin m → ℝ → ℝ≥0∞} (hm : m ≤ Y) (h₀ : 0 ≤ h)
    (mδ : ∀ i, Measurable (δ i)) (hδ : ∀ i, ∫⁻ t, δ i t ∂μ ≤ .ofReal (Y * h)) :
    ∫⁻ t, ∑ i, δ i t ∂μ ≤ .ofReal (Y ^ 2 * h) := by
  have hY : 0 ≤ Y := m.cast_nonneg.trans hm
  rw [lintegral_finsetSum _ fun i _ => mδ i]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hδ i).trans ?_
  rw [Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul m.cast_nonneg, sq, mul_assoc]
  gcongr

/-- The input of `F` has the law `⨂ i, κ i t`, whose factors are shifts. -/
private theorem lintegral_pi_sub_le {m : ℕ} {F : (Fin m → ℝ) → ℝ≥0∞} (mF : Measurable F) (hF : ∀ y, F y ≤ 1)
    (J : Jitter τ h R) {κ : Fin m → ℝ → Measure ℝ} {a : Fin m → ℝ} (s : ∀ i, Shift (κ i) τ (a i) h R Y) (hm : m ≤ Y)
    {E : ℝ≥0∞} (hE : ∀ y, ∫⁻ t in Set.Icc (-R) R,
      F (y + t • fun i => (s i).slope) - F (y + τ t • fun i => (s i).slope) ≤ E) :
    ∫⁻ t in Set.Icc (-R) R, ∫⁻ y, F y ∂.pi (κ · t) - ∫⁻ y, F y ∂.pi (κ · (τ t)) ≤
      E * .ofReal Y ^ m + .ofReal (Y ^ 2 * h) := by
  set b : Fin m → ℝ := fun i => (s i).slope
  have mτ := J.measurable
  have prob (i t) : IsProbabilityMeasure ((s i).ν t) := (s i).prob t
  have finite (i) : IsFiniteMeasure (s i).bound := ⟨(s i).mass.trans_lt ENNReal.ofReal_lt_top⟩
  have shifted (t) : ∫⁻ y, F y ∂.pi (κ · t) = ∫⁻ y, F (y + t • b) ∂.pi fun i => (s i).ν t := by
    simp only [fun i => (s i).law t]
    rw [← Measure.pi_map_pi fun _ => by fun_prop]
    exact lintegral_map mF (by fun_prop)
  have tv_le (t) : .ofReal ((Measure.pi fun i => (s i).ν t).totalVariation (.pi fun i => (s i).ν (τ t))) ≤ ∑ i,
      (s i).δ t := by
    refine (ENNReal.ofReal_le_ofReal (Measure.tv_pi_le _ _)).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Measure.tv_nonneg _ _]
    exact Finset.sum_le_sum fun i _ => (s i).tv_le t
  have mG : Measurable (Function.uncurry fun (t : ℝ) y => F (y + t • b) - F (y + τ t • b)) := by fun_prop
  have pointwise (t) (ht : t ∈ Set.Icc (-R) R) : ∫⁻ y, F y ∂.pi (κ · t) - ∫⁻ y, F y ∂.pi (κ · (τ t)) ≤
      ∫⁻ y, F (y + t • b) - F (y + τ t • b) ∂.pi (fun i => (s i).bound) + ∑ i, (s i).δ t := by
    rw [shifted, shifted, tsub_le_iff_left]
    calc
      _ ≤ ∫⁻ y, F (y + τ t • b) + (F (y + t • b) - F (y + τ t • b)) ∂.pi fun i => (s i).ν t :=
        lintegral_mono fun _ => le_add_tsub
      _ ≤ (∫⁻ y, F (y + τ t • b) ∂.pi (fun i => (s i).ν (τ t)) + ∑ i, (s i).δ t) +
          ∫⁻ y, F (y + t • b) - F (y + τ t • b) ∂.pi fun i => (s i).bound := by
        rw [lintegral_add_left (by fun_prop)]
        refine add_le_add ?_ (lintegral_mono' (by
          simpa using pi_le_smul (c := 1) fun i => by simpa using (s i).le t ht) le_rfl)
        exact (Measure.lintegral_le_add_tv _ _ (by fun_prop) fun _ => hF _).trans (add_le_add_right (tv_le t) _)
      _ = _ := by ring
  refine (setLIntegral_mono' measurableSet_Icc pointwise).trans ?_
  rw [lintegral_add_left mG.lintegral_prod_right, lintegral_lintegral_swap mG.aemeasurable]
  refine add_le_add ((lintegral_mono hE).trans ?_)
    (lintegral_sum_le hm J.nonneg (fun i => (s i).measurable) fun i => (s i).lintegral_le)
  rw [lintegral_const, Measure.pi_univ]
  gcongr
  simpa using Finset.prod_le_pow_card _ _ _ fun i (_ : i ∈ Finset.univ) => (s i).mass

/-- The rate at which the argument of the cell `c` moves in the direction `v`. -/
private noncomputable def RCell.rate (c : RCell) (v : ℕ → ℝ) : ℝ := ∑ j : Fin c.1.length, (c.1[j] : ℝ) * v j

private theorem RCell.law_add_smul (c : RCell) (s v : ℕ → ℝ) (t : ℝ) :
    c.law (s + t • v) = c.2.2.law (c.rate s + c.2.1 + c.rate v * t) := by
  simp only [RCell.law, RCell.affine, rate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul]
  congr 1
  simp only [mul_comm t, mul_assoc]
  ring

private theorem RCell.abs_rate_le {c : RCell} {v : ℕ → ℝ} {A V : ℝ} (hc : ∑ j : Fin c.1.length, |(c.1[j] : ℝ)| ≤ A)
    (hv : ∀ j, |v j| ≤ V) : |c.rate v| ≤ A * V :=
  calc |c.rate v| ≤ ∑ j : Fin c.1.length, |(c.1[j] : ℝ) * v j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ j : Fin c.1.length, |(c.1[j] : ℝ)| * V := by
      simp only [abs_mul]
      gcongr with j
      exact hv j
    _ ≤ A * V := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hc ((abs_nonneg _).trans (hv 0))

private theorem ext0_add_smul {m : ℕ} (y b : Fin m → ℝ) (t : ℝ) :
    extendByZero (y + t • b) = extendByZero y + t • extendByZero b := by
  funext j
  by_cases hj : j < m <;> simp [extendByZero, hj]

/-- The error of the later layers is multiplied by `Y ^ m`, and `Y ^ 2 h` is added. -/
private theorem error_step {m N k : ℕ} (hm : m ≤ N) (hY : 2 ≤ Y) (h₀ : 0 ≤ h) :
    .ofReal (Y ^ ((N + 2) * (k + 1)) * h) * .ofReal Y ^ m + .ofReal (Y ^ 2 * h) ≤
      ENNReal.ofReal (Y ^ ((N + 2) * (k + 1 + 1)) * h) := by
  have one_le : 1 ≤ Y := one_le_two.trans hY
  have later : Y ^ ((N + 2) * (k + 1) + m) ≤ Y ^ ((N + 2) * (k + 1) + N) := by gcongr
  have this_layer : Y ^ 2 ≤ Y ^ ((N + 2) * (k + 1) + N) := pow_le_pow_right₀ one_le (by nlinarith)
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_right_comm, ← add_mul, ← pow_add]
  gcongr
  calc _ ≤ Y ^ ((N + 2) * (k + 1) + N) * 2 := by linarith
    _ ≤ Y ^ ((N + 2) * (k + 1) + N) * Y ^ 2 := by gcongr; nlinarith
    _ = _ := by rw [← pow_add]; ring_nf

/-! ### All layers -/

/-- The empty program. -/
private theorem lintegral_val_nil_sub_le {V : ℝ} (J : Jitter τ h R) (hn : n ≤ Y) (hY : 200 * (R + 1) * (V + 1) ≤ Y)
    {v : ℕ → ℝ} (hv : ∀ j, |v j| ≤ V) (s : ℕ → ℝ) :
    ∫⁻ t in Set.Icc (-R) R, RProg.val [] B (s + t • v) - RProg.val [] B (s + τ t • v) ≤ .ofReal (Y ^ 2 * h) := by
  have hV : 0 ≤ V := (abs_nonneg _).trans (hv 0)
  have jumps (t) : RProg.val [] B (s + t • v) - RProg.val [] B (s + τ t • v) ≤ ∑ i : Fin n, jump τ (s i) (v i) t := by
    by_cases same : ∀ i : Fin n, ⌊s i + v i * t⌋ = ⌊s i + v i * τ t⌋
    · simp [RProg.val_nil, mul_comm _ (v _), same]
    · obtain ⟨i, hi⟩ := not_forall.1 same
      calc _ ≤ 1 := tsub_le_self.trans (RProg.val_le_one ..)
        _ = jump τ (s i) (v i) t := by simp [jump, hi]
        _ ≤ _ := Finset.single_le_sum (f := fun i : Fin n => jump τ (s i) (v i) t) (fun _ _ => zero_le)
          (Finset.mem_univ i)
  exact (lintegral_mono jumps).trans (lintegral_sum_le hn J.nonneg (fun _ => J.measurable_jump ..) fun i =>
    J.lintegral_jump (by linarith [hv i]) (by linarith) hY _)

/-- The induction over the layers, for the positive part of the difference. -/
private theorem RProg.lintegral_val_sub_le {P : RProg} {N : ℕ} {A V : ℝ} (wide : P.Above 1) (bd : P.Bd N A)
    (hA : 1 ≤ A) (hn : n ≤ N) (J : Jitter τ h R) (hN : N + 1 ≤ Y)
    (hY : 200 * (R + 1) * (V + 1) * A ^ (P.length + 1) ≤ Y)
    {v : ℕ → ℝ} (hv : ∀ j, |v j| ≤ V) (s : ℕ → ℝ) :
    ∫⁻ t in Set.Icc (-R) R, P.val B (s + t • v) - P.val B (s + τ t • v) ≤
      .ofReal (Y ^ ((N + 2) * (P.length + 1)) * h) := by
  have h₀ := J.nonneg
  have hR := J.radius
  have below {m : ℕ} (hm : m ≤ N) : (m : ℝ) ≤ Y := by linarith [(Nat.cast_le (α := ℝ)).2 hm]
  have one_le : 1 ≤ Y := by linarith [N.cast_nonneg (α := ℝ)]
  induction P generalizing s v V with
  | nil =>
    have hV : 0 ≤ V := (abs_nonneg _).trans (hv 0)
    have first : 200 * (R + 1) * (V + 1) ≤ Y := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)).trans hY
    refine (lintegral_val_nil_sub_le J (below hn) first hv s).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    simp
  | cons l P ih =>
    have hV : 0 ≤ V := (abs_nonneg _).trans (hv 0)
    rw [List.length_cons, pow_succ' A, ← mul_assoc, mul_assoc _ (V + 1)] at hY
    have first : 200 * (R + 1) * ((V + 1) * A) ≤ Y :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)).trans hY
    have later : 200 * (R + 1) * (A * V + 1) * A ^ (P.length + 1) ≤ Y := le_trans (by gcongr; nlinarith) hY
    have scale : 1 ≤ (V + 1) * A := by nlinarith
    obtain ⟨cells, cell⟩ := bd l List.mem_cons_self
    have rate (i : Fin l.length) : |l[i].rate v| ≤ A * V := RCell.abs_rate_le (cell _ (List.getElem_mem i.2)).1 hv
    have shift (i : Fin l.length) : Shift (fun t => l[i].law (s + t • v)) τ (l[i].rate v) h R Y := by
      simp only [RCell.law_add_smul]
      exact (ROp.shift J ((rate i).trans (by nlinarith)) scale first _
        (wide l List.mem_cons_self _ (List.getElem_mem i.2))
        ((cell _ (List.getElem_mem i.2)).2.trans (by nlinarith))).some
    have slow (j) : |extendByZero (fun i => (shift i).slope) j| ≤ A * V := by
      unfold extendByZero
      split
      · exact (shift _).slope_le.trans (rate _)
      · rw [abs_zero]
        positivity
    simp only [val_cons]
    refine (lintegral_pi_sub_le (measurable_val_ext0 P B _) (fun _ => val_le_one ..) J shift (below cells)
      fun y => ?_).trans (error_step cells (by nlinarith) h₀)
    simp only [ext0_add_smul]
    exact ih (fun l hl => wide l (.tail _ hl)) (fun l hl => bd l (.tail _ hl)) later slow _

private theorem RProg.val_compl (P : RProg) (B : Set (Fin n → ℤ)) (s) : P.val Bᶜ s = 1 - P.val B s :=
  prob_compl_eq_one_sub (measurableSet_floor_mem B)

/-- P04 (A.3), in the proof of Lemma A.5; `Y` is any number with the two lower bounds. -/
theorem RProg.lintegral_abs_val_sub_le {P : RProg} {N : ℕ} {A V : ℝ} (wide : P.Above 1) (bd : P.Bd N A) (hA : 1 ≤ A)
    (hn : n ≤ N) (J : Jitter τ h R) (hN : 2 * (N + 1) ≤ Y) (hY : 400 * (R + 1) * (V + 1) * A ^ (P.length + 1) ≤ Y)
    {v : ℕ → ℝ} (hv : ∀ j, |v j| ≤ V) (s : ℕ → ℝ) :
    ∫⁻ t in Set.Icc (-R) R, .ofReal |(P.val B (s + t • v)).toReal - (P.val B (s + τ t • v)).toReal| ≤
      .ofReal (Y ^ ((N + 2) * (P.length + 1)) * h) := by
  have mτ := J.measurable
  have Y_nonneg : 0 ≤ Y := le_trans (by positivity) hN
  have part (B : Set (Fin n → ℤ)) := lintegral_val_sub_le (B := B) (Y := Y / 2) wide bd hA hn J (by linarith)
    (by linarith) hv s
  have both (a b : ℝ≥0∞) (ha : a ≤ 1) (hb : b ≤ 1) : .ofReal |a.toReal - b.toReal| ≤ (a - b) + ((1 - a) - (1 - b)) := by
    lift a to NNReal using (ha.trans_lt ENNReal.one_lt_top).ne
    lift b to NNReal using (hb.trans_lt ENNReal.one_lt_top).ne
    norm_cast at ha hb ⊢
    simp only [NNReal.coe_add, NNReal.coe_sub_def, NNReal.coe_one, ENNReal.coe_toReal]
    have ha' : (a : ℝ) ≤ 1 := ha
    have hb' : (b : ℝ) ≤ 1 := hb
    grind
  have measurable : Measurable fun t => P.val B (s + t • v) - P.val B (s + τ t • v) :=
    ((P.measurable_val B).comp (by fun_prop)).sub ((P.measurable_val B).comp (by fun_prop))
  refine (lintegral_mono fun t => both _ _ (val_le_one ..) (val_le_one ..)).trans ?_
  rw [lintegral_add_left measurable]
  refine (add_le_add (part B) (by simpa only [val_compl] using part Bᶜ)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, div_pow, ← add_div, ← mul_two, mul_div_assoc]
  gcongr
  exact mul_le_of_le_one_right (by positivity)
    (div_le_one_of_le₀ (le_self_pow₀ one_le_two (by positivity)) (by positivity))

/-! ## The laws and the running time of the machine -/

/-- The law of what the machine does in place of an operation, at the precision `p`. -/
@[expose] noncomputable def ROp.simLaw (p : ℕ) : ROp → ℚ → PMF ℚ
  | keep, x => .pure x
  | floor, x => .pure ⌊x⌋
  | gauss ρ, x => if 0 < ρ then (sampleLaw (4 ^ p * ρ) 0 p).map fun z : ℤ => x + z / 2 ^ p else .pure x
  | unif, x => (uniformBelow (2 ^ p)).map fun u : ℕ => x + u / 2 ^ p
  | disc ρ, x => (sampleLaw ρ x p).map fun z : ℤ => (z : ℚ)

/-- The law of the registers after a run of the machine. -/
@[expose] noncomputable def RProg.simLaw (p : ℕ) : RProg → List ℚ → PMF (List ℚ)
  | [], r => .pure r
  | l :: P, r => (l.mapM fun c => c.2.2.simLaw p (c.arg r) : PMF (List ℚ)).bind (RProg.simLaw p P)

/-- The law of the output of the machine. -/
@[expose] noncomputable def simOrc (T : ℕ) : RandomFunction (RProg × ℕ) RAns := fun x =>
  (x.1.simLaw (precision (leafCount x + T)) []).map fun r => some fun i => ⌊r.getD i 0⌋

theorem RCell.cast_arg (c : RCell) (r : List ℚ) :
    (c.arg r : ℝ) = ∑ j : Fin c.1.length, (c.1[j] : ℝ) * (r.getD j 0 : ℚ) + c.2.1 := by
  obtain ⟨a, v, o⟩ := c
  rw [RCell.arg, Rat.cast_add]
  congr 1
  dsimp only
  induction a generalizing r with
  | nil => simp
  | cons x a ih => cases r <;> simp [Fin.sum_univ_succ, ih]

theorem ROp.dist_sim (p : ℕ) (o : ROp) (x : ℚ) : (o.sim p x).Dist .fair (o.simLaw p x) := by
  cases o
  exacts [.pure _, .pure _, .ite (fun _ => (dist_sampleZ _ _ _).map _) fun _ => .pure _, (Draw.dist_bits p).map _,
    (dist_sampleZ _ _ _).map _]

/-- The machine reads the number of the operation. -/
private theorem ROp.sim_eq (p : ℕ) (o : ROp) (x : ℚ) : o.sim p x =
    if o.code.1 = 1 then .pure (⌊x⌋ : ℚ)
    else if o.code.1 = 2 ∧ 0 < o.code.2 then (sampleZ (4 ^ p * o.code.2) 0 p).bind fun v => .pure (x + v / 2 ^ p)
    else if o.code.1 = 3 then (Draw.bits p).bind fun u => .pure (x + u / 2 ^ p)
    else if o.code.1 = 4 then (sampleZ o.code.2 x p).bind fun v => .pure (v : ℚ)
    else .pure x := by cases o <;> simp [sim, code]

theorem RProg.dist_sim (p : ℕ) (P : RProg) (r : List ℚ) : (P.sim p r).Dist .fair (P.simLaw p r) := by
  refine (Alg.Law.forEach fun l _ r => ((Alg.Law.mapA fun c _ => c.2.2.dist_sim p _).map_step id).congr
    (PMF.map_id _)).congr ?_
  induction P generalizing r with
  | nil => rfl
  | cons l P ih => exact congrArg (PMF.bind _) (funext ih)

theorem dist_simReal (T : ℕ) (x : RProg × ℕ) : (simReal T x).Dist .fair (simOrc T x) := fun f =>
  (RProg.dist_sim _ _ _).map_step (l := [9, 6, 3]) _ f

/-! ## Sizes of the registers -/

private theorem sure_sample {p b : ℕ} {ρ c : ℚ} {ans} (hp : 1 ≤ p) (h : |ρ| ≤ 2 ^ b) :
    (sampleZ ρ c p).Sure ans fun z => |(z : ℚ)| ≤ |c| + 2 ^ (p + b + 7) := by
  have power : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have ceil : ⌈ρ⌉₊ ≤ 2 ^ b := Nat.ceil_le.2 (by simpa using le_of_abs_le h)
  have above : sqrtUp ρ ≤ 2 ^ b * 2 := by
    have := (⌈ρ⌉₊ - 1).sqrt_le_self
    rw [sqrtUp_eq]
    omega
  have window : p * sqrtUp ρ ≤ 2 ^ (p + b + 7) := by logs [p.lt_two_pow_self]
  refine (sure_sampleZ hp).mono fun z near => ?_
  have window : (p * sqrtUp ρ : ℚ) ≤ 2 ^ (p + b + 7) := mod_cast window
  linarith [abs_sub_abs_le_abs_sub (z : ℚ) c]

private theorem sure_op {p b d M : ℕ} {o : ROp} {x : ℚ} {ans} (hp : 1 ≤ p) (h : |o.code.2| ≤ 2 ^ b)
    (hx : Tame d M x) :
    (o.sim p x).Sure ans (Tame (d * 2 ^ p) (M + 2 ^ (3 * p + b + 7))) := by
  have int {z : ℤ} (hz : |(z : ℚ)| ≤ |x| + 2 ^ (3 * p + b + 7)) :
      Tame (d * 2 ^ p) (M + 2 ^ (3 * p + b + 7)) (z : ℚ) := by
    refine (Tame.intCast z).mono (one_dvd _) ?_
    zify
    exact_mod_cast hz.trans (add_le_add_left (tame_rat.1 hx).2 _)
  have add {z : ℤ} (hz : |(z : ℚ)| ≤ 2 ^ (3 * p + b + 7)) :
      Tame (d * 2 ^ p) (M + 2 ^ (3 * p + b + 7)) (x + z / 2 ^ p) := by
    have grid : Tame (2 ^ p) z.natAbs (z / 2 ^ p : ℚ) := .of_mul_eq (by positivity) (by push_cast; field_simp)
    refine (hx.mono (dvd_mul_right ..) le_rfl).add (grid.mono (dvd_mul_left ..) ?_)
    zify
    exact_mod_cast hz
  rw [ROp.sim_eq]
  split_ifs
  · rintro _ rfl
    have floor : |(⌊x⌋ : ℚ)| ≤ |x| + 1 := by
      rw [abs_le]
      constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x, le_abs_self x, neg_abs_le x]
    exact int (floor.trans (add_le_add_right (one_le_pow₀ one_le_two) _))
  · rintro _ ⟨z, hz, rfl⟩
    have width : |4 ^ p * o.code.2| ≤ 2 ^ (2 * p + b) := by
      rw [abs_mul, abs_pow, pow_add, pow_mul]
      gcongr
      norm_num
    exact add ((sure_sample hp width z hz).trans_eq (by ring_nf))
  · rintro _ ⟨u, hu, rfl⟩
    have bits : u ≤ 2 ^ (3 * p + b + 7) := (Draw.sure_bits u hu).le.trans (Nat.pow_le_pow_right two_pos (by omega))
    simpa using add (z := u) (by simpa using mod_cast bits)
  · rintro _ ⟨z, hz, rfl⟩
    refine int ((sure_sample hp h z hz).trans ?_)
    gcongr
    exacts [one_le_two, by omega]
  · rintro _ rfl
    simpa using add (z := 0) (by simp)

/-- The affine form of a cell with coefficients over `e` at registers over `d`. -/
private theorem tame_arg {b k d e : ℕ} {c : RCell} {r : List ℚ} (len : leafCount c.1 ≤ b)
    (coef : ∀ a ∈ c.2.1 :: c.1, Tame e (2 ^ b) a) (hr : ∀ q ∈ r, Tame d (2 ^ k) q) :
    Tame (e * d) (2 ^ b * (2 ^ b * 2 ^ k) + 2 ^ b) (c.arg r) := by
  have terms : ∀ y ∈ List.zipWith (· * ·) c.1 r, Tame (e * d) (2 ^ b * 2 ^ k) y := by
    simp only [← List.map_uncurry_zip_eq_zipWith, List.forall_mem_map]
    exact fun y hy => (coef _ (.tail _ (List.of_mem_zip hy).1)).mul (hr _ (List.of_mem_zip hy).2)
  have count : (List.zipWith (· * ·) c.1 r).length ≤ 2 ^ b := by
    have short : c.1.length < leafCount c.1 := length_lt_leafCount c.1
    have power : b < 2 ^ b := b.lt_two_pow_self
    rw [List.length_zipWith]
    omega
  refine ((Tame.list_sum terms).add ((coef _ (.head _)).mono (dvd_mul_right ..) le_rfl)).mono dvd_rfl ?_
  gcongr

private theorem pow_add_le (p b k : ℕ) :
    2 ^ b * (2 ^ b * 2 ^ k) + 2 ^ b + 2 ^ (3 * p + b + 7) ≤ 2 ^ (k + (3 * p + 2 * b + 9)) := by logs

private theorem sure_layer {p b k : ℕ} {l : List RCell} {r : List ℚ} {ans} (hp : 1 ≤ p) (hl : leafCount l ≤ b)
    (hr : HtOn k (· ∈ r)) :
    (Alg.mapA l fun c => c.2.2.sim p (c.arg r)).Sure ans
      fun r' => r'.length ≤ b ∧ HtOn (k + (3 * p + 2 * b + 9)) (· ∈ r') := by
  have coef_le (c : RCell) : leafCount (c.2.1 :: c.1) ≤ leafCount c := by
    change leafCount c.2.1 + leafCount c.1 ≤ leafCount c.1 + (leafCount c.2.1 + _)
    omega
  obtain ⟨d, d0, hd, hr⟩ := hr
  obtain ⟨e, e0, he, hc⟩ := (HtOn.list _).of_le ((leafCount_flatMap_le coef_le l).trans hl)
  have cell (c) (mem : c ∈ l) :
      (c.2.2.sim p (c.arg r)).Sure ans (Tame (e * d * 2 ^ p) (2 ^ (k + (3 * p + 2 * b + 9)))) := by
    obtain ⟨coefficients, -, parameter⟩ := RCell.parts_le ((leafCount_le_of_mem mem).trans hl)
    have arg := tame_arg coefficients (fun a ha => hc a (List.mem_flatMap.2 ⟨c, mem, ha⟩)) hr
    exact (sure_op hp (rat_abs_le_of_leafCount parameter) arg).mono fun y hy => hy.mono dvd_rfl (pow_add_le p b k)
  have denominator : e * d * 2 ^ p ≤ 2 ^ (k + (3 * p + 2 * b + 9)) := by
    grw [he, hd, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  refine (Alg.Sure.mapA cell).mono fun r' h =>
    ⟨h.length_eq.ge.trans ((length_lt_leafCount l).le.trans hl), e * d * 2 ^ p, by
      positivity, denominator, fun q hq => ?_⟩
  obtain ⟨i, rfl⟩ := List.get_of_mem hq
  exact h.get (i.2.trans_eq h.length_eq.symm) i.2

/-! ## Polynomial time -/

section
variable {Γ : Ctx} {p T : Γ.ι → ℕ}

private theorem brisk_op {o : Γ.ι → ROp} {x : Γ.ι → ℚ} (hp : PolyU Γ p) (ho : Poly Γ o) (hx : Poly Γ x) :
    Brisk Γ (fun _ => ⊤) fun i => (o i).sim (p i) (x i) := by
  simp only [ROp.sim_eq]
  poly

private derive_poly RCell.arg

theorem brisk_sim {P : Γ.ι → RProg} (hp : PolyU Γ p) (hP : Poly Γ P) (pos : ∀ i, 1 ≤ p i) :
    Brisk Γ (fun _ => ⊤) fun i => (P i).sim (p i) [] := by
  let Inv i (u : RProg) (r : List ℚ) : Prop :=
    r.length ≤ leafCount (P i) ∧ HtOn (u.length * (3 * p i + 2 * leafCount (P i) + 9)) (· ∈ r)
  have height : PBd Γ fun i => leafCount (P i) * (3 * p i + 2 * leafCount (P i) + 9) := by poly
  have small : Small Γ (fun _ => List ℚ) fun i r => ∃ u v, P i = u ++ v ∧ Inv i u r := by
    refine ((Small.tame (.const 1) height).list hP.leafCount).mono fun i r ⟨u, v, e, h, hr⟩ => ⟨h, fun q hq => ?_⟩
    have len : u.length ≤ leafCount (P i) := le_trans (by simp [e]) (length_lt_leafCount (P i)).le
    obtain ⟨d, d0, hd, hr⟩ := hr.of_le (Nat.mul_le_mul_right _ len)
    exact ⟨d, _, d0, hd, le_rfl, hr q hq⟩
  refine .forEach Inv (fun _ => ⟨zero_le, 1, one_pos, Nat.one_le_two_pow, nofun⟩) (fun i u l v r e h => ?_)
    small hP .nil (by poly [brisk_op])
  refine .bind ?_ fun _ => .step
  simpa [Inv, add_mul] using sure_layer (pos i) (leafCount_le_of_mem (by simp [e])) h.2

/-- P04 Lemma A.5, the running time of the text `simReal`. -/
theorem brisk_simReal {x : Γ.ι → RProg × ℕ} (hT : PolyU Γ T) (hx : Poly Γ x) (hn : PolyU Γ fun i => (x i).2) :
    Brisk Γ (fun _ => ⊤) fun i => simReal (T i) (x i) := by
  have hν : PolyU Γ fun i => precision (leafCount (x i) + T i) := (hx.un_leafCount.un_add hT).un_pow 11
  have registers := PolyEnum.fin hn
  refine .step_share hν.toPoly fun recorded => .share (PolyU.of_bd recorded hν.bd.weaken) fun ν => ?_
  refine (brisk_sim ν hx.fst.weaken.weaken fun _ =>
    Nat.one_le_pow _ _ (Nat.add_pos_left (BinaryTree.size_pos _) _)).bind (.step _ ?_)
  poly

end

/-! ## The approximation -/

private theorem lintegral_le_add_tv {μ ν : Measure ℤ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : ℤ → ℝ≥0∞}
    (h1 : ∀ x, f x ≤ 1) {ε : ℝ} (h : μ.totalVariation ν ≤ ε) : ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + .ofReal ε :=
  (μ.lintegral_le_add_tv ν .of_discrete h1).trans (by gcongr)

/-- A sample with a bounded density is rounded. -/
private theorem lintegral_le_round {μ : Measure ℝ} {c R : ℝ} {η δ : ℝ≥0∞} (density : ∀ B, μ B ≤ .ofReal c * volume B)
    (tail : μ (Set.Icc (-R) R)ᶜ ≤ δ) {g g' : ℝ → ℝ≥0∞} (hg' : Measurable g') (h1 : ∀ t, g t ≤ 1)
    (h : ∫⁻ t in Set.Icc (-R) R, g t - g' t ≤ η) : ∫⁻ t, g t ∂μ ≤ ∫⁻ t, g' t ∂μ + (.ofReal c * η + δ) := by
  have dominated : μ ≤ ENNReal.ofReal c • volume := Measure.le_iff'.2 density
  refine (lintegral_mono fun t => le_add_tsub (a := g t) (b := g' t)).trans ?_
  rw [lintegral_add_left hg', ← lintegral_add_compl (fun t => g t - g' t) (measurableSet_Icc (a := -R) (b := R))]
  gcongr
  · refine (lintegral_mono' (Measure.restrict_mono_measure dominated _) le_rfl).trans ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
    gcongr
  · exact (lintegral_mono fun t => tsub_le_self.trans (h1 t)).trans (by simpa using tail)

private theorem lintegral_cast_map {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ : PMF α) (g : α → ℚ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ t, f t ∂(μ.map g).toMeasure.map (↑) = ∫⁻ a, f (g a) ∂μ.toMeasure := by
  rw [← PMF.toMeasure_map _ _ .of_discrete, lintegral_map hf .of_discrete, lintegral_map .of_discrete .of_discrete]

private theorem tv_sample {p L : ℕ} {ρ : ℚ} (c : ℚ) (wide : 1 ≤ ρ) (hp : L ≤ p) (large : 16 ≤ L) :
    (integerGaussianAt √ρ c).toMeasure.totalVariation (sampleLaw ρ c p).toMeasure ≤ 10 * 2⁻¹ ^ L := by
  rw [PMF.tv_toMeasure, PMF.tv_comm]
  linarith [tv_sampleLaw (c := c) wide (large.trans hp), half_pow_le (K := ℝ) hp,
    pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) L]

private theorem abs_grid_sub_le {p : ℕ} {t : ℝ} {z : ℤ} (h : |z - 2 ^ p * t| ≤ 1) : |z / 2 ^ p - t| ≤ 2⁻¹ ^ p := by
  have scale : z / 2 ^ p - t = (z - 2 ^ p * t) / 2 ^ p := by field_simp
  rw [scale, abs_div, abs_of_pos (a := 2 ^ p) (by positivity), inv_pow, ← one_div]
  gcongr

/-- The rounded continuous Gaussian and the simulated discrete Gaussian on the grid `2^(-q-S) ℤ`. -/
private theorem tv_round_realGaussian {ρ : ℚ} {S q L : ℕ} (lo : 1 ≤ 2 ^ S * √ρ) (h8 : 16 ≤ L) (hq : L ≤ q) :
    ((realGaussian √ρ).map fun t => round (2 ^ (q + S) * t)).totalVariation
      (sampleLaw (4 ^ (q + S) * ρ) 0 (q + S)).toMeasure ≤
      11 * 2⁻¹ ^ L := by
  have wide : 1 ≤ 4 ^ S * ρ := mod_cast one_le_sqrt.1 (lo.trans_eq (Real.sqrt_four_pow_mul S ρ).symm)
  have near := tv_sampleLaw_round (ν := q + S) (by omega : 1 ≤ q) wide (by omega)
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Real.sqrt_four_pow_mul, ← realGaussian_map_const_mul,
    Measure.map_map (by exact Real.measurable_round.comp (by fun_prop))
    (by fun_prop), Measure.tv_comm] at near
  simp only [Function.comp_def, ← mul_assoc, ← pow_add] at near
  have small : (1 : ℝ) / 4 ^ q ≤ 2⁻¹ ^ L := by logs
  linarith [half_pow_le (K := ℝ) (hq.trans (Nat.le_add_right q S)), pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) L]

/-- The function `f` changes little in the mean if its argument is moved by at most `2^(-p)`. -/
private def Osc (f : ℝ → ℝ≥0∞) (p : ℕ) (R η : ℝ) : Prop :=
  ∀ (x : ℝ) (τ : ℝ → ℝ), Measurable τ → (∀ t, |τ t - t| ≤ 2⁻¹ ^ p) →
    ∫⁻ t in Set.Icc (-R) R, f (x + t) - f (x + τ t) ≤ .ofReal η

/-! ## One operation -/

section
variable {S L p u : ℕ} {η : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h1 : ∀ t, f t ≤ 1)
include hf h1

private theorem near_gauss {ρ : ℚ} (x : ℝ) (lo : 1 ≤ 2 ^ S * √ρ) (hi : √ρ ≤ 2 ^ S) (h8 : 16 ≤ L) (hp : S + L ≤ p)
    (hu : exp (-π * u ^ 2) ≤ 2⁻¹ ^ L) (hη : 2 ^ S * η ≤ 2⁻¹ ^ L) (osc : Osc f p (u * 2 ^ S) η) :
    ∫⁻ t, f (x + t) ∂realGaussian √ρ ≤
      ∫⁻ z : ℤ, f (x + z / 2 ^ p) ∂(sampleLaw (4 ^ p * ρ) 0 p).toMeasure + .ofReal (14 * 2⁻¹ ^ L) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + S := ⟨p - S, by omega⟩
  have pos : 0 < √ρ := (mul_pos_iff_of_pos_left (by positivity)).1 (one_pos.trans_le lo)
  have density (B) : realGaussian √ρ B ≤ .ofReal (2 ^ S) * volume B :=
    (realGaussian_le_volume pos B).trans (by gcongr; rwa [div_le_iff₀ pos])
  have tail : realGaussian √ρ (Set.Icc (-(u * 2 ^ S)) (u * 2 ^ S))ᶜ ≤ .ofReal (2 * 2⁻¹ ^ L) := by
    refine (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2
      ((measureReal_mono fun t ht => ?_).trans ((realGaussian_abs_tail pos u.cast_nonneg).trans (by linarith)))
    exact (mul_le_mul_of_nonneg_left hi u.cast_nonneg).trans (not_le.1 fun h => ht (abs_le.1 h)).le
  have grid : Measurable fun t : ℝ => round (2 ^ (q + S) * t) := Real.measurable_round.comp (by fun_prop)
  have rounded := lintegral_le_round density tail (by fun_prop) (fun _ => h1 _)
    (osc x (fun t => round (2 ^ (q + S) * t) / 2 ^ (q + S)) (by fun_prop) fun t =>
      abs_grid_sub_le ((abs_sub_comm ..).trans_le ((abs_sub_round _).trans (by norm_num))))
  have simulated := lintegral_le_add_tv (f := fun z : ℤ => f (x + z / 2 ^ (q + S))) (fun _ => h1 _)
    (tv_round_realGaussian (q := q) lo h8 (by omega))
  rw [lintegral_map .of_discrete grid] at simulated
  refine rounded.trans ((add_le_add_left simulated _).trans ?_)
  rw [add_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  grw [hη]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem near_unif {R : ℝ} (x : ℝ) (hR : 1 ≤ R) (osc : Osc f p R η) :
    ∫⁻ t in .Ico 0 1, f (x + t) ≤ ∫⁻ z : ℕ, f (x + z / 2 ^ p) ∂(uniformBelow (2 ^ p)).toMeasure + .ofReal η := by
  have tail : volume.restrict (.Ico 0 1) (Set.Icc (-R) R)ᶜ ≤ 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.disjoint_iff_inter_eq_empty.1, measure_empty]
    exact Set.disjoint_compl_left_iff_subset.2 fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have rounded := lintegral_le_round (c := 1) (fun B => (Measure.restrict_apply_le ..).trans_eq (by simp)) tail
    (by fun_prop) (fun _ => h1 _) (osc x (fun t => ⌊2 ^ p * t⌋ / 2 ^ p) (by fun_prop) fun t =>
      abs_grid_sub_le (Int.abs_sub_lt_one_of_floor_eq_floor (by simp)).le)
  have residues (q) [h : NeZero q] : ((uniformLaw (ZMod q)).map fun a => (a.val : ℤ)) = (uniformBelow q).map (↑) := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne
    same_draws [uniformBelow]
  have law := map_floor_unitIco (2 ^ p)
  rw [residues, ← PMF.toMeasure_map _ _ .of_discrete] at law
  have mean := congrArg (∫⁻ z : ℤ, f (x + z / 2 ^ p) ∂·) law
  simp only [lintegral_map .of_discrete (by fun_prop : Measurable fun u : ℝ => ⌊((2 ^ p : ℕ) : ℝ) * u⌋),
    lintegral_map (f := fun z : ℤ => f (x + z / 2 ^ p)) .of_discrete (.of_discrete (f := ((↑) : ℕ → ℤ)))] at mean
  push_cast at mean
  simpa [mean] using rounded

omit hf h1 in
/-- A positive rational number of at most `S` bits lies between `2^(-S)` and `2^S`, and so does its root. -/
private theorem sqrt_mem_of_leafCount {ρ : ℚ} (pos : 0 < ρ) (hS : leafCount ρ ≤ S) : 1 ≤ 2 ^ S * √ρ ∧ √ρ ≤ 2 ^ S := by
  logs [le_two_pow_leafCount (K := ℝ) ρ, inv_two_pow_le_of_leafCount (K := ℝ) pos hS]

private theorem near_op {o : ROp} (x : ℚ) (wide : ∀ ρ, o = .disc ρ → (1 : ℝ) ≤ ρ) (hS : leafCount o.code.2 ≤ S)
    (h8 : 16 ≤ L) (hp : S + L ≤ p) (hu₁ : 1 ≤ u) (hu : exp (-π * u ^ 2) ≤ 2⁻¹ ^ L) (h0 : 0 ≤ η)
    (hη : 2 ^ S * η ≤ 2⁻¹ ^ L) (osc : Osc f p (u * 2 ^ S) η) :
    ∫⁻ t, f t ∂o.law x ≤ ∫⁻ t, f t ∂(o.simLaw p x).toMeasure.map (↑) + .ofReal (14 * 2⁻¹ ^ L) := by
  have exact (y : ℚ) :
      ∫⁻ t, f t ∂.dirac (y : ℝ) ≤ ∫⁻ t, f t ∂(PMF.pure y).toMeasure.map (↑) + .ofReal (14 * 2⁻¹ ^ L) := by
    rw [PMF.toMeasure_pure, Measure.map_dirac' .of_discrete]
    exact le_self_add
  have one_le : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ one_le_two
  have err_pos : (0 : ℝ) < 2⁻¹ ^ L := by positivity
  cases o with
  | keep => simpa [ROp.law, ROp.simLaw] using exact x
  | floor => simpa [ROp.law, ROp.simLaw] using exact ⌊x⌋
  | gauss ρ =>
    by_cases pos : 0 < ρ
    · obtain ⟨lo, hi⟩ := sqrt_mem_of_leafCount pos hS
      simp only [ROp.law, ROp.simLaw, pos, ↓reduceIte]
      rw [lintegral_cast_map _ _ hf, lintegral_map hf (by fun_prop)]
      push_cast
      exact near_gauss hf h1 x lo hi h8 hp hu hη osc
    · have root : √(ρ : ℝ) = 0 := sqrt_eq_zero_of_nonpos (mod_cast not_lt.1 pos)
      simpa [ROp.law, ROp.simLaw, pos, root] using exact x
  | unif =>
    simp only [ROp.law, ROp.simLaw]
    rw [lintegral_cast_map _ _ hf, lintegral_map hf (by fun_prop)]
    push_cast
    refine (near_unif hf h1 x (one_le_mul_of_one_le_of_one_le (mod_cast hu₁) one_le) osc).trans ?_
    gcongr
    nlinarith
  | disc ρ =>
    simp only [ROp.law, ROp.simLaw]
    rw [lintegral_cast_map _ _ hf, lintegral_map hf .of_discrete]
    push_cast
    refine (lintegral_le_add_tv (fun _ => h1 _)
      (tv_sample (p := p) (L := L) x (mod_cast wide ρ rfl) (by omega) h8)).trans ?_
    gcongr
    norm_num

end

/-! ## All operations -/

private theorem ext0_update {m : ℕ} (y : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    extendByZero (Function.update y i t) = Function.update (extendByZero y) i t := by
  funext j
  by_cases hj : j = i
  · simp [extendByZero, hj]
  · simp [extendByZero, hj, Fin.ext_iff]

/-- Every operation of `P` may be simulated at the price `ε`, whatever the rest of the program tests. -/
private def Simulated {n : ℕ} (B : Set (Fin n → ℤ)) (p : ℕ) (ε : ℝ≥0∞) (P : RProg) : Prop :=
  ∀ l P', l :: P' <:+ P → ∀ c ∈ l, ∀ (x : ℚ) (s : ℕ → ℝ) (i : ℕ),
    ∫⁻ t, RProg.val P' B (Function.update s i t) ∂c.2.2.law x ≤
      ∫⁻ t, RProg.val P' B (Function.update s i t) ∂(c.2.2.simLaw p x).toMeasure.map (↑) + ε

/-- The errors of the operations add up. -/
private theorem val_le {n N p : ℕ} {ε : ℝ≥0∞} {B : Set (Fin n → ℤ)} {P : RProg} (hN : ∀ l ∈ P, l.length ≤ N)
    (h : Simulated B p ε P) (r : List ℚ) : P.val B (fun j => (r.getD j 0 : ℚ)) ≤
      (P.simLaw p r).toOuterMeasure {r | (fun i : Fin n => ⌊r.getD i 0⌋) ∈ B} + P.length * (N * ε) := by
  induction P generalizing r with
  | nil =>
    classical
    rw [RProg.val_nil, RProg.simLaw, PMF.toOuterMeasure_pure_apply]
    simp [Set.indicator_apply]
  | cons l P ih =>
    have later := ih (fun l hl => hN l (.tail _ hl)) fun l P' hs => h l P' (hs.trans (List.suffix_cons ..))
    have measurable := RProg.measurable_val_ext0 P B l.length
    have registers (y : Fin l.length → ℚ) :
        (extendByZero fun i => (y i : ℝ)) = fun j => (((List.ofFn y).getD j 0 : ℚ) : ℝ) := by
      funext j
      unfold extendByZero
      split <;> simp [*]
    rw [RProg.val_cons]
    simp only [RCell.law, ← RCell.cast_arg]
    refine (lintegral_pi_le_add (ν := fun i => (l[i].2.2.simLaw p (l[i].arg r)).toMeasure.map (↑)) (ε := ε)
      measurable fun i y => ?_).trans ?_
    · simp only [ext0_update]
      exact h l P List.suffix_rfl _ (List.getElem_mem _) ..
    rw [← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable, ← PMF.toMeasure_pi,
      lintegral_map measurable .of_discrete, RProg.simLaw, PMF.mapM_eq_pi, PMF.bind_map,
      PMF.toOuterMeasure_bind_apply, List.length_cons, Nat.cast_succ, add_mul, one_mul, ← add_assoc, Fintype.card_fin]
    refine add_le_add ((lintegral_mono fun y => (congrArg _ (registers y)).trans_le (later _)).trans_eq ?_) ?_
    · rw [lintegral_add_right _ measurable_const, lintegral_countable']
      simp [mul_comm, PMF.toMeasure_apply_singleton]
    · gcongr
      exact hN l (.head _)

private theorem size_le {S X k : ℕ} (hX : S + 8 ≤ X) (hk : k ≤ S) :
    400 * (X * 2 ^ S + 1) * (1 + 1) * (4 ^ S) ^ k ≤ 2 ^ (3 * X ^ 2) := by
  have radius : X * 2 ^ S + 1 ≤ 2 ^ X * 2 ^ S := by nlinarith [X.lt_two_pow_self, Nat.two_pow_pos S]
  logs [9 + X + S + 1 + 2 * S * k ≤ 3 * X ^ 2]

/-- The rest `P'` of a program changes little in the mean if one register is moved by at most `2^(-p)`: one side of
(A.3), with `X` in place of `b + t` (so `ζ₀ = 2^b X`, `Y = 2^(3 X²)`) and `b + n` for the number of entries. -/
private theorem osc_val {P P' : RProg} {n X p : ℕ} (wide : P.Above 1) (sub : P' ⊆ P)
    (short : P'.length + 1 ≤ leafCount P) (hX : leafCount P + n + 8 ≤ X) (B : Set (Fin n → ℤ)) (s : ℕ → ℝ) (i : ℕ) :
    Osc (fun t => P'.val B (Function.update s i t)) p (X * 2 ^ leafCount P)
      ((2 ^ (3 * X ^ 2)) ^ ((leafCount P + n + 2) * (P'.length + 1)) * 2⁻¹ ^ p) := by
  intro x τ mτ near
  have line (t : ℝ) : Function.update s i (x + t) = Function.update s i x + t • Pi.single i 1 := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  have bd : P'.Bd (leafCount P + n) (4 ^ leafCount P) := fun l hl =>
    (P.bd_leafCount l (sub hl)).imp_left (·.trans (Nat.le_add_right ..))
  have cells : 2 * (leafCount P + n + 1) ≤ 2 ^ (3 * X ^ 2) := le_trans (by nlinarith) Nat.lt_two_pow_self.le
  simp only [line]
  have sub_le (a b : ℝ≥0∞) (ha : a ≤ 1) : a - b ≤ .ofReal |a.toReal - b.toReal| := by
    rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (ha.trans_lt ENNReal.one_lt_top).ne)]
    rcases le_total a b with le | le
    · simp [tsub_eq_zero_of_le le]
    · exact ENNReal.ofReal_le_ofReal
        ((ENNReal.toReal_sub_of_le le (ha.trans_lt ENNReal.one_lt_top).ne).trans_le (le_abs_self _))
  refine (lintegral_mono fun t => sub_le _ _ (RProg.val_le_one ..)).trans (RProg.lintegral_abs_val_sub_le (V := 1)
    (fun l hl => wide l (sub hl)) bd (one_le_pow₀ (by norm_num)) (Nat.le_add_left ..)
    ⟨mτ, near, pow_le_one₀ (by norm_num) (by norm_num), by positivity⟩ (mod_cast cells)
    (mod_cast size_le (by omega) short) (fun j => ?_) _)
  by_cases hj : j = i <;> simp [hj]

/-- At a precision `p ≥ X^5` every operation is simulated within `14 · 2^(-5X)`. -/
private theorem simulated {P : RProg} {n X p : ℕ} (wide : P.Above 1) (hX : leafCount P + n + 8 ≤ X) (hp : X ^ 5 ≤ p)
    (B : Set (Fin n → ℤ)) : Simulated B p (.ofReal (14 * 2⁻¹ ^ (5 * X))) P := by
  intro l P' suffix c hc y s i
  have layer : l ∈ P := suffix.subset List.mem_cons_self
  have short : P'.length + 1 ≤ leafCount P := suffix.length_le.trans P.length_le_leafCount
  have eight : (8 : ℝ) ≤ X := by exact_mod_cast (by omega : 8 ≤ X)
  have fourth : 8 * X ≤ X ^ 4 := by nlinarith [Nat.pow_le_pow_left (by omega : 2 ≤ X) 3]
  have fifth : 8 * X ^ 4 ≤ X ^ 5 := by logs
  obtain ⟨-, -, parameter⟩ := RCell.parts_le ((leafCount_le_of_mem hc).trans (leafCount_le_of_mem layer))
  have exponent : (leafCount P + n + 2) * (P'.length + 1) ≤ X * X := by gcongr <;> omega
  refine near_op (S := leafCount P) (u := X) ((RProg.measurable_val P' _).comp (measurable_update s))
    (fun _ => RProg.val_le_one ..) y (wide l layer c hc) parameter (by omega) (by omega) (by omega) ?_
    (by positivity) ?_ (osc_val wide (fun _ h => suffix.subset (.tail _ h)) short hX B s i)
  · rw [neg_mul]
    refine exp_neg_le_half_pow_of_mul_le ?_
    push_cast
    nlinarith [two_le_pi]
  · rw [← mul_assoc, ← pow_mul, ← pow_add]
    exact mul_half_pow_le le_rfl (by nlinarith)

/-- P04 Lemma A.5, the statistical distance for the text `simReal`: the step «The total error». -/
theorem tv_simOrc {T : ℕ} (hT : 1 ≤ T) {x : RProg × ℕ} (h : x.1.Above 1) (fits : RFits x) :
    (simOrc T x).totalVariation (realOrc x) ≤ 1 / 2 ^ T := by
  obtain ⟨P, n⟩ := x
  obtain ⟨X, hX⟩ : ∃ X, X = leafCount P + n + T + 8 := ⟨_, rfl⟩
  have enough : X ^ 5 ≤ precision (leafCount (P, n) + T) := by
    obtain ⟨y, hy⟩ : ∃ y, y = leafCount P + leafCount n + T := ⟨_, rfl⟩
    have : 0 < leafCount P := BinaryTree.size_pos _
    have : 0 < leafCount n := BinaryTree.size_pos _
    have fits : n ≤ leafCount P := fits
    rw [show precision (leafCount (P, n) + T) = y ^ 11 from hy ▸ rfl]
    refine (Nat.pow_le_pow_left (by omega : X ≤ 2 * y + 5) 5).trans ?_
    obtain rfl | four : y = 3 ∨ 4 ≤ y := by omega
    · norm_num
    · exact (Nat.pow_le_pow_left (by nlinarith : 2 * y + 5 ≤ y ^ 2) 5).trans
        (pow_mul y 2 5 ▸ Nat.pow_le_pow_right (by omega) (by norm_num))
  have operations : P.length * (leafCount P * 14) ≤ 2 ^ X * (2 ^ X * 2 ^ X) := by
    have layers := P.length_le_leafCount
    have lt := X.lt_two_pow_self
    have sixteen := Nat.pow_le_pow_right two_pos (by omega : 4 ≤ X)
    gcongr <;> omega
  have operations' : (P.length * (leafCount P * 14) : ℝ) ≤ 2 ^ (X + (X + X)) := by
    simp only [pow_add]
    exact_mod_cast operations
  rw [PMF.tv_comm]
  refine PMF.tv_le_of_pr _ _ fun A => ?_
  have total := val_le (fun l hl => (P.bd_leafCount l hl).1)
    (simulated (P := P) (X := X) h (by omega) enough (some ⁻¹' A)) []
  rw [realOrc, simOrc, PMF.pr_map, PMF.pr_map, ← PMF.real_toMeasure _ .of_discrete, Measure.toPMF_toMeasure,
    map_measureReal_apply (by fun_prop) .of_discrete]
  simp only [List.getD_nil, Rat.cast_zero] at total
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.toOuterMeasure_ne_top _ _, by finiteness⟩) total).trans ?_
  rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (by finiteness)]
  refine add_le_add le_rfl ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_div, ← inv_pow,
    ← mul_assoc _ 14, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right operations' (by positivity)).trans (mul_half_pow_le le_rfl (by omega))

/-- Lemma A.5 for a text with at most `E` computations with real numbers: the distances add up. -/
theorem exists_dist_withBits {α : Type} {t : Alg RAsk α} {μ : PMF α} {E T : ℕ} (hT : 1 ≤ T)
    (h : t.Dist (askLaws realBd realSpec) μ) (wide : t.Asks (askAns realBd) (Sum.elim ⊤ (·.1.Above 1)))
    (fits : t.Asks (askAns realBd) (Sum.elim ⊥ RFits)) (hE : t.events (.on (askAns realBd)) ≤ E) :
    ∃ ν, (t.withBits T).Dist .fair ν ∧ ν.totalVariation μ ≤ E * (1 / 2 ^ T) := by
  obtain ⟨ν, hν⟩ := exists_dist_ask hE (simOrc T)
  refine ⟨ν, hν.via fair_coin fun x _ => dist_simReal T x, tv_le_of_near (by positivity) ?_ ?_ hν h⟩
  · rintro x o _ rfl
    exact ⟨_, realSpec_eq ▸ rfl, tv_simOrc hT (wide _ (o.mono askAns_of_laws)) (fits _ (o.mono askAns_of_laws))⟩
  · exact (Alg.wp_mono_laws (L' := .on (askAns realBd)) (fun q μ h a e => askAns_of_laws q a ⟨μ, h, e⟩)
      (fun | .inl _ => zero_le | .inr _ => le_rfl) zero_le).trans hE

/-- The same, for the running time. -/
theorem brisk_withBits {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg RAsk (α i)} {T : Γ.ι → ℕ}
    (h : Brisk Γ (fun _ => askAns (O := RAns) realBd) t) (fits : ∀ i, (t i).Asks (askAns realBd) (Sum.elim ⊥ RFits))
    (hT : PolyU Γ T) : Brisk Γ (fun _ => ⊤) fun i => (t i).withBits (T i) :=
  h.via_ask quick_coin (realBd.polyU .var) (brisk_simReal hT.weaken .var
    (.of_le Poly.var.snd Poly.var.fst.un_leafCount fun p => fits _ (.inr _) p.2.2))

/-- P04 Lemma A.5, on the machine. Nothing is assumed. -/
theorem lem_maps : ∃ᵈ s : MadeAfter, End.LemMaps s.oalg := by
  let Γ := told (ι := {p : ℕ × RProg × ℕ // RFits p.2}) (fun p => p.1.1) (·.1)
  have hg : Poly Γ fun p => (UnaryNumber.mk p.1.1, p.1) := .given
  obtain ⟨s, hs⟩ := exists_drawsUntold (brisk_simReal (Γ := Γ) (x := fun p => p.1.2) hg.fst hg.snd.snd
    (.of_le hg.snd.snd.snd hg.snd.snd.fst.un_leafCount fun p => p.2)) (of_input (·.fst))
  refine ⟨s, s.untold, fun T n R hT wide fits => ⟨(hs ⟨(T, R, n), fits⟩).2 _ fun μ hμ =>
    ⟨realOrc (R, n), congrFun realSpec_eq _, by simp [realOrc], fun B => ?_⟩, (hs ⟨(T, R, n), fits⟩).1⟩⟩
  obtain rfl : μ = simOrc T (R, n) := hμ.eq fun f => (dist_simReal T _ f).le
  exact (PMF.abs_pr_sub_le_tv ..).trans (tv_simOrc hT wide fits)

end QL.Common
