/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Sym.Card
import QL.Gauss.RandomMatrix.Singular
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Convex.Integral
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Integrable
import QL.Gauss.Continuous.Stein
import QL.Analysis.Matrix.Trace
import QL.Gauss.RandomMatrix.Symmetric
import QL.Gauss.RandomMatrix.Trace

/-! # The bounds of Bandeira and van Handel for the norm of a Gaussian matrix with independent entries -/

namespace QL.Cycles

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

local notation "𝒩" => Measure.pi fun _ => gaussianReal 0 1

/-! ## From the moments to the norm -/

open Real

/-- Moments from a Gaussian tail. -/
private theorem lintegral_pow_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : Measurable Z) (h0 : ∀ ω, 0 ≤ Z ω) (ht : ∀ t > 0, μ.real {ω | t < Z ω} ≤ 2 * exp (-t ^ 2 / 2))
    (q : ℕ) :
    ∫⁻ ω, .ofReal (Z ω ^ (2 * (q + 1))) ∂μ ≤ .ofReal ((2 * √(q + 1)) ^ (2 * (q + 1))) := by
  have hs : (-1 : ℝ) < (2 * (q + 1) : ℕ) - 1 := by push_cast; linarith [q.cast_nonneg (α := ℝ)]
  simp only [← rpow_natCast (Z _)]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (.of_forall h0) hZ.aemeasurable (by positivity)]
  calc _ ≤ .ofReal (2 * (q + 1) : ℕ) * ∫⁻ t in Set.Ioi (0 : ℝ),
          .ofReal (2 * (t ^ (((2 * (q + 1) : ℕ) : ℝ) - 1) * exp (-(1 / 2) * t ^ (2 : ℝ)))) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t (h : 0 < t) => ?_) _
        rw [mul_comm, mul_left_comm, ENNReal.ofReal_mul (by positivity), ← ofReal_measureReal]
        gcongr
        exact (ht t h).trans_eq (by rw [rpow_two]; ring_nf)
    _ ≤ _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_rpow_mul_exp_neg_mul_rpow hs two_pos (by norm_num)).const_mul 2)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t (h : 0 < t) => by positivity), integral_const_mul,
          integral_rpow_mul_exp_neg_mul_rpow two_pos hs (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (((2 * (q + 1) : ℕ) : ℝ) - 1 + 1) / 2 = (q + 1 : ℕ) := by push_cast; ring
        rw [neg_div, e, Nat.cast_succ q, Gamma_nat_eq_factorial]
        logs [Nat.factorial_le_pow (q + 1), Nat.factorial_succ q]

/-- The triangle inequality for the `2p`-th moment, by convexity. -/
private theorem integral_pow_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ}
    (hW : Measurable W) (h0 : ∀ ω, 0 ≤ W ω) {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ t > 0, μ.real {ω | a + t < W ω} ≤ 2 * exp (-t ^ 2 / 2)) (q : ℕ) :
    ∫ ω, W ω ^ (2 * (q + 1)) ∂μ ≤ (a + 2 * √(q + 1)) ^ (2 * (q + 1)) := by
  have L := lintegral_pow_le (μ := μ) (Z := fun ω => max (W ω - a) 0) (by fun_prop) (fun _ => le_max_right _ _)
    (fun t h => le_of_eq_of_le (by simp [h.not_gt, lt_sub_iff_add_lt']) (ht t h)) q
  have hc : 0 < 2 * √(q + 1) := by positivity
  generalize 2 * √(q + 1) = c at *
  generalize 2 * (q + 1) = k at *
  obtain ⟨i, I⟩ := integrable_and_integral_le (by fun_prop) (fun _ => by positivity) (by positivity) L
  calc _ ≤ ∫ ω, a / (a + c) * (a + c) ^ k + c / (a + c) * ((a + c) / c) ^ k * max (W ω - a) 0 ^ k ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (h0 ω) _)
          ((integrable_const _).add (i.const_mul _)) (.of_forall fun ω => ?_)
        have := (convexOn_pow k).2 (show 0 ≤ a + c by positivity) (show 0 ≤ (a + c) / c * max (W ω - a) 0 by positivity)
          (show 0 ≤ a / (a + c) by positivity) (show 0 ≤ c / (a + c) by positivity) (by field_simp)
        simp only [smul_eq_mul, mul_pow, ← mul_assoc] at this
        refine (pow_le_pow_left₀ (h0 ω) ?_ k).trans this
        field_simp
        linarith [le_max_left (W ω - a) 0]
    _ ≤ a / (a + c) * (a + c) ^ k + c / (a + c) * ((a + c) / c) ^ k * c ^ k := by
        rw [integral_add (integrable_const _) (i.const_mul _), integral_const_mul (c / (a + c) * _)]
        simp only [integral_const, probReal_univ, one_smul]
        gcongr
    _ = _ := by rw [div_pow]; field_simp

/-- The choice `p = ⌈α log n⌉` with `exp (1 / (2 α)) = 1 + ε`. -/
private theorem le_of_moments {n : ℕ} (h : 2 ≤ n) {x S c ε : ℝ} (hS : 0 ≤ S) (hc : 0 ≤ c) (h0 : 0 < ε)
    (h1 : ε ≤ 1 / 2) (moments : ∀ q : ℕ, x ^ (2 * (q + 1)) ≤ n * (S + c * √(q + 1)) ^ (2 * (q + 1))) :
    x ≤ (1 + ε) * (S + c / √(log (1 + ε)) * √(log n)) := by
  have hl : 0 < log (1 + ε) := log_pos (by linarith)
  have hx : 1 / 2 ≤ log n / (2 * log (1 + ε)) := by logs [log (1 + ε) ≤ log n]
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (one_half_pos.trans_le hx))
  have lo : log n / (2 * log (1 + ε)) ≤ q + 1 := (Nat.le_ceil _).trans_eq (by simp [hq])
  have hi : q + 1 ≤ log n / log (1 + ε) := by
    have : (q : ℝ) < log n / (2 * log (1 + ε)) := Nat.lt_ceil.1 (by omega)
    have e : log n / log (1 + ε) = 2 * (log n / (2 * log (1 + ε))) := by field_simp
    obtain _ | q := q
    · simp only [CharP.cast_eq_zero]; linarith
    · push_cast at *; linarith [q.cast_nonneg (α := ℝ)]
  refine le_of_pow_le_pow_left₀ (n := 2 * (q + 1)) (by omega) (by positivity) ((moments q).trans ?_)
  rw [mul_pow, div_mul_eq_mul_div, mul_div_assoc, ← sqrt_div' _ hl.le]
  gcongr
  logs

/-- The dimension `r = ⌈σ²⌉ + p` of the matrix of comparison. -/
private theorem exists_dim {σ : ℝ} (h : 0 ≤ σ) (q : ℕ) :
    ∃ r : ℕ, 1 ≤ r ∧ σ ^ 2 + (q + 1) ≤ r ∧ √r ≤ σ + 3 / 2 * √(q + 1) := by
  refine ⟨⌈σ ^ 2⌉₊ + (q + 1), by omega, by push_cast; linarith [Nat.le_ceil (σ ^ 2)], sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  push_cast
  nlinarith [Nat.ceil_lt_add_one (sq_nonneg σ), sq_sqrt (show (0 : ℝ) ≤ q + 1 by positivity), q.cast_nonneg (α := ℝ),
    mul_nonneg h (sqrt_nonneg (q + 1))]

/-! ## What the two theorems share -/

section Shared
variable {α β E : Type} [Fintype α] [Fintype β] [Fintype E] [DecidableEq α] [DecidableEq β]
  (e : α × β → E) (b : E → ℝ)

omit [Fintype E] [DecidableEq α] in
private theorem continuous_norm_entries : Continuous fun g => ‖entries e b g‖ :=
  continuous_norm.comp (continuous_matrix fun i j => by simp only [entries, of_apply]; fun_prop)

private theorem integrable_norm_pow (q : ℕ) : Integrable (fun g => ‖entries e b g‖ ^ (2 * (q + 1))) 𝒩 :=
  (integrable_trace e b q).mono' ((continuous_norm_entries e b).pow _).aestronglyMeasurable
    (.of_forall fun g => by simpa using norm_pow_le_trace _ q.succ_ne_zero)

/-- `E ‖X‖ ≤ E[Tr[(X Xᵀ)^p]]^(1/2p)` -/
private theorem integral_norm_le_trace (q : ℕ) : (∫ g, ‖entries e b g‖ ∂𝒩) ^ (2 * (q + 1)) ≤
    ∫ g, ((entries e b g * (entries e b g)ᵀ) ^ (q + 1)).trace ∂𝒩 := by
  have integrable : Integrable (fun g => ‖entries e b g‖) 𝒩 :=
    ((memLp_two_iff_integrable_sq (continuous_norm_entries e b).aestronglyMeasurable).2
      (integrable_norm_pow e b 0)).integrable one_le_two
  exact ((convexOn_pow _).map_integral_le (by fun_prop) isClosed_Ici (.of_forall fun _ => norm_nonneg _) integrable
    (integrable_norm_pow e b q)).trans
      (integral_mono (integrable_norm_pow e b q) (integrable_trace e b q) fun g => norm_pow_le_trace _ q.succ_ne_zero)

variable {e b}

/-- From the comparison with a matrix `Y` of `r` rows, where `Tr[(Y Yᵀ)^p] ≤ r ‖Y‖^(2p)`. -/
private theorem integral_norm_pow_le_of_compare {β' E' : Type} [Fintype β'] [Fintype E'] [DecidableEq β']
    {r q : ℕ} (hr : 1 ≤ r) {e' : Fin r × β' → E'} {M : ℝ}
    (compare : r * ∫ g, ((entries e b g * (entries e b g)ᵀ) ^ (q + 1)).trace ∂𝒩 ≤
      Fintype.card α * ∫ g, ((entries e' 1 g * (entries e' 1 g)ᵀ) ^ (q + 1)).trace ∂𝒩)
    (moment : ∫ g, ‖entries e' 1 g‖ ^ (2 * (q + 1)) ∂𝒩 ≤ M) :
    (∫ g, ‖entries e b g‖ ∂𝒩) ^ (2 * (q + 1)) ≤ Fintype.card α * M := by
  refine (integral_norm_le_trace e b q).trans (le_of_mul_le_mul_left (compare.trans ?_) (by positivity))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∫ g, r * ‖entries e' 1 g‖ ^ (2 * (q + 1)) ∂𝒩 :=
        integral_mono (integrable_trace e' 1 q) ((integrable_norm_pow e' 1 q).const_mul r) fun g =>
          (trace_le_norm_pow _ _).trans_eq (by simp)
    _ ≤ r * M := by grw [integral_const_mul, moment]

/-- The case of one row. -/
private theorem integral_norm_le_of_card {σ : ℝ} (h : Fintype.card α = 1) (hσ : 0 ≤ σ)
    (hA : ∀ i, ∑ j, b (e (i, j)) ^ 2 ≤ σ ^ 2) : ∫ g, ‖entries e b g‖ ∂𝒩 ≤ σ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero hσ ((integral_norm_le_trace e b 0).trans ?_)
  have i (x : E) : Integrable (fun g : E → ℝ => b x ^ 2 * g x ^ 2) 𝒩 :=
    (integrable_comp_eval (μ := fun _ => gaussianReal 0 1) (i := x) (integrable_pow_gaussianReal 1 2)).const_mul _
  have variance (x : E) : ∫ g : E → ℝ, g x ^ 2 ∂𝒩 = 1 := by
    rw [integral_comp_eval (μ := fun _ => gaussianReal 0 1) (i := x) (f := fun y : ℝ => y ^ 2) (by fun_prop)]
    exact integral_sq_gaussianReal 1
  simp only [zero_add, pow_one, trace, Matrix.diag, Matrix.mul_apply, transpose_apply, entries, of_apply, ← sq, mul_pow]
  rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ => i _]
  simp only [integral_finsetSum _ fun _ _ => i _, integral_const_mul, variance, mul_one]
  simpa [h] using sum_le_card_nsmul univ _ _ fun i _ => hA i

omit [DecidableEq α] in
/-- The normalization `σ_* = 1`. -/
private theorem integral_norm_le_of_scaled [Nonempty E] {s a S c : ℝ} (hb : ∀ x, |b x| ≤ s) (ha : 0 ≤ a) (hS : 0 ≤ S)
    (scaled : 0 < s → ∫ g, ‖entries e (b · / s) g‖ ∂𝒩 ≤ a * (S / s + c)) :
    ∫ g, ‖entries e b g‖ ∂𝒩 ≤ a * (S + s * c) := by
  obtain rfl | hs := ((abs_nonneg _).trans (hb (Classical.arbitrary _))).eq_or_lt
  · have zero (g) : entries e b g = 0 := ext fun i j => by simp [entries, abs_nonpos_iff.1 (hb _)]
    simp only [zero, norm_zero, integral_zero, zero_mul]
    positivity
  have scale (g) : entries e b g = s • entries e (b · / s) g := by
    ext i j
    simp [entries]
    field_simp
  simp only [scale, norm_smul, integral_const_mul, norm_eq_abs, abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (scaled hs) hs.le).trans_eq (by field_simp)

end Shared

/-! ## Symmetric matrices -/

/-- [BvH16, Lemma 2.2]. -/
private theorem integral_norm_symm_pow_le {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    ∫ g : Sym2 (Fin r) → ℝ, ‖entries unordered 1 g‖ ^ (2 * (q + 1)) ∂𝒩 ≤
      (2 * √r + 2 * √(2 * (q + 1))) ^ (2 * (q + 1)) := by
  have tail (t) (ht : 0 < t) : Measure.real 𝒩 {g : Sym2 (Fin r) → ℝ | 2 * √r / √2 + t < ‖entries unordered 1 g‖ / √2} ≤
      2 * exp (-t ^ 2 / 2) := by
    refine (measureReal_mono fun g hg => ?_).trans
      ((gaussianSymmetricTail r hr (t := t * √2) (by positivity)).trans_eq (by field_simp))
    rw [Set.mem_ofPred_eq, lt_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)] at hg
    simpa [entries] using hg.le
  have moment := integral_pow_le ((continuous_norm_entries _ _).measurable.div_const √2) (fun _ => by positivity)
    (by positivity) tail q
  simp only [div_pow, integral_div] at moment
  rw [div_le_iff₀ (by positivity), ← mul_pow] at moment
  refine moment.trans_eq (congrArg (· ^ _) ?_)
  rw [sqrt_mul zero_le_two]
  field_simp

/-- The proof of [BvH16, Theorem 1.1] for `σ_* ≤ 1`. -/
private theorem integral_norm_symm_le {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {b : Sym2 α → ℝ} {σ ε : ℝ}
    (hb : ∀ x, |b x| ≤ 1) (hσ : 0 ≤ σ) (hA : ∀ i, ∑ j, b s(i, j) ^ 2 ≤ σ ^ 2) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∫ g, ‖entries unordered b g‖ ∂𝒩 ≤ (1 + ε) * (2 * σ + 6 / √(log (1 + ε)) * √(log (Fintype.card α))) := by
  obtain h | h := (Fintype.card_pos (α := α)).nat_succ_le.eq_or_lt
  · refine (integral_norm_le_of_card h.symm hσ hA).trans ?_
    simp only [← h, Nat.succ_eq_add_one, zero_add, Nat.cast_one, log_one, sqrt_zero]
    nlinarith
  refine le_of_moments h (by positivity) (by positivity) h0 h1 fun q => ?_
  obtain ⟨r, hr, large, root⟩ := exists_dim hσ q
  have root_two : √(2 * (q + 1)) ≤ 3 / 2 * √(q + 1) := by
    rw [sqrt_mul zero_le_two]
    gcongr
    exact sqrt_le_iff.2 (by norm_num)
  refine integral_norm_pow_le_of_compare hr (integral_trace_symm_le hb hA large)
    ((integral_norm_symm_pow_le hr q).trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

/-! ## Rectangular matrices -/

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Exchanging the roles of rows and columns. -/
private theorem integral_transpose (F : ℝ → ℝ) (b : α × β → ℝ) :
    ∫ g, F ‖entries id b g‖ ∂𝒩 = ∫ g, F ‖entries id (b ∘ Prod.swap) g‖ ∂𝒩 := by
  rw [← (measurePreserving_piCongrLeft (fun _ : α × β => gaussianReal 0 1) (Equiv.prodComm β α)).symm.integral_comp']
  refine integral_congr_ae (.of_forall fun g => congrArg F ?_)
  rw [← l2_opNorm_conjTranspose]
  rfl

/-- [BvH16, Section 3.1], the rectangular form of Lemma 2.2. -/
private theorem integral_norm_pow_le {r r' : ℕ} (hr : 1 ≤ r) (hr' : 1 ≤ r') (q : ℕ) :
    ∫ g : Fin r × Fin r' → ℝ, ‖entries id 1 g‖ ^ (2 * (q + 1)) ∂𝒩 ≤ (√r + √r' + 2 * √(q + 1)) ^ (2 * (q + 1)) := by
  wlog H : r' ≤ r generalizing r r'
  · exact (integral_transpose (· ^ (2 * (q + 1))) 1).trans_le (add_comm √r _ ▸ this hr' hr (le_of_not_ge H))
  refine integral_pow_le (continuous_norm_entries _ _).measurable (fun _ => norm_nonneg _) (by positivity)
    (fun t ht => (measureReal_mono fun g hg => ?_).trans
      ((gaussianSingular r r' hr' H t ht).1.le.trans (le_mul_of_one_le_left (exp_nonneg _) one_le_two))) q
  by_contra hn
  refine hg.not_ge (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx =>
    le_of_not_gt fun hx' => hn ?_)
  refine ⟨x, by simpa [EuclideanSpace.norm_eq] using hx, ?_⟩
  simpa [EuclideanSpace.norm_eq, entries, mulVec, dotProduct] using hx'.le

variable [Nonempty α] [Nonempty β] {b : α × β → ℝ} {σ₁ σ₂ ε : ℝ}

/-- The proof of [BvH16, Theorem 3.1] for `σ_* ≤ 1`, with `r = ⌈σ₂²⌉ + p` and `r' = ⌈σ₁²⌉ + p`. -/
private theorem integral_norm_le_one (hb : ∀ x, |b x| ≤ 1) (h₁ : 0 ≤ σ₁) (h₂ : 0 ≤ σ₂)
    (hA : ∀ i, ∑ j, b (i, j) ^ 2 ≤ σ₁ ^ 2) (hB : ∀ j, ∑ i, b (i, j) ^ 2 ≤ σ₂ ^ 2) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∫ g, ‖entries id b g‖ ∂𝒩 ≤ (1 + ε) * (σ₁ + σ₂ + 5 / √(log (1 + ε)) * √(log (Fintype.card α))) := by
  obtain h | h := (Fintype.card_pos (α := α)).nat_succ_le.eq_or_lt
  · refine (integral_norm_le_of_card h.symm h₁ hA).trans ?_
    simp only [← h, Nat.succ_eq_add_one, zero_add, Nat.cast_one, log_one, sqrt_zero]
    nlinarith
  refine le_of_moments h (by positivity) (by positivity) h0 h1 fun q => ?_
  obtain ⟨r, hr, large, root⟩ := exists_dim h₂ q
  obtain ⟨r', hr', large', root'⟩ := exists_dim h₁ q
  refine integral_norm_pow_le_of_compare hr (integral_trace_le hb hA hB large large')
    ((integral_norm_pow_le hr hr' q).trans ?_)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

private theorem integral_norm_le {s : ℝ} (hb : ∀ x, |b x| ≤ s) (h₁ : 0 ≤ σ₁) (h₂ : 0 ≤ σ₂)
    (hA : ∀ i, ∑ j, b (i, j) ^ 2 ≤ σ₁ ^ 2) (hB : ∀ j, ∑ i, b (i, j) ^ 2 ≤ σ₂ ^ 2) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∫ g, ‖entries id b g‖ ∂𝒩 ≤ (1 + ε) * (σ₁ + σ₂ + s * (5 / √(log (1 + ε)) * √(log (Fintype.card α)))) :=
  integral_norm_le_of_scaled hb (by positivity) (by positivity) fun hs => add_div σ₁ σ₂ s ▸
    integral_norm_le_one (fun x => by simpa [abs_div, abs_of_pos hs, div_le_one hs] using hb x) (by positivity)
      (by positivity) (fun i => by simp only [div_pow, ← sum_div]; gcongr; exact hA i)
      (fun j => by simp only [div_pow, ← sum_div]; gcongr; exact hB j) h0 h1

end QL.Cycles

namespace QL

open MeasureTheory ProbabilityTheory Real Cycles
open scoped Matrix.Norms.L2Operator

/-- PAPER. [BvH16, Theorem 1.1], quoted in the proof of P01 Lemma 29.11, for the symmetric matrix with the entries
`b s(i, j) * g s(i, j)`; the norm is the operator norm. -/
public theorem gaussianSymmetric {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {ε : ℝ} (b : Sym2 α → ℝ)
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∫ g : Sym2 α → ℝ, ‖Matrix.of fun i j => b s(i, j) * g s(i, j)‖ ∂Measure.pi (fun _ => gaussianReal 0 1) ≤
      (1 + ε) * (2 * (⨆ i, √(∑ j, b s(i, j) ^ 2)) +
        6 / √(log (1 + ε)) * (⨆ x, |b x|) * √(log (Fintype.card α))) := by
  have hb := Finite.le_ciSup fun x => |b x|
  have hσ : 0 ≤ ⨆ i, √(∑ j, b s(i, j) ^ 2) := Real.iSup_nonneg fun _ => sqrt_nonneg _
  have : Nonempty (Sym2 α) := ⟨.diag (Classical.arbitrary α)⟩
  rw [mul_comm (6 / _), mul_assoc]
  refine integral_norm_le_of_scaled (e := unordered) hb (by positivity) (by positivity) fun hs => ?_
  rw [mul_div_assoc]
  refine integral_norm_symm_le (fun x => by simpa [abs_div, abs_of_pos hs, div_le_one hs] using hb x) (by positivity)
    (fun i => ?_) h0 h1
  simp only [div_pow, ← Finset.sum_div]
  gcongr
  exact le_iSup_sqrt_sq (fun i => ∑ j, b s(i, j) ^ 2) i

/-- PAPER. [BvH16, Theorem 3.1], quoted in the proof of P01 Lemma 29.11, for the matrix with the entries
`b (i, j) * g (i, j)`; the norm is the operator norm. -/
public theorem gaussianMatrix {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
    [Nonempty β] {ε : ℝ} (b : α × β → ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) :
    ∫ g : α × β → ℝ, ‖Matrix.of fun i j => b (i, j) * g (i, j)‖ ∂Measure.pi (fun _ => gaussianReal 0 1) ≤
      (1 + ε) * ((⨆ i, √(∑ j, b (i, j) ^ 2)) + (⨆ j, √(∑ i, b (i, j) ^ 2)) +
        5 / √(log (1 + ε)) * (⨆ x, |b x|) * √(log (min (Fintype.card α) (Fintype.card β) : ℕ))) := by
  have pos {ι : Type} (f : ι → ℝ) : 0 ≤ ⨆ i, √(f i) := Real.iSup_nonneg fun _ => sqrt_nonneg _
  have hb := Finite.le_ciSup fun x => |b x|
  rw [mul_comm (5 / _), mul_assoc]
  obtain h | h := le_total (Fintype.card α) (Fintype.card β)
  · rw [min_eq_left h]
    exact integral_norm_le hb (pos _) (pos _) (le_iSup_sqrt_sq _) (le_iSup_sqrt_sq _) h0 h1
  · rw [min_eq_right h, add_comm (⨆ _, _) (⨆ _, _)]
    exact (integral_transpose id b).trans_le (integral_norm_le (fun x => hb x.swap) (pos _) (pos _)
      (le_iSup_sqrt_sq _) (le_iSup_sqrt_sq _) h0 h1)

end QL
