/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Uniform
public import QLStatement.P01.Keys.Search
import Mathlib.Probability.Moments.SubGaussian
import QL.Data.Number.Root
public import Mathlib.Data.Nat.NthRoot.Defs
import QL.Num.Logs.Basic
import QL.Prob.Measure.Indep
import QL.LinAlg.Matrix.Inverse

/-! # The hypotheses of Theorem C; the solution, the radius, arbitrary secrets -/

/-! Hoeffding's inequality for a sum of squares in the proof of Theorem C: for bounded variables (part (c)), and
conditionally on the event that all variables are small (part (a), the solution). -/

open scoped QL.P01.ModuleLWE

namespace QL.MLWE

open MeasureTheory ProbabilityTheory Real

section

variable {Ω : Type} [MeasurableSpace Ω]

/-- A bound for the second moment depends only on the law. -/
public theorem _root_.QL.ModuleLattices.Moment.comp {α : Type} [MeasurableSpace α] {ν : Measure α} {x : α → ℤ} {σ : ℝ}
    (h : ModuleLattices.Moment ν x σ) {P : Measure Ω} {X : Ω → α} (hX : HasLaw X ν P) :
    ModuleLattices.Moment P (fun ω => x (X ω)) σ :=
  ⟨hX.integrable_comp h.1, (hX.integral_comp h.1.1).trans_le h.2⟩

variable {ι : Type} [Fintype ι] {P : Measure Ω} [IsProbabilityMeasure P] {y : ι → Ω → ℝ}

/-- Hoeffding's inequality for the variables `yᵢ² ∈ [0, B² σ²]`. -/
public theorem prob_sum_sq_ge_of_bounded (hm : ∀ i, AEMeasurable (y i) P) (hi : iIndepFun y P) {σ B η : ℝ}
    (hσ : 0 < σ) (hB : 0 < B) (hη : 0 < η) (h2 : ∀ i, ∫ ω, y i ω ^ 2 ∂P ≤ σ ^ 2)
    (hb : ∀ i, ∀ᵐ ω ∂P, |y i ω| ≤ B * σ) :
    P.real {ω | (1 + η / √2) * Fintype.card ι * σ ^ 2 ≤ ∑ i, y i ω ^ 2} ≤
      exp (-η ^ 2 * Fintype.card ι / B ^ 4) := by
  rcases (Fintype.card ι).eq_zero_or_pos with hN | hN
  · simp [hN]
  have hb (i) : ∀ᵐ ω ∂P, y i ω ^ 2 ∈ Set.Icc 0 ((B * σ) ^ 2) := by
    filter_upwards [hb i] with ω h using ⟨sq_nonneg _, sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)⟩
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    (hi.comp (fun i x => x ^ 2 - ∫ ω, y i ω ^ 2 ∂P) fun _ => by fun_prop)
    (fun i _ => hasSubgaussianMGF_of_mem_Icc ((hm i).pow_const 2) (hb i)) (ε := η / √2 * Fintype.card ι * σ ^ 2)
    (by positivity)
  refine (measureReal_mono fun ω hω => ?_).trans (H.trans_eq ?_)
  · have := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
    simp only [Set.mem_ofPred_eq, Function.comp, Finset.sum_sub_distrib, nsmul_eq_mul, Finset.card_univ] at *
    linarith
  · congr 1
    simp [abs_of_pos hσ, abs_of_pos hB, mul_pow, div_pow]
    field_simp

/-- Conditionally on the event that all `yᵢ` lie in `t`, the vector `(yᵢ)` has the product of the laws of the `yᵢ`
conditioned on `t`. -/
private theorem hasLaw_cond_pi (hm : ∀ i, AEMeasurable (y i) P) (hi : iIndepFun y P) {t : Set ℝ} (ht : MeasurableSet t)
    (h0 : P {ω | ∀ i, y i ω ∈ t} ≠ 0) :
    HasLaw (fun ω i => y i ω) (Measure.pi fun i => (P.map (y i))[|t]) P[|{ω | ∀ i, y i ω ∈ t}] := by
  have hY : AEMeasurable (fun ω i => y i ω) P := .of_eval hm
  have hP (s : ι → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) : P {ω | ∀ i, y i ω ∈ s i} = ∏ i, P.map (y i) (s i) := by
    rw [← Measure.pi_pi, ← (iIndepFun_iff_map_fun_eq_pi_map hm).1 hi,
      Measure.map_apply_of_aemeasurable hY (.univ_pi hs)]
    congr 1 with ω
    simp
  have hG : NullMeasurableSet {ω | ∀ i, y i ω ∈ t} P := by
    convert hY.nullMeasurableSet_preimage (MeasurableSet.univ_pi fun _ => ht) using 1 with ω
    ext ω
    simp
  have hY' := hY.mono_ac (cond_absolutelyContinuous (s := {ω | ∀ i, y i ω ∈ t}))
  refine ⟨hY', (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply_of_aemeasurable hY' (.univ_pi hs), ProbabilityTheory.cond, Measure.smul_apply,
    Measure.restrict_apply₀' hG, hP _ fun _ => ht, smul_eq_mul]
  rw [hP _ fun _ => ht, Finset.prod_ne_zero_iff] at h0
  simp only [cond_apply ht, Finset.prod_mul_distrib, ← hP _ fun i => ht.inter (hs i)]
  rw [ENNReal.prod_inv_distrib fun i _ j _ _ => .inl (h0 i (Finset.mem_univ i))]
  congr 2 with ω
  simp [forall_and, and_comm]

/-- Conditioning on `|x| ≤ c` does not increase `𝔼 x²`. -/
private theorem integral_sq_cond_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Integrable (fun x => x ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) : ∫ x, x ^ 2 ∂μ[|{x | |x| ≤ c}] ≤ ∫ x, x ^ 2 ∂μ := by
  have ht : MeasurableSet {x : ℝ | |x| ≤ c} := measurableSet_le (by fun_prop) measurable_const
  have inside : ∫ x in {x | |x| ≤ c}, x ^ 2 ∂μ ≤ μ.real {x | |x| ≤ c} * c ^ 2 := by
    simpa using setIntegral_mono_on h.integrableOn (integrable_const (c ^ 2)).integrableOn ht
      fun x hx => sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
  have outside : (1 - μ.real {x | |x| ≤ c}) * c ^ 2 ≤ ∫ x in {x | |x| ≤ c}ᶜ, x ^ 2 ∂μ := by
    simpa [probReal_compl_eq_one_sub ht] using setIntegral_mono_on (integrable_const (c ^ 2)).integrableOn
      h.integrableOn ht.compl fun x hx => sq_le_sq.2 ((abs_of_nonneg hc).trans_le (le_of_not_ge hx))
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    ← integral_add_compl ht h, smul_eq_mul]
  rcases (measureReal_nonneg (μ := μ) (s := {x | |x| ≤ c})).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, zero_mul]
    exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  · rw [inv_mul_le_iff₀ h0]
    nlinarith [measureReal_le_one (μ := μ) (s := {x | |x| ≤ c})]

/-- Proof of Theorem C (a), the solution: conditionally on the event that all `|yᵢ| ≤ c`, the `yᵢ` are independent, and
still `𝔼 yᵢ² ≤ σ²`. -/
private theorem cond_indep_moment (hm : ∀ i, AEMeasurable (y i) P) (hi : iIndepFun y P) {σ c : ℝ} (hc : 0 ≤ c)
    (h2 : ∀ i, Integrable (y i · ^ 2) P ∧ ∫ ω, y i ω ^ 2 ∂P ≤ σ ^ 2) (h0 : P {ω | ∀ i, |y i ω| ≤ c} ≠ 0) :
    iIndepFun y P[|{ω | ∀ i, |y i ω| ≤ c}] ∧ ∀ i, ∫ ω, y i ω ^ 2 ∂P[|{ω | ∀ i, |y i ω| ≤ c}] ≤ σ ^ 2 := by
  have ht : MeasurableSet {x : ℝ | |x| ≤ c} := measurableSet_le (by fun_prop) measurable_const
  have := cond_isProbabilityMeasure h0
  have hp (i) : IsProbabilityMeasure (P.map (y i)) := (HasLaw.mk (hm i) rfl).isProbabilityMeasure_iff.1 inferInstance
  have hq (i) : IsProbabilityMeasure (P.map (y i))[|{x : ℝ | |x| ≤ c}] := cond_isProbabilityMeasure fun e =>
    h0 (measure_mono_null (fun ω hω => hω i) ((Measure.map_apply_of_aemeasurable (hm i) ht).symm.trans e))
  have H := hasLaw_cond_pi hm hi ht h0
  have l (i) : HasLaw (y i) (P.map (y i))[|{x : ℝ | |x| ≤ c}] P[|{ω | ∀ i, |y i ω| ≤ c}] :=
    (measurePreserving_eval _ i).hasLaw.comp H
  have hs {ν : Measure ℝ} : AEStronglyMeasurable (fun x : ℝ => x ^ 2) ν := by fun_prop
  refine ⟨(iIndepFun_iff_hasLaw_pi_pi l).2 H, fun i => ((l i).integral_comp hs).trans_le ?_⟩
  exact (integral_sq_cond_le ((integrable_map_measure hs (hm i)).2 (h2 i).1) hc).trans
    ((integral_map (hm i) hs).trans_le (h2 i).2)

/-- Proof of Theorem C (a), the solution: Hoeffding's inequality, conditionally on the event that no `|yᵢ|` exceeds `B
σ`. -/
public theorem prob_sum_sq_ge (hm : ∀ i, AEMeasurable (y i) P) (hi : iIndepFun y P) {σ B η : ℝ} (hσ : 0 < σ)
    (hB : 0 < B) (hη : 0 < η) (h2 : ∀ i, Integrable (y i · ^ 2) P ∧ ∫ ω, y i ω ^ 2 ∂P ≤ σ ^ 2) :
    P.real {ω | (1 + η / √2) * Fintype.card ι * σ ^ 2 ≤ ∑ i, y i ω ^ 2} ≤
      exp (-η ^ 2 * Fintype.card ι / B ^ 4) + P.real {ω | ∃ i, B * σ < |y i ω|} := by
  set G := {ω | ∀ i, |y i ω| ≤ B * σ}
  set S := {ω | (1 + η / √2) * Fintype.card ι * σ ^ 2 ≤ ∑ i, y i ω ^ 2}
  have hG : NullMeasurableSet G P := by
    simp only [G, Set.ofPred_forall]
    exact .iInter fun i => nullMeasurableSet_le (by fun_prop) aemeasurable_const
  refine (measureReal_mono (s₂ := S ∩ G ∪ _) fun ω hω => ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add_left ?_ _))
  · exact (em _).symm.imp_left fun h => ⟨hω, fun i => not_lt.1 fun e => h ⟨i, e⟩⟩
  by_cases h0 : P G = 0
  · rw [measureReal_def, measure_mono_null Set.inter_subset_right h0]
    exact (exp_pos _).le
  have := cond_isProbabilityMeasure h0
  obtain ⟨hi', h2'⟩ := cond_indep_moment hm hi (by positivity) h2 h0
  refine le_trans ?_ (prob_sum_sq_ge_of_bounded (fun i => (hm i).mono_ac cond_absolutelyContinuous) hi' hσ hB hη h2'
    fun i => (ae_cond_mem₀ hG).mono fun ω h => h i)
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply₀' hG, smul_eq_mul]
  exact le_mul_of_one_le_left zero_le (ENNReal.one_le_inv.2 prob_le_one)

end

/-! Definition 12.8, the hypotheses of Theorem C, and the norm of `(s, e)` (proof of Theorem C (a), third step). -/

section

/-- Definition 12.8: the numbers `σ_s`, `σ_e`, `B₀`. -/
@[sign] public structure ErrParams where
  (σs σe B₀ : ℝ)
  σs_pos : 0 < σs
  σe_pos : 0 < σe
  scaling : IsScaling (σe / σs)
  one_le : 1 ≤ B₀

namespace ErrParams

variable (E : ErrParams) (d m q : ℕ)

/-- `ω = σ_e / σ_s`. -/
@[expose] public noncomputable def ω : ℝ := E.σe / E.σs

/-- `σ = σ_s^(d/k) σ_e^(m/k)`. -/
@[expose] public noncomputable def σ : ℝ := E.σs ^ ((d : ℝ) / (d + m)) * E.σe ^ ((m : ℝ) / (d + m))

/-- The ratio `α_e = σ / q`. -/
@[expose] public noncomputable def rate : ℝ := E.σ d m / q

/-- `σ_s` for the entries of `s`, `σ_e` for those of `e`. -/
@[expose] public def width : Fin d ⊕ Fin m → ℝ := Sum.elim (fun _ => E.σs) fun _ => E.σe

end ErrParams

/-- (Small ratio): `α_e ≤ q^(-d/k) / (2^η γ₀ √(kn))`. -/
@[expose] public def SmallRate (n q d m : ℕ) (E : ErrParams) (γ₀ η : ℝ) : Prop :=
  E.rate d m q ≤ (q : ℝ) ^ (-(d : ℝ) / (d + m)) / (2 ^ η * γ₀ * √((d + m) * n))

/-- (Small ratio), multiplied by `q`. -/
public theorem smallRate_iff_mul_le {n q d m : ℕ} {E : ErrParams} {γ₀ η : ℝ} (hk : d + m ≠ 0) (hn : n ≠ 0) (hq : q ≠ 0)
    (hγ : 0 < γ₀) :
    SmallRate n q d m E γ₀ η ↔ 2 ^ η * γ₀ * (E.σ d m * √((d + m) * n)) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m)) := by
  have k_pos : (0 : ℝ) < d + m := by exact_mod_cast Nat.pos_of_ne_zero hk
  have q_pos : (0 : ℝ) < q := by positivity
  have exponent : (m : ℝ) / (d + m) = -(d : ℝ) / (d + m) + 1 := by field_simp; ring
  rw [SmallRate, le_div_iff₀ (by positivity), ErrParams.rate, div_mul_eq_mul_div, div_le_iff₀ q_pos, exponent,
    rpow_add_one q_pos.ne', mul_left_comm]

/-- The radius of Theorem C (a): `e^(-η/3) λ_q ≤ γ₀ ϱ ≤ e^(-η/4) λ_q`. -/
public structure IsRadius (q d m : ℕ) (ω γ₀ η ϱ : ℝ) : Prop where
  le : exp (-η / 3) * lamq d m q ω ≤ γ₀ * ϱ
  ge : γ₀ * ϱ ≤ exp (-η / 4) * lamq d m q ω

variable {Ω : Type} [MeasurableSpace Ω] {n q d m : ℕ} [NeZero n]

/-- Definition 12.8: `p₀`, the probability that some coefficient exceeds `B₀ σ_s` or `B₀ σ_e`. -/
@[expose] public noncomputable def pZero (P : Measure Ω) (E : ErrParams) (s : Ω → Fin d → Negacyclic ℤ n)
    (e : Ω → Fin m → Negacyclic ℤ n) : ℝ :=
  P.real {x | ∃ p, E.B₀ * E.width d m p.1 < |(coef (s x) (e x) p : ℝ)|}

/-- First hypothesis of Theorem C: the `k n` coefficients of `(s, e)` are independent random variables with
`𝔼 x² ≤ σ_s²` for those of `s` and `𝔼 x² ≤ σ_e²` for those of `e`. -/
public structure IndepCoef (P : Measure Ω) (E : ErrParams) (s : Ω → Fin d → Negacyclic ℤ n)
    (e : Ω → Fin m → Negacyclic ℤ n) :
    Prop where
  meas : ∀ p, AEMeasurable (fun x => coef (s x) (e x) p) P
  indep : iIndepFun (fun p x => coef (s x) (e x) p) P
  moment : ∀ p, ModuleLattices.Moment P (fun x => coef (s x) (e x) p) (E.width d m p.1)

/-- Proof of Theorem C (a), the solution: `½ log (1 + 2^(-1/2) η) ≤ 2^(-3/2) η < (log 2 - 1/3) η`. -/
private theorem sqrt_mul_rpow_lt {η : ℝ} (hη : 0 < η) : √(1 + η / √2) * 2 ^ (-η) < exp (-η / 3) := by
  have log_le : log (1 + η / √2) / 2 ≤ η / (2 * √2) := by logs
  have lt_log_two : η / (2 * √2) < (log 2 - 1 / 3) * η := by logs [7 / 5 ≤ √2]
  rw [← log_lt_iff_lt_exp (by positivity), log_mul (by positivity) (by positivity), log_sqrt (by positivity),
    log_rpow two_pos]
  linarith

/-- Proof of Theorem C (a), the solution: the display, for `r = ‖(s, e)‖_ω`. -/
public theorem lt_radius {E : ErrParams} {γ₀ η ϱ r : ℝ} (hk : d + m ≠ 0) (hq : q ≠ 0) (hγ : 0 < γ₀) (hη : 0 < η)
    (hr : SmallRate n q d m E γ₀ η) (hϱ : IsRadius q d m E.ω γ₀ η ϱ)
    (h : r ^ 2 < (1 + η / √2) * ((d + m) * n) * E.σe ^ 2) : r < ϱ := by
  have hk' : (0 : ℝ) < d + m := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hs := E.σs_pos
  have he := E.σe_pos
  have ω_pos : 0 < E.ω := div_pos he hs
  have σe_eq : E.σe = E.ω ^ ((d : ℝ) / (d + m)) * E.σ d m := by
    have exponents : (d : ℝ) / (d + m) + m / (d + m) = 1 := by field_simp
    rw [ErrParams.ω, ErrParams.σ, ← mul_assoc, ← mul_rpow (by positivity) hs.le, div_mul_cancel₀ _ hs.ne',
      ← rpow_add he, exponents, rpow_one]
  have rate : √((d + m) * n) * E.σe ≤ 2 ^ (-η) * (lamq d m q E.ω / γ₀) := by
    rw [smallRate_iff_mul_le hk (NeZero.ne n) hq hγ] at hr
    rw [rpow_neg zero_le_two, le_inv_mul_iff₀ (by positivity), le_div_iff₀ hγ, σe_eq, lamq]
    exact (mul_le_mul_of_nonneg_left hr (rpow_nonneg ω_pos.le _)).trans_eq' (by ring)
  have lam_pos := lamq_pos (d := d) (m := m) hq ω_pos
  calc r < √(1 + η / √2) * (√((d + m) * n) * E.σe) := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) (h.trans_eq ?_)
        rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), mul_assoc]
    _ ≤ √(1 + η / √2) * 2 ^ (-η) * (lamq d m q E.ω / γ₀) := by rw [mul_assoc]; gcongr
    _ < exp (-η / 3) * (lamq d m q E.ω / γ₀) := by gcongr; exact sqrt_mul_rpow_lt hη
    _ ≤ ϱ := by rw [← mul_div_assoc, div_le_iff₀' hγ]; exact hϱ.le

/-- Proof of Theorem C (a), the solution: `‖(s, e)‖_ω < ϱ` except with probability `exp(-η² k n / B₀⁴) + p₀`. -/
public theorem prob_radius_le_normW {P : Measure Ω} [IsProbabilityMeasure P] {E : ErrParams}
    {s : Ω → Fin d → Negacyclic ℤ n} {e : Ω → Fin m → Negacyclic ℤ n} (h : IndepCoef P E s e) {γ₀ η ϱ : ℝ}
    (hk : d + m ≠ 0) (hq : q ≠ 0) (hγ : 0 < γ₀) (hη : 0 < η) (hr : SmallRate n q d m E γ₀ η)
    (hϱ : IsRadius q d m E.ω γ₀ η ϱ) :
    P.real {x | ϱ ≤ normW E.ω (s x) (e x)} ≤ exp (-η ^ 2 * ((d + m) * n) / E.B₀ ^ 4) + pZero P E s e := by
  have hs := E.σs_pos
  have hw (i : Fin d ⊕ Fin m) : 0 < weight d m E.ω i ∧ E.σe = weight d m E.ω i * E.width d m i := by
    rcases i with i | i <;> simp [weight, ErrParams.width, ErrParams.ω, hs.ne', hs, E.σe_pos]
  have key := prob_sum_sq_ge (y := fun p x => weight d m E.ω p.1 * coef (s x) (e x) p)
    (fun p => (measurable_from_top (f := fun z : ℤ => weight d m E.ω p.1 * z)).comp_aemeasurable (h.meas p))
    (h.indep.comp (fun p (z : ℤ) => weight d m E.ω p.1 * z) fun _ => measurable_from_top) E.σe_pos
    (one_pos.trans_le E.one_le) hη fun p => ⟨by simpa only [mul_pow] using (h.moment p).1.const_mul _, by
      simp only [mul_pow]
      rw [integral_const_mul, (hw p.1).2, mul_pow]
      exact mul_le_mul_of_nonneg_left (h.moment p).2 (sq_nonneg _)⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, ← normW_sq] at key
  refine (measureReal_mono fun x hx => ?_).trans (key.trans_eq ?_)
  · exact le_of_not_gt fun hlt => (lt_radius hk hq hγ hη hr hϱ hlt).not_ge hx
  · rw [pZero]
    congr 3 with x
    refine exists_congr fun p => ?_
    rw [(hw p.1).2, abs_mul, abs_of_pos (hw p.1).1, mul_left_comm, mul_lt_mul_iff_right₀ (hw p.1).1]

end

/-! Proof of Theorem C (a), first step: a number `ϱ` with `ϱ² ∈ ℚ` and `e^(-η/3) λ_q ≤ γ₀ ϱ ≤ e^(-η/4) λ_q`, computed
from `d`, `m`, `q`, `ω²`, `γ₀` and `η`. -/

/-- `ϱ² = (1 - η/4)² ⌊N λ_q²⌋ / (N γ₀²)` for `N = ⌈36/η⌉`, where `λ_q²` is the `k`-th root of `ω^(2d) q^(2m)`. -/
@[expose] public def radiusSq (q d m : ℕ) (ωsq γ₀ η : ℚ) : ℚ :=
  (1 - η / 4) ^ 2 * Nat.nthRoot (d + m) ⌊(⌈36 / η⌉₊ : ℚ) ^ (d + m) * (ωsq ^ d * (q : ℚ) ^ (2 * m))⌋₊ /
    (⌈36 / η⌉₊ * γ₀ ^ 2)

variable {q d m : ℕ} {ω : ℝ} {ωsq γ₀ η : ℚ}

private theorem exp_neg_third_le {η : ℝ} (pos : 0 < η) (le : η ≤ 1) : exp (-η / 3) ≤ (1 - η / 4) * (1 - η / 36) := by
  have le_exp := quadratic_le_exp_of_nonneg (x := η / 3) (by positivity)
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le_exp (mul_nonneg (by linarith) (by linarith)))
  nlinarith [mul_nonneg pos.le (sub_nonneg.2 le), sq_nonneg η, mul_pos pos pos]

public theorem isRadius_radiusSq (hk : d + m ≠ 0) (hq : q ≠ 0) (hω : 1 ≤ ω) (hsq : ω ^ 2 = ωsq) (hγ : 0 < γ₀)
    (hη : 0 < η) (hη1 : η ≤ 1) : IsRadius q d m ω γ₀ η √(radiusSq q d m ωsq γ₀ η) := by
  have hη' : (0 : ℝ) < η := by exact_mod_cast hη
  have hη1' : (η : ℝ) ≤ 1 := by exact_mod_cast hη1
  have hγ' : (0 : ℝ) < γ₀ := by exact_mod_cast hγ
  have hN : (36 : ℝ) / η ≤ ⌈36 / η⌉₊ := by exact_mod_cast Nat.le_ceil (36 / η)
  set N := ⌈36 / η⌉₊
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hl := lamq_pos (d := d) (m := m) hq (zero_lt_one.trans_le hω)
  have hp := lamq_pow (q := q) hk (zero_le_one.trans hω)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero hq
  set l := lamq d m q ω
  have hl1 : 1 ≤ l := (one_le_pow_iff_of_nonneg hl.le hk).1 (hp ▸ one_le_mul_of_one_le_of_one_le (one_le_pow₀ hω)
    (one_le_pow₀ hq1))
  obtain ⟨root_le, lt_root⟩ := Real.nthRoot_natFloor_mem hk (q := (N : ℚ) ^ (d + m) * (ωsq ^ d * (q : ℚ) ^ (2 * m)))
    (x := N * l ^ 2) (by positivity) (by
      push_cast
      rw [mul_pow, ← pow_mul, mul_comm 2, pow_mul, hp, ← hsq]
      ring)
  set r := Nat.nthRoot (d + m) ⌊(N : ℚ) ^ (d + m) * (ωsq ^ d * (q : ℚ) ^ (2 * m))⌋₊
  have e : γ₀ * √(radiusSq q d m ωsq γ₀ η) = (1 - η / 4) * √(r / N) := by
    rw [← sqrt_sq hγ'.le, ← sqrt_mul (sq_nonneg _), ← sqrt_sq (by linarith : (0 : ℝ) ≤ 1 - η / 4),
      ← sqrt_mul (sq_nonneg _), show radiusSq q d m ωsq γ₀ η = (1 - η / 4) ^ 2 * r / (N * γ₀ ^ 2) from rfl]
    congr 1
    push_cast
    field_simp
  have hNη : 36 ≤ N * (η : ℝ) := by rwa [div_le_iff₀ hη'] at hN
  constructor <;> rw [e]
  · refine (mul_le_mul_of_nonneg_right (exp_neg_third_le hη' hη1') hl.le).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (by linarith)
    rw [le_div_iff₀ hN0]
    have one_le_sq : 1 ≤ l ^ 2 := one_le_pow₀ hl1
    have sq_le : (1 - η / 36 : ℝ) ^ 2 ≤ 1 - η / 36 := pow_le_of_le_one (by linarith) (by linarith) two_ne_zero
    linarith [mul_le_mul_of_nonneg_right sq_le (by positivity : 0 ≤ l ^ 2 * N),
      mul_le_mul hNη one_le_sq zero_le_one (by positivity)]
  · refine mul_le_mul (by linarith [add_one_le_exp (-η / 4 : ℝ)]) (sqrt_le_iff.2 ⟨hl.le, ?_⟩) (sqrt_nonneg _)
      (exp_pos _).le
    rw [div_le_iff₀ hN0]
    linarith

public theorem IsRadius.pos {γ₀ η ϱ : ℝ} (h : IsRadius q d m ω γ₀ η ϱ) (hq : q ≠ 0) (hω : 0 < ω) (hγ : 0 < γ₀) :
    0 < ϱ :=
  (mul_pos_iff_of_pos_left hγ).1 ((mul_pos (exp_pos _) (lamq_pos hq hω)).trans_le h.le)

/-! Theorem C (b): arbitrary secrets. Conditionally on an invertible `A₁`, the hypotheses of part (a) hold for the
matrix `-A A₁⁻¹` and the pair `(s, e)`. -/

open Matrix

variable {n q d m : ℕ}

/-- Theorem C (b), the secret: `s₀ = A₁⁻¹ (u₁ - s)` for `u₁ = A₁ s₀ + s`. -/
public theorem secret_eq {A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod n q)} (h : IsUnit A₁)
    (s₀ : Fin d → NegacyclicMod n q) (s : Fin d → Negacyclic ℤ n) :
    s₀ = A₁⁻¹ *ᵥ ((A₁ *ᵥ s₀ + reduceVector q s) - reduceVector q s) := by
  rw [add_sub_cancel_right, inv_mulVec_cancel _ ((isUnit_iff_isUnit_det _).1 h)]

/-- `u - A A₁⁻¹ u₁ = (-A A₁⁻¹) s + e` for `u₁ = A₁ s₀ + s` and `u = A s₀ + e`. -/
public theorem sub_eq_sample {A₁ : Matrix (Fin d) (Fin d) (NegacyclicMod n q)} (h : IsUnit A₁)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) (s₀ : Fin d → NegacyclicMod n q) (s : Fin d → Negacyclic ℤ n)
    (e : Fin m → Negacyclic ℤ n) :
    (A *ᵥ s₀ + reduceVector q e) - (A * A₁⁻¹) *ᵥ (A₁ *ᵥ s₀ + reduceVector q s) = sample (-(A * A₁⁻¹)) s e := by
  rw [sample, mulVec_add, mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 h), neg_mulVec]
  abel

variable {Ω : Type} [MeasurableSpace Ω] [NeZero n] [NeZero q] {P : Measure Ω} [IsProbabilityMeasure P]
  {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {A₁ : Ω → Matrix (Fin d) (Fin d) (NegacyclicMod n q)}
  {s : Ω → Fin d → Negacyclic ℤ n} {e : Ω → Fin m → Negacyclic ℤ n} {E : ErrParams}

/-- `IndepCoef` and `p₀` depend only on the law of the vector of coefficients. -/
theorem IndepCoef.of_hasLaw (h : IndepCoef P E s e) {P' : Measure Ω} [IsProbabilityMeasure P'] {ν : Measure _}
    (hP : HasLaw (fun x => coef (s x) (e x)) ν P) (hP' : HasLaw (fun x => coef (s x) (e x)) ν P') :
    IndepCoef P' E s e ∧ pZero P' E s e = pZero P E s e := by
  have moment (p) : ModuleLattices.Moment ν (· p) (E.width d m p.1) :=
    have meas : AEStronglyMeasurable (fun v => (v p : ℝ) ^ 2) ν := Measurable.of_discrete.aestronglyMeasurable
    ⟨hP.map_eq ▸ (integrable_map_measure (hP.map_eq ▸ meas) hP.aemeasurable).2 (h.moment p).1,
      (hP.integral_comp meas).symm.trans_le (h.moment p).2⟩
  exact ⟨⟨fun p => (measurable_pi_apply p).comp_aemeasurable hP'.aemeasurable,
    iIndepFun_of_hasLaw hP hP' measurable_pi_apply h.indep, fun p => (moment p).comp hP'⟩,
    (hP'.measureReal_eq (p := fun v => ∃ p, E.B₀ * E.width d m p.1 < |(v p : ℝ)|) .of_discrete).trans
      (hP.measureReal_eq .of_discrete).symm⟩

/-- Conditionally on `A₁ = B`, `B` invertible: `-A B⁻¹` is uniform and `(s, e)` is distributed as before. -/
public theorem cond_secrets (hA : HasLaw A (unif _) P) (h : IndepCoef P E s e) (hA₁ : HasLaw A₁ (unif _) P)
    (hi : IndepFun A₁ (fun x => (A x, s x, e x)) P) {B : Matrix (Fin d) (Fin d) (NegacyclicMod n q)} (hB : IsUnit B) :
    IsProbabilityMeasure P[|A₁ ⁻¹' {B}] ∧ HasLaw (fun x => -(A x * B⁻¹)) (unif _) P[|A₁ ⁻¹' {B}] ∧
      IndepCoef P[|A₁ ⁻¹' {B}] E s e ∧ pZero P[|A₁ ⁻¹' {B}] E s e = pZero P E s e := by
  have hS : MeasurableSet {B} := measurableSet_singleton B
  have h0 : P (A₁ ⁻¹' {B}) ≠ 0 := by
    rw [← Measure.map_apply_of_aemeasurable hA₁.aemeasurable hS, hA₁.map_eq]
    simp [uniformOn_eq_zero_iff Set.finite_univ]
  have := cond_isProbabilityMeasure h0
  have hC : HasLaw (fun x => coef (s x) (e x)) _ P := ⟨.of_eval h.meas, rfl⟩
  have hC' := hasLaw_cond (hi.comp measurable_id ((Measurable.of_discrete
    (f := fun z : (Fin d → Negacyclic ℤ n) × (Fin m → Negacyclic ℤ n) => coef z.1 z.2)).comp measurable_snd))
    hA₁.aemeasurable hC hS h0
  refine ⟨this, ?_, h.of_hasLaw hC hC'⟩
  have hd := (isUnit_iff_isUnit_det _).1 hB
  exact (hasLaw_unif_equiv ⟨fun M => -(M * B⁻¹), fun M => -(M * B), fun M => by simp [hd], fun M => by simp [hd]⟩).comp
    (hasLaw_cond (hi.comp measurable_id measurable_fst) hA₁.aemeasurable hA hS h0)

end QL.MLWE
