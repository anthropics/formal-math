/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.State.Regress
import QL.P04.State.State
public import QL.P04.Prelim.Average
public import QL.P04.Printed.State
import QL.P04.Prelim.Wishart
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.Functions

/-! # Paper 4, Lemmas 4.8 and 4.9; Taylor's formula -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid
open scoped MatrixOrder

/-! ## Lemmas 4.8 and 4.9 -/

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : Matrix ι κ ℝ → ℝ}

omit [Fintype ι] [Fintype κ] in
private theorem dirD_vec (j : ℕ) (x v : Matrix ι κ ℝ) :
    dirD j a x v = dirD j (fun w => a (Matrix.ofPairs w)) (vec x) (vec v) :=
  rfl

private theorem isOpen_strip (w : ℝ) : IsOpen {ξ : ℂ | |ξ.im| < w} := isOpen_lt (by fun_prop) continuous_const

theorem Analytic.line_two (h : Analytic a) (x v) : ContDiff ℝ 2 fun ξ : ℝ => a (x + ξ • v) :=
  h.contDiff.comp (f := fun ξ : ℝ => vec x + ξ • vec v) (by fun_prop)

theorem Analytic.line_unit (h : Analytic a) (x) {v} (hv : frob v = 1) (j : ℕ) :
    ContDiff ℝ j fun ξ : ℝ => a (x + ξ • v) := by
  obtain ⟨U, w, hw, hU, e, -⟩ := h.strip x v hv
  have : (fun ξ : ℝ => a (x + ξ • v)) = fun ξ : ℝ => (U ξ).re := funext fun ξ => by rw [e, Complex.ofReal_re]
  rw [this, contDiff_iff_contDiffAt]
  exact fun ξ => ((hU.contDiffOn (isOpen_strip w)).contDiffAt
    ((isOpen_strip w).mem_nhds (by simpa using by linarith))).real_of_complex

theorem Analytic.deriv_le (h : Analytic a) (x v j) : |dirD j a x v| ≤ 2 * j.factorial * frob v ^ j :=
  abs_dirD_le (N := frob) (fun _ => norm_nonneg _) (fun _ => frob_eq_zero.1) frob_smul (h.abs_le x)
    (fun v hv => ⟨h.line_unit x hv j, h.deriv x v hv j⟩) v

private theorem Analytic.second (h : Analytic a) {v : Matrix ι κ ℝ} {b c C : ℝ}
    (hb : ∀ t : ℝ, |a (0 + t • v) - b - c * t ^ 2| ≤ C ^ 2 * t ^ 4) : 1 / 2 * dirD 2 a 0 v = c := by
  have h0 : a (0 + (0 : ℝ) • v) = b := by simpa [sub_eq_zero] using hb 0
  rw [dirD, iteratedDeriv_two_eq (h.line_two 0 v) (c := c)]
  · ring
  · refine (Asymptotics.IsBigO.of_bound' (g := fun t : ℝ => C ^ 2 * t ^ 4)
      (.of_forall fun t => ?_)).trans_isLittleO ((Asymptotics.isLittleO_pow_pow (by norm_num)).const_mul_left _)
    have plus := _root_.abs_le.1 (hb t)
    have minus := _root_.abs_le.1 (hb (-t))
    rw [h0, norm_eq_abs, norm_eq_abs, abs_of_nonneg (a := _ * t ^ 4) (by positivity), _root_.abs_le]
    constructor <;> nlinarith [plus.1, plus.2, minus.1, minus.2]

variable [DecidableEq ι]

private theorem frobIp_mul_le (M : Matrix ι ι ℝ) (y : Matrix ι κ ℝ) :
    frobIp (M * y) (M * y) ≤ frobIp M M * frobIp y y := by
  simp only [← frob_sq_eq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((frob_mul_le M y).trans (mul_le_mul_of_nonneg_right (l2_opNorm_le_frob M) (norm_nonneg _))) 2

private theorem frobIp_sqrt {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (y : Matrix ι κ ℝ) :
    frobIp (CFC.sqrt A * y) (CFC.sqrt A * y) = (yᵀ * A * y).trace := by
  rw [frobIp_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A)ᵀ, transpose_sqrt,
    CFC.sqrt_mul_sqrt_self _ hA.nonneg, Matrix.mul_assoc]

variable [DecidableEq κ]

theorem Analytic.dirD_one (h : Analytic a) (x v) : dirD 1 a x v = frobIp (grad a x) v := by
  have e (p : ι × κ) : vec (single p.1 p.2 (1 : ℝ)) = Pi.single p 1 := by
    ext q
    simp [vec, single_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
  rw [dirD_vec, dirD_one_eq h.contDiff, clm_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← e, ← dirD_one_eq h.contDiff, smul_eq_mul, mul_comm]
  rfl

/-- `Hess a(x)(v, v)` is the quadratic form of a symmetric matrix. -/
theorem Analytic.exists_hess (h : Analytic a) (x) :
    ∃ E : Matrix (ι × κ) (ι × κ) ℝ, E.IsSymm ∧ ∀ v, dirD 2 a x v = quad E (vec v) :=
  let ⟨E, symm, hess⟩ := exists_hess_vec h.contDiff (vec x)
  ⟨E, symm, fun v => hess (vec v)⟩

/-- `(1 - κ)^(-R/2) ≤ 2`; the proof passes through `exp(κ R/(2 (1 - κ)))`. -/
private theorem moment_le_two {c : ℝ} {R : ℕ} (small : c ≤ 1 / 9) (product : c * R ≤ 11 / 9) :
    (√(1 - c))⁻¹ ^ R ≤ 2 := by
  have pos : 0 < 1 - c := by linarith
  have factor : (√(1 - c))⁻¹ ≤ exp (c / (1 - c) / 2) := by
    rw [exp_half, ← sqrt_inv]
    exact sqrt_le_sqrt (le_trans (le_of_eq (by field)) (add_one_le_exp _))
  calc _ ≤ exp (c / (1 - c) / 2) ^ R := by gcongr
    _ = exp (1 / 2 * (c * R) / (1 - c)) := by
      rw [← exp_nat_mul]
      congr 1
      field
    _ ≤ exp (1 / 2 * (11 / 9) / (1 - 1 / 9)) := by gcongr
    _ ≤ 2 := by
      rw [← le_log_iff_exp_le two_pos]
      linarith [log_two_gt_d9]

/-- The entire functions of the proof of Lemma 4.8, for the values `ω = (A, ζ)`; their mean at real points is `a`. -/
private structure Entire {Z : Type} [MeasurableSpace Z] (ν : Measure (Matrix ι ι ℝ × Z)) (σ : ℝ) (a : Matrix ι κ ℝ → ℝ)
    (F : (ι × κ → ℂ) → Matrix ι ι ℝ × Z → ℂ) : Prop where
  measurable : ∀ z, Measurable (F z)
  holo : ∀ ω, Differentiable ℂ (F · ω)
  bound : ∀ z ω, ‖F z ω‖ ≤
    exp (π * σ⁻¹ ^ 2 * frobIp (CFC.sqrt ω.1 * Matrix.ofPairs fun p => (z p).im) (CFC.sqrt ω.1 * Matrix.ofPairs fun p =>
      (z p).im))
  mean : ∀ x : Matrix ι κ ℝ, ∫ ω, F (fun p => (vec x p : ℝ)) ω ∂ν = a x

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]

/-- These functions are averages of `Y ↦ φ(σ A^(-1/2) Y; A, ζ)` for fixed `A` and `ζ`. -/
private theorem exists_entire (W : Measure (Matrix ι ι ℝ)) [IsProbabilityMeasure W] (hae : ∀ᵐ ω ∂W.prod μ, ω.1.PosDef)
    {φ : Matrix ι κ ℝ × Matrix ι ι ℝ × Z → ℝ} (hφ : Measurable φ) (h1 : ∀ y, |φ y| ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    ∃ F, Entire (W.prod μ) σ
      (fun x => ∫ y, φ (x + σ • ((CFC.sqrt y.1)⁻¹ * y.2.1), y.1, y.2.2) ∂W.prod ((gaussMat ι κ).prod μ)) F := by
  let Q (ω : Matrix ι ι ℝ × Z) (g : ι × κ → ℝ) : ℝ := φ (σ • ((CFC.sqrt ω.1)⁻¹ * Matrix.ofPairs g), ω)
  have hQ : Measurable (Function.uncurry Q) := by unfold Function.uncurry; fun_prop
  have entire (ω) := (lem_average (P := Q ω) hQ.of_uncurry_left fun _ => h1 _).1
  refine ⟨fun z ω => averageC (Q ω) fun p => ∑ j, (σ⁻¹ • CFC.sqrt ω.1) p.1 j * z (j, p.2),
    fun z => measurable_averageC hQ (.of_eval fun p => Finset.measurable_sum _ fun j _ =>
      (Complex.measurable_ofReal.comp (Measurable.eval_matrix (by fun_prop))).mul_const _),
    fun ω => (entire ω).1.comp (by fun_prop),
    fun z ω => ((entire ω).2.2 _).trans_eq ?_, fun x => ?_⟩
  · generalize σ⁻¹ = t
    simp [frobIp, vec, dotProduct, Matrix.mul_apply, Matrix.ofPairs, mul_assoc, ← Finset.mul_sum, ← sq, mul_pow]
  · have hm : Measurable fun y : Matrix ι ι ℝ × Matrix ι κ ℝ × Z =>
      φ (x + σ • ((CFC.sqrt y.1)⁻¹ * y.2.1), y.1, y.2.2) := by fun_prop
    have fubini : ∫ y, φ (x + σ • ((CFC.sqrt y.1)⁻¹ * y.2.1), y.1, y.2.2) ∂W.prod ((gaussMat ι κ).prod μ) =
        ∫ ω, ∫ G, φ (x + σ • ((CFC.sqrt ω.1)⁻¹ * G), ω) ∂gaussMat ι κ ∂W.prod μ := by
      rw [integral_prod _ (integrable_of_abs_le hm fun _ => h1 _), integral_prod _ (integrable_of_abs_le
        (measurable_integral (by unfold Function.uncurry; fun_prop)) fun _ => abs_integral_le_one fun _ => h1 _)]
      exact integral_congr_ae
        (.of_forall fun A => integral_prod_symm _ (integrable_of_abs_le (by fun_prop) fun _ => h1 _))
    rw [fubini, ← integral_complex_ofReal]
    refine integral_congr_ae (hae.mono fun ω hω => ?_)
    have real := (entire ω).2.1 (vec ((σ⁻¹ • CFC.sqrt ω.1) * x))
    refine Eq.trans (congrArg (averageC (Q ω)) (funext fun p => by simp [vec, Matrix.mul_apply])) (real.trans ?_)
    beta_reduce
    rw [gaussMat, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)), average]
    refine congrArg _ (integral_congr_ae (.of_forall fun g => congrArg φ (Prod.ext ?_ rfl)))
    change σ • ((CFC.sqrt ω.1)⁻¹ * ((σ⁻¹ • CFC.sqrt ω.1) * x + Matrix.ofPairs g)) = x +
      σ • ((CFC.sqrt ω.1)⁻¹ * Matrix.ofPairs g)
    rw [Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, nonsing_inv_mul_cancel_left _ _ hω.isUnit_det_sqrt, smul_add,
      smul_inv_smul₀ hσ.ne']

section
variable {σ e c : ℝ} {R : ℕ} {F : (ι × κ → ℂ) → Matrix ι ι ℝ × Z → ℂ}
  (hae : ∀ᵐ ω ∂(wishartLaw R (e ^ 2 • (1 : Matrix ι ι ℝ))).prod μ, ω.1.PosDef) (hc : c = σ⁻¹ ^ 2 * e ^ 2)
include hae hc

/-- The extension to the strip; `c` is the number `κ = (e/σ)²`. -/
private theorem Entire.strip (h : Entire ((wishartLaw R (e ^ 2 • 1)).prod μ) σ a F) (small : c ≤ 1 / 9)
    (product : c * R ≤ 11 / 9) (x v : Matrix ι κ ℝ) (hv : frob v = 1) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U {ξ | |ξ.im| < 2} ∧ (∀ ξ : ℝ, U ξ = a (x + ξ • v)) ∧
      ∀ ξ : ℂ, |ξ.im| ≤ 1 → ‖U ξ‖ ≤ 2 := by
  set W := wishartLaw R (e ^ 2 • (1 : Matrix ι ι ℝ))
  have unit : frobIp v v = 1 := by rw [← frob_sq_eq, hv, one_pow]
  have on_line (w : ℝ) : ∀ᵐ ω ∂W.prod μ, ∀ ξ : ℂ, |ξ.im| ≤ w → ‖F (fun p => (vec x p : ℝ) + ξ * (vec v p : ℝ)) ω‖ ≤
      exp (π * (σ⁻¹ ^ 2 * w ^ 2) * (vᵀ * ω.1 * v).trace) := hae.mono fun ω hω ξ hξ => by
    have imaginary : (Matrix.ofPairs fun p => ((vec x p : ℝ) + ξ * (vec v p : ℝ) : ℂ).im) = ξ.im • v := by
      ext i j
      simp [Matrix.ofPairs, vec]
    have nonneg := (hω.posSemidef.conjTranspose_mul_mul_same v).trace_nonneg
    refine (h.bound _ ω).trans ?_
    rw [imaginary, frobIp_sqrt hω.posSemidef, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, trace_smul, smul_eq_mul, ← sq, ← sq_abs ξ.im, ← mul_assoc, mul_assoc π]
    gcongr
  have moment (w : ℝ) (lt : c * w ^ 2 < 1) := wishart_exp R e v (c := σ⁻¹ ^ 2 * w ^ 2) (by positivity)
    (by rw [unit]; linarith [hc ▸ lt])
  refine ⟨fun ξ => ∫ ω, F (fun p => (vec x p : ℝ) + ξ * (vec v p : ℝ)) ω ∂W.prod μ,
    differentiableOn_integral (isOpen_strip 2) (fun _ _ => (h.measurable _).aestronglyMeasurable)
      (.of_forall fun ω => ((h.holo ω).comp (by fun_prop)).differentiableOn) ((moment 2 (by linarith)).1.comp_fst μ)
      ((on_line 2).mono fun ω le ξ hξ => le ξ (le_of_lt hξ)), fun ξ => ?_, fun ξ hξ => ?_⟩
  · rw [← h.mean]
    simp [vec]
  · obtain ⟨integrable, expectation⟩ := moment 1 (by linarith)
    refine (norm_integral_le_of_norm_le (integrable.comp_fst μ) ((on_line 1).mono fun ω le => le ξ hξ)).trans ?_
    rw [integral_fun_fst fun A : Matrix ι ι ℝ => exp (π * (σ⁻¹ ^ 2 * 1 ^ 2) * (vᵀ * A * v).trace), probReal_univ,
      one_smul]
    rw [unit, one_pow, mul_one, mul_one, ← hc] at expectation
    simpa using expectation.trans (moment_le_two small product)

omit [DecidableEq κ] in
/-- The function `a` is twice continuously differentiable; the proof extends it to the matrices `x + i y` with
`‖y‖_F < 1`. -/
private theorem Entire.contDiff (h : Entire ((wishartLaw R (e ^ 2 • 1)).prod μ) σ a F)
    (rank : c * Fintype.card ι < 1) : ContDiff ℝ 2 fun v => a (Matrix.ofPairs v) := by
  have tube : IsOpen {z : ι × κ → ℂ | ∑ p, (z p).im * (z p).im < 1} := isOpen_lt (by fun_prop) continuous_const
  have integrable := (wishart_exp R e (1 : Matrix ι ι ℝ) (c := σ⁻¹ ^ 2) (by positivity)
    (by simpa [frobIp_trace, hc, mul_assoc] using rank)).1.comp_fst μ
  have holo := contDiffOn_of_differentiableOn tube 2
    (differentiableOn_integral tube (fun _ _ => (h.measurable _).aestronglyMeasurable)
    (.of_forall fun ω => (h.holo ω).differentiableOn) integrable (hae.mono fun ω hω z hz => (h.bound z ω).trans ?_))
  · have real_part : (fun v => a (Matrix.ofPairs v)) = fun v => Complex.reCLM
        (∫ ω, F (fun p => Complex.ofRealCLM (v p)) ω ∂(wishartLaw R (e ^ 2 • (1 : Matrix ι ι ℝ))).prod μ) :=
      funext fun v => (congrArg Complex.re (h.mean (Matrix.ofPairs v))).symm
    rw [real_part]
    exact Complex.reCLM.contDiff.comp ((holo.restrict_scalars ℝ).comp_contDiff (by fun_prop) fun v => by simp)
  · have trace_eq := frobIp_sqrt hω.posSemidef (1 : Matrix ι ι ℝ)
    rw [Matrix.mul_one] at trace_eq
    rw [← trace_eq]
    gcongr
    exact (frobIp_mul_le _ _).trans (mul_le_of_le_one_right ((sq_nonneg _).trans_eq (frob_sq_eq _)) (le_of_lt hz))

end

end

/-- The proof of Lemma 4.8, for a function with the representation of Lemma 4.5. -/
private theorem Par.Represents.analytic {P : Par} {l f : ℕ} {a : Matrix (Fin P.n) (Fin f) ℝ → ℝ} {Z : Type}
    [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {φ} (h : P.Represents l a μ φ) : Analytic a := by
  obtain ⟨hφ, mem, ha⟩ := h
  have hk : (1 : ℝ) ≤ P.k := mod_cast P.one_le_k
  have hn : (2 : ℝ) ≤ P.n := mod_cast P.two_le_n
  have pos : (0 : ℝ) < P.κ := mod_cast Par.κ_pos
  have width : (P.κ : ℝ) * (P.k * P.n) ≤ 1 / 9 := by simpa using Rat.cast_le (K := ℝ).2 Par.κ_mul_kn_le
  have rank : (P.κ : ℝ) * P.n ≤ 1 / (9 * P.k) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have rank_lt : (P.κ : ℝ) * Fintype.card (Fin P.n) < 1 :=
    (Fintype.card_fin P.n).symm ▸ rank.trans_lt ((div_lt_one (by positivity)).2 (by linarith))
  have small : (P.κ : ℝ) ≤ 1 / 9 := le_trans (le_mul_of_one_le_right pos.le (by nlinarith)) width
  have product : (P.κ : ℝ) * P.R ≤ 11 / 9 := by
    rw [Par.R]
    push_cast
    linarith
  have ratio : (P.κ : ℝ) = (P.σ (l - 1) : ℝ)⁻¹ ^ 2 * P.e (l - 1) ^ 2 := by
    rw [Par.κ_eq (l - 1)]
    push_cast
    ring
  have bound (y) : |φ y| ≤ 1 := abs_le.2 ⟨by linarith [(mem y).1], (mem y).2⟩
  have hae : ∀ᵐ ω ∂(wishartLaw P.R ((P.e (l - 1) : ℝ) ^ 2 • (1 : Matrix (Fin P.n) (Fin P.n) ℝ))).prod μ, ω.1.PosDef :=
    Measure.quasiMeasurePreserving_fst.ae
      (ae_posDef_wishart ((Fintype.card_fin _).trans_le Par.n_le_R) (PosDef.one.smul (by positivity)))
  obtain ⟨F, entire⟩ := exists_entire _ hae hφ bound (σ := P.σ (l - 1)) (by positivity)
  rw [← funext ha] at entire
  have strip := entire.strip hae ratio small product
  refine ⟨fun x v hv => ?_, fun x v hv j => ?_, entire.contDiff hae ratio rank_lt, fun x => ?_⟩
  · obtain ⟨U, extension⟩ := strip x v hv
    exact ⟨U, 2, one_lt_two, extension⟩
  · obtain ⟨U, holo, real, le⟩ := strip x v hv
    have disk (ξ : ℂ) (h : ξ ∈ Metric.closedBall ((0 : ℝ) : ℂ) 1) : |ξ.im| ≤ 1 :=
      (Complex.abs_im_le_norm ξ).trans (by simpa using h)
    simpa [real, dirD, mul_comm] using abs_iteratedDeriv_le (isOpen_strip 2) holo (x := 0) one_pos
      (fun ξ h => (disk ξ h).trans_lt one_lt_two) (fun ξ h => le ξ (disk ξ h)) j
  · rw [ha]
    exact (abs_integral_le_one fun _ => bound _).trans one_le_two

/-- PAPER. P04 Lemma 4.8. -/
theorem Printed.IsState.smooth {P : Par} (O : Oracle P.Query) {B} {L : ℕ → Submodule ℤ (Printed.Amb P.k P.n)} {l f : ℕ}
    {H} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)} (c : Printed.IsState B H Φ) :
    Analytic (Printed.aG O B H Φ) ∧ Analytic (Printed.aU O B H Φ) :=
  let ⟨_, _, _, _, _, _, gaussian, uniform, _⟩ := c.regress O
  ⟨gaussian.analytic, uniform.analytic⟩

/-- Lemma 4.8 for the state that `s` represents. -/
theorem State.lem_smooth {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}
    (h : s.Valid B) : Analytic (s.aG O B) ∧ Analytic (s.aU O) := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  rw [← funext (coords.aG_eq c), ← funext (coords.aU_eq c)]
  exact c.smooth O

/-- The proof of Lemma 4.9, for a bounded function `φ` of `Ω = Zᵀ Z` and the scale matrices `G Δ`: the regression of
`Z_l` on `Z_>` does not depend on `Δ`, and the conditional parameter is `N + S Δ Sᵀ`. -/
private theorem exists_expansion {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {R : ℕ}
    (hR : 22 ≤ R) {N S : Matrix ι ι ℝ} (root : S * Sᵀ ≤ N) {G : Matrix ι ι ℝ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hG : ∀ Δ, Δ.PosSemidef → (G Δ).PosDef ∧ sch Sum.inl (G Δ) = N + S * Δ * Sᵀ)
    (fixed : ∀ Δ, (G Δ).toBlocks₂₂ = (G 0).toBlocks₂₂ ∧ (G Δ).toBlocks₂₁ = (G 0).toBlocks₂₁)
    {φ : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ → ℝ} (hφ : Measurable φ) (bound : ∀ Ω, |φ Ω| ≤ 1) :
    ∃ Θ : Matrix ι ι ℝ, Θ.IsSymm ∧ ∀ Δ, Δ.PosSemidef →
      |∫ Ω, φ Ω ∂wishartLaw R (G Δ) - ∫ Ω, φ Ω ∂wishartLaw R (G 0) - (Θ * Δ).trace| ≤ R ^ 2 * Δ.trace ^ 2 := by
  let Z (Y : Matrix (Fin R) ι ℝ) (Z' : Matrix (Fin R) κ ℝ) :=
    fromCols (Z' * ((G 0).toBlocks₂₂⁻¹ * (G 0).toBlocks₂₁) + Y) Z'
  let overZ (Y : Matrix (Fin R) ι ℝ) : ℝ := ∫ Z', φ ((Z Y Z')ᵀ * Z Y Z') ∂rows (Fin R) (G 0).toBlocks₂₂
  have overZ_meas : Measurable overZ := measurable_integral (by unfold Function.uncurry; fun_prop)
  have overZ_le (Y) : |overZ Y| ≤ 1 := abs_integral_le_one fun _ => bound _
  let overG (Y : Matrix (Fin R) ι ℝ) : ℝ := ∫ G'', overZ (Y * Sᵀ + G'') ∂rows (Fin R) (N - S * Sᵀ)
  have overG_meas : Measurable overG := measurable_integral (by unfold Function.uncurry; fun_prop)
  have mean (Δ : Matrix ι ι ℝ) (hΔ : Δ.PosSemidef) :
      ∫ Ω, φ Ω ∂wishartLaw R (G Δ) = ∫ Y, overG Y ∂rows (Fin R) (Δ + 1) := by
    have split : sch Sum.inl (G Δ) = S * (Δ + 1) * Sᵀ + (N - S * Sᵀ) :=
      (hG Δ hΔ).2.trans (by rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]; abel)
    have wide := hΔ.add PosSemidef.one
    rw [wishart_eq (hG Δ hΔ).1.posSemidef, integral_map (by fun_prop) hφ.aestronglyMeasurable,
      ← rows_regress_sch (hG Δ hΔ).1, split, (fixed Δ).1, (fixed Δ).2,
      integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
      integral_prod_symm _ (integrable_of_abs_le (by fun_prop) fun _ => bound _)]
    change ∫ Y, overZ Y ∂_ = _
    rw [integral_rows_add (by simpa using wide.mul_mul_conjTranspose_same S) root overZ_meas overZ_le, ← rows_map wide,
      integral_map (by fun_prop) (measurable_integral (by unfold Function.uncurry; fun_prop)).aestronglyMeasurable]
  obtain ⟨Θ, symm, taylor⟩ := exists_theta overG_meas fun _ => abs_integral_le_one fun _ => overZ_le _
  refine ⟨Θ, symm, fun Δ hΔ => ?_⟩
  have error := taylor Δ hΔ
  rw [← mean Δ hΔ, ← zero_add (1 : Matrix ι ι ℝ), ← mean 0 .zero, Fintype.card_fin] at error
  refine le_of_mul_le_mul_left (error.trans ?_) (by positivity)
  have degrees : 1 + 2 / (R : ℝ) ≤ 1 + 2 / 22 := by
    gcongr
    exact_mod_cast hR
  have constants : 24 * (1 + 2 / (R : ℝ)) ≤ 4 * π ^ 2 := by nlinarith [pi_gt_three]
  calc _ = 24 * (1 + 2 / (R : ℝ)) * (R ^ 2 * Δ.trace ^ 2) := by field_simp
    _ ≤ _ := by grw [constants]; exact le_of_eq (by ring)

namespace Printed

variable {P : Par} (O : Oracle P.Query) {B : Matrix (Fin P.n) (Fin P.n) ℝ} {L : ℕ → Submodule ℤ (Amb P.k P.n)}
  {H : Space L →L[ℝ] Space L}

section
variable {l f : ℕ} {Φ : EuclideanSpace ℝ (Fin f) ≃L[ℝ] linearSpan (L l)}

/-- PAPER. P04 Lemma 4.9. -/
theorem IsState.raise (c : IsState B H Φ) : ∃ Θ, IsTheta O B H Φ Θ := by
  obtain ⟨r, u, up, out, G, S, h⟩ := c.exists_coords
  let s : State ℝ P.n := ⟨l, f, r, u, up, out, G, S⟩
  have valid := h.valid_iff.2 c
  have posDef {Δ} (hΔ : PosSemidef Δ) : (s.raised Δ).PosDef := (valid.noise hΔ).1.posDef
  have regression (Δ) :
      (s.raised Δ).toBlocks₂₂ = (s.raised 0).toBlocks₂₂ ∧ (s.raised Δ).toBlocks₂₁ = (s.raised 0).toBlocks₂₁ := by
    constructor <;> ext <;> simp [State.raised, toBlocks₂₂, toBlocks₂₁]
  have mean {Δ} (hΔ : PosSemidef Δ) :
      bee O B H Φ Δ = ∫ Ω, P.acc O (P04.hybrid P.k P.q s.fam Ω) ∂wishartLaw P.R (s.raised Δ) := by
    rw [h.bee_eq c hΔ, State.bee, Par.accept]
  obtain ⟨Θ, symm, near⟩ := exists_expansion (R := P.R) (by rw [Par.R]; nlinarith [P.one_le_k, P.two_le_n])
    valid.root.2 (fun Δ hΔ => ⟨posDef hΔ, (valid.noise hΔ).2.1⟩) regression (Par.measurable_acc_hybrid (O := O) s.fam)
    fun _ => (abs_of_nonneg (Par.acc_hybrid_mem ..).1).trans_le (Par.acc_hybrid_mem ..).2
  exact ⟨Θ, symm, fun Δ hΔ => by rw [mean hΔ, mean .zero]; exact near Δ hΔ⟩

/-- PAPER. P04 Section 4, before (4.1): `a^U(x) = B(0) + κ tr(Θ xᵀ x) + O(‖x‖_F⁴)`. -/
theorem IsState.aU_expansion (c : IsState B H Φ) {Θ} (hΘ : IsTheta O B H Φ Θ) (x) :
    |aU O B H Φ x - bee O B H Φ 0 - P.κ * (Θ * (xᵀ * x)).trace| ≤ (P.R * P.κ) ^ 2 * frob x ^ 4 := by
  have near := hΘ.2 _ ((posSemidef_transpose_mul x).smul (Rat.cast_pos (K := ℝ).2 (Par.κ_pos (P := P))).le)
  rw [Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ← frob_sq_eq_trace] at near
  rw [c.aU_eq O]
  exact near.trans_eq (by ring)

/-- PAPER. P04 (4.1). -/
theorem IsState.second (c : IsState B H Φ) {Θ} (hΘ : IsTheta O B H Φ Θ) (v) :
    1 / 2 * dirD 2 (aU O B H Φ) 0 v = P.κ * (Θ * (vᵀ * v)).trace := by
  have expansion (t : ℝ) : |aU O B H Φ (0 + t • v) - bee O B H Φ 0 - P.κ * (Θ * (vᵀ * v)).trace * t ^ 2| ≤
      (P.R * P.κ * frob v ^ 2) ^ 2 * t ^ 4 := by
    have near := c.aU_expansion O hΘ (t • v)
    rw [frob_smul, mul_pow |t|, Even.pow_abs (by decide), transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul] at near
    rw [zero_add]
    exact (congrArg _ (by ring)).trans_le (near.trans_eq (by ring))
  exact (c.smooth O).2.second expansion

end

/-- PAPER. P04 Section 4, after (4.1): if `Θ` is definite, the right-hand side of (4.1) vanishes only for `v = 0`. -/
theorem second_eq_zero_iff {f : ℕ} {Θ : Matrix (Fin f) (Fin f) ℝ} (hΘ : Θ.PosDef ∨ (-Θ).PosDef)
    (v : Matrix (Fin P.n) (Fin f) ℝ) : P.κ * (Θ * (vᵀ * v)).trace = 0 ↔ v = 0 := by
  have positive {Θ : Matrix (Fin f) (Fin f) ℝ} (hΘ : Θ.PosDef) (zero : (Θ * (vᵀ * v)).trace = 0) : v = 0 := by
    have rows : (Θ * (vᵀ * v)).trace = ∑ r, quad Θ (v r) := by
      rw [← Matrix.mul_assoc, trace_mul_comm]
      rfl
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Matrix.PosSemidef.quad_nonneg hΘ.posSemidef (v r)).1 (rows.symm.trans zero)
    exact funext fun r => hΘ.eq_zero_of_quad_eq_zero (each r (Finset.mem_univ r))
  refine ⟨fun zero => ?_, fun zero => by simp [zero]⟩
  rw [mul_eq_zero, or_iff_right (Rat.cast_pos.2 Par.κ_pos).ne'] at zero
  exact hΘ.elim (positive · zero) (positive · (by rw [Matrix.neg_mul, trace_neg, zero, neg_zero]))

/-- PAPER. P04 Appendix A.2: the property of `Θ` in coordinates. -/
theorem Coords.isTheta_iff {s : State ℝ P.n} {Φ : EuclideanSpace ℝ (Fin s.f) ≃L[ℝ] linearSpan (L s.l)}
    (h : Coords B H s Φ) (c : IsState B H Φ) {Θ} : IsTheta O B H Φ Θ ↔ s.IsTheta O Θ :=
  and_congr_right' (forall₂_congr fun Δ hΔ => by rw [h.bee_eq c hΔ, h.bee_eq c .zero, State.bee_zero])

end Printed

namespace State

variable {P : Par} {O : Oracle P.Query} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {s : State ℝ P.n}

/-- PAPER. P04 Appendix A.2: Lemma 4.9 for the state that `s` represents. -/
theorem lem_raise (h : s.Valid B) : ∃ Θ, s.IsTheta O Θ :=
  have ⟨_, _, _, coords, c⟩ := h.exists_printed
  (c.raise O).imp fun _ => (coords.isTheta_iff O c).1

/-- (4.1) for the state that `s` represents. -/
theorem eq_second (h : s.Valid B) {Θ} (hΘ : s.IsTheta O Θ) (v) :
    1 / 2 * dirD 2 (s.aU O) 0 v = P.κ * (Θ * (vᵀ * v)).trace := by
  obtain ⟨L, H, Φ, coords, c⟩ := h.exists_printed
  rw [← funext (coords.aU_eq c)]
  exact c.second O ((coords.isTheta_iff O c).2 hΘ) v

end State

/-! ## Section 7.3: Taylor's formula along lines -/

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : Matrix ι κ ℝ → ℝ}

private theorem Analytic.taylor (h : Analytic a) (x) {v} (hv : frob v = 1) (j : ℕ) {δ : ℝ} (hδ : δ ≠ 0) :
    |a (x + δ • v) - ∑ i ∈ .range (j + 1), δ ^ i / i.factorial * dirD i a x v| ≤ 2 * |δ| ^ (j + 1) := by
  refine (abs_sub_taylor_le (K := 2 * (j + 1).factorial) (h.line_unit x hv _) (fun t => ?_) hδ).trans_eq (by field_simp)
  rw [iteratedDeriv_line]
  exact h.deriv _ _ hv _

/-- The central difference quotient (proof of Lemma 7.12 (a)). -/
theorem Analytic.central (h : Analytic a) (x) {v} (hv : frob v = 1) {δ : ℝ} (hδ : 0 < δ) :
    |(a (x + δ • v) - a (x - δ • v)) / (2 * δ) - dirD 1 a x v| ≤ 2 * δ ^ 2 := by
  let T (t : ℝ) : ℝ := ∑ i ∈ .range 3, t ^ i / i.factorial * dirD i a x v
  have forward : |a (x + δ • v) - T δ| ≤ 2 * δ ^ 3 := by simpa [abs_of_pos hδ] using h.taylor x hv 2 hδ.ne'
  have backward : |a (x - δ • v) - T (-δ)| ≤ 2 * δ ^ 3 := by
    simpa [abs_of_pos hδ, sub_eq_add_neg] using h.taylor x hv 2 (neg_ne_zero.2 hδ.ne')
  have odd_part : T δ - T (-δ) = 2 * δ * dirD 1 a x v := by
    simp [T, Finset.sum_range_succ]
    ring
  calc _ = |(a (x + δ • v) - T δ - (a (x - δ • v) - T (-δ))) / (2 * δ)| := by
        rw [sub_sub_sub_comm, odd_part, sub_div _ (2 * δ * _), mul_div_cancel_left₀ _ (by positivity)]
    _ ≤ (2 * δ ^ 3 + 2 * δ ^ 3) / (2 * δ) := by grw [abs_div, abs_sub, forward, backward, abs_of_pos (by positivity)]
    _ = 2 * δ ^ 2 := by field

/-- A function that is constant up to `ε` along a line has a small derivative, as `|μ''| ≤ 4` for `μ(ξ) = a(x + ξ v)`
(proof of Proposition 7.13 (a)). -/
theorem Analytic.deriv_small (h : Analytic a) (x) {v} (hv : frob v = 1) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ ξ : ℝ, |a (x + ξ • v) - a x| ≤ ε) : |dirD 1 a x v| ≤ 3 * √ε := by
  have root_pos : 0 < √ε := sqrt_pos.2 hε
  have taylor : |a (x + √ε • v) - a x - √ε * dirD 1 a x v| ≤ 2 * √ε ^ 2 := by
    simpa [Finset.sum_range_succ, abs_of_pos root_pos, sub_sub, show dirD 0 a x v = a x by simp [dirD]]
      using h.taylor x hv 1 root_pos.ne'
  calc |dirD 1 a x v| = |a (x + √ε • v) - a x - (a (x + √ε • v) - a x - √ε * dirD 1 a x v)| / √ε := by
        rw [sub_sub_cancel, abs_mul, abs_of_pos root_pos, mul_div_cancel_left₀ _ root_pos.ne']
    _ ≤ (ε + 2 * √ε ^ 2) / √ε := by grw [abs_sub, hc, taylor]
    _ = ε / √ε + 2 * √ε := by field
    _ = 3 * √ε := by rw [div_sqrt]; ring

/-- The mean value theorem for `μ(ξ) = a(ξ x)`, where `|μ''| ≤ 4 ‖x‖_F² ≤ K`, and a point of the grid near the point
that it gives (proof of Lemma 7.12 (b)). -/
theorem Analytic.exists_grid (h : Analytic a) (x) {N : ℕ} (hN : 1 ≤ N) {K : ℝ} (hK : 4 * frob x ^ 2 ≤ K) :
    ∃ j ≤ N, |a x - a 0| - K / N ≤ |dirD 1 a ((j / N : ℝ) • x) x| := by
  let μ (ξ : ℝ) : ℝ := a (0 + ξ • x)
  have smooth : ContDiff ℝ 2 μ := h.line_two 0 x
  have first (ξ : ℝ) : _root_.deriv μ ξ = dirD 1 a (ξ • x) x := by
    simpa [μ] using iteratedDeriv_line (a := a) (x := 0) (v := x) (j := 1) ξ
  have second (ξ : ℝ) : ‖_root_.deriv (_root_.deriv μ) ξ‖ ≤ K := by
    have bound := h.deriv_le (0 + ξ • x) x 2
    rw [← iteratedDeriv_line, iteratedDeriv_succ, iteratedDeriv_one] at bound
    exact (bound.trans_eq (by norm_num [Nat.factorial])).trans hK
  obtain ⟨ξ, ⟨ξ_pos, ξ_lt⟩, mean⟩ : ∃ ξ ∈ Set.Ioo (0 : ℝ) 1, _root_.deriv μ ξ = a x - a 0 := by
    simpa [μ] using exists_deriv_eq_slope μ zero_lt_one smooth.continuous.continuousOn
      (smooth.differentiable (by norm_num)).differentiableOn
  have N_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set j := ⌊ξ * N⌋₊
  have near : ‖ξ - j / N‖ ≤ 1 / N := by
    have below : (j : ℝ) / N ≤ ξ := (div_le_iff₀ N_pos).2 (Nat.floor_le (by positivity))
    rw [Real.norm_of_nonneg (sub_nonneg.2 below), sub_le_iff_le_add', ← add_div, le_div_iff₀ N_pos]
    exact (Nat.lt_floor_add_one _).le
  have differentiable : Differentiable ℝ (_root_.deriv μ) := by
    simpa using smooth.differentiable_iteratedDeriv 1 (by norm_num)
  have close : |_root_.deriv μ ξ - _root_.deriv μ (j / N)| ≤ K / N :=
    calc _ ≤ K * ‖ξ - j / N‖ := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ => differentiable t)
          (fun t _ => second t) convex_univ (Set.mem_univ _) (Set.mem_univ _)
      _ ≤ K * (1 / N) := mul_le_mul_of_nonneg_left near ((norm_nonneg _).trans (second 0))
      _ = K / N := mul_one_div ..
  refine ⟨j, Nat.floor_le_of_le (mul_le_of_le_one_left N_pos.le ξ_lt.le), ?_⟩
  rw [← mean, ← first]
  linarith [abs_sub_abs_le_abs_sub (_root_.deriv μ ξ) (_root_.deriv μ (j / N))]

end QL.P04
