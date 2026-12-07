/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/Transfer/Dependence.lean — ξ′ TRACE TRANSFER: [XF′ Lemma 6.1] AT FIXED T over the
abstract taper data (p : PrimeSide.Setting, F : PrimeSide.LocalFun, LocalHypsCore).

  A. integrability / linearity of the prime-side entry in the coefficients:
     GentryW 1 c₁ − GentryW 1 c₂ = GentryNu (P_{c₁−c₂})  (the μ and Π_X parts cancel);
     Q_{kl}(e) := GentryNu (P_e) k l is a FINITE ℝ-linear functional of (Re e_N, Im e_N)_{N≤X}, so an
     entrywise expansion e^{kl}_N = Σ_r e_r(N) δ_{kl}^r (HasSum) transfers to Q_{kl}(e^{kl}) = Σ_r δ^r Q_{kl}(e_r).
  B. the Dirichlet-kernel bound A_φ(y)‖Σ_{k<K} e^{−iτ_k y}‖ ≤ L²/(2 log 2) for EVERY K (ThmE's
     Aphi_mul_norm_tauKernel_le is the case K = d), and Abel summation in k with complex summands.
  C. the two fixed-T conclusions: Frobenius (Minkowski over r, Abstract §B) and trace (Abel over k).
-/
import Zeta23.XiPrime.Transfer.Inputs
import Zeta23.XiPrime.Transfer.Abstract
import Zeta23.XiPrime.PrimeSide.Trace

noncomputable section

open Finset Filter Topology RHLinalg MeasureTheory Real
open scoped BigOperators

namespace Zeta23
namespace XiPrime
namespace Transfer

open PrimeSide

variable {cϱ : ℝ} {p : Setting} {Fn : LocalFun}

/-! ### A. Integrability, linearity, and Q as a finite linear functional -/

lemma Pc_sub (X : ℝ) (c₁ c₂ : ℕ → ℂ) (τ : ℝ) : Pc X c₁ τ - Pc X c₂ τ = Pc X (c₁ - c₂) τ := by
  unfold Pc; rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun N _ => by simp only [Pi.sub_apply, Complex.sub_re, Complex.sub_im]; ring

private lemma abs_mul_le_half_sum_sq (a b : ℝ) : |a| * |b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  nlinarith [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

/-- φ̂(·−τ_k) φ̂(·−τ_l) g is integrable for g continuous and bounded (2|ab| ≤ a² + b²). -/
lemma integrable_phiHat_mul_mul_bdd (hF : LocalHypsCore cϱ p Fn) (k l : ℤ) {g : ℝ → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : ∀ x, |g x| ≤ c) :
    Integrable (fun τ => Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l) * g τ) := by
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0)
  refine Integrable.mono'
    (((hF.phiHat_sq_integrable.comp_sub_right (p.tau k)).add
      (hF.phiHat_sq_integrable.comp_sub_right (p.tau l))).mul_const (c / 2))
    (by have := hF.phiHat_cont; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_mul (abs_mul_le_half_sum_sq _ _) (hc τ) (abs_nonneg _) (by positivity)).trans_eq
    (by simp only [Pi.add_apply]; ring)

/-- φ̂(·−t)² ν is integrable for ν = μ + ϖ·Π_X + P_c, t > 0 (translate the three diagonal part lemmas). -/
lemma integrable_phiHat_sq_shift_mul_nucW (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p Fn)
    (cPi : ℝ) (c : ℕ → ℂ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun τ => Fn.phiHat (τ - t) ^ 2 * nucW cPi p.X c τ) :=
  ((((mu_part_integrable hΓ hF ht).add ((Pi_part_integrable hF t).const_mul cPi)).add
    (Pc_part_integrable hF c t)).comp_sub_right t).congr
    (Eventually.of_forall fun τ => by simp only [Pi.add_apply, nucW, add_sub_cancel]; ring)

/-- the full integrand of GentryW ϖ c is integrable (0 < τ_k, τ_l). -/
lemma integrable_gentryW_integrand (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p Fn) (hX : 0 < p.X)
    (cPi : ℝ) (c : ℕ → ℂ) {k l : ℤ} (hk : 0 < p.tau k) (hl : 0 < p.tau l) :
    Integrable (fun τ => Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l) * nucW cPi p.X c τ) := by
  refine Integrable.mono'
    ((((integrable_phiHat_sq_shift_mul_nucW hΓ hF cPi c hk).norm).add
      ((integrable_phiHat_sq_shift_mul_nucW hΓ hF cPi c hl).norm)).div_const 2)
    (by have := hF.phiHat_cont; have := nucW_continuous hΓ hX cPi c
        exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun τ => ?_)
  simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply, abs_pow, sq_abs]
  exact (mul_le_mul_of_nonneg_right (abs_mul_le_half_sum_sq _ _) (abs_nonneg _)).trans_eq (by ring)

/-- **linearity**: the μ- and Π-parts cancel in a difference of two fixed-coefficient entries (any pole weight). -/
lemma gentryW_sub (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p Fn) (hX : 0 < p.X) (cPi : ℝ)
    (c₁ c₂ : ℕ → ℂ) {k l : ℤ} (hk : 0 < p.tau k) (hl : 0 < p.tau l) :
    GentryW cPi c₁ p Fn k l - GentryW cPi c₂ p Fn k l = GentryNu (Pc p.X (c₁ - c₂)) p Fn k l := by
  simp only [GentryW, GentryNu]
  rw [← integral_sub (integrable_gentryW_integrand hΓ hF hX cPi c₁ hk hl)
    (integrable_gentryW_integrand hΓ hF hX cPi c₂ hk hl)]
  congr 1; funext τ; rw [← Pc_sub]; simp only [nucW]; ring

lemma gentryW_one_sub (hΓ : Zeta23.GammaFacts) (hF : LocalHypsCore cϱ p Fn) (hX : 0 < p.X)
    (c₁ c₂ : ℕ → ℂ) {k l : ℤ} (hk : 0 < p.tau k) (hl : 0 < p.tau l) :
    GentryW 1 c₁ p Fn k l - GentryW 1 c₂ p Fn k l = GentryNu (Pc p.X (c₁ - c₂)) p Fn k l :=
  gentryW_sub hΓ hF hX 1 c₁ c₂ hk hl

section Qsum
variable (p Fn)

/-- trig weight of frequency `log N` in `Q_{kl}`: `∫ φ̂_k φ̂_l f(τ log N)/(π√N)`. -/
def Jtrig (f : ℝ → ℝ) (k l : ℤ) (N : ℕ) : ℝ :=
  ∫ τ, Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l)
    * (f (τ * Real.log N) / (Real.pi * Real.sqrt N))

/-- the cosine weight of frequency log N in Q_{kl}:  ∫ φ̂_k φ̂_l cos(τ log N)/(π√N). -/
def Jc (k l : ℤ) (N : ℕ) : ℝ := Jtrig p Fn Real.cos k l N

/-- the sine weight. -/
def Js (k l : ℤ) (N : ℕ) : ℝ := Jtrig p Fn Real.sin k l N

end Qsum

lemma abs_trig_div_le (x N : ℝ) (f : ℝ → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |f x / (Real.pi * Real.sqrt N)| ≤ 1 / (Real.pi * Real.sqrt N) := by
  rw [abs_div, abs_of_nonneg (by positivity : (0:ℝ) ≤ Real.pi * Real.sqrt N)]
  exact div_le_div_of_nonneg_right (hf x) (by positivity)

private lemma integrable_Jtrig (hF : LocalHypsCore cϱ p Fn) (k l : ℤ) (N : ℕ)
    {f : ℝ → ℝ} (hf : Continuous f) (hfb : ∀ x, |f x| ≤ 1) :
    Integrable (fun τ => Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l)
      * (f (τ * Real.log N) / (Real.pi * Real.sqrt N))) :=
  integrable_phiHat_mul_mul_bdd hF k l
    ((hf.comp (continuous_id.mul continuous_const)).div_const _)
    (fun x => abs_trig_div_le x N (fun u => f (u * Real.log N)) (fun u => hfb (u * Real.log N)))

/-- **Q_{kl}(e) as a finite ℝ-linear functional of the coefficients**:
GentryNu (P_e) k l = Σ_{N≤X} (Re e_N · Jc N + Im e_N · Js N). -/
lemma gentryNu_Pc_eq_sum (hF : LocalHypsCore cϱ p Fn) (e : ℕ → ℂ) (k l : ℤ) :
    GentryNu (Pc p.X e) p Fn k l
      = ∑ N ∈ Finset.Ioc 0 ⌊p.X⌋₊, ((e N).re * Jc p Fn k l N + (e N).im * Js p Fn k l N) := by
  unfold GentryNu
  have hic := fun N => integrable_Jtrig hF k l N Real.continuous_cos Real.abs_cos_le_one
  have his := fun N => integrable_Jtrig hF k l N Real.continuous_sin Real.abs_sin_le_one
  rw [show (fun τ => Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l) * Pc p.X e τ)
      = fun τ => ∑ N ∈ Finset.Ioc 0 ⌊p.X⌋₊,
          ((e N).re * (Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l) * (Real.cos (τ * Real.log N) / (Real.pi * Real.sqrt N)))
            + (e N).im * (Fn.phiHat (τ - p.tau k) * Fn.phiHat (τ - p.tau l) * (Real.sin (τ * Real.log N) / (Real.pi * Real.sqrt N)))) by
        funext τ; unfold Pc; rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by field_simp,
    MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun N _ => ?_
    rw [integral_add ((hic N).const_mul _) ((his N).const_mul _), integral_const_mul, integral_const_mul]; rfl
  · exact fun N _ => ((hic N).const_mul _).add ((his N).const_mul _)

/-- **series transfer**: an entrywise expansion of the coefficients transfers to Q_{kl}. -/
theorem hasSum_gentryNu_Pc (hF : LocalHypsCore cϱ p Fn) {g : ℕ → ℂ} {e : ℕ → ℕ → ℂ} {δ : ℝ}
    (k l : ℤ)
    (h : ∀ N ∈ Finset.Ioc 0 ⌊p.X⌋₊, HasSum (fun r : ℕ => e (r + 1) N * (δ : ℂ) ^ (r + 1)) (g N)) :
    HasSum (fun r : ℕ => δ ^ (r + 1) * GentryNu (Pc p.X (e (r + 1))) p Fn k l)
      (GentryNu (Pc p.X g) p Fn k l) := by
  rw [gentryNu_Pc_eq_sum hF]
  have hN : ∀ N ∈ Finset.Ioc 0 ⌊p.X⌋₊, HasSum
      (fun r : ℕ => (e (r + 1) N * (δ : ℂ) ^ (r + 1)).re * Jc p Fn k l N
        + (e (r + 1) N * (δ : ℂ) ^ (r + 1)).im * Js p Fn k l N)
      ((g N).re * Jc p Fn k l N + (g N).im * Js p Fn k l N) := fun N hN =>
    ((Complex.reCLM.hasSum (h N hN)).mul_right (Jc p Fn k l N)).add
      ((Complex.imCLM.hasSum (h N hN)).mul_right (Js p Fn k l N))
  convert hasSum_sum hN using 1
  funext r; rw [gentryNu_Pc_eq_sum hF, Finset.mul_sum]
  exact Finset.sum_congr rfl fun N _ => by
    rw [← Complex.ofReal_pow, Complex.re_mul_ofReal, Complex.im_mul_ofReal]; ring

/-! ### B. The Dirichlet kernel for every K, and Abel summation with complex summands -/

/-- `A_φ(y) · ‖Σ_{k<K} e^{−iτ_k y}‖ ≤ L² / (2 log 2)` for every `K`. -/
lemma Aphi_mul_norm_tauKernel_le' (hF : LocalHypsCoreW cϱ p Fn) {y : ℝ} (hy : Real.log 2 ≤ y)
    (K : ℕ) :
    Fn.Aphi y * ‖∑ k ∈ Finset.range K, Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I)‖
      ≤ p.L ^ 2 / (2 * Real.log 2) :=
  PrimeSide.Aphi_mul_norm_tauKernel_le_of hF hy K

/-- Abel summation with monotone bounded real weights and vector summands:
‖Σ_{k<d} w_k • q_k‖ ≤ 2WB when every ‖Σ_{k<K} q_k‖ ≤ B (K ≤ d). -/
theorem norm_sum_smul_le_of_monotone {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (w : ℕ → ℝ) (q : ℕ → E) {W B : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hwW : ∀ k, w k ≤ W) (hmono : Monotone w)
    (hq : ∀ K ≤ d, ‖∑ k ∈ Finset.range K, q k‖ ≤ B) :
    ‖∑ k ∈ Finset.range d, w k • q k‖ ≤ 2 * W * B := by
  have hB0 : 0 ≤ B := by simpa using hq 0 (Nat.zero_le _)
  have hW0 : 0 ≤ W := (hw0 0).trans (hwW 0)
  rw [Finset.sum_range_by_parts w q d]
  have h1 : ‖w (d - 1) • ∑ k ∈ Finset.range d, q k‖ ≤ W * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
    exact mul_le_mul (hwW _) (hq d le_rfl) (norm_nonneg _) hW0
  have h2 : ‖∑ i ∈ Finset.range (d - 1), (w (i + 1) - w i) • ∑ k ∈ Finset.range (i + 1), q k‖ ≤ W * B := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun i => (w (i + 1) - w i) * B) fun i hi => ?_).trans ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hmono (Nat.le_succ i)))]
      exact mul_le_mul_of_nonneg_left (hq _ (by have := Finset.mem_range.1 hi; omega))
        (sub_nonneg.2 (hmono (Nat.le_succ i)))
    · rw [← Finset.sum_mul, Finset.sum_range_sub]
      exact mul_le_mul_of_nonneg_right (by linarith [hw0 0, hwW (d - 1)]) hB0
  exact (norm_sub_le _ _).trans (by linarith)

/-- the per-frequency oscillating sum of [XF′ Lemma 6.1]'s trace part, with monotone weights
0 ≤ w_k ≤ W:  |Σ_{k<d} w_k A_φ(y)(a cos(τ_k y) + b sin(τ_k y))| ≤ ‖a + bi‖ · 2W · L²/(2 log 2)
for y ≥ log 2  (a cos + b sin = Re((a+bi)e^{−iτy})). -/
theorem abs_weighted_diag_sum_le (hF : LocalHypsCoreW cϱ p Fn) {y : ℝ} (hy : Real.log 2 ≤ y)
    (d : ℕ) (w : ℕ → ℝ) {W : ℝ} (hw0 : ∀ k, 0 ≤ w k) (hwW : ∀ k, w k ≤ W) (hmono : Monotone w)
    (z : ℂ) :
    |∑ k ∈ Finset.range d, w k * (Fn.Aphi y *
        (z.re * Real.cos (p.tau k * y) + z.im * Real.sin (p.tau k * y)))|
      ≤ ‖z‖ * (2 * W * (p.L ^ 2 / (2 * Real.log 2))) := by
  set q : ℕ → ℂ := fun k => (Fn.Aphi y : ℂ) * Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I)
  have habel := norm_sum_smul_le_of_monotone d w q hw0 hwW hmono fun K _ => by
    rw [show ∑ k ∈ Finset.range K, q k = (Fn.Aphi y : ℂ) * ∑ k ∈ Finset.range K,
        Complex.exp ((-(p.tau k * y) : ℝ) * Complex.I) by rw [Finset.mul_sum],
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hF.Aphi_nonneg y)]
    exact Aphi_mul_norm_tauKernel_le' hF hy K
  rw [show ∑ k ∈ Finset.range d, w k * (Fn.Aphi y *
        (z.re * Real.cos (p.tau k * y) + z.im * Real.sin (p.tau k * y)))
      = (z * ∑ k ∈ Finset.range d, w k • q k).re by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [q]; simp only [Complex.real_smul]; rw [Complex.exp_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.neg_re, Complex.neg_im]; ring]
  exact ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)).trans
    (mul_le_mul_of_nonneg_left habel (norm_nonneg _))

/-! ### C. The fixed-T conclusions -/

lemma hasSum_geom_succ {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun r : ℕ => x ^ (r + 1)) (x * (1 - x)⁻¹) := by
  have := (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
  simpa [pow_succ'] using this

lemma mul_inv_one_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : x * (1 - x)⁻¹ ≤ 2 * x := by
  rw [mul_comm]
  gcongr
  rw [inv_le_comm₀ (by linarith) two_pos]; linarith

/-- geometric partial sums: Σ_{r<R} x^{r+1} ≤ 2x for 0 ≤ x ≤ 1/2. -/
lemma geom_partial_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (R : ℕ) :
    ∑ r ∈ Finset.range R, x ^ (r + 1) ≤ 2 * x := by
  have hs := hasSum_geom_succ hx0 (by linarith)
  exact (hs.summable.sum_le_tsum _ fun r _ => by positivity).trans
    (hs.tsum_eq.le.trans (mul_inv_one_sub_le hx0 hx))

/-- cast helper: frobSq of a real d×d matrix indexed through Fin d → ℕ, as a double range sum. -/
lemma frobSq_ofReal_fin (d : ℕ) (M : ℕ → ℕ → ℝ) :
    frobSq (fun (k l : Fin d) => ((M k l : ℝ) : ℂ)) = ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, M k l ^ 2 := by
  erw [Assembly.frobSq_eq_sum_norm_sq]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc ∑ k : Fin d, ∑ l : Fin d, M k l ^ 2 = ∑ k : Fin d, ∑ l ∈ Finset.range d, M k l ^ 2 :=
        Finset.sum_congr rfl fun k _ => Fin.sum_univ_eq_sum_range (fun l => M k l ^ 2) d
    _ = ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d, M k l ^ 2 :=
        Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range d, M k l ^ 2) d

/-- **[XF′ Lemma 6.1], Frobenius part, at fixed T.**  If every entry's coefficient sequence expands as
g^{kl}_N = Σ_{r≥1} e_r(N) δ_{kl}^r with 0 ≤ δ_{kl} ≤ 1/2, and Σ_{kl} Q_{kl}(e_r)² ≤ K₁ρ^{2r} + K₀ (ρ ≤ 1),
then Σ_{kl} Q_{kl}(g^{kl})² ≤ 2(K₁ρ² + K₀). -/
theorem dependence_frob (hF : LocalHypsCore cϱ p Fn) {e : ℕ → ℕ → ℂ} {g : ℕ → ℕ → ℕ → ℂ}
    {δm : ℕ → ℕ → ℝ} (hδ0 : ∀ k l, 0 ≤ δm k l) (hδ1 : ∀ k l, δm k l ≤ 1 / 2)
    (hexp : ∀ k, k < p.d → ∀ l, l < p.d → ∀ N ∈ Finset.Ioc 0 ⌊p.X⌋₊,
      HasSum (fun r : ℕ => e (r + 1) N * (δm k l : ℂ) ^ (r + 1)) (g k l N))
    {K₁ K₀ ρ : ℝ} (hK₁ : 0 ≤ K₁) (hK₀ : 0 ≤ K₀) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hQ : ∀ r : ℕ, 1 ≤ r → (∑ k ∈ Finset.range p.d, ∑ l ∈ Finset.range p.d,
      GentryNu (Pc p.X (e r)) p Fn k l ^ 2) ≤ K₁ * ρ ^ (2 * r) + K₀) :
    (∑ k ∈ Finset.range p.d, ∑ l ∈ Finset.range p.d, GentryNu (Pc p.X (g k l)) p Fn k l ^ 2)
      ≤ 2 * (K₁ * ρ ^ 2 + K₀) := by
  set d := p.d
  set D : Matrix (Fin d) (Fin d) ℂ := fun k l => ((GentryNu (Pc p.X (g k l)) p Fn k l : ℝ) : ℂ)
  set Q : ℕ → Matrix (Fin d) (Fin d) ℂ := fun r k l => ((GentryNu (Pc p.X (e r)) p Fn k l : ℝ) : ℂ)
  set S : ℕ → Matrix (Fin d) (Fin d) ℂ := fun r k l => ((δm k l ^ (r + 1) : ℝ) : ℂ) * Q (r + 1) k l
  set s : ℕ → ℝ := fun r => (1 / 2) ^ (r + 1) * (Real.sqrt K₁ * ρ ^ (r + 1) + Real.sqrt K₀)
  have hS : ∀ r, frobSq (S r) ≤ s r ^ 2 := fun r => by
    have h1 : frobSq (S r) ≤ ((1 / 2 : ℝ) ^ (r + 1)) ^ 2 * frobSq (Q (r + 1)) :=
      frobSq_hadamard_le (fun (k l : Fin d) => δm k l ^ (r + 1)) (Q (r + 1)) fun k l => by
        rw [abs_of_nonneg (pow_nonneg (hδ0 _ _) _)]; exact pow_le_pow_left₀ (hδ0 _ _) (hδ1 _ _) _
    have h2 : frobSq (Q (r + 1)) ≤ K₁ * ρ ^ (2 * (r + 1)) + K₀ :=
      (show frobSq (Q (r + 1)) = _ from
        frobSq_ofReal_fin d (fun k l => GentryNu (Pc p.X (e (r + 1))) p Fn k l)).trans_le (hQ (r + 1) (by omega))
    have h3 : K₁ * ρ ^ (2 * (r + 1)) + K₀ ≤ (Real.sqrt K₁ * ρ ^ (r + 1) + Real.sqrt K₀) ^ 2 := by
      have e1 : (Real.sqrt K₁ * ρ ^ (r + 1)) ^ 2 = K₁ * ρ ^ (2 * (r + 1)) := by
        rw [mul_pow, Real.sq_sqrt hK₁, ← pow_mul, mul_comm (r + 1) 2]
      nlinarith [Real.sq_sqrt hK₀, mul_nonneg (mul_nonneg (Real.sqrt_nonneg K₁) (pow_nonneg hρ0 (r + 1))) (Real.sqrt_nonneg K₀)]
    exact (h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (sq_nonneg _))).trans_eq (by dsimp [s]; ring)
  have hB : ∀ R, ∑ r ∈ Finset.range R, s r ≤ Real.sqrt K₁ * ρ + Real.sqrt K₀ := fun R => by
    have h1 : ∀ r, s r ≤ (Real.sqrt K₁ * ρ + Real.sqrt K₀) * (1 / 2 : ℝ) ^ (r + 1) := fun r => by
      dsimp [s]
      have : ρ ^ (r + 1) ≤ ρ := (pow_succ' ρ r).trans_le ((mul_le_mul_of_nonneg_left (pow_le_one₀ hρ0 hρ1) hρ0).trans_eq (mul_one _))
      nlinarith [show Real.sqrt K₁ * ρ ^ (r + 1) + Real.sqrt K₀ ≤ Real.sqrt K₁ * ρ + Real.sqrt K₀ by gcongr,
        show (0:ℝ) ≤ (1 / 2 : ℝ) ^ (r + 1) by positivity]
    exact ((Finset.sum_le_sum fun r _ => h1 r).trans_eq (Finset.mul_sum _ _ _).symm).trans <|
      (mul_le_mul_of_nonneg_left (geom_partial_le (by norm_num) le_rfl R) (by positivity)).trans_eq (by ring)
  have hfin := frobSq_le_of_tendsto_partialSums D S s (fun _ => by dsimp [s]; positivity) hS hB fun i j => by
    have h2 := (Complex.ofRealCLM.hasSum (hasSum_gentryNu_Pc hF (i : ℤ) (j : ℤ) (hexp i i.isLt j j.isLt))).tendsto_sum_nat
    simp only [Complex.ofRealCLM_apply, Complex.ofReal_mul] at h2; convert h2 using 1
  rw [show frobSq D = _ from frobSq_ofReal_fin d (fun k l => GentryNu (Pc p.X (g k l)) p Fn k l)] at hfin
  refine hfin.trans ?_
  have e1 : (Real.sqrt K₁ * ρ) ^ 2 = K₁ * ρ ^ 2 := by rw [mul_pow, Real.sq_sqrt hK₁]
  nlinarith [Real.sq_sqrt hK₀, sq_nonneg (Real.sqrt K₁ * ρ - Real.sqrt K₀)]

/-- translation: the diagonal entry as ∫ φ̂(s)² P_c(τ_k + s) ds. -/
lemma gentryNu_Pc_diag (c : ℕ → ℂ) (k : ℤ) :
    GentryNu (Pc p.X c) p Fn k k = ∫ s, Fn.phiHat s ^ 2 * Pc p.X c (p.tau k + s) := by
  unfold GentryNu; rw [← integral_add_right_eq_self _ (p.tau k)]
  congr 1; funext s; rw [add_sub_cancel_right, add_comm s (p.tau k)]; ring

/-- **[XF′ Lemma 6.1], trace part, at fixed T.**  With the diagonal expansion g^{k}_N = Σ_{r≥1} e_r(N) δ_k^r
(0 ≤ δ_k ≤ 1/2, δ_k monotone in k), e_r(1) = 0 and S₁(e_r) ≤ σρ^r (ρ ≤ 1):
|Σ_{k<d} Q_{kk}(g^k)| ≤ (2/log 2)·L²·σ·ρ  (Abel in k against the Dirichlet kernel). -/
theorem dependence_trace (hF : LocalHypsCore cϱ p Fn) {e : ℕ → ℕ → ℂ} (he1 : ∀ r, e r 1 = 0)
    {g : ℕ → ℕ → ℂ} {δv : ℕ → ℝ} (hδ0 : ∀ k, 0 ≤ δv k) (hδ1 : ∀ k, δv k ≤ 1 / 2)
    (hmono : Monotone δv)
    (hexp : ∀ k, k < p.d → ∀ N ∈ Finset.Ioc 0 ⌊p.X⌋₊,
      HasSum (fun r : ℕ => e (r + 1) N * (δv k : ℂ) ^ (r + 1)) (g k N))
    {σ ρ : ℝ} (hσ : 0 ≤ σ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hS1 : ∀ r : ℕ, 1 ≤ r → S1 (e r) p.X ≤ σ * ρ ^ r) :
    |∑ k ∈ Finset.range p.d, GentryNu (Pc p.X (g k)) p Fn k k|
      ≤ 2 / Real.log 2 * p.L ^ 2 * σ * ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set Tm : ℕ → ℝ := fun r => ∑ k ∈ Finset.range p.d, δv k ^ (r + 1) * GentryNu (Pc p.X (e (r + 1))) p Fn k k
  have hT : HasSum Tm (∑ k ∈ Finset.range p.d, GentryNu (Pc p.X (g k)) p Fn k k) :=
    hasSum_sum fun k hk => hasSum_gentryNu_Pc hF k k (hexp k (Finset.mem_range.1 hk))
  set Kc : ℝ := 2 * p.L ^ 2 / Real.log 2 * σ; have hKc0 : 0 ≤ Kc := by positivity
  set u : ℕ → ℝ := fun r => Kc * ((ρ / 2) ^ (r + 1))
  have hTu : ∀ r, |Tm r| ≤ u r := fun r => by
    set c := e (r + 1); set w : ℕ → ℝ := fun k => δv k ^ (r + 1)
    have eT : Tm r = 2 * ∑ N ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Real.sqrt N)⁻¹ *
        ∑ k ∈ Finset.range p.d, w k * (Fn.Aphi (Real.log N) *
          ((c N).re * Real.cos (p.tau k * Real.log N) + (c N).im * Real.sin (p.tau k * Real.log N))) := by
      have hdiag : ∀ k : ℕ, GentryNu (Pc p.X (e (r + 1))) p Fn k k = _ := fun k =>
        (gentryNu_Pc_diag (e (r + 1)) k).trans (Pc_part_eq hF.toCoreW c (p.tau k))
      dsimp only [Tm]; simp only [hdiag, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by dsimp only [w, c]; ring
    have hN : ∀ N ∈ Finset.Ioc 0 ⌊p.X⌋₊,
        |∑ k ∈ Finset.range p.d, w k * (Fn.Aphi (Real.log N) *
          ((c N).re * Real.cos (p.tau k * Real.log N) + (c N).im * Real.sin (p.tau k * Real.log N)))|
          ≤ ‖c N‖ * (2 * (1 / 2 : ℝ) ^ (r + 1) * (p.L ^ 2 / (2 * Real.log 2))) := fun N hNmem => by
      rcases Nat.lt_or_ge N 2 with hN2 | hN2
      · have hN1 : N = 1 := by have := (Finset.mem_Ioc.1 hNmem).1; omega
        subst hN1; simp [c, he1]
      · exact abs_weighted_diag_sum_le hF.toCoreW (Real.log_le_log two_pos (by exact_mod_cast hN2)) p.d w
          (fun k => pow_nonneg (hδ0 k) _) (fun k => pow_le_pow_left₀ (hδ0 k) (hδ1 k) _)
          (fun a b hab => pow_le_pow_left₀ (hδ0 a) (hmono hab) _) (c N)
    rw [eT, abs_mul, abs_two]
    calc 2 * |∑ N ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Real.sqrt N)⁻¹ *
          ∑ k ∈ Finset.range p.d, w k * (Fn.Aphi (Real.log N) *
            ((c N).re * Real.cos (p.tau k * Real.log N) + (c N).im * Real.sin (p.tau k * Real.log N)))|
        ≤ 2 * ∑ N ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Real.sqrt N)⁻¹ *
            (‖c N‖ * (2 * (1 / 2 : ℝ) ^ (r + 1) * (p.L ^ 2 / (2 * Real.log 2)))) := by
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun N hNm => ?_)
          rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Real.sqrt N)⁻¹)]
          exact mul_le_mul_of_nonneg_left (hN N hNm) (by positivity)
      _ = (2 * p.L ^ 2 / Real.log 2) * (1 / 2 : ℝ) ^ (r + 1) * S1 c p.X := by
          rw [S1, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring
      _ ≤ (2 * p.L ^ 2 / Real.log 2) * (1 / 2 : ℝ) ^ (r + 1) * (σ * ρ ^ (r + 1)) := by
          gcongr; exact hS1 (r + 1) (by omega)
      _ = u r := by dsimp only [u, Kc]; rw [show ρ / 2 = (1 / 2) * ρ by ring, mul_pow]; ring
  have hu_has : HasSum u (Kc * ((ρ / 2) * (1 - ρ / 2)⁻¹)) :=
    (hasSum_geom_succ (by positivity) (by linarith)).mul_left Kc
  have hsT : Summable (fun r => ‖Tm r‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => by rw [Real.norm_eq_abs]; exact hTu r) hu_has.summable
  rw [← hT.tsum_eq]
  exact (((Real.norm_eq_abs _).symm.trans_le (norm_tsum_le_tsum_norm hsT)).trans
    ((Summable.tsum_le_tsum (fun r => by rw [Real.norm_eq_abs]; exact hTu r) hsT hu_has.summable).trans_eq
      hu_has.tsum_eq)).trans <|
    (mul_le_mul_of_nonneg_left (mul_inv_one_sub_le (by positivity) (by linarith)) hKc0).trans_eq
      (by dsimp [Kc]; field_simp)

end Transfer
end XiPrime
end Zeta23
