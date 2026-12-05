/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/TestWeight.lean — TEST-WEIGHT ESTIMATES for the ξ′ explicit formula.

Canonical text: [XF′] §3 (Lemma 3.1) and §4 (Thm 4.2 proof (b),(c)).
Consumer: EntryError.lean (the entry error 𝓔_{kl} of (EF4)).

WHAT IS HERE.  For a height family `Pf : ℝ → Params` with `hPf : FamilyHyps Pf` (ExplicitFormula.lean §7)
put P := Pf T, φ := P.phi T, L := P.L T, X := P.X T = e^L, τ_k := P.tau T k, and the Weil test function
    kfun P T k l := Zeta23.EF.weilTest (P.fk T k) (P.fk T l)      (k l : ℤ),
so that  paperFT (kfun P T k l) z = φ̂(z − τ_k) · φ̂(z − τ_l)  for ALL complex z (paperFT_kfun; this is
[XF′ Lemma 3.1] "Φ(s) = φ̂(t−ic−τ_k) φ̂(t−ic−τ_l)"), and H := Zeta23.WeilEF.Hfn (kfun …) is the weight of
the zero-side summand.  We prove, with constants depending only on hPf (never on T, k, l, t):
 (W5) the Cauchy-convolution lemma  ∫ dt/((1+(t−a)²)(1+(t−b)²)) ≤ 32π/(4+(a−b)²), its integrability, and
      the far-region bound  ∫_{|t−a| ≥ R} (same) ≤ π/R²;
 (W0) kfun ∈ C_c², tsupport ⊆ [−L, L] (also for u ↦ kfun(−u)); 0 < L, 1 ≤ L eventually;
 (W1) ‖H(5/4+it)‖ ≤ C X^{3/4} L² / ((1+(t−τ_k)²)(1+(t−τ_l)²));
 (W2) (|t−τ_k|+|t−τ_l|) ‖H(5/4+it)‖ ≤ C X^{3/4} L / ((1+(t−τ_k)²)(1+(t−τ_l)²))   (uses φ′, φ‴);
 (W3) the same two for the mirrored weight u ↦ kfun(−u), with τ ↦ −τ;
 (W4) on ℝ: paperFT kfun τ = φ̂_ℝ(τ−τ_k) φ̂_ℝ(τ−τ_l) (real), integrable, ∫‖·‖ ≤ C L²/(1+(τ_k−τ_l)²);
 (W6) ∫‖H‖ and ∫(1+|t−τ⋆|)‖H‖ ≤ C X^{3/4} L²/(1+(τ_k−τ_l)²), and the far-region bound
      ∫_{|t−τ⋆| ≥ 3τ⋆/4} ‖H‖ ≤ C X^{3/4} L²/T² when T ≤ τ_k, τ_l ≤ 2T (true for 0 ≤ k,l < d: tau_mem_Icc);
      same for the mirrored weight around −τ⋆.
ORGANISATION.  §A generic real analysis (W5).  §B paperFT helpers.  §C `WindowAt P T C`: the window
facts FamilyHyps gives at ONE good height (plus 1 ≤ L, 1 ≤ T), and `FamilyHyps.windowAt : ∃ C T₁, …`.
§D–§H: every estimate at a fixed height under `WindowAt`, with an EXPLICIT constant (a polynomial in C)
— these are the uniform statements; §I re-packages each in the "∃ C T₁, ∀ T ≥ T₁, ∀ k l" form.
A consumer needing ONE (C, T₁) for several items should use §C + the §D–§H lemmas directly.
The line is Re s = 5/4, written `(5/4 : ℂ) + t * I`.
-/
import Zeta23.XiPrime.ExplicitFormula
import Zeta23.Taper.Strip
import Zeta23.Hypotheses.GzGp

open scoped BigOperators ComplexConjugate
open Complex MeasureTheory Set Filter Topology

noncomputable section

-- as in Zeta23/ExplicitFormula.lean and ~40 other files of the tree: lets `rw` match `deriv`/`∫` terms whose
-- (defeq) instance arguments were synthesized along different paths in different files.
set_option backward.isDefEq.respectTransparency false

namespace Zeta23
namespace XiPrime

open Zeta23.WeilEF (Hfn)

namespace TestWeight

/-! ## §A. Generic real analysis: the Cauchy convolution lemma (W5) -/

/-! ## §B. paperFT helpers -/

/-- [eq:hfbound], first order: supp f ⊆ [−Λ, Λ], f ∈ C_c¹ ⇒ ‖h_f(z)‖·‖z‖ ≤ e^{|Im z|Λ}‖f′‖₁.
(Same statement and proof as Zeta23.Taper.norm_paperFT_mul_le.) -/
theorem norm_paperFT_mul_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv f u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp1 : ∀ u, deriv f u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f := support_deriv_subset (Function.mem_support.mpr hu)
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv
  have := norm_paperFT_le hint hsupp1 z
  rw [paperFT_deriv hf hcs, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    mul_comm] at this
  exact this

/-- [eq:hfbound], third order: f ∈ C_c³ ⇒ ‖h_f(z)‖·‖z‖³ ≤ e^{|Im z|Λ}‖f‴‖₁ (three integrations by parts). -/
theorem norm_paperFT_mul_cube_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 3 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ^ 3 ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv (deriv (deriv f)) u‖ := by
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp1 : ∀ u, deriv f u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f := support_deriv_subset (Function.mem_support.mpr hu)
    exact abs_le.mpr (hts this)
  have h1 : ContDiff ℝ 2 (deriv f) := hf.deriv'
  have := norm_paperFT_mul_sq_le h1 hsupp1 z
  rw [paperFT_deriv (hf.of_le (by norm_num)) hcs, norm_mul, norm_neg, norm_mul, Complex.norm_I,
    one_mul] at this
  calc ‖paperFT f z‖ * ‖z‖ ^ 3 = ‖z‖ * ‖paperFT f z‖ * ‖z‖ ^ 2 := by ring
    _ ≤ _ := this

/-- paperFT of u ↦ k(−u) is paperFT k reflected. -/
theorem paperFT_comp_neg (k : ℝ → ℂ) (z : ℂ) : paperFT (fun u => k (-u)) z = paperFT k (-z) := by
  rw [paperFT_def, paperFT_def]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
    (integral_neg_eq_self (fun v : ℝ => k v * cexp (I * (-z) * v)) volume)
  show k (-u) * cexp (I * z * u) = k (-u) * cexp (I * (-z) * ((-u : ℝ) : ℂ))
  push_cast
  ring_nf

/-- H(5/4 + it) = h_k(t − 3i/4). -/
theorem Hfn_five_four (k : ℝ → ℂ) (t : ℝ) :
    Hfn k ((5 / 4 : ℂ) + t * I) = paperFT k ((t : ℂ) - 3 / 4 * I) := by
  unfold Hfn
  congr 1
  rw [div_eq_iff Complex.I_ne_zero]
  linear_combination (3 / 4 : ℂ) * Complex.I_sq

/-- the mirrored weight on the line: H_{k∘neg}(5/4 + it) = h_k(−t + 3i/4). -/
theorem Hfn_five_four_neg (k : ℝ → ℂ) (t : ℝ) :
    Hfn (fun u => k (-u)) ((5 / 4 : ℂ) + t * I) = paperFT k (-(t : ℂ) + 3 / 4 * I) := by
  rw [Hfn_five_four, paperFT_comp_neg]
  congr 1
  ring

theorem line_re (x : ℝ) : ((x : ℂ) - 3 / 4 * I).re = x := by simp
theorem line_im (x : ℝ) : |((x : ℂ) - 3 / 4 * I).im| = 3 / 4 := by norm_num [Complex.sub_im]
theorem mline_re (x : ℝ) : (-(x : ℂ) + 3 / 4 * I).re = -x := by simp
theorem mline_im (x : ℝ) : |(-(x : ℂ) + 3 / 4 * I).im| = 3 / 4 := by norm_num [Complex.add_im]

/-! ## §C. The window at one good height -/

/-- What `FamilyHyps` gives at ONE height T ≥ T₁ (plus 1 ≤ L, 1 ≤ T), with a single constant C ≥ 1
bounding ‖φ′‖₁, ‖φ″‖₁, ‖φ‴‖₁.  Every estimate of §§D–H is proved under this hypothesis with an explicit
constant; `FamilyHyps.windowAt` produces it eventually in T. -/
structure WindowAt (P : Params) (T : ℝ) (C : ℝ) : Prop where
  one_le_T : 1 ≤ T
  one_le_L : 1 ≤ P.L T
  one_le_C : 1 ≤ C
  contDiff : ContDiff ℝ 3 (P.phi T)
  tsupport_subset : tsupport (P.phi T) ⊆ Icc (-(P.L T / 2)) (P.L T / 2)
  abs_le_one : ∀ u, |P.phi T u| ≤ 1
  deriv_le : ∫ u, |deriv (P.phi T) u| ≤ C
  deriv2_le : ∫ u, |deriv (deriv (P.phi T)) u| ≤ C
  deriv3_le : ∫ u, |deriv (deriv (deriv (P.phi T))) u| ≤ C

/-- `FamilyHyps` ⇒ the window facts hold at every large height, with one constant. -/
theorem _root_.Zeta23.XiPrime.FamilyHyps.windowAt {Pf : ℝ → Params} (hPf : FamilyHyps Pf) :
    ∃ C T₁ : ℝ, 1 ≤ C ∧ ∀ T : ℝ, T₁ ≤ T → WindowAt (Pf T) T C := by
  obtain ⟨lam, hlam0, _, hlam⟩ := hPf.lam_const
  obtain ⟨C, T₀, hW⟩ := hPf.window
  refine ⟨max C 1, max T₀ (max 1 (2 * Real.pi * Real.exp (1 / lam))), le_max_right _ _,
    fun T hT => ?_⟩
  have hT₀ : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTe : 2 * Real.pi * Real.exp (1 / lam) ≤ T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  obtain ⟨hcd, hsupp, -, habs, hder⟩ := hW T hT₀
  have hL : 1 ≤ (Pf T).L T := by
    have h2π : 0 < 2 * Real.pi := by positivity
    have hlog : 1 / lam ≤ Real.log (T / (2 * Real.pi)) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ h2π]
      calc Real.exp (1 / lam) * (2 * Real.pi) = 2 * Real.pi * Real.exp (1 / lam) := mul_comm _ _
        _ ≤ T := hTe
    show 1 ≤ (Pf T).lam * l T
    rw [hlam T, l]
    calc (1 : ℝ) = lam * (1 / lam) := by field_simp
      _ ≤ lam * Real.log (T / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hlog hlam0.le
  have hd : ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∫ u, |iteratedDeriv j ((Pf T).phi T) u| ≤ max C 1 :=
    fun j h1 h3 => ((hder j h1 h3).2).trans (le_max_left _ _)
  refine ⟨hT1, hL, le_max_right _ _, hcd, hsupp, habs, ?_, ?_, ?_⟩
  · simpa only [iteratedDeriv_one] using hd 1 le_rfl (by norm_num)
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd 2 (by norm_num) (by norm_num)
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hd 3 (by norm_num) le_rfl

namespace WindowAt

variable {P : Params} {T C : ℝ}

theorem L_pos (h : WindowAt P T C) : 0 < P.L T := lt_of_lt_of_le one_pos h.one_le_L
theorem T_pos (h : WindowAt P T C) : 0 < T := lt_of_lt_of_le one_pos h.one_le_T
theorem C_nonneg (h : WindowAt P T C) : 0 ≤ C := le_trans zero_le_one h.one_le_C
theorem X_pos (_h : WindowAt P T C) : 0 < P.X T := Real.exp_pos _

/-! ### §D. φ as a complex function, and the two per-factor bounds -/

theorem phiC_contDiff (h : WindowAt P T C) : ContDiff ℝ 3 (fun u => (P.phi T u : ℂ)) :=
  ofRealCLM.contDiff.comp h.contDiff

theorem phiC_supp (h : WindowAt P T C) : ∀ u, (P.phi T u : ℂ) ≠ 0 → |u| ≤ P.L T / 2 := by
  intro u hu
  have hu' : P.phi T u ≠ 0 := fun h0 => hu (by rw [h0, Complex.ofReal_zero])
  exact abs_le.mpr (h.tsupport_subset (subset_tsupport _ (Function.mem_support.mpr hu')))

theorem phiC_hasCompactSupport (h : WindowAt P T C) : HasCompactSupport (fun u => (P.phi T u : ℂ)) :=
  hasCompactSupport_of_support_subset_abs h.phiC_supp

theorem phiC_integrable (h : WindowAt P T C) : Integrable (fun u => (P.phi T u : ℂ)) :=
  h.phiC_contDiff.continuous.integrable_of_hasCompactSupport h.phiC_hasCompactSupport

theorem norm_phiC_le_indicator (h : WindowAt P T C) (u : ℝ) :
    ‖(P.phi T u : ℂ)‖ ≤ (Icc (-(P.L T / 2)) (P.L T / 2)).indicator (fun _ => (1 : ℝ)) u := by
  by_cases hu : u ∈ Icc (-(P.L T / 2)) (P.L T / 2)
  · rw [indicator_of_mem hu, Complex.norm_real, Real.norm_eq_abs]
    exact h.abs_le_one u
  · have h0 : (P.phi T u : ℂ) = 0 := by
      by_contra hne
      exact hu (abs_le.mp (h.phiC_supp u hne))
    rw [indicator_of_notMem hu, h0, norm_zero]

/-- ‖φ‖₁ ≤ L (|φ| ≤ 1 on its support [−L/2, L/2]). -/
theorem integral_norm_phiC_le (h : WindowAt P T C) : ∫ u, ‖(P.phi T u : ℂ)‖ ≤ P.L T := by
  have hL := h.L_pos
  have hint : Integrable ((Icc (-(P.L T / 2)) (P.L T / 2)).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (continuous_const.continuousOn.integrableOn_compact isCompact_Icc)
  calc ∫ u, ‖(P.phi T u : ℂ)‖
      ≤ ∫ u, (Icc (-(P.L T / 2)) (P.L T / 2)).indicator (fun _ => (1 : ℝ)) u :=
        integral_mono_of_nonneg (Eventually.of_forall fun u => norm_nonneg _) hint
          (Eventually.of_forall h.norm_phiC_le_indicator)
    _ = P.L T := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul, mul_one]
        ring

theorem deriv_phiC (h : WindowAt P T C) :
    deriv (fun u => (P.phi T u : ℂ)) = fun u => ((deriv (P.phi T) u : ℝ) : ℂ) :=
  Taper.deriv_ofReal_comp (h.contDiff.differentiable (by norm_num))

theorem deriv2_phiC (h : WindowAt P T C) :
    deriv (deriv (fun u => (P.phi T u : ℂ))) = fun u => ((deriv (deriv (P.phi T)) u : ℝ) : ℂ) := by
  rw [h.deriv_phiC]
  exact Taper.deriv_ofReal_comp ((h.contDiff.deriv' (n := 2)).differentiable (by norm_num))

theorem deriv3_phiC (h : WindowAt P T C) :
    deriv (deriv (deriv (fun u => (P.phi T u : ℂ))))
      = fun u => ((deriv (deriv (deriv (P.phi T))) u : ℝ) : ℂ) := by
  rw [h.deriv2_phiC]
  exact Taper.deriv_ofReal_comp (((h.contDiff.deriv' (n := 2)).deriv' (n := 1)).differentiable (by norm_num))

theorem integral_norm_deriv_phiC_le (h : WindowAt P T C) :
    ∫ u, ‖deriv (fun u => (P.phi T u : ℂ)) u‖ ≤ C := by
  rw [h.deriv_phiC]; simp only [Complex.norm_real, Real.norm_eq_abs]; exact h.deriv_le

theorem integral_norm_deriv2_phiC_le (h : WindowAt P T C) :
    ∫ u, ‖deriv (deriv (fun u => (P.phi T u : ℂ))) u‖ ≤ C := by
  rw [h.deriv2_phiC]; simp only [Complex.norm_real, Real.norm_eq_abs]; exact h.deriv2_le

theorem integral_norm_deriv3_phiC_le (h : WindowAt P T C) :
    ∫ u, ‖deriv (deriv (deriv (fun u => (P.phi T u : ℂ)))) u‖ ≤ C := by
  rw [h.deriv3_phiC]; simp only [Complex.norm_real, Real.norm_eq_abs]; exact h.deriv3_le

theorem re_sq_le_norm_sq (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm z) 2

/-- **per-factor bound (size)**: ‖φ̂(z)‖ (1 + (Re z)²) ≤ (1+C) e^{|Im z| L/2} L
(zeroth-order [eq:hfbound] with ‖φ‖₁ ≤ L, plus second-order with ‖φ″‖₁ ≤ C and (Re z)² ≤ ‖z‖², L ≥ 1). -/
theorem phiHat_bound (h : WindowAt P T C) (z : ℂ) :
    ‖P.phiHat T z‖ * (1 + z.re ^ 2) ≤ (1 + C) * Real.exp (|z.im| * (P.L T / 2)) * P.L T := by
  have he := Real.exp_pos (|z.im| * (P.L T / 2))
  have hL := h.one_le_L
  have hC := h.C_nonneg
  have h0 : ‖P.phiHat T z‖ ≤ Real.exp (|z.im| * (P.L T / 2)) * P.L T :=
    (norm_paperFT_le h.phiC_integrable h.phiC_supp z).trans
      (mul_le_mul_of_nonneg_left h.integral_norm_phiC_le he.le)
  have h2 : ‖P.phiHat T z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (P.L T / 2)) * C :=
    (norm_paperFT_mul_sq_le (h.phiC_contDiff.of_le (by norm_num)) h.phiC_supp z).trans
      (mul_le_mul_of_nonneg_left h.integral_norm_deriv2_phiC_le he.le)
  have hn : 0 ≤ ‖P.phiHat T z‖ := norm_nonneg _
  calc ‖P.phiHat T z‖ * (1 + z.re ^ 2) = ‖P.phiHat T z‖ + ‖P.phiHat T z‖ * z.re ^ 2 := by ring
    _ ≤ Real.exp (|z.im| * (P.L T / 2)) * P.L T + Real.exp (|z.im| * (P.L T / 2)) * C :=
        add_le_add h0 ((mul_le_mul_of_nonneg_left (re_sq_le_norm_sq z) hn).trans h2)
    _ ≤ (1 + C) * Real.exp (|z.im| * (P.L T / 2)) * P.L T := by
        nlinarith [mul_nonneg (mul_nonneg hC he.le) (sub_nonneg.mpr hL)]

/-- **per-factor bound (first moment)**: ‖z‖ ‖φ̂(z)‖ (1 + (Re z)²) ≤ 2C e^{|Im z| L/2}
(first- and third-order [eq:hfbound]: ‖φ′‖₁, ‖φ‴‖₁ ≤ C). -/
theorem phiHat_moment_bound (h : WindowAt P T C) (z : ℂ) :
    ‖z‖ * ‖P.phiHat T z‖ * (1 + z.re ^ 2) ≤ 2 * C * Real.exp (|z.im| * (P.L T / 2)) := by
  have he := Real.exp_pos (|z.im| * (P.L T / 2))
  have h1 : ‖P.phiHat T z‖ * ‖z‖ ≤ Real.exp (|z.im| * (P.L T / 2)) * C :=
    (norm_paperFT_mul_le (h.phiC_contDiff.of_le (by norm_num)) h.phiC_supp z).trans
      (mul_le_mul_of_nonneg_left h.integral_norm_deriv_phiC_le he.le)
  have h3 : ‖P.phiHat T z‖ * ‖z‖ ^ 3 ≤ Real.exp (|z.im| * (P.L T / 2)) * C :=
    (norm_paperFT_mul_cube_le h.phiC_contDiff h.phiC_supp z).trans
      (mul_le_mul_of_nonneg_left h.integral_norm_deriv3_phiC_le he.le)
  have hre := re_sq_le_norm_sq z
  calc ‖z‖ * ‖P.phiHat T z‖ * (1 + z.re ^ 2)
      = ‖P.phiHat T z‖ * ‖z‖ + ‖P.phiHat T z‖ * ‖z‖ * z.re ^ 2 := by ring
    _ ≤ ‖P.phiHat T z‖ * ‖z‖ + ‖P.phiHat T z‖ * ‖z‖ * ‖z‖ ^ 2 := by gcongr
    _ = ‖P.phiHat T z‖ * ‖z‖ + ‖P.phiHat T z‖ * ‖z‖ ^ 3 := by ring
    _ ≤ Real.exp (|z.im| * (P.L T / 2)) * C + Real.exp (|z.im| * (P.L T / 2)) * C := add_le_add h1 h3
    _ = 2 * C * Real.exp (|z.im| * (P.L T / 2)) := by ring

theorem norm_phiHat_le (h : WindowAt P T C) (z : ℂ) :
    ‖P.phiHat T z‖ ≤ (1 + C) * Real.exp (|z.im| * (P.L T / 2)) * P.L T / (1 + z.re ^ 2) := by
  rw [le_div_iff₀ (by positivity)]; exact h.phiHat_bound z

theorem abs_re_mul_norm_phiHat_le (h : WindowAt P T C) (z : ℂ) :
    |z.re| * ‖P.phiHat T z‖ ≤ 2 * C * Real.exp (|z.im| * (P.L T / 2)) / (1 + z.re ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  calc |z.re| * ‖P.phiHat T z‖ * (1 + z.re ^ 2) ≤ ‖z‖ * ‖P.phiHat T z‖ * (1 + z.re ^ 2) := by
        gcongr; exact Complex.abs_re_le_norm z
    _ ≤ _ := h.phiHat_moment_bound z

/-- X^{3/8} · X^{3/8} = X^{3/4}, X = e^L. -/
theorem exp_mul_exp_eq_X_rpow (P : Params) (T : ℝ) :
    Real.exp (3 / 4 * (P.L T / 2)) * Real.exp (3 / 4 * (P.L T / 2)) = P.X T ^ (3 / 4 : ℝ) := by
  rw [← Real.exp_add, Params.X, ← Real.exp_mul]; congr 1; ring

/-- the factor on the line Im z = −3/4:  ‖φ̂(x − 3i/4)‖ ≤ (1+C) X^{3/8} L/(1+x²). -/
theorem factor_le (h : WindowAt P T C) (x : ℝ) :
    ‖P.phiHat T ((x : ℂ) - 3 / 4 * I)‖ ≤ (1 + C) * Real.exp (3 / 4 * (P.L T / 2)) * P.L T / (1 + x ^ 2) := by
  have := h.norm_phiHat_le ((x : ℂ) - 3 / 4 * I); rwa [line_re, line_im] at this

theorem factor_moment_le (h : WindowAt P T C) (x : ℝ) :
    |x| * ‖P.phiHat T ((x : ℂ) - 3 / 4 * I)‖ ≤ 2 * C * Real.exp (3 / 4 * (P.L T / 2)) / (1 + x ^ 2) := by
  have := h.abs_re_mul_norm_phiHat_le ((x : ℂ) - 3 / 4 * I); rwa [line_re, line_im] at this

/-- the factor on the mirrored line:  ‖φ̂(−x + 3i/4)‖ ≤ (1+C) X^{3/8} L/(1+x²). -/
theorem mfactor_le (h : WindowAt P T C) (x : ℝ) :
    ‖P.phiHat T (-(x : ℂ) + 3 / 4 * I)‖ ≤ (1 + C) * Real.exp (3 / 4 * (P.L T / 2)) * P.L T / (1 + x ^ 2) := by
  have := h.norm_phiHat_le (-(x : ℂ) + 3 / 4 * I); rwa [mline_re, mline_im, neg_sq] at this

theorem mfactor_moment_le (h : WindowAt P T C) (x : ℝ) :
    |x| * ‖P.phiHat T (-(x : ℂ) + 3 / 4 * I)‖ ≤ 2 * C * Real.exp (3 / 4 * (P.L T / 2)) / (1 + x ^ 2) := by
  have := h.abs_re_mul_norm_phiHat_le (-(x : ℂ) + 3 / 4 * I)
  rwa [mline_re, mline_im, neg_sq, abs_neg] at this

end WindowAt

end TestWeight

/-! ## §E. The Weil test function k = f_k ⋆ f̃_l and its transform -/

namespace TestWeight
namespace WindowAt

variable {P : Params} {T C : ℝ}

theorem fk_contDiff (h : WindowAt P T C) (k : ℤ) : ContDiff ℝ 2 (P.fk T k) :=
  GzGp.fk_contDiff P T (h.phiC_contDiff.of_le (by norm_num)) k

theorem fk_tsupport (h : WindowAt P T C) (k : ℤ) :
    tsupport (P.fk T k) ⊆ Icc (-(P.L T / 2)) (P.L T / 2) :=
  GzGp.fk_tsupport P T h.tsupport_subset k

theorem fk_hasCompactSupport (h : WindowAt P T C) (k : ℤ) : HasCompactSupport (P.fk T k) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (h.fk_tsupport k)

theorem fk_continuous (h : WindowAt P T C) (k : ℤ) : Continuous (P.fk T k) :=
  (h.fk_contDiff k).continuous

/-- (W0) k ∈ C². -/
theorem kfun_contDiff (h : WindowAt P T C) (k l : ℤ) : ContDiff ℝ 2 (kfun P T k l) :=
  EF.weilTest_contDiff (h.fk_contDiff k) (h.fk_continuous l) (h.fk_hasCompactSupport k)

/-- (W0) k has compact support. -/
theorem kfun_hasCompactSupport (h : WindowAt P T C) (k l : ℤ) : HasCompactSupport (kfun P T k l) :=
  EF.weilTest_hasCompactSupport (h.fk_hasCompactSupport k) (h.fk_hasCompactSupport l)

/-- (W0) tsupport k ⊆ [−L, L]. -/
theorem kfun_tsupport (h : WindowAt P T C) (k l : ℤ) :
    tsupport (kfun P T k l) ⊆ Icc (-P.L T) (P.L T) :=
  EF.tsupport_weilTest_subset (h.fk_tsupport k) (h.fk_tsupport l)

/-- (W0, mirrored) u ↦ k(−u) ∈ C². -/
theorem kfun_neg_contDiff (h : WindowAt P T C) (k l : ℤ) :
    ContDiff ℝ 2 (fun u => kfun P T k l (-u)) :=
  (h.kfun_contDiff k l).comp contDiff_neg

theorem kfun_neg_hasCompactSupport (h : WindowAt P T C) (k l : ℤ) :
    HasCompactSupport (fun u => kfun P T k l (-u)) :=
  (h.kfun_hasCompactSupport k l).comp_homeomorph (Homeomorph.neg ℝ)

theorem kfun_neg_tsupport (h : WindowAt P T C) (k l : ℤ) :
    tsupport (fun u => kfun P T k l (-u)) ⊆ Icc (-P.L T) (P.L T) := by
  refine closure_minimal ?_ isClosed_Icc
  intro u hu
  have hu' : -u ∈ tsupport (kfun P T k l) :=
    subset_tsupport _ (by simpa [Function.mem_support] using hu)
  have := h.kfun_tsupport k l hu'
  simp only [mem_Icc] at this ⊢
  constructor <;> linarith [this.1, this.2]

/-- **[XF′ Lemma 3.1]**  h_k(z) = φ̂(z − τ_k) · φ̂(z − τ_l)  for all complex z
(h_{f⋆g̃}(z) = h_f(z)·conj h_g(z̄), h_{f_k}(z) = φ̂(z − τ_k), and conj φ̂(z̄) = φ̂(z) as φ is real and even). -/
theorem paperFT_kfun (h : WindowAt P T C) (k l : ℤ) (z : ℂ) :
    paperFT (kfun P T k l) z = P.phiHat T (z - P.tau T k) * P.phiHat T (z - P.tau T l) := by
  unfold kfun
  rw [EF.paperFT_weilTest (h.fk_continuous k) (h.fk_continuous l) (h.fk_hasCompactSupport k)
      (h.fk_hasCompactSupport l),
    GzGp.paperFT_fk, GzGp.paperFT_fk, ← Complex.conj_ofReal (P.tau T l), ← map_sub,
    GzGp.phiHat_conj, Complex.conj_conj, Complex.conj_ofReal]

/-- the weight on the line Re s = 5/4:  H(5/4+it) = φ̂((t−τ_k) − 3i/4) · φ̂((t−τ_l) − 3i/4). -/
theorem Hfn_kfun (h : WindowAt P T C) (k l : ℤ) (t : ℝ) :
    Hfn (kfun P T k l) ((5 / 4 : ℂ) + t * I)
      = P.phiHat T (((t - P.tau T k : ℝ) : ℂ) - 3 / 4 * I)
        * P.phiHat T (((t - P.tau T l : ℝ) : ℂ) - 3 / 4 * I) := by
  rw [Hfn_five_four, h.paperFT_kfun]
  congr 2 <;> (push_cast; ring)

/-- the mirrored weight on the line:  H_{k∘neg}(5/4+it) = φ̂(−(t+τ_k) + 3i/4) · φ̂(−(t+τ_l) + 3i/4). -/
theorem Hfn_kfun_neg (h : WindowAt P T C) (k l : ℤ) (t : ℝ) :
    Hfn (fun u => kfun P T k l (-u)) ((5 / 4 : ℂ) + t * I)
      = P.phiHat T (-((t + P.tau T k : ℝ) : ℂ) + 3 / 4 * I)
        * P.phiHat T (-((t + P.tau T l : ℝ) : ℂ) + 3 / 4 * I) := by
  rw [Hfn_five_four_neg, h.paperFT_kfun]
  congr 2 <;> (push_cast; ring)

/-! ## §F. (W1)–(W3): pointwise bounds on the line Re s = 5/4 -/

private lemma norm_prod_bound (h : WindowAt P T C) {f : ℝ → ℂ} {x y : ℝ}
    (hf : ∀ u, ‖f u‖ ≤ (1 + C) * Real.exp (3 / 4 * (P.L T / 2)) * P.L T / (1 + u ^ 2)) :
    ‖f x * f y‖ ≤ (1 + C) ^ 2 * P.X T ^ (3 / 4 : ℝ) * P.L T ^ 2 /
        ((1 + x ^ 2) * (1 + y ^ 2)) := by
  have hC := h.C_nonneg
  have hL := h.L_pos
  rw [norm_mul]
  calc ‖f x‖ * ‖f y‖
      ≤ ((1 + C) * Real.exp (3 / 4 * (P.L T / 2)) * P.L T / (1 + x ^ 2))
        * ((1 + C) * Real.exp (3 / 4 * (P.L T / 2)) * P.L T / (1 + y ^ 2)) :=
        mul_le_mul (hf x) (hf y) (norm_nonneg _) (by positivity)
    _ = (1 + C) ^ 2 * (Real.exp (3 / 4 * (P.L T / 2)) * Real.exp (3 / 4 * (P.L T / 2))) * P.L T ^ 2 /
          ((1 + x ^ 2) * (1 + y ^ 2)) := by
        rw [div_mul_div_comm]; ring
    _ = _ := by rw [exp_mul_exp_eq_X_rpow]

private lemma moment_norm_prod_bound (h : WindowAt P T C) {f : ℝ → ℂ} {x y : ℝ}
    (hf : ∀ u, ‖f u‖ ≤ (1 + C) * Real.exp (3 / 4 * (P.L T / 2)) * P.L T / (1 + u ^ 2))
    (hf' : ∀ u, |u| * ‖f u‖ ≤ 2 * C * Real.exp (3 / 4 * (P.L T / 2)) / (1 + u ^ 2)) :
    (|x| + |y|) * ‖f x * f y‖ ≤ 4 * C * (1 + C) * P.X T ^ (3 / 4 : ℝ) * P.L T /
        ((1 + x ^ 2) * (1 + y ^ 2)) := by
  have hC := h.C_nonneg
  have hL := h.L_pos
  rw [norm_mul, ← exp_mul_exp_eq_X_rpow]
  set e := Real.exp (3 / 4 * (P.L T / 2))
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hq : 0 < 1 + y ^ 2 := by positivity
  calc (|x| + |y|) * (‖f x‖ * ‖f y‖)
      = (|x| * ‖f x‖) * ‖f y‖ + ‖f x‖ * (|y| * ‖f y‖) := by ring
    _ ≤ (2 * C * e / (1 + x ^ 2)) * ((1 + C) * e * P.L T / (1 + y ^ 2))
        + ((1 + C) * e * P.L T / (1 + x ^ 2)) * (2 * C * e / (1 + y ^ 2)) :=
        add_le_add (mul_le_mul (hf' x) (hf y) (by positivity) (by positivity))
          (mul_le_mul (hf x) (hf' y) (by positivity) (by positivity))
    _ = 4 * C * (1 + C) * (e * e) * P.L T / ((1 + x ^ 2) * (1 + y ^ 2)) := by
        field_simp
        ring

private lemma moment_norm_kfun_signed (h : WindowAt P T C) (neg : Bool) (k l : ℤ) (t : ℝ) :
    let s : ℝ := if neg then 1 else -1
    let kf := if neg then fun u => kfun P T k l (-u) else kfun P T k l
    (|t + s * P.tau T k| + |t + s * P.tau T l|) * ‖Hfn kf ((5 / 4 : ℂ) + t * I)‖
      ≤ 4 * C * (1 + C) * P.X T ^ (3 / 4 : ℝ) * P.L T /
          ((1 + (t + s * P.tau T k) ^ 2) * (1 + (t + s * P.tau T l) ^ 2)) := by
  cases neg
  · simpa [sub_eq_add_neg] using
      h.Hfn_kfun k l t ▸ h.moment_norm_prod_bound h.factor_le h.factor_moment_le
  · simpa using
      h.Hfn_kfun_neg k l t ▸ h.moment_norm_prod_bound h.mfactor_le h.mfactor_moment_le

/-- **(W1)** ‖H(5/4+it)‖ ≤ (1+C)² X^{3/4} L² / ((1+(t−τ_k)²)(1+(t−τ_l)²)). -/
theorem norm_Hfn_kfun_le (h : WindowAt P T C) (k l : ℤ) (t : ℝ) :
    ‖Hfn (kfun P T k l) ((5 / 4 : ℂ) + t * I)‖
      ≤ (1 + C) ^ 2 * P.X T ^ (3 / 4 : ℝ) * P.L T ^ 2 /
          ((1 + (t - P.tau T k) ^ 2) * (1 + (t - P.tau T l) ^ 2)) :=
  h.Hfn_kfun k l t ▸ h.norm_prod_bound h.factor_le

/-- **(W2)** (|t−τ_k| + |t−τ_l|) ‖H(5/4+it)‖ ≤ 4C(1+C) X^{3/4} L / ((1+(t−τ_k)²)(1+(t−τ_l)²)). -/
theorem moment_norm_Hfn_kfun_le (h : WindowAt P T C) (k l : ℤ) (t : ℝ) :
    (|t - P.tau T k| + |t - P.tau T l|) * ‖Hfn (kfun P T k l) ((5 / 4 : ℂ) + t * I)‖
      ≤ 4 * C * (1 + C) * P.X T ^ (3 / 4 : ℝ) * P.L T /
          ((1 + (t - P.tau T k) ^ 2) * (1 + (t - P.tau T l) ^ 2)) := by
  simpa [sub_eq_add_neg] using h.moment_norm_kfun_signed false k l t

/-- **(W3, size)** the mirrored weight: ‖H_{k∘neg}(5/4+it)‖ ≤ (1+C)² X^{3/4} L² / ((1+(t+τ_k)²)(1+(t+τ_l)²)). -/
theorem norm_Hfn_kfun_neg_le (h : WindowAt P T C) (k l : ℤ) (t : ℝ) :
    ‖Hfn (fun u => kfun P T k l (-u)) ((5 / 4 : ℂ) + t * I)‖
      ≤ (1 + C) ^ 2 * P.X T ^ (3 / 4 : ℝ) * P.L T ^ 2 /
          ((1 + (t + P.tau T k) ^ 2) * (1 + (t + P.tau T l) ^ 2)) :=
  h.Hfn_kfun_neg k l t ▸ h.norm_prod_bound h.mfactor_le

/-- **(W3, first moment)** (|t+τ_k| + |t+τ_l|) ‖H_{k∘neg}(5/4+it)‖ ≤ 4C(1+C) X^{3/4} L / (…). -/
theorem moment_norm_Hfn_kfun_neg_le (h : WindowAt P T C) (k l : ℤ) (t : ℝ) :
    (|t + P.tau T k| + |t + P.tau T l|) * ‖Hfn (fun u => kfun P T k l (-u)) ((5 / 4 : ℂ) + t * I)‖
      ≤ 4 * C * (1 + C) * P.X T ^ (3 / 4 : ℝ) * P.L T /
          ((1 + (t + P.tau T k) ^ 2) * (1 + (t + P.tau T l) ^ 2)) := by
  simpa using h.moment_norm_kfun_signed true k l t

/-! ## §G. (W4): the transform on the real line -/

/-! ## §H. (W6): integrated consequences on the line Re s = 5/4 -/

/-! ### far region: |t − τ⋆| ≥ 3τ⋆/4  (τ⋆ = (τ_k+τ_l)/2, T ≤ τ_k, τ_l ≤ 2T) -/

end WindowAt
end TestWeight

/-! ## §I. The "∃ C T₁, ∀ T ≥ T₁, ∀ k l" packaging (constants depend only on hPf)

Each item below is a one-line corollary of `FamilyHyps.windowAt` and the fixed-height lemma of §§E–H named
in its proof. -/

section Family

variable {Pf : ℝ → Params}

/-- **(W0)** regularity and support of the weight and its mirror; 0 < L, 1 ≤ L eventually. -/
theorem testWeight_regular (hPf : FamilyHyps Pf) :
    ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → (0 < (Pf T).L T ∧ 1 ≤ (Pf T).L T) ∧ ∀ k l : ℤ,
      (ContDiff ℝ 2 (kfun (Pf T) T k l) ∧ HasCompactSupport (kfun (Pf T) T k l) ∧
        tsupport (kfun (Pf T) T k l) ⊆ Icc (-(Pf T).L T) ((Pf T).L T)) ∧
      (ContDiff ℝ 2 (fun u => kfun (Pf T) T k l (-u)) ∧
        HasCompactSupport (fun u => kfun (Pf T) T k l (-u)) ∧
        tsupport (fun u => kfun (Pf T) T k l (-u)) ⊆ Icc (-(Pf T).L T) ((Pf T).L T)) := by
  obtain ⟨C, T₁, -, hW⟩ := hPf.windowAt
  refine ⟨T₁, fun T hT => ?_⟩
  have h := hW T hT
  exact ⟨⟨h.L_pos, h.one_le_L⟩, fun k l =>
    ⟨⟨h.kfun_contDiff k l, h.kfun_hasCompactSupport k l, h.kfun_tsupport k l⟩,
     ⟨h.kfun_neg_contDiff k l, h.kfun_neg_hasCompactSupport k l, h.kfun_neg_tsupport k l⟩⟩⟩

/-- **(W1)** size on the line Re s = 5/4. -/
theorem testWeight_norm_le (hPf : FamilyHyps Pf) :
    ∃ C T₁ : ℝ, 0 < C ∧ ∀ T : ℝ, T₁ ≤ T → ∀ (k l : ℤ) (t : ℝ),
      ‖Hfn (kfun (Pf T) T k l) ((5 / 4 : ℂ) + t * I)‖
        ≤ C * (Pf T).X T ^ (3 / 4 : ℝ) * (Pf T).L T ^ 2 /
            ((1 + (t - (Pf T).tau T k) ^ 2) * (1 + (t - (Pf T).tau T l) ^ 2)) := by
  obtain ⟨C, T₁, hC, hW⟩ := hPf.windowAt
  exact ⟨(1 + C) ^ 2, T₁, by positivity, fun T hT k l t => (hW T hT).norm_Hfn_kfun_le k l t⟩

/-- **(W2)** first moment on the line Re s = 5/4. -/
theorem testWeight_moment_norm_le (hPf : FamilyHyps Pf) :
    ∃ C T₁ : ℝ, 0 < C ∧ ∀ T : ℝ, T₁ ≤ T → ∀ (k l : ℤ) (t : ℝ),
      (|t - (Pf T).tau T k| + |t - (Pf T).tau T l|) * ‖Hfn (kfun (Pf T) T k l) ((5 / 4 : ℂ) + t * I)‖
        ≤ C * (Pf T).X T ^ (3 / 4 : ℝ) * (Pf T).L T /
            ((1 + (t - (Pf T).tau T k) ^ 2) * (1 + (t - (Pf T).tau T l) ^ 2)) := by
  obtain ⟨C, T₁, hC, hW⟩ := hPf.windowAt
  exact ⟨4 * C * (1 + C), T₁, by positivity, fun T hT k l t => (hW T hT).moment_norm_Hfn_kfun_le k l t⟩

/-- **(W3)** the mirrored weight u ↦ k(−u): the same two bounds with τ ↦ −τ (written t + τ). -/
theorem testWeight_neg_norm_le (hPf : FamilyHyps Pf) :
    ∃ C T₁ : ℝ, 0 < C ∧ ∀ T : ℝ, T₁ ≤ T → ∀ (k l : ℤ) (t : ℝ),
      ‖Hfn (fun u => kfun (Pf T) T k l (-u)) ((5 / 4 : ℂ) + t * I)‖
          ≤ C * (Pf T).X T ^ (3 / 4 : ℝ) * (Pf T).L T ^ 2 /
              ((1 + (t + (Pf T).tau T k) ^ 2) * (1 + (t + (Pf T).tau T l) ^ 2)) ∧
      (|t + (Pf T).tau T k| + |t + (Pf T).tau T l|)
          * ‖Hfn (fun u => kfun (Pf T) T k l (-u)) ((5 / 4 : ℂ) + t * I)‖
          ≤ C * (Pf T).X T ^ (3 / 4 : ℝ) * (Pf T).L T /
              ((1 + (t + (Pf T).tau T k) ^ 2) * (1 + (t + (Pf T).tau T l) ^ 2)) := by
  obtain ⟨C, T₁, hC, hW⟩ := hPf.windowAt
  refine ⟨4 * (1 + C) ^ 2, T₁, by positivity, fun T hT k l t => ⟨?_, ?_⟩⟩
  · refine ((hW T hT).norm_Hfn_kfun_neg_le k l t).trans ?_
    have hXr : 0 ≤ (Pf T).X T ^ (3 / 4 : ℝ) := Real.rpow_nonneg (hW T hT).X_pos.le _
    have hL := (hW T hT).L_pos
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hXr
    nlinarith [sq_nonneg (1 + C)]
  · refine ((hW T hT).moment_norm_Hfn_kfun_neg_le k l t).trans ?_
    have hXr : 0 ≤ (Pf T).X T ^ (3 / 4 : ℝ) := Real.rpow_nonneg (hW T hT).X_pos.le _
    have hL := (hW T hT).L_pos
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hL.le
    apply mul_le_mul_of_nonneg_right _ hXr
    nlinarith [sq_nonneg (1 + C)]

end Family

end XiPrime
end Zeta23
