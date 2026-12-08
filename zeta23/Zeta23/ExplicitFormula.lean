/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ExplicitFormula.lean  —  the explicit formula, normalisations (paper App. A [app:EF]).

The *normalisation chain*: the passage from a literature-verbatim explicit formula to the paper's
density ν_X = μ + Π_X + P_X [eq:mudef]–[eq:nudef], with every 2π and every sign:

  * `EF.literatureRHS` / `EF_lit` : the right-hand side of [eq:EFstd] (App. A, first display), i.e. the
    Weil explicit formula in the form the paper quotes from [IK04, Thm 5.12] / [Wei52] / [Bom00],
    for a single test function k ∈ C_c²(ℝ) with h(z) := ∫ k(u) e^{izu} du;
  * `EF.prop_EF_of_lit` : [eq:EFstd] for k := f ⋆ g̃  ⟹  [eq:EF]  W(f,g) = ∫ h_f(τ) conj(h_g(τ)) ν_X(τ) dτ,
    X = e^L, for f, g ∈ C_c²(ℝ) supported in [−L/2, L/2]  — exactly App. A's three identifications
    (Gamma term, prime term, pole term) plus h_{f⋆g̃}(z) = h_f(z)·conj(h_g(conj z)).

The truth of [eq:EFstd] itself (contour integration of
h((s-1/2)/i)·ξ'/ξ(s)) is the hypothesis `EF_lit`, stated for the zero configuration
abstractly.

CONVENTIONS (paper [Notation]).  Paper Fourier transform:
    f̂(τ) = h_f(τ) := ∫_ℝ f(u) e^{iτu} du,   inversion  f(u) = (1/2π) ∫_ℝ h_f(r) e^{-iru} dr.
Mathlib: 𝓕 f w = ∫ v, exp(-2πi v w) • f v.  Dictionary (proved below, `paperFT_ofReal_eq_fourier`):
    h_f(τ) = 𝓕 f (-τ/(2π)).
-/
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Zeta23.Defs

open MeasureTheory Complex Filter Set
open scoped Real FourierTransform Convolution ComplexConjugate ArithmeticFunction

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Zeta23
namespace EF

/-! ### App. A objects owned by this file -/

/-- App. A: `g̃(u) := conj (g(−u))`. -/
def tilde (g : ℝ → ℂ) : ℝ → ℂ := fun u => conj (g (-u))

/-- App. A: the Weil test function `k := f ⋆ g̃`, i.e. `k(x) = ∫ f(t) g̃(x − t) dt`
(Mathlib convolution w.r.t. Lebesgue measure and the ℝ-bilinear map `ContinuousLinearMap.mul ℝ ℂ`). -/
def weilTest (f g : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℝ ℂ] tilde g

end EF

namespace EF

/-! ## The literature form [eq:EFstd] -/

/-- The Gamma-factor bracket in [eq:EFstd]: `Re Γ'/Γ(1/4 + ir/2) − log π`
( = Γ_ℝ'/Γ_ℝ(1/2+ir) + Γ_ℝ'/Γ_ℝ(1/2−ir), Γ_ℝ(s) = π^{-s/2}Γ(s/2); equals 2π μ(r) by [eq:mudef]).
Γ'/Γ is spelled `Complex.digamma` (= logDeriv Gamma), identically to `Zeta23.mu` in Defs.lean. -/
def gammaBracket (r : ℝ) : ℝ := (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log π

/-- Parameterised right-hand side of the literature explicit formula [IK04, Thm 5.12]:
covers both ζ (`κ = 0, q = 1, c = 1, hasPoles = true`) and primitive χ mod q > 1
(`hasPoles = false`). -/
def literatureRHS_of (κ q : ℕ) (c : ℕ → ℂ) (hasPoles : Bool) (k : ℝ → ℂ) : ℂ :=
  (if hasPoles then paperFT k (I / 2) + paperFT k (-I / 2) else 0)
  - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * k (Real.log n) + conj (c n) * k (-Real.log n))
  + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
      * (((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log ((q : ℝ) / π) : ℝ) : ℂ)

/-- Right-hand side of [eq:EFstd] (App. A, first display), VERBATIM:
`h(i/2) + h(−i/2) − Σ_{n≥1} Λ(n) n^{-1/2} (k(log n) + k(−log n)) + (1/2π) ∫_ℝ h(r) [Re Γ'/Γ(1/4 + ir/2) − log π] dr`
with `h := paperFT k`. -/
def literatureRHS (k : ℝ → ℂ) : ℂ :=
  paperFT k (I / 2) + paperFT k (-I / 2)
  - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (k (Real.log n) + k (-Real.log n))
  + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * (gammaBracket r : ℂ)

/-- Generic literature-form explicit formula predicate for a zero configuration `Z` and
right-hand side functional `rhs`. -/
def EF_lit_of (rhs : (ℝ → ℂ) → ℂ) (Z : ZeroConfig) : Prop :=
  ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) = rhs k

/-- **H-EF, literature form** ([eq:EFstd]; [IK04, Thm 5.12] specialised to ζ / [Wei52] / [Bom00]). -/
def EF_lit (Z : ZeroConfig) : Prop := EF_lit_of literatureRHS Z

/-! ## ℂ-specialised integral helpers

(In this toolchain `rw [← integral_const_mul]` fails to key-match on ℂ-valued integrals because the
RCLike-generic lemma elaborates `Mul ℂ`/`NormedAddCommGroup ℂ` through a different instance path than
a goal written with `*`; restating the lemmas at ℂ (proved by `exact`) makes `rw` usable.) -/

theorem cintegral_const_mul (c : ℂ) (f : ℝ → ℂ) : ∫ x, c * f x = c * ∫ x, f x :=
  integral_const_mul c f

theorem cintegral_mul_const (c : ℂ) (f : ℝ → ℂ) : ∫ x, f x * c = (∫ x, f x) * c :=
  integral_mul_const c f

theorem cintegral_conj (f : ℝ → ℂ) : ∫ x, conj (f x) = conj (∫ x, f x) := integral_conj

/-! ## Dictionary with Mathlib's Fourier transform -/

/-- `h_k(τ) = 𝓕 k (−τ/(2π))` for real τ. -/
theorem paperFT_ofReal_eq_fourier (k : ℝ → ℂ) (τ : ℝ) :
    paperFT k τ = 𝓕 k (-τ / (2 * π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, paperFT]
  congr 1; ext u
  rw [smul_eq_mul, mul_comm (k u), show (-2 * π * u * (-τ / (2 * π))) = τ * u by field_simp]
  congr 1; push_cast; ring_nf

/-- `h_k` is integrable on the real line when `𝓕 k` is (dictionary + linear substitution). -/
theorem integrable_paperFT_ofReal {k : ℝ → ℂ} (hFk : Integrable (𝓕 k)) :
    Integrable (fun τ : ℝ => paperFT k τ) := by
  rw [show (fun τ : ℝ => paperFT k τ) = fun τ => (𝓕 k) ((-(1 / (2 * π))) * τ) from
    funext fun τ => by rw [paperFT_ofReal_eq_fourier, show -(1 / (2 * π)) * τ = -τ / (2 * π) by ring]]
  exact hFk.comp_mul_left' (neg_ne_zero.mpr (by positivity))

/-- Paper inversion `k(u) = (1/2π) ∫ h(r) e^{−iru} dr` (App. A, "so that …"), from Mathlib's
`Continuous.fourierInv_fourier_eq` and the substitution `v = −r/(2π)`. -/
theorem paper_inversion {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hFk : Integrable (𝓕 k)) (u : ℝ) :
    k u = (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * cexp (-I * r * u) := by
  rw [← congrFun (hk.fourierInv_fourier_eq hki hFk) u, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul,
    show (fun r : ℝ => paperFT k r * cexp (-I * r * u))
        = fun r => (fun v : ℝ => 𝓕 k v * cexp (2 * π * I * v * u)) ((-(1 / (2 * π))) * r) from
      funext fun r => by
        rw [paperFT_ofReal_eq_fourier, show -(1 / (2 * π)) * r = -r / (2 * π) by ring]
        congr 1; push_cast; field_simp,
    Measure.integral_comp_mul_left (fun v : ℝ => 𝓕 k v * cexp (2 * π * I * v * u)),
    show |(-(1 / (2 * π)) : ℝ)⁻¹| = 2 * π by rw [inv_neg, abs_neg, one_div, inv_inv, abs_of_pos (by positivity)],
    Complex.real_smul, ← mul_assoc,
    show (1 / (2 * π) : ℂ) * ((2 * π : ℝ) : ℂ) = 1 by push_cast; field_simp, one_mul]
  congr 1; ext v; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring

/-! ## The test function k = f ⋆ g̃ -/

theorem continuous_tilde {g : ℝ → ℂ} (hg : Continuous g) : Continuous (tilde g) :=
  Complex.continuous_conj.comp (hg.comp continuous_neg)

theorem hasCompactSupport_tilde {g : ℝ → ℂ} (hgs : HasCompactSupport g) :
    HasCompactSupport (tilde g) :=
  (hgs.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := fun w : ℂ => conj w) (map_zero _)

theorem support_tilde_subset (g : ℝ → ℂ) : Function.support (tilde g) ⊆ -tsupport g := fun _ hu =>
  subset_tsupport _ (by simpa [Function.mem_support, tilde] using hu)

theorem tsupport_tilde_subset {g : ℝ → ℂ} {L : ℝ} (hgs : tsupport g ⊆ Icc (-(L / 2)) (L / 2)) :
    tsupport (tilde g) ⊆ Icc (-(L / 2)) (L / 2) :=
  closure_minimal ((support_tilde_subset g).trans fun _ hu =>
    ⟨by linarith [(hgs hu).2], by linarith [(hgs hu).1]⟩) isClosed_Icc

theorem paperFT_tilde (g : ℝ → ℂ) (z : ℂ) :
    paperFT (tilde g) z = conj (paperFT g (conj z)) := by
  unfold paperFT tilde; rw [← cintegral_conj, ← integral_neg_eq_self]
  congr 1; ext u
  simp only [map_mul, ← Complex.exp_conj, conj_conj, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg, neg_neg]; ring_nf

private lemma integrable_weilTest_kernel {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (z : ℂ) :
    Integrable (Function.uncurry fun (x t : ℝ) => f t * tilde g (x - t) * cexp (I * z * x))
      (volume.prod volume) := by
  have hgt : Continuous (tilde g) := continuous_tilde hg
  refine (show Continuous fun p : ℝ × ℝ => f p.2 * tilde g (p.1 - p.2) * cexp (I * z * p.1) by fun_prop).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (((hasCompactSupport_tilde hgs).isCompact.add hfs.isCompact).prod hfs.isCompact) fun ⟨x, t⟩ hxt => ?_)
  change f t * tilde g (x - t) * cexp (I * z * x) = 0
  by_cases ht : t ∈ tsupport f
  · rw [image_eq_zero_of_notMem_tsupport fun h => hxt ⟨⟨x - t, h, t, ht, by ring⟩, ht⟩]; simp
  · rw [image_eq_zero_of_notMem_tsupport ht]; simp

private lemma integral_tilde_shift (g : ℝ → ℂ) (z : ℂ) (t : ℝ) :
    ∫ x : ℝ, tilde g (x - t) * cexp (I * z * x)
      = cexp (I * z * t) * ∫ v : ℝ, tilde g v * cexp (I * z * v) := by
  rw [← cintegral_const_mul,
    ← integral_sub_right_eq_self (fun v : ℝ => cexp (I * z * t) * (tilde g v * cexp (I * z * v))) t]
  congr 1; ext x; simp only [Complex.ofReal_sub]; rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring

/-- App. A: `h_{f⋆g̃}(z) = h_f(z) · conj(h_g(conj z))` for all complex z. -/
theorem paperFT_weilTest {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) (z : ℂ) :
    paperFT (weilTest f g) z = paperFT f z * conj (paperFT g (conj z)) := by
  rw [← paperFT_tilde]
  calc paperFT (weilTest f g) z
      = ∫ x : ℝ, ∫ t : ℝ, f t * tilde g (x - t) * cexp (I * z * x) := by
        simp only [paperFT, weilTest, convolution_def, ContinuousLinearMap.mul_apply']
        congr 1; ext x; rw [← cintegral_mul_const]
    _ = ∫ t : ℝ, ∫ x : ℝ, f t * tilde g (x - t) * cexp (I * z * x) :=
        integral_integral_swap (integrable_weilTest_kernel hf hg hfs hgs z)
    _ = ∫ t : ℝ, f t * cexp (I * z * t) * ∫ v : ℝ, tilde g v * cexp (I * z * v) := by
        congr 1; ext t
        rw [show (fun x : ℝ => f t * tilde g (x - t) * cexp (I * z * x))
            = fun x => f t * (tilde g (x - t) * cexp (I * z * x)) from funext fun _ => mul_assoc _ _ _,
          cintegral_const_mul, integral_tilde_shift g z t]; ring
    _ = paperFT f z * paperFT (tilde g) z := by simp only [paperFT]; rw [← cintegral_mul_const]

theorem weilTest_contDiff {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hfs : HasCompactSupport f) :
    ContDiff ℝ 2 (weilTest f g) :=
  hfs.contDiff_convolution_left (n := 2) (L := ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
    hf (continuous_tilde hg).locallyIntegrable

theorem weilTest_hasCompactSupport {f g : ℝ → ℂ}
    (hfs : HasCompactSupport f) (hgs : HasCompactSupport g) :
    HasCompactSupport (weilTest f g) :=
  hfs.convolution _ (hasCompactSupport_tilde hgs)

/-- App. A: `supp k ⊆ [−L, L]` when `supp f, supp g ⊆ [−L/2, L/2]`. -/
theorem tsupport_weilTest_subset {f g : ℝ → ℂ} {L : ℝ}
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) (hgs : tsupport g ⊆ Icc (-(L / 2)) (L / 2)) :
    tsupport (weilTest f g) ⊆ Icc (-L) L :=
  closure_minimal ((support_convolution_subset _).trans fun _ ⟨_, ha, _, hb, h⟩ => by
    subst h; have ha' := hfs (subset_tsupport _ ha); have hb' := tsupport_tilde_subset hgs (subset_tsupport _ hb)
    exact ⟨by linarith [ha'.1, hb'.1], by linarith [ha'.2, hb'.2]⟩) isClosed_Icc

/-! ## App. A: the three identifications -/

/-- *Gamma term*: `(1/2π) ∫ h(r)[Re Γ'/Γ(1/4+ir/2) − log π] dr = ∫ h μ` — definitional ([eq:mudef]). -/
theorem gamma_term (k : ℝ → ℂ) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * (gammaBracket r : ℂ)
      = ∫ τ : ℝ, paperFT k τ * (mu τ : ℂ) := by
  rw [← cintegral_const_mul]; congr 1; ext r; simp only [gammaBracket, mu]; push_cast; ring

/-- Compact support from a support bound. -/
theorem hasCompactSupport_of_tsupport_subset {k : ℝ → ℂ} {L : ℝ}
    (hks : tsupport k ⊆ Icc (-L) L) : HasCompactSupport k :=
  IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport k) hks

/-- `h(r) e^{-irw}` is integrable in r when h is. -/
theorem integrable_paperFT_mul_cexp {k : ℝ → ℂ} (hFk : Integrable (𝓕 k)) (w : ℝ) :
    Integrable (fun r : ℝ => paperFT k r * cexp (-I * r * w)) :=
  (integrable_paperFT_ofReal hFk).mul_bdd (c := 1) (by fun_prop)
    (Eventually.of_forall fun _ => by rw [Complex.norm_exp]; simp)

/-- `h(r) cos(r y)` is integrable in r when h is. -/
theorem integrable_paperFT_mul_cos {k : ℝ → ℂ} (hFk : Integrable (𝓕 k)) (y : ℝ) :
    Integrable (fun r : ℝ => paperFT k r * (Real.cos (r * y) : ℂ)) :=
  (integrable_paperFT_ofReal hFk).mul_bdd (c := 1) (by fun_prop)
    (Eventually.of_forall fun _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- `h(r) sin(r y)` is integrable in r when h is. -/
theorem integrable_paperFT_mul_sin {k : ℝ → ℂ} (hFk : Integrable (𝓕 k)) (y : ℝ) :
    Integrable (fun r : ℝ => paperFT k r * (Real.sin (r * y) : ℂ)) :=
  (integrable_paperFT_ofReal hFk).mul_bdd (c := 1) (by fun_prop)
    (Eventually.of_forall fun _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _)

/-- Twisted inversion pairing: `cc * k(y) + conj(cc) * k(-y) = (1/π) ∫ h(τ)(Re cc cos(τy) + Im cc sin(τy))`. -/
theorem ck_add_conj_k_neg {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hFk : Integrable (𝓕 k)) (cc : ℂ) (y : ℝ) :
    cc * k y + conj cc * k (-y)
      = (1 / π : ℂ) * ∫ τ : ℝ, paperFT k τ
          * ((cc.re * Real.cos (τ * y) + cc.im * Real.sin (τ * y) : ℝ) : ℂ) := by
  rw [paper_inversion hk hki hFk y, paper_inversion hk hki hFk (-y),
    mul_left_comm cc, mul_left_comm (conj cc), ← mul_add,
    ← cintegral_const_mul cc, ← cintegral_const_mul (conj cc),
    ← integral_add ((integrable_paperFT_mul_cexp hFk y).const_mul cc)
      ((integrable_paperFT_mul_cexp hFk (-y)).const_mul _)]
  have h2 : ∀ τ : ℝ, cc * (paperFT k τ * cexp (-I * τ * y))
      + conj cc * (paperFT k τ * cexp (-I * τ * ↑(-y)))
      = 2 * (paperFT k τ * ((cc.re * Real.cos (τ * y) + cc.im * Real.sin (τ * y) : ℝ) : ℂ)) := fun τ => by
    rw [show cexp (-I * τ * y) = Real.cos (τ * y) - Real.sin (τ * y) * I by
        rw [show (-I * τ * y : ℂ) = ((-(τ * y) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; push_cast; simp; ring,
      show cexp (-I * τ * ((-y : ℝ) : ℂ)) = Real.cos (τ * y) + Real.sin (τ * y) * I by
        rw [show (-I * τ * ((-y : ℝ) : ℂ) : ℂ) = (((τ * y) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]; push_cast; ring]
    nth_rewrite 1 [(Complex.re_add_im cc).symm]
    rw [show conj cc = (cc.re : ℂ) - (cc.im : ℂ) * I by apply Complex.ext <;> simp]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [h2]; rw [cintegral_const_mul, ← mul_assoc]; congr 1; field_simp

/-- App. A, *prime term*, first step: `k(y) + k(−y) = (1/π) ∫ h(τ) cos(τy) dτ`. -/
theorem k_add_k_neg {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hFk : Integrable (𝓕 k)) (y : ℝ) :
    k y + k (-y) = (1 / π : ℂ) * ∫ τ : ℝ, paperFT k τ * (Real.cos (τ * y) : ℂ) := by
  simpa using ck_add_conj_k_neg hk hki hFk 1 y

/-- Twisted support step: the summand vanishes for `n` outside `(0, ⌊e^L⌋]`. -/
theorem prime_summand_twisted_eq_zero {c : ℕ → ℂ} {k : ℝ → ℂ} {L : ℝ}
    (hks : tsupport k ⊆ Icc (-L) L) {n : ℕ} (hn : n ∉ Finset.Ioc 0 ⌊Real.exp L⌋₊) :
    ((Λ n / Real.sqrt n : ℝ) : ℂ) * (c n * k (Real.log n) + conj (c n) * k (-Real.log n)) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp
  · have hlog : L < Real.log n := Real.log_exp L ▸ Real.log_lt_log (Real.exp_pos L)
      ((Nat.floor_lt (Real.exp_pos L).le).mp (by simp only [Finset.mem_Ioc, not_and, not_le] at hn; exact hn hpos))
    rw [image_eq_zero_of_notMem_tsupport fun (h : Real.log n ∈ tsupport k) => by linarith [(hks h).2],
      image_eq_zero_of_notMem_tsupport fun (h : -Real.log n ∈ tsupport k) => by linarith [(hks h).1]]; simp

/-- App. A, *prime term*, support step: `k(±log n) = 0` for `n > X = e^L`. -/
theorem prime_summand_eq_zero {k : ℝ → ℂ} {L : ℝ} (hks : tsupport k ⊆ Icc (-L) L)
    {n : ℕ} (hn : n ∉ Finset.Ioc 0 ⌊Real.exp L⌋₊) :
    ((Λ n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)) = 0 := by
  simpa using prime_summand_twisted_eq_zero (c := fun _ => 1) hks hn

theorem paperFT_mul_PX_eq (k : ℝ → ℂ) (L : ℝ) :
    (fun τ : ℝ => paperFT k τ * (PX (Real.exp L) τ : ℂ))
      = fun τ : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊Real.exp L⌋₊, (-(1 / π) * ((Λ n / Real.sqrt n : ℝ) : ℂ)) *
          (paperFT k τ * (Real.cos (τ * Real.log n) : ℂ)) := by
  ext τ; simp only [PX]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- *Prime term*: for k continuous with `supp k ⊆ [−L, L]` and h integrable on ℝ,
`−Σ_{n≥1} Λ(n)n^{-1/2}(k(log n)+k(−log n)) = ∫ h P_X`, `X = e^L`
(uses inversion: `k(y)+k(−y) = (1/π)∫ h(τ)cos(τy)dτ`, and `k(±log n) = 0` for `n > X`). -/
theorem prime_term {k : ℝ → ℂ} {L : ℝ} (hk : Continuous k)
    (hks : tsupport k ⊆ Icc (-L) L) (hFk : Integrable (𝓕 k)) :
    -(∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)))
      = ∫ τ : ℝ, paperFT k τ * (PX (Real.exp L) τ : ℂ) := by
  have hki : Integrable k :=
    hk.integrable_of_hasCompactSupport (hasCompactSupport_of_tsupport_subset hks)
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp L⌋₊) (fun n hn => prime_summand_eq_zero hks hn),
    paperFT_mul_PX_eq, integral_finsetSum _ (fun n _ => (integrable_paperFT_mul_cos hFk _).const_mul _),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [k_add_k_neg hk hki hFk, cintegral_const_mul]; ring

/-! ### Pole term: inversion + Fubini, and the two explicit integrals -/

theorem norm_cexp_neg_I_mul (τ u : ℝ) : ‖cexp (-I * τ * u)‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-- Joint integrability of `(u,τ) ↦ h(τ) e^{−iτu} E(u)` for integrable h (on ℝ) and E. -/
theorem integrable_inversion_kernel {k : ℝ → ℂ} (hFk : Integrable (𝓕 k)) {E : ℝ → ℂ}
    (hE : Integrable E) :
    Integrable (Function.uncurry fun (u τ : ℝ) => paperFT k τ * cexp (-I * τ * u) * E u)
      (volume.prod volume) :=
  (hE.mul_prod (integrable_paperFT_ofReal hFk)).norm.mono'
    ((((integrable_paperFT_ofReal hFk).aestronglyMeasurable.comp_snd).mul
      (by fun_prop : Continuous fun p : ℝ × ℝ => cexp (-I * p.2 * p.1)).aestronglyMeasurable).mul
      hE.aestronglyMeasurable.comp_fst)
    (Eventually.of_forall fun p => by simp only [Function.uncurry, norm_mul, norm_cexp_neg_I_mul, mul_one]; exact le_of_eq (mul_comm _ _))

/-- App. A, "inserting `k(u) = (1/2π)∫ h(τ)e^{−iτu}dτ` and interchanging (all integrals absolutely
convergent)": for an integrable weight E,  `∫ k(u)E(u)du = (1/2π) ∫ h(τ) (∫ E(u)e^{−iτu}du) dτ`. -/
theorem integral_k_mul_weight {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hFk : Integrable (𝓕 k)) {E : ℝ → ℂ} (hE : Integrable E) :
    ∫ u : ℝ, k u * E u
      = (1 / (2 * π) : ℂ) * ∫ τ : ℝ, paperFT k τ * ∫ u : ℝ, E u * cexp (-I * τ * u) := by
  rw [show (fun u : ℝ => k u * E u) = fun u : ℝ => (1 / (2 * π) : ℂ) * ∫ τ : ℝ, paperFT k τ * cexp (-I * τ * u) * E u from
      funext fun u => by rw [paper_inversion hk hki hFk u, mul_assoc, ← cintegral_mul_const],
    cintegral_const_mul, integral_integral_swap (integrable_inversion_kernel hFk hE)]
  congr 2; ext τ; rw [← cintegral_const_mul]; congr 1; ext u; ring

/-- The τ-integrand produced by `integral_k_mul_weight` is integrable (Fubini). -/
theorem integrable_paperFT_mul_weightFT {k : ℝ → ℂ} (hFk : Integrable (𝓕 k)) {E : ℝ → ℂ}
    (hE : Integrable E) :
    Integrable (fun τ : ℝ => paperFT k τ * ∫ u : ℝ, E u * cexp (-I * τ * u)) :=
  (integrable_inversion_kernel hFk hE).swap.integral_prod_left.congr
    (Eventually.of_forall fun τ => by
      simp only [Function.comp, Function.uncurry, Prod.swap]; rw [← cintegral_const_mul]; congr 1; ext u; ring)

theorem half_add_I_mul_ne_zero (τ : ℝ) : (1 / 2 : ℂ) + I * τ ≠ 0 :=
  fun h => by simpa using congrArg Complex.re h

theorem half_sub_I_mul_ne_zero (τ : ℝ) : (1 / 2 : ℂ) - I * τ ≠ 0 :=
  fun h => by simpa using congrArg Complex.re h

theorem neg_half_sub_I_mul_ne_zero (τ : ℝ) : (-(1 / 2) : ℂ) - I * τ ≠ 0 :=
  fun h => by have := congrArg Complex.re h; norm_num at this

private lemma quarter_add_sq_ne_zero (τ : ℝ) : (1 / 4 : ℂ) + τ ^ 2 ≠ 0 := by
  rw [show (1 / 4 : ℂ) + τ ^ 2 = ((1 / 4 + τ ^ 2 : ℝ) : ℂ) by push_cast; ring]
  exact_mod_cast (by positivity : (1 / 4 + τ ^ 2 : ℝ) ≠ 0)

private lemma exp_neg_abs_half_eqOn (τ : ℝ) :
    EqOn (fun u : ℝ => (Real.exp (-|u| / 2) : ℂ) * cexp (-I * τ * u))
      (fun u : ℝ => cexp ((1 / 2 - I * τ) * u)) (Iic 0) ∧
    EqOn (fun u : ℝ => (Real.exp (-|u| / 2) : ℂ) * cexp (-I * τ * u))
      (fun u : ℝ => cexp ((-(1 / 2) - I * τ) * u)) (Ioi 0) :=
  ⟨fun _ hu => by simp only [abs_of_nonpos (Set.mem_Iic.mp hu), Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring,
   fun _ hu => by simp only [abs_of_pos (Set.mem_Ioi.mp hu), Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring⟩

/-- Integrability of `u ↦ e^{−|u|/2} e^{−iτu}` on ℝ (two half-lines). -/
theorem integrable_exp_neg_abs_half_mul (τ : ℝ) :
    Integrable (fun u : ℝ => (Real.exp (-|u| / 2) : ℂ) * cexp (-I * τ * u)) := by
  obtain ⟨eIic, eIoi⟩ := exp_neg_abs_half_eqOn τ
  have := ((integrableOn_exp_mul_complex_Iic (by simp) 0).congr_fun eIic.symm measurableSet_Iic).union
    ((integrableOn_exp_mul_complex_Ioi (by norm_num) 0).congr_fun eIoi.symm measurableSet_Ioi)
  rwa [Iic_union_Ioi, integrableOn_univ] at this

theorem integrable_exp_neg_abs_half :
    Integrable (fun u : ℝ => (Real.exp (-|u| / 2) : ℂ)) := by
  simpa using integrable_exp_neg_abs_half_mul 0

/-- App. A: `∫_ℝ e^{−|u|/2} e^{−iτu} du = (1/4 + τ²)^{−1}`. -/
theorem integral_exp_neg_abs_half (τ : ℝ) :
    ∫ u : ℝ, (Real.exp (-|u| / 2) : ℂ) * cexp (-I * τ * u) = 1 / ((1 / 4 : ℂ) + τ ^ 2) := by
  obtain ⟨eIic, eIoi⟩ := exp_neg_abs_half_eqOn τ
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0)
      ((integrableOn_exp_mul_complex_Iic (by simp) 0).congr_fun eIic.symm measurableSet_Iic)
      ((integrableOn_exp_mul_complex_Ioi (by norm_num) 0).congr_fun eIoi.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Iic eIic, setIntegral_congr_fun measurableSet_Ioi eIoi,
    integral_exp_mul_complex_Iic (by simp) 0, integral_exp_mul_complex_Ioi (by norm_num) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [div_add_div _ _ (half_sub_I_mul_ne_zero τ) (neg_half_sub_I_mul_ne_zero τ),
    div_eq_div_iff (mul_ne_zero (half_sub_I_mul_ne_zero τ) (neg_half_sub_I_mul_ne_zero τ)) (quarter_add_sq_ne_zero τ)]
  ring_nf; rw [Complex.I_sq]; ring

/-- The truncated growing weight `E_L(u) := 1_{[−L,L]}(u) e^{|u|/2}`. -/
def EL (L : ℝ) : ℝ → ℂ := (Icc (-L) L).indicator fun u => (Real.exp (|u| / 2) : ℂ)

theorem integrable_EL (L : ℝ) : Integrable (EL L) :=
  ((by fun_prop : Continuous fun u : ℝ => (Real.exp (|u| / 2) : ℂ)).continuousOn.integrableOn_compact
    isCompact_Icc).integrable_indicator measurableSet_Icc

/-- `X^s = e^{Ls}` for `X = e^L`. -/
theorem exp_cpow (L : ℝ) (s : ℂ) : ((Real.exp L : ℝ) : ℂ) ^ s = cexp (L * s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos L).ne'),
    ← Complex.ofReal_log (Real.exp_pos L).le, Real.log_exp]

/-- App. A: `∫_{−L}^{L} e^{|u|/2}e^{−iτu}du = 2Re∫_0^L e^{us̄}du = 2Re((X^s−1)/s)`, `s = 1/2+iτ`,
`X = e^L`. -/
theorem integral_EL_mul (τ : ℝ) {L : ℝ} (hL : 0 < L) :
    ∫ u : ℝ, EL L u * cexp (-I * τ * u)
      = ((2 * ((((Real.exp L : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re : ℝ) : ℂ) := by
  set s : ℂ := 1 / 2 + I * τ with hs
  have hs0 : s ≠ 0 := half_add_I_mul_ne_zero τ
  have hsc : conj s = 1 / 2 - I * τ := by
    rw [hs, map_add, map_mul, Complex.conj_I, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]; ring
  have hcont : Continuous fun u : ℝ => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u) := by fun_prop
  rw [show (fun u : ℝ => EL L u * cexp (-I * τ * u))
        = (Icc (-L) L).indicator (fun u => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u)) from
      funext fun u => by simp only [EL, Set.indicator_mul_left],
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -L ≤ L),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e1 : EqOn (fun u : ℝ => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u)) (fun u => cexp (-s * u)) (uIcc (-L) 0) :=
    fun _ hu => by rw [uIcc_of_le (by linarith)] at hu; simp only [abs_of_nonpos hu.2, Complex.ofReal_exp, ← Complex.exp_add, hs]; congr 1; push_cast; ring
  have e2 : EqOn (fun u : ℝ => (Real.exp (|u| / 2) : ℂ) * cexp (-I * τ * u)) (fun u => cexp (conj s * u)) (uIcc 0 L) :=
    fun _ hu => by rw [uIcc_of_le hL.le] at hu; simp only [abs_of_nonneg hu.1, Complex.ofReal_exp, ← Complex.exp_add, hsc]; congr 1; push_cast; ring
  rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_congr e2,
    integral_exp_mul_complex (neg_ne_zero.mpr hs0), integral_exp_mul_complex (hsc ▸ half_sub_I_mul_ne_zero τ),
    show (cexp (-s * (0 : ℝ)) - cexp (-s * ((-L : ℝ) : ℂ))) / -s = (((Real.exp L : ℝ) : ℂ) ^ s - 1) / s by
      rw [exp_cpow]; simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
      rw [mul_comm s L]; field_simp; ring,
    show (cexp (conj s * (L : ℝ)) - cexp (conj s * ((0 : ℝ) : ℂ))) / conj s = conj ((((Real.exp L : ℝ) : ℂ) ^ s - 1) / s) by
      rw [exp_cpow, map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]; rw [mul_comm (conj s) L],
    Complex.add_conj]

private lemma pole_parts_integrable {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hFk : Integrable (𝓕 k)) :
    Integrable (fun τ : ℝ => paperFT k τ * (1 / ((1 / 4 : ℂ) + τ ^ 2))) ∧
    Integrable (fun τ : ℝ => paperFT k τ *
      ((2 * ((((Real.exp L : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re : ℝ) : ℂ)) :=
  ⟨by simpa only [integral_exp_neg_abs_half] using integrable_paperFT_mul_weightFT hFk integrable_exp_neg_abs_half,
   by simpa only [integral_EL_mul _ hL] using integrable_paperFT_mul_weightFT hFk (integrable_EL L)⟩

private lemma pole_integrand_eq (k : ℝ → ℂ) (L τ : ℝ) :
    (1 / (2 * π) : ℂ) * (paperFT k τ * (1 / ((1 / 4 : ℂ) + τ ^ 2)) +
      paperFT k τ * ((2 * ((((Real.exp L : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + I * τ) - 1) / ((1 / 2 : ℂ) + I * τ)).re : ℝ) : ℂ))
      = paperFT k τ * (PiX (Real.exp L) τ : ℂ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h3 := quarter_add_sq_ne_zero τ
  simp only [PiX]; push_cast; field_simp

/-- *Pole term*: for k continuous with `supp k ⊆ [−L, L]` and h integrable on ℝ,
`h(i/2) + h(−i/2) = ∫ h Π_X`, `X = e^L`
(uses `∫_ℝ e^{−|u|/2}e^{−iτu}du = (1/4+τ²)^{-1}` and `∫_{−L}^{L} e^{|u|/2}e^{−iτu}du = 2Re((X^s−1)/s)`). -/
theorem pole_term {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hk : Continuous k)
    (hks : tsupport k ⊆ Icc (-L) L) (hFk : Integrable (𝓕 k)) :
    paperFT k (I / 2) + paperFT k (-I / 2)
      = ∫ τ : ℝ, paperFT k τ * (PiX (Real.exp L) τ : ℂ) := by
  have hkc := hasCompactSupport_of_tsupport_subset hks
  have hki : Integrable k := hk.integrable_of_hasCompactSupport hkc
  have hmul : ∀ g : ℝ → ℂ, Continuous g → Integrable (fun u => k u * g u) := fun _ hg =>
    (hk.mul hg).integrable_of_hasCompactSupport hkc.mul_right
  have step1 : paperFT k (I / 2) + paperFT k (-I / 2)
      = (∫ u : ℝ, k u * (Real.exp (-|u| / 2) : ℂ)) + ∫ u : ℝ, k u * (Real.exp (|u| / 2) : ℂ) := by
    rw [← integral_add (hmul (fun u => (Real.exp (-|u| / 2) : ℂ)) (by fun_prop))
        (hmul (fun u => (Real.exp (|u| / 2) : ℂ)) (by fun_prop)),
      paperFT, paperFT, ← integral_add (hmul (fun u => cexp (I * (I / 2) * u)) (by fun_prop))
        (hmul (fun u => cexp (I * (-I / 2) * u)) (by fun_prop))]
    congr 1; ext u; rw [← mul_add, ← mul_add]; congr 1
    rw [show I * (I / 2) * (u : ℂ) = ((-u / 2 : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      show I * (-I / 2) * (u : ℂ) = ((u / 2 : ℝ) : ℂ) by push_cast; ring_nf; rw [Complex.I_sq]; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_add, ← Complex.ofReal_add]
    congr 1
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu, neg_div]
    · rw [abs_of_nonpos hu, neg_neg, add_comm, neg_div]
  have hkEL : (fun u : ℝ => k u * (Real.exp (|u| / 2) : ℂ)) = fun u => k u * EL L u := funext fun u => by
    by_cases hu : u ∈ Icc (-L) L
    · simp [EL, hu]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hu (hks h), zero_mul, zero_mul]
  obtain ⟨hintA, hintB⟩ := pole_parts_integrable hL hFk
  rw [step1, integral_k_mul_weight hk hki hFk integrable_exp_neg_abs_half,
    hkEL, integral_k_mul_weight hk hki hFk (integrable_EL L)]
  simp_rw [integral_exp_neg_abs_half, integral_EL_mul _ hL]
  rw [← mul_add, ← integral_add hintA hintB, ← cintegral_const_mul]
  congr 1; ext τ; exact pole_integrand_eq k L τ

/-! ### Integrability of the three densities against h (from the computations above) -/

theorem integrable_paperFT_mul_PiX {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hFk : Integrable (𝓕 k)) :
    Integrable (fun τ : ℝ => paperFT k τ * (PiX (Real.exp L) τ : ℂ)) :=
  let ⟨hintA, hintB⟩ := pole_parts_integrable hL hFk
  ((hintA.add hintB).const_mul (1 / (2 * π) : ℂ)).congr (Eventually.of_forall fun τ => pole_integrand_eq k L τ)

theorem integrable_paperFT_mul_PX {k : ℝ → ℂ} (L : ℝ) (hFk : Integrable (𝓕 k)) :
    Integrable (fun τ : ℝ => paperFT k τ * (PX (Real.exp L) τ : ℂ)) := by
  rw [paperFT_mul_PX_eq]
  exact integrable_finsetSum _ (fun n _ => (integrable_paperFT_mul_cos hFk _).const_mul _)

/-- `h·ν_X` is integrable, given that `h·μ` is (μ grows like log|τ|, so this last fact needs the
decay [eq:hfbound] of h and the Stirling bound [eq:mufacts]; it is supplied by the caller). -/
theorem integrable_paperFT_mul_nuX {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hFk : Integrable (𝓕 k))
    (hμ : Integrable (fun τ : ℝ => paperFT k τ * (mu τ : ℂ))) :
    Integrable (fun τ : ℝ => paperFT k τ * (nuX (Real.exp L) τ : ℂ)) :=
  ((hμ.add (integrable_paperFT_mul_PiX hL hFk)).add (integrable_paperFT_mul_PX L hFk)).congr
    (Eventually.of_forall fun τ => by simp only [nuX, Pi.add_apply]; push_cast; ring)

/-! ## Adding up -/

/-- App. A, "Adding the three identifications gives (eq:EF)": the literature right-hand side equals
`∫ h ν_X`, `X = e^L`, for k ∈ C_c(ℝ) with `supp k ⊆ [−L, L]`, `𝓕 k` integrable and `h·μ` integrable. -/
theorem literatureRHS_eq_integral_nu {k : ℝ → ℂ} {L : ℝ} (hL : 0 < L) (hk : Continuous k)
    (hks : tsupport k ⊆ Icc (-L) L) (hFk : Integrable (𝓕 k))
    (hμ : Integrable (fun τ : ℝ => paperFT k τ * (mu τ : ℂ))) :
    literatureRHS k = ∫ τ : ℝ, paperFT k τ * (nuX (Real.exp L) τ : ℂ) := by
  have hPi := integrable_paperFT_mul_PiX hL hFk
  have hP := integrable_paperFT_mul_PX L hFk
  have hPiP : Integrable (fun τ : ℝ => paperFT k τ * (PiX (Real.exp L) τ : ℂ)
      + paperFT k τ * (PX (Real.exp L) τ : ℂ)) := hPi.add hP
  unfold literatureRHS
  rw [pole_term hL hk hks hFk, sub_eq_add_neg, prime_term hk hks hFk, gamma_term k,
    ← integral_add hPi hP, ← integral_add hPiP hμ]
  congr 1; ext τ; simp only [nuX]; push_cast; ring

/-! ## [prop:EF] from the literature form -/

/-- **Generic `[prop:EF]` from a literature-form EF**: converts a single-function literature EF
`Σ_ρ m_ρ h_k(γ_ρ) = rhs k` into the bilinear pair form `Z.W f g = ∫ h_f(τ) conj(h_g(τ)) nu(τ) dτ`
for `k = weilTest f g`, given `rhs k = ∫ h_k nu` and `Integrable (h_k · nu)`. -/
theorem prop_EF_of_lit_gen (Z : ZeroConfig) (rhs : (ℝ → ℂ) → ℂ) (nu : ℝ → ℝ)
    (hEF : ∀ k : ℝ → ℂ, ContDiff ℝ 2 k → HasCompactSupport k →
      Summable (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ)) ∧
      ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * paperFT k (gammaOf ρ) = rhs k)
    {L : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) (hgs : tsupport g ⊆ Icc (-(L / 2)) (L / 2))
    (hnuint : Integrable (fun τ : ℝ => paperFT (weilTest f g) τ * (nu τ : ℂ)))
    (hrhs : rhs (weilTest f g) = ∫ τ : ℝ, paperFT (weilTest f g) τ * (nu τ : ℂ)) :
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nu τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nu τ : ℂ) := by
  have hfc := hasCompactSupport_of_tsupport_subset hfs; have hgc := hasCompactSupport_of_tsupport_subset hgs
  obtain ⟨hsum, heq⟩ := hEF (weilTest f g) (weilTest_contDiff hf hg.continuous hfc) (weilTest_hasCompactSupport hfc hgc)
  have hfac := paperFT_weilTest hf.continuous hg.continuous hfc hgc
  have hterm : (fun ρ : Z.carrier => (Z.mult ρ : ℂ) * paperFT (weilTest f g) (gammaOf ρ)) =
      (fun ρ : Z.carrier => Z.Wsummand f g ρ) :=
    funext fun _ => by simp only [ZeroConfig.Wsummand, hfac, mul_assoc]
  have hreal : (fun τ : ℝ => paperFT (weilTest f g) τ * (nu τ : ℂ))
      = fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nu τ : ℂ) :=
    funext fun _ => by rw [hfac, Complex.conj_ofReal]
  exact ⟨hterm ▸ hsum, hreal ▸ hnuint, by rw [hrhs, hreal] at heq; rw [← heq, ZeroConfig.W, ← hterm]⟩

/-- **Main theorem.**  [eq:EFstd] (hypothesis `EF_lit`) ⟹ [eq:EF] for the pair `(f, g)`. -/
theorem prop_EF_of_lit (Z : ZeroConfig) (hEF : EF_lit Z) {L : ℝ} (hL : 0 < L) {f g : ℝ → ℂ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfs : tsupport f ⊆ Icc (-(L / 2)) (L / 2)) (hgs : tsupport g ⊆ Icc (-(L / 2)) (L / 2))
    (hFk : Integrable (𝓕 (weilTest f g)))
    (hμ : Integrable (fun τ : ℝ => paperFT (weilTest f g) τ * (mu τ : ℂ))) :
    Summable (fun ρ : Z.carrier => Z.Wsummand f g ρ) ∧
    Integrable (fun τ : ℝ => paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ)) ∧
    Z.W f g = ∫ τ : ℝ, paperFT f τ * conj (paperFT g τ) * (nuX (Real.exp L) τ : ℂ) :=
  prop_EF_of_lit_gen Z literatureRHS (nuX (Real.exp L)) hEF hf hg hfs hgs
    (integrable_paperFT_mul_nuX hL hFk hμ)
    (literatureRHS_eq_integral_nu hL
      (weilTest_contDiff hf hg.continuous (hasCompactSupport_of_tsupport_subset hfs)).continuous
      (tsupport_weilTest_subset hfs hgs) hFk hμ)

end EF
end Zeta23
