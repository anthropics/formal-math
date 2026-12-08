/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/ZeroFree.lean — (F2): every zero of ξ′ lies in the open critical strip.

TARGETS (interface: Zeta23/XiPrime/ExplicitFormula.lean §2):
  re_logDeriv_xi_pos            : 1 ≤ Re s → 0 < Re ξ′/ξ(s)
  xiDeriv_ne_zero_of_one_le_re  : 1 ≤ Re s → ξ′(s) ≠ 0
  xiDeriv_ne_zero_of_re_nonpos  : Re s ≤ 0 → ξ′(s) ≠ 0
  xiDerivZerosInStrip_holds     : XiDerivZerosInStrip
all four in namespace Zeta23.XiPrime; every auxiliary statement lives in Zeta23.XiPrime.ZeroFree.

ROUTE (Hadamard-free; no product formula for ξ is used).  Fix s with ξ(s) ≠ 0, put s′ := reflect s
= 1 − s̄ and the weight  wt s w := 1/(s − w) − 1/(s′ − w)  (two simple poles, O(|w|⁻²) at ∞).
(1) Weighted argument principle with a MEROMORPHIC weight (generic, on top of
    Zeta23.Analytic.residueTheorem_finset): (1/2πi)∮ g·f′/f = Σ_{zeros ρ} ord_ρ(f) g(ρ) + Σ_{poles q of g} r_q f′/f(q).
(2) Applied to f = ξ (entire; zeros = nontrivial zeros of ζ with the same order) and g = wt s on the
    SQUARE [1 − R, R] × [−R, R] at a good height R = R_j of Zeta23.WeilEF.good_heights:
      (1/2πi)∮ = Σ_{|γ_ρ|<R} m_ρ wt s ρ − ξ′/ξ(s) + ξ′/ξ(s′).
(3) The whole border integral → 0 as j → ∞: on the border |wt s| ≤ 4|s − s′|/R² while
    |ξ′/ξ| ≤ C(log²(j+10) + log(2+R)) (good heights + Γℝ′/Γℝ growth in the strip; Stirling for ψ and
    |ζ′/ζ| bounded to the right of 3/2; the functional equation ξ′/ξ(1−w) = −ξ′/ξ(w) to the left),
    and the perimeter is 8R − 2: total O(log²j / j).  [Growing the square kills the vertical sides
    directly, so no full-line integrals are needed, as opposed to sending R → ∞ at fixed width and
    then the width → ∞.]
    The finite zero sums → the tsum over Zeta23.zetaZeroConfig (|wt s ρ| ≤ C_s/(1+|γ_ρ|²) and
    Zeta23.WeilEF.zero_sum_inv_sq).  Hence  ξ′/ξ(s) − ξ′/ξ(s′) = Σ'_ρ m_ρ wt s ρ.
(4) Symmetry: ξ′/ξ(s′) = −conj ξ′/ξ(s), so the left side is 2 Re ξ′/ξ(s); and
    Re wt s ρ = Re 1/(s−ρ) + Re 1/(s − reflect ρ), so reindexing by the involution ρ ↦ reflect ρ of the
    zero set gives  Re ξ′/ξ(s) = Σ'_ρ m_ρ (σ − β)/|s − ρ|²  (re_logDeriv_xi_eq_tsum).
(5) For σ ≥ 1 every term is > 0 (β < 1) and a zero exists (Riemann–von Mangoldt), so Re ξ′/ξ(s) > 0 and
    ξ′(s) = ξ(s)·ξ′/ξ(s) ≠ 0; σ ≤ 0 follows from ξ′(1−s) = −ξ′(s) (Seam.xiDeriv_one_sub).
-/
import Zeta23.XiPrime.ExplicitFormula
import Zeta23.RvM.Statement
import Zeta23.Assembly

open scoped BigOperators ComplexConjugate
open Complex MeasureTheory Set Filter Topology Asymptotics

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroFree

/-! ## §A. Generic residue calculus: a meromorphic weight against f′/f; an ML bound -/

/-- Near a zero ρ of finite order of an analytic f, with a weight g analytic at ρ:
g·f′/f − ord_ρ(f)·g(ρ)/(· − ρ) is bounded on a punctured neighbourhood of ρ. -/
theorem isBigO_mul_logDeriv_near_zero {f g : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hord : analyticOrderAt f ρ ≠ ⊤) (hg : AnalyticAt ℂ g ρ) :
    ((fun s => g s * logDeriv f s) - fun s => (analyticOrderNatAt f ρ : ℂ) * g ρ / (s - ρ))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  obtain ⟨h, hh, hh0, hfh⟩ := hf.analyticOrderAt_ne_top.mp hord
  have hexp : ∀ᶠ s in 𝓝[≠] ρ,
      (analyticOrderNatAt f ρ : ℂ) * ((g s - g ρ) / (s - ρ)) + g s * logDeriv h s
        = ((fun s => g s * logDeriv f s) - fun s =>
            (analyticOrderNatAt f ρ : ℂ) * g ρ / (s - ρ)) s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hfh.eventually_nhds,
      mem_nhdsWithin_of_mem_nhds (hh.continuousAt.eventually_ne hh0),
      mem_nhdsWithin_of_mem_nhds hh.eventually_analyticAt] with s hs hfs hhs hhas
    have hsρ : s - ρ ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    have hfs' : f =ᶠ[𝓝 s] fun x => (x - ρ) ^ analyticOrderNatAt f ρ * h x :=
      Filter.Eventually.mono hfs fun x hx => by simpa [smul_eq_mul] using hx
    have hld : logDeriv f s = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) + logDeriv h s := by
      rw [show logDeriv f s = logDeriv (fun s => (s - ρ) ^ analyticOrderNatAt f ρ * h s) s by
            simp only [logDeriv_apply, hfs'.deriv_eq, hfs'.eq_of_nhds],
        logDeriv_mul (f := fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ) (g := h) s
          (pow_ne_zero _ hsρ) hhs (by fun_prop) hhas.differentiableAt,
        show logDeriv (fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ) s
            = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) by
          rw [show (fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ)
              = (· ^ analyticOrderNatAt f ρ) ∘ (· - ρ) from rfl,
            logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]; simp]
    simp only [Pi.sub_apply, hld]; ring
  have hslope : Tendsto (fun s => (g s - g ρ) / (s - ρ)) (𝓝[≠] ρ) (𝓝 (deriv g ρ)) := by
    simpa only [slope_fun_def_field] using hasDerivAt_iff_tendsto_slope.mp hg.differentiableAt.hasDerivAt
  have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] ρ) (𝓝 (g ρ * logDeriv h ρ)) :=
    (hg.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0) :
      ContinuousAt (fun s => g s * (deriv h s / h s)) ρ).tendsto.mono_left nhdsWithin_le_nhds
  exact (((hslope.const_mul (analyticOrderNatAt f ρ : ℂ)).add hcont).isBigO_one ℂ).congr'
    hexp EventuallyEq.rfl

/-- Near a simple pole q of the weight g (principal part r/(· − q)), with F differentiable at q:
g·F − r·F(q)/(· − q) is bounded on a punctured neighbourhood of q. -/
theorem isBigO_mul_near_weightPole {F g : ℂ → ℂ} {q r : ℂ} (hF : DifferentiableAt ℂ F q)
    (hg : (g - fun s => r / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ)) :
    ((fun s => g s * F s) - fun s => r * F q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
  have hslope : Tendsto (fun s => (F s - F q) / (s - q)) (𝓝[≠] q) (𝓝 (deriv F q)) := by
    simpa only [slope_fun_def_field] using hasDerivAt_iff_tendsto_slope.mp hF.hasDerivAt
  have h1 : (fun s => (g - fun s => r / (s - q)) s * F s) =O[𝓝[≠] q] (1 : ℂ → ℂ) := by
    simpa only [Pi.one_apply, mul_one, Pi.one_def] using
      hg.mul ((hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ)
  refine (h1.add ((hslope.const_mul r).isBigO_one ℂ)).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsq : s - q ≠ 0 := sub_ne_zero.mpr hs
  simp only [Pi.sub_apply]; field_simp; ring

/-- **Weighted argument principle with a meromorphic weight.**  f analytic on a neighbourhood of
every point of the closed rectangle and nonvanishing on its border, Z its (finite) zero set there;
g analytic on the rectangle off a finite set Q of interior points, disjoint from Z, with principal
part r q/(· − q) at q ∈ Q.  Then
(1/2πi)∮ g·f′/f = Σ_{ρ∈Z} ord_ρ(f)·g(ρ) + Σ_{q∈Q} r q·(f′/f)(q). -/
theorem rectangleIntegral_mul_logDeriv_weightPoles {f g : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (Z Q : Finset ℂ) (hZQ : Disjoint Z Q)
    (hQint : ∀ q ∈ Q, Rectangle z w ∈ 𝓝 q)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w))
    (hg : ∀ p ∈ Rectangle z w \ (Q : Set ℂ), AnalyticAt ℂ g p)
    (hborder : ∀ p ∈ RectangleBorder z w, f p ≠ 0)
    (hZ : ∀ p ∈ Rectangle z w, f p = 0 ↔ p ∈ Z) (hZsub : (Z : Set ℂ) ⊆ Rectangle z w)
    (r : ℂ → ℂ) (hnear : ∀ q ∈ Q, (g - fun s => r q / (s - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ)) :
    RectangleIntegral' (fun s => g s * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ + ∑ q ∈ Q, r q * logDeriv f q := by
  classical
  have hZnotQ : ∀ ρ ∈ Z, ρ ∉ Q := fun ρ hρ => Finset.disjoint_left.mp hZQ hρ
  have hQnotZ : ∀ q ∈ Q, q ∉ Z := fun q hq hqZ => Finset.disjoint_left.mp hZQ hqZ hq
  have hzB : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))
  have hord : ∀ ρ ∈ Z, analyticOrderAt f ρ ≠ ⊤ := fun ρ hρ =>
    hf.analyticOrderAt_ne_top_of_isPreconnected (by rw [rectangle_eq_convexHull]; exact (convex_convexHull ℝ _).isPreconnected)
      (rectangleBorder_subset_rectangle z w hzB) (hZsub hρ)
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr (hborder z hzB))]; exact ENat.zero_ne_top)
  let A : ℂ → ℂ := fun p => if p ∈ Q then r p * logDeriv f p else (analyticOrderNatAt f p : ℂ) * g p
  have hint : ∀ p ∈ Z ∪ Q, Rectangle z w ∈ 𝓝 p := fun p hp =>
    (Finset.mem_union.mp hp).elim
      (fun hρ => rectangle_mem_nhds_of_mem_of_not_mem_border hre him (hZsub hρ)
        fun h => hborder p h ((hZ p (hZsub hρ)).mpr hρ)) (hQint p)
  have hholo : DifferentiableOn ℂ (fun s => g s * logDeriv f s)
      (Rectangle z w \ ((Z ∪ Q : Finset ℂ) : Set ℂ)) := fun s hs =>
    ((hg s ⟨hs.1, fun h => hs.2 (by simp [h])⟩).differentiableAt.mul
      ((hf s hs.1).deriv.differentiableAt.div (hf s hs.1).differentiableAt
        fun h => hs.2 (by simp [(hZ s hs.1).mp h]))).differentiableWithinAt
  have hnear_all : ∀ p ∈ Z ∪ Q,
      ((fun s => g s * logDeriv f s) - fun s => A p / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := fun p hp => by
    rcases Finset.mem_union.mp hp with hρ | hq
    · rw [show A p = (analyticOrderNatAt f p : ℂ) * g p by simp [A, hZnotQ p hρ]]
      exact isBigO_mul_logDeriv_near_zero (hf p (hZsub hρ)) (hord p hρ)
        (hg p ⟨hZsub hρ, by simpa using hZnotQ p hρ⟩)
    · rw [show A p = r p * logDeriv f p by simp [A, hq]]
      have hpR : p ∈ Rectangle z w := mem_of_mem_nhds (hQint p hq)
      exact isBigO_mul_near_weightPole (F := logDeriv f)
        ((hf p hpR).deriv.differentiableAt.div (hf p hpR).differentiableAt
          fun h => hQnotZ p hq ((hZ p hpR).mp h)) (hnear p hq)
  rw [Zeta23.Analytic.residueTheorem_finset (f := fun s => g s * logDeriv f s) hre him
    (Z ∪ Q) A hint hholo hnear_all, Finset.sum_union hZQ]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => by simp [A, hZnotQ p hp]
  · exact Finset.sum_congr rfl fun p hp => by simp [A, hp]

/-- **ML bound** for a rectangle integral: ‖∮ f‖ ≤ (sup_border ‖f‖) · (perimeter). -/
theorem norm_rectangleIntegral_le {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {M : ℝ} (hf : ∀ p ∈ RectangleBorder z w, ‖f p‖ ≤ M) :
    ‖RectangleIntegral f z w‖ ≤ M * (2 * (w.re - z.re) + 2 * (w.im - z.im)) := by
  have hH : ∀ y : ℝ, (∀ x ∈ Set.uIcc z.re w.re, ((x : ℂ) + y * I) ∈ RectangleBorder z w) →
      ‖HIntegral f z.re w.re y‖ ≤ M * (w.re - z.re) := fun y hy => by
    simpa [HIntegral, abs_of_nonneg (sub_nonneg.mpr hre)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := z.re) (b := w.re) (C := M)
        (f := fun x : ℝ => f (x + y * I)) (fun x hx => hf _ (hy x (Set.uIoc_subset_uIcc hx)))
  have hV : ∀ x : ℝ, (∀ y ∈ Set.uIcc z.im w.im, ((x : ℂ) + y * I) ∈ RectangleBorder z w) →
      ‖VIntegral f x z.im w.im‖ ≤ M * (w.im - z.im) := fun x hx => by
    rw [VIntegral, norm_smul, Complex.norm_I, one_mul]
    simpa [abs_of_nonneg (sub_nonneg.mpr him)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := z.im) (b := w.im) (C := M)
        (f := fun y : ℝ => f (x + y * I)) (fun y hy => hf _ (hx y (Set.uIoc_subset_uIcc hy)))
  unfold RectangleIntegral
  linarith [hH z.im (fun _ hx => mapsTo_rectangleBorder_left_im z w hx),
    hH w.im (fun _ hx => mapsTo_rectangleBorder_right_im z w hx),
    hV w.re (fun _ hy => mapsTo_rectangleBorder_right_re z w hy),
    hV z.re (fun _ hy => mapsTo_rectangleBorder_left_re z w hy),
    norm_sub_le (HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im + VIntegral f w.re z.im w.im)
      (VIntegral f z.re z.im w.im),
    norm_add_le (HIntegral f z.re w.re z.im - HIntegral f z.re w.re w.im) (VIntegral f w.re z.im w.im),
    norm_sub_le (HIntegral f z.re w.re z.im) (HIntegral f z.re w.re w.im)]

/-! ## §B. Facts about ξ: zeros, orders, symmetries of ξ′/ξ -/

/-- The zeros of ξ are exactly the nontrivial zeros of ζ (ξ(0) = ξ(1) = 1/2; off {0,1},
ξ = s(s−1)/2·Λ and the zeros of Λ are the nontrivial zeros of ζ). -/
theorem xi_eq_zero_iff (s : ℂ) : xi s = 0 ↔ IsNontrivialZero s := by
  by_cases h0 : s = 0
  · subst h0; exact ⟨fun h => by simp [xi] at h, fun ⟨_, h, _⟩ => by simp at h⟩
  by_cases h1 : s = 1
  · subst h1; exact ⟨fun h => by simp [xi] at h, fun ⟨_, _, h⟩ => by simp at h⟩
  rw [xi_eq s h0 h1, mul_eq_zero, ← Zeta23.RvM.completedRiemannZeta_eq_zero_iff]
  simp [div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero]

theorem xi_eventuallyEq {ρ : ℂ} (h0 : ρ ≠ 0) (h1 : ρ ≠ 1) :
    xi =ᶠ[𝓝 ρ] fun s => s * (s - 1) / 2 * completedRiemannZeta s := by
  filter_upwards [isOpen_compl_singleton.mem_nhds h0, isOpen_compl_singleton.mem_nhds h1]
    with s hs0 hs1
  exact xi_eq s (by simpa using hs0) (by simpa using hs1)

/-- At a nontrivial zero, ord(ξ) = ord(Λ) = ord(ζ) = zeroMult. -/
theorem analyticOrderNatAt_xi {ρ : ℂ} (hρ : IsNontrivialZero ρ) :
    analyticOrderNatAt xi ρ = zeroMult ρ := by
  have h0 : ρ ≠ 0 := fun h => by have := hρ.2.1; simp [h] at this
  have h1 : ρ ≠ 1 := fun h => by have := hρ.2.2; simp [h] at this
  have hp : AnalyticAt ℂ (fun s : ℂ => s * (s - 1) / 2) ρ :=
    (by fun_prop : Differentiable ℂ (fun s : ℂ => s * (s - 1) / 2)).analyticAt ρ
  rw [← Zeta23.RvM.analyticOrderNatAt_completedRiemannZeta hρ.2.1 h1, analyticOrderNatAt,
    analyticOrderAt_congr (xi_eventuallyEq h0 h1),
    show (fun s : ℂ => s * (s - 1) / 2 * completedRiemannZeta s)
      = (fun s : ℂ => s * (s - 1) / 2) * completedRiemannZeta from rfl,
    analyticOrderAt_mul hp (Zeta23.RvM.analyticAt_completedRiemannZeta h0 h1),
    hp.analyticOrderAt_eq_zero.mpr (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero), zero_add]
  rfl

/-- ξ′/ξ(1 − s) = −ξ′/ξ(s). -/
theorem logDeriv_xi_one_sub (s : ℂ) : logDeriv xi (1 - s) = -logDeriv xi s := by
  have key := logDeriv_comp (x := s) (xi_differentiable (1 - s))
    ((differentiableAt_const _).sub differentiableAt_id)
  rw [show xi ∘ (fun u : ℂ => 1 - u) = xi from funext fun u => xi_one_sub u,
    deriv_const_sub, deriv_id''] at key
  linear_combination key

/-- ξ′/ξ(s̄) = conj ξ′/ξ(s). -/
theorem logDeriv_xi_conj (s : ℂ) : logDeriv xi (conj s) = conj (logDeriv xi s) := by
  rw [logDeriv_apply, logDeriv_apply, show deriv xi = xiDeriv from rfl, xiDeriv_conj, xi_conj,
    ← map_div₀]

/-- ξ(1 − s̄) = conj ξ(s). -/
theorem xi_reflect (s : ℂ) : xi (reflect s) = conj (xi s) := by rw [reflect, xi_one_sub, xi_conj]

/-- ξ′/ξ(1 − s̄) = −conj ξ′/ξ(s). -/
theorem logDeriv_xi_reflect (s : ℂ) : logDeriv xi (reflect s) = -conj (logDeriv xi s) := by
  rw [reflect, logDeriv_xi_one_sub, logDeriv_xi_conj]

/-! ## §C. Growth of ξ′/ξ on the contour -/

/-- iterated functional equation: ψ(z + n) = ψ(z) + Σ_{k<n} 1/(z + k)  (Re z > 0). -/
theorem digamma_add_nat {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Complex.digamma (z + n) = Complex.digamma z + ∑ k ∈ Finset.range n, 1 / (z + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ∀ m : ℕ, z + n ≠ -(m : ℂ) := fun m h => by
      have := congrArg Complex.re h; simp at this
      linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, ← add_assoc, Complex.digamma_apply_add_one _ hne, ih, Finset.sum_range_succ, one_div]; ring

private lemma add_const_le_mul_log {a c x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    c * Real.log (2 + x) + a ≤ (c + a / Real.log 2) * Real.log (2 + x) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hL : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log two_pos (by linarith)
  have : a ≤ (a / Real.log 2) * Real.log (2 + x) := by
    nth_rw 1 [← div_mul_cancel₀ a hlog2.ne']; exact mul_le_mul_of_nonneg_left hL (by positivity)
  linarith

/-- ψ grows logarithmically on Re z ≥ 1/2: shift z into `[1/2, 3/2)` via `digamma_add_nat`,
apply `WeilEF.digamma_growth_wide`, and bound the harmonic shift by `2(1 + log(2 + ‖z‖))`. -/
theorem norm_digamma_le : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 ≤ z.re →
    ‖Complex.digamma z‖ ≤ C * Real.log (2 + ‖z‖) := by
  obtain ⟨Cw, hCw, hwide⟩ := Zeta23.WeilEF.digamma_growth_wide
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Cw + 2 + 2 / Real.log 2, by positivity, fun z hz => ?_⟩
  have hL0 : 0 < Real.log (2 + ‖z‖) := hlog2.trans_le (Real.log_le_log two_pos (by linarith [norm_nonneg z]))
  set n : ℕ := ⌊z.re - 1 / 2⌋₊
  set z₀ : ℂ := z - n
  have hfl : (n : ℝ) ≤ z.re - 1 / 2 := Nat.floor_le (by linarith)
  have hfl2 : z.re - 1 / 2 < n + 1 := Nat.lt_floor_add_one (z.re - 1 / 2)
  have hz₀re : z₀.re = z.re - n := by simp [z₀]
  have hψ0 : ‖Complex.digamma z₀‖ ≤ Cw * Real.log (2 + ‖z‖) :=
    (hwide z₀ (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (by simp only [z₀, Complex.sub_im, Complex.natCast_im, sub_zero]; linarith [Complex.abs_im_le_norm z])) hCw.le)
  have hterm : ∀ k ∈ Finset.range n, ‖1 / (z₀ + (k : ℂ))‖ ≤ 2 * (1 / ((k : ℝ) + 1)) := fun k _ => by
    have hnk : z₀.re + k ≤ ‖z₀ + (k : ℂ)‖ := by
      simpa [abs_of_pos (show 0 < z₀.re + k by linarith [Nat.cast_nonneg (α := ℝ) k])] using Complex.abs_re_le_norm (z₀ + (k : ℂ))
    rw [norm_div, norm_one, mul_one_div, div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlogn : Real.log n ≤ Real.log (2 + ‖z‖) :=
    (Nat.eq_zero_or_pos n).elim (fun h => by rw [h]; simpa using hL0.le) fun hpos =>
      Real.log_le_log (by exact_mod_cast hpos) (by linarith [le_trans (le_abs_self z.re) (Complex.abs_re_le_norm z)])
  have hsum : ‖∑ k ∈ Finset.range n, 1 / (z₀ + (k : ℂ))‖ ≤ 2 * (1 + Real.log (2 + ‖z‖)) :=
    ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)).trans
      (by rw [← Finset.mul_sum, ← Zeta23.DigammaSeries.harmonic_cast_eq]; linarith [harmonic_le_one_add_log n])
  rw [show Complex.digamma z = Complex.digamma z₀ + ∑ k ∈ Finset.range n, 1 / (z₀ + k) by
    rw [show z = z₀ + n by simp [z₀]]; exact digamma_add_nat (by linarith) n]
  exact ((norm_add_le _ _).trans (by linarith)).trans (add_const_le_mul_log (by norm_num) (norm_nonneg z))

/-- ‖Γℝ′/Γℝ(w)‖ ≤ C log(2 + |w|) for Re w ≥ 1. -/
theorem norm_logDeriv_Gammaℝ_le_far : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 1 ≤ w.re →
    ‖logDeriv Complex.Gammaℝ w‖ ≤ C * Real.log (2 + ‖w‖) := by
  obtain ⟨C, hC, hψ⟩ := norm_digamma_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨C / 2 + (Real.log Real.pi / 2) / Real.log 2, by positivity, fun w hw => ?_⟩
  rw [Zeta23.RvM.logDeriv_Gammaℝ (by linarith)]
  have h1 : ‖-(Real.log Real.pi : ℂ) / 2‖ = Real.log Real.pi / 2 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogπ, Complex.norm_ofNat]
  have h2 : ‖(1 / 2 : ℂ) * Complex.digamma (w / 2)‖ ≤ C / 2 * Real.log (2 + ‖w‖) := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith [(hψ (w / 2) (by simp; linarith)).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (show 2 + ‖w / 2‖ ≤ 2 + ‖w‖ by rw [norm_div, Complex.norm_ofNat]; linarith [norm_nonneg w])) hC.le)]
  exact ((norm_add_le _ _).trans (by linarith)).trans (add_const_le_mul_log (by positivity) (norm_nonneg w))

/-- ‖ζ′/ζ(w)‖ ≤ Σ Λ(n) n^{−3/2} for Re w ≥ 3/2. -/
theorem norm_logDeriv_zeta_le_far : ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv riemannZeta w‖ ≤ M := by
  set a : ℕ → ℂ := fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) with ha
  have hsum : Summable (fun n : ℕ => ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; norm_num))
  refine ⟨∑' n : ℕ, ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖, tsum_nonneg fun _ => norm_nonneg _, fun w hw => ?_⟩
  have hle : ∀ n : ℕ, ‖LSeries.term a w n‖ ≤ ‖LSeries.term a ((3 / 2 : ℝ) : ℂ) n‖ := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [LSeries.term_zero]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp only [hn.ne', if_false, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hw)
  have hsum' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum
  rw [show logDeriv riemannZeta w = -LSeries a w by
    rw [logDeriv, Pi.div_apply, ha, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by linarith)]; ring,
    norm_neg, LSeries]
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hle hsum)

/-- ‖ξ′/ξ(w)‖ ≤ C log(2 + |w|) for Re w ≥ 3/2  (ξ′/ξ = Γℝ′/Γℝ + 1/w + 1/(w−1) + ζ′/ζ). -/
theorem norm_logDeriv_xi_le_far : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, 3 / 2 ≤ w.re →
    ‖logDeriv xi w‖ ≤ C * Real.log (2 + ‖w‖) := by
  obtain ⟨C, hC, hΓ⟩ := norm_logDeriv_Gammaℝ_le_far
  obtain ⟨M, hM0, hζ⟩ := norm_logDeriv_zeta_le_far
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C + (3 + M) / Real.log 2, by positivity, fun w hw => ?_⟩
  have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw; norm_num at hw
  rw [logDeriv_xi_eq (by linarith) hw1 (riemannZeta_ne_zero_of_one_le_re (by linarith)), Lfn]
  have hn1 : ‖1 / w‖ ≤ 1 := by
    rw [norm_div, norm_one, div_le_one (by linarith [le_trans (le_abs_self w.re) (Complex.abs_re_le_norm w)])]
    linarith [le_trans (le_abs_self w.re) (Complex.abs_re_le_norm w)]
  have hn2 : ‖1 / (w - 1)‖ ≤ 2 := by
    have h := Complex.abs_re_le_norm (w - 1); rw [Complex.sub_re, Complex.one_re, abs_of_pos (by linarith)] at h
    rw [norm_div, norm_one, div_le_iff₀ (by linarith)]; linarith
  exact (show ‖logDeriv Gammaℝ w + 1 / w + 1 / (w - 1) + logDeriv riemannZeta w‖ ≤ C * Real.log (2 + ‖w‖) + (3 + M) by
    linarith [norm_add_le (logDeriv Gammaℝ w + 1 / w + 1 / (w - 1)) (logDeriv riemannZeta w),
      norm_add_le (logDeriv Gammaℝ w + 1 / w) (1 / (w - 1)), norm_add_le (logDeriv Gammaℝ w) (1 / w),
      hΓ w (by linarith), hζ w hw]).trans (add_const_le_mul_log (by positivity) (norm_nonneg w))

/-- On the horizontal segments Im w = ±R, −1/2 ≤ Re w ≤ 3/2 of a good height R (ζ ≠ 0 and
‖ζ′/ζ‖ ≤ L on Im = ±R, 1/2 ≤ Re ≤ 2): ‖ξ′/ξ(w)‖ ≤ C (L + log(2 + R)). -/
theorem norm_logDeriv_xi_le_goodHeight : ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℝ), 1 ≤ L → 1 ≤ R →
    (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ L) →
    ∀ w : ℂ, (w.im = R ∨ w.im = -R) → -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖logDeriv xi w‖ ≤ C * (L + Real.log (2 + R)) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := Zeta23.WeilEF.norm_logDeriv_Gammaℝ_le
  refine ⟨CΓ + 3, by positivity, fun L R hL hR hgood => ?_⟩
  have aux : ∀ w : ℂ, (w.im = R ∨ w.im = -R) → 1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖logDeriv xi w‖ ≤ (CΓ + 3) * (L + Real.log (2 + R)) := fun w him h1 h2 => by
    have habs : |w.im| = R := by rcases him with h | h <;> simp [h, abs_of_pos (by linarith : 0 < R)]
    have hw1 : w ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at habs; linarith
    obtain ⟨hζne, hζb⟩ := hgood w him h1 (by linarith)
    rw [logDeriv_xi_eq (by linarith) hw1 hζne, Lfn]
    have hn1 : ‖1 / w‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (by linarith [habs ▸ Complex.abs_im_le_norm w])]
      linarith [habs ▸ Complex.abs_im_le_norm w]
    have hn2 : ‖1 / (w - 1)‖ ≤ 1 := by
      have : R ≤ ‖w - 1‖ := by simpa [habs] using Complex.abs_im_le_norm (w - 1)
      rw [norm_div, norm_one, div_le_one (by linarith)]; linarith
    have hG : ‖logDeriv Gammaℝ w‖ ≤ CΓ * Real.log (2 + R) := by
      simpa [Complex.re_add_im, habs] using hΓ w.re w.im h1 h2
    have hlog0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
    nlinarith [norm_add_le (logDeriv Gammaℝ w + 1 / w + 1 / (w - 1)) (logDeriv riemannZeta w),
      norm_add_le (logDeriv Gammaℝ w + 1 / w) (1 / (w - 1)), norm_add_le (logDeriv Gammaℝ w) (1 / w)]
  intro w him h1 h2
  rcases le_or_gt (1 / 2 : ℝ) w.re with hre | hre; · exact aux w him hre h2
  rw [← norm_neg, ← logDeriv_xi_one_sub]
  exact aux (1 - w) (him.elim (fun h => Or.inr (by simp [h])) (fun h => Or.inl (by simp [h])))
    (by simp; linarith) (by simp; linarith)

/-- lower-left corner of the square contour [1 − R, R] × [−R, R]. -/
def zc (R : ℝ) : ℂ := ((1 - R : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I

/-- upper-right corner of the square contour [1 − R, R] × [−R, R]. -/
def wc (R : ℝ) : ℂ := ((R : ℝ) : ℂ) + ((R : ℝ) : ℂ) * I

@[simp] theorem zc_re (R : ℝ) : (zc R).re = 1 - R := by simp [zc]
@[simp] theorem zc_im (R : ℝ) : (zc R).im = -R := by simp [zc]
@[simp] theorem wc_re (R : ℝ) : (wc R).re = R := by simp [wc]
@[simp] theorem wc_im (R : ℝ) : (wc R).im = R := by simp [wc]

private lemma mem_rectangleBorder_zc_wc {R : ℝ} {p : ℂ} (hp : p ∈ RectangleBorder (zc R) (wc R)) :
    p.im = -R ∨ p.re = 1 - R ∨ p.im = R ∨ p.re = R := by
  simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm, Set.mem_singleton_iff,
    zc_re, zc_im, wc_re, wc_im] at hp
  tauto

/-- ‖ξ′/ξ‖ ≤ C (L + log(2 + R)) on the whole border of the square at a good height R ≥ 2. -/
theorem norm_logDeriv_xi_le_border : ∃ C : ℝ, 0 < C ∧ ∀ (L R : ℝ), 1 ≤ L → 2 ≤ R →
    (∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ L) →
    ∀ p ∈ RectangleBorder (zc R) (wc R), ‖logDeriv xi p‖ ≤ C * (L + Real.log (2 + R)) := by
  obtain ⟨C₁, hC₁, hmid⟩ := norm_logDeriv_xi_le_goodHeight
  obtain ⟨C₂, hC₂, hfar⟩ := norm_logDeriv_xi_le_far
  refine ⟨C₁ + 2 * C₂, by positivity, fun L R hL hR hgood p hp => ?_⟩
  have hlog0 : 0 ≤ Real.log (2 + R) := Real.log_nonneg (by linarith)
  have hmem : (1 - R ≤ p.re ∧ p.re ≤ R) ∧ (-R ≤ p.im ∧ p.im ≤ R) := by
    simpa only [Rectangle, Complex.mem_reProdIm, zc_re, zc_im, wc_re, wc_im,
      Set.uIcc_of_le (show (1 - R : ℝ) ≤ R by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc]
      using rectangleBorder_subset_rectangle _ _ hp
  have hpn : ‖p‖ ≤ 2 * R := by
    linarith [Complex.norm_le_abs_re_add_abs_im p, abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩,
      abs_le.mpr ⟨hmem.2.1, hmem.2.2⟩]
  have hR' : ∀ q : ℂ, ‖q‖ ≤ 2 * R + 2 → 3 / 2 ≤ q.re →
      ‖logDeriv xi q‖ ≤ 2 * C₂ * Real.log (2 + R) := fun q hq hre => by
    have hlogq : Real.log (2 + ‖q‖) ≤ 2 * Real.log (2 + R) := by
      rw [show 2 * Real.log (2 + R) = Real.log ((2 + R) ^ 2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by positivity) (by nlinarith [norm_nonneg q])
    nlinarith [hfar q hre]
  rcases le_or_gt (3 / 2 : ℝ) p.re with h1 | h1; · nlinarith [hR' p (by linarith) h1]
  rcases le_or_gt p.re (-1 / 2 : ℝ) with h2 | h2
  · rw [← norm_neg, ← logDeriv_xi_one_sub]
    nlinarith [hR' (1 - p) (by linarith [norm_sub_le (1 : ℂ) p, norm_one (α := ℂ)]) (by simp; linarith)]
  have him : p.im = R ∨ p.im = -R := by
    rcases mem_rectangleBorder_zc_wc hp with h | h | h | h
    exacts [Or.inr h, by linarith, Or.inl h, by linarith]
  nlinarith [hmid L R hL (by linarith) hgood p him (by linarith) (by linarith)]

/-- the weight: wt s w = 1/(s − w) − 1/(s′ − w), s′ = reflect s = 1 − s̄. -/
def wt (s w : ℂ) : ℂ := 1 / (s - w) - 1 / (reflect s - w)

theorem wt_eq (s w : ℂ) (h1 : s - w ≠ 0) (h2 : reflect s - w ≠ 0) :
    wt s w = (reflect s - s) / ((s - w) * (reflect s - w)) := by unfold wt; field_simp; ring

/-- on the border of the square, |wt s| ≤ 4|s − s′|/R² once R ≥ 2|s| + 4. -/
theorem norm_wt_le_border {s : ℂ} {R : ℝ} (hR : 2 * ‖s‖ + 4 ≤ R) :
    ∀ p ∈ RectangleBorder (zc R) (wc R), ‖wt s p‖ ≤ 4 * ‖s - reflect s‖ / R ^ 2 := by
  have hR0 : 0 < R := by linarith [norm_nonneg s]
  have hdist : ∀ a : ℂ, 2 * ‖a‖ + 2 ≤ R → ∀ p ∈ RectangleBorder (zc R) (wc R), R / 2 ≤ ‖a - p‖ := fun a ha p hp => by
    have hare' := abs_le.mp (Complex.abs_re_le_norm a)
    have haim' := abs_le.mp (Complex.abs_im_le_norm a)
    have h1 := abs_le.mp (show |a.re - p.re| ≤ ‖a - p‖ by simpa [Complex.sub_re] using Complex.abs_re_le_norm (a - p))
    have h2 := abs_le.mp (show |a.im - p.im| ≤ ‖a - p‖ by simpa [Complex.sub_im] using Complex.abs_im_le_norm (a - p))
    rcases mem_rectangleBorder_zc_wc hp with h' | h' | h' | h' <;> linarith
  intro p hp
  have hrs : ‖reflect s‖ ≤ 1 + ‖s‖ := by
    simpa [reflect, Complex.norm_conj] using norm_sub_le (1 : ℂ) (conj s)
  have d1 := hdist s (by linarith) p hp
  have d2 := hdist (reflect s) (by linarith) p hp
  rw [wt_eq s p (norm_pos_iff.mp (by linarith)) (norm_pos_iff.mp (by linarith)),
    norm_div, norm_mul, norm_sub_rev (reflect s) s,
    div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by positivity)]
  nlinarith [mul_le_mul d1 d2 (by positivity) (norm_nonneg _), norm_nonneg (s - reflect s)]

/-! ## §D. The square identity at a good height -/

/-- Principal part of `wt s` near a pole `q ∈ {s, reflect s}`: subtracting `r/(w - q)` leaves
the other simple-pole term `c/(a - w)`, which is continuous at `q ≠ a`. -/
private lemma isBigO_sub_one_div_of_ne {a q : ℂ} (hne : a ≠ q) (c : ℂ) :
    (fun w : ℂ => c / (a - w)) =O[𝓝[≠] q] (1 : ℂ → ℂ) :=
  ((continuousAt_const.div (by fun_prop) (sub_ne_zero.mpr hne)).tendsto.mono_left
    nhdsWithin_le_nhds).isBigO_one ℂ

/-- **Square identity.**  ξ(s) ≠ 0, Re s ≠ 1/2, R ≥ |s| + 2 with ζ ≠ 0 on Im = ±R, 1/2 ≤ Re ≤ 2:
(1/2πi)∮_{∂([1−R,R]×[−R,R])} wt s · ξ′/ξ = Σ_{|Im ρ| < R} m_ρ wt s ρ − ξ′/ξ(s) + ξ′/ξ(reflect s). -/
theorem square_identity {s : ℂ} (hxi : xi s ≠ 0) (hs : s.re ≠ 1 / 2) {R : ℝ} (hR : ‖s‖ + 2 ≤ R)
    (hζ : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → 1 / 2 ≤ p.re → p.re ≤ 2 → riemannZeta p ≠ 0) :
    ∃ Z : Finset ℂ, ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc R) (wc R)
        = (∑ ρ ∈ Z, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s + logDeriv xi (reflect s) := by
  classical
  have hσ := abs_le.mp (Complex.abs_re_le_norm s)
  have ht := abs_le.mp (Complex.abs_im_le_norm s)
  have hR1 : 2 ≤ R := by linarith [norm_nonneg s]
  have hre : (zc R).re ≤ (wc R).re := by simp; linarith
  have him : (zc R).im ≤ (wc R).im := by simp; linarith
  have hmem : ∀ p : ℂ, p ∈ Rectangle (zc R) (wc R) ↔
      (1 - R ≤ p.re ∧ p.re ≤ R) ∧ (-R ≤ p.im ∧ p.im ≤ R) := fun p => by
    simp only [Rectangle, Complex.mem_reProdIm, zc_re, zc_im, wc_re, wc_im,
      Set.uIcc_of_le (show (1 - R : ℝ) ≤ R by linarith),
      Set.uIcc_of_le (show (-R : ℝ) ≤ R by linarith), Set.mem_Icc]
  have hint : ∀ p : ℂ, Rectangle (zc R) (wc R) ∈ 𝓝 p ↔
      (1 - R < p.re ∧ p.re < R) ∧ (-R < p.im ∧ p.im < R) := fun p => by
    rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, Set.uIoo_of_le hre, Set.uIoo_of_le him,
      zc_re, zc_im, wc_re, wc_im, Set.mem_Ioo, Set.mem_Ioo]
  have hΛ := Zeta23.WeilEF.completedZeta_ne_zero_on_horizontals (c := 3 / 2) (R := R)
    (by norm_num) le_rfl hζ
  have hnoZ : ∀ p : ℂ, (p.im = R ∨ p.im = -R) → xi p ≠ 0 := fun p hp h0 => by
    have hnz := (xi_eq_zero_iff p).mp h0
    exact hΛ p hp (by linarith [hnz.2.1]) (by linarith [hnz.2.2])
      (Zeta23.RvM.completedRiemannZeta_eq_zero_iff.mpr hnz)
  have hfin : {ρ : ℂ | IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R}.Finite :=
    (zetaSeam.finite_window (-R) R).subset (fun ρ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩)
  set Z : Finset ℂ := hfin.toFinset with hZdef
  have hZmem : ∀ ρ, ρ ∈ Z ↔ IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R := fun ρ => by simp [hZdef]
  refine ⟨Z, hfin.coe_toFinset, ?_⟩
  have hsr : s ≠ reflect s := fun h => hs (by have := congrArg Complex.re h; simp [reflect] at this; linarith)
  have hxi' : xi (reflect s) ≠ 0 := by rw [xi_reflect]; exact (map_ne_zero _).mpr hxi
  set Q : Finset ℂ := {s, reflect s} with hQdef
  have hZQ : Disjoint Z Q := Finset.disjoint_right.mpr fun q hq hqZ => by
    have hz := (xi_eq_zero_iff q).mpr ((hZmem q).mp hqZ).1
    rcases (by simpa [hQdef] using hq : q = s ∨ q = reflect s) with rfl | rfl
    exacts [hxi hz, hxi' hz]
  have hQint : ∀ q ∈ Q, Rectangle (zc R) (wc R) ∈ 𝓝 q := fun q hq => by
    rw [hint]; rcases (by simpa [hQdef] using hq : q = s ∨ q = reflect s) with rfl | rfl
    · exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · simp only [reflect, Complex.sub_re, Complex.one_re, Complex.conj_re, Complex.sub_im, Complex.one_im, Complex.conj_im, zero_sub]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hf : AnalyticOnNhd ℂ xi (Rectangle (zc R) (wc R)) := fun p _ => xi_differentiable.analyticAt p
  have hg : ∀ p ∈ Rectangle (zc R) (wc R) \ (Q : Set ℂ), AnalyticAt ℂ (wt s) p := fun p ⟨_, hpQ⟩ => by
    have hopen : IsOpen (({s, reflect s} : Set ℂ)ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
    refine DifferentiableOn.analyticAt (s := (({s, reflect s} : Set ℂ)ᶜ)) (fun w hw => ?_)
      (hopen.mem_nhds (by simpa [hQdef] using hpQ))
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    have h1 : s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.1)
    have h2 : reflect s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw.2)
    exact (by fun_prop (disch := assumption) :
      DifferentiableAt ℂ (fun w => 1 / (s - w) - 1 / (reflect s - w)) w).differentiableWithinAt
  have hborder : ∀ p ∈ RectangleBorder (zc R) (wc R), xi p ≠ 0 := fun p hp h0 => by
    have hnz := (xi_eq_zero_iff p).mp h0
    rcases mem_rectangleBorder_zc_wc hp with h' | h' | h' | h'
    exacts [hnoZ p (Or.inr h') h0, by linarith [hnz.2.1], hnoZ p (Or.inl h') h0, by linarith [hnz.2.2]]
  have hZchar : ∀ p ∈ Rectangle (zc R) (wc R), xi p = 0 ↔ p ∈ Z := fun p hp => by
    rw [hZmem, xi_eq_zero_iff]
    obtain ⟨_, ⟨hi1, hi2⟩⟩ := (hmem p).mp hp
    exact ⟨fun hnz => ⟨hnz, lt_of_le_of_ne hi1 fun h => hnoZ p (Or.inr h.symm) ((xi_eq_zero_iff p).mpr hnz),
      lt_of_le_of_ne hi2 fun h => hnoZ p (Or.inl h) ((xi_eq_zero_iff p).mpr hnz)⟩, fun h => h.1⟩
  have hZsub : (Z : Set ℂ) ⊆ Rectangle (zc R) (wc R) := fun ρ hρ => by
    obtain ⟨h1, h2, h3⟩ := (hZmem ρ).mp (Finset.mem_coe.mp hρ)
    exact (hmem ρ).mpr ⟨⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩, h2.le, h3.le⟩
  set r : ℂ → ℂ := fun q => if q = s then -1 else 1 with hrdef
  have hr1 : r s = -1 := by simp [hrdef]
  have hr2 : r (reflect s) = 1 := by simp [hrdef, hsr.symm]
  have hnear : ∀ q ∈ Q, (wt s - fun w => r q / (w - q)) =O[𝓝[≠] q] (1 : ℂ → ℂ) := fun q hq => by
    rcases (by simpa [hQdef] using hq : q = s ∨ q = reflect s) with rfl | rfl
    · refine (isBigO_sub_one_div_of_ne hsr.symm (-1)).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 : w - q ≠ 0 := sub_ne_zero.mpr hw; have h2 : q - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      simp only [Pi.sub_apply, wt, hr1]; field_simp; ring
    · refine (isBigO_sub_one_div_of_ne hsr 1).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with w hw
      have h1 : w - reflect s ≠ 0 := sub_ne_zero.mpr hw; have h2 : reflect s - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
      simp only [Pi.sub_apply, wt, hr2]; field_simp; ring
  rw [rectangleIntegral_mul_logDeriv_weightPoles hre him Z Q hZQ hQint hf hg hborder hZchar hZsub r hnear,
    Finset.sum_congr rfl (fun ρ hρ => by rw [analyticOrderNatAt_xi ((hZmem ρ).mp hρ).1]),
    hQdef, Finset.sum_insert (by simpa using hsr), Finset.sum_singleton, hr1, hr2]; ring

/-! ## §E. Limits along the good heights -/

/-- the border integral tends to 0 along the good heights. -/
theorem tendsto_rectangleIntegral (s : ℂ) {Cg : ℝ} (hCg : 0 < Cg) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8)
    (hgood : ∀ j : ℕ, ∀ p : ℂ, (p.im = R j ∨ p.im = -R j) → 1 / 2 ≤ p.re → p.re ≤ 2 →
      riemannZeta p ≠ 0 ∧ ‖logDeriv riemannZeta p‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2) :
    Tendsto (fun j : ℕ => RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j)))
      atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := norm_logDeriv_xi_le_border
  set K : ℝ := 32 * ‖s - reflect s‖ * C * (Cg + 2) with hK
  have hlim : Tendsto (fun j : ℕ => K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7))) atTop (𝓝 0) := by
    have h3 := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (10 : ℝ))))).const_mul K
    rw [mul_zero] at h3; exact h3.congr fun j => by simp only [Function.comp_apply]; ring_nf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_ge_atTop (Nat.ceil (2 * ‖s‖))] with j hj
  have hRj := hR j
  have hj' : 2 * ‖s‖ ≤ j := le_trans (Nat.le_ceil _) (by exact_mod_cast hj)
  have hR0 : 0 < R j := by linarith [norm_nonneg s]
  set L : ℝ := Cg * Real.log ((j : ℝ) + 10) ^ 2 + 1 with hL
  have hlog10 : 1 ≤ Real.log ((j : ℝ) + 10) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) j])
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hI := norm_rectangleIntegral_le (f := fun p => wt s p * logDeriv xi p) (z := zc (R j)) (w := wc (R j))
    (by simp; linarith) (by simp; linarith) fun p hp => by
      rw [norm_mul]
      exact mul_le_mul (norm_wt_le_border (by linarith) p hp)
        (hb L (R j) hL1 (by linarith [norm_nonneg s])
          (fun p hp h1 h2 => ⟨(hgood j p hp h1 h2).1, by rw [hL]; linarith [(hgood j p hp h1 h2).2]⟩) p hp)
        (norm_nonneg _) (by positivity)
  simp only [zc_re, wc_re, zc_im, wc_im] at hI
  have hA : L + Real.log (2 + R j) ≤ (Cg + 2) * Real.log ((j : ℝ) + 10) ^ 2 := by
    have := Real.log_le_log (by linarith) (show 2 + R j ≤ (j : ℝ) + 10 by linarith); rw [hL]; nlinarith
  have hB : (4 * ‖s - reflect s‖ / R j ^ 2) * (C * (L + Real.log (2 + R j)))
      * (2 * (R j - (1 - R j)) + 2 * (R j - -R j)) ≤ K * (Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7)) := by
    calc _ ≤ (4 * ‖s - reflect s‖ / R j ^ 2) * (C * ((Cg + 2) * Real.log ((j : ℝ) + 10) ^ 2)) * (8 * R j) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA hC.le) (by positivity))
            (by linarith) (by linarith) (by positivity)
      _ = K * Real.log ((j : ℝ) + 10) ^ 2 / R j := by rw [hK]; field_simp; ring
      _ ≤ K * Real.log ((j : ℝ) + 10) ^ 2 / ((j : ℝ) + 7) := div_le_div_of_nonneg_left (by positivity) (by positivity) hRj.1
      _ = _ := by ring
  have h2π : ‖(1 / (2 * (Real.pi : ℂ) * I) : ℂ)‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  rw [RectangleIntegral', norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) h2π).trans (hI.trans hB)

/-- a point off the zero set is at distance ≫_s (1 + |γ_ρ|²)^{1/2} from every zero ρ. -/
theorem exists_normSq_sub_ge {s : ℂ} (hxi : xi s ≠ 0) : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ,
    IsNontrivialZero ρ → c * (1 + Complex.normSq (gammaOf ρ)) ≤ Complex.normSq (s - ρ) := by
  classical
  set t : ℝ := s.im with ht
  set F : Finset ℂ := (zetaSeam.finite_window (t - 1) (t + 1)).toFinset with hF
  have hmemF : ∀ ρ : ℂ, ρ ∈ F ↔ IsNontrivialZero ρ ∧ t - 1 < ρ.im ∧ ρ.im ≤ t + 1 := fun ρ => by simp [hF]
  obtain ⟨d, hd0, hd⟩ : ∃ d : ℝ, 0 < d ∧ ∀ ρ ∈ F, d ≤ Complex.normSq (s - ρ) := by
    by_cases hne : F.Nonempty
    · refine ⟨F.inf' hne (fun ρ => Complex.normSq (s - ρ)), ?_, fun ρ hρ => Finset.inf'_le _ hρ⟩
      obtain ⟨ρ₀, hρ₀, heq⟩ := Finset.exists_mem_eq_inf' hne (fun ρ => Complex.normSq (s - ρ))
      rw [heq]; exact Complex.normSq_pos.mpr (sub_ne_zero.mpr fun h => hxi (h ▸ (xi_eq_zero_iff ρ₀).mpr ((hmemF ρ₀).mp hρ₀).1))
    · exact ⟨1, one_pos, fun ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩
  refine ⟨min (d / (5 / 4 + (|t| + 1) ^ 2)) (1 / (13 / 4 + 2 * t ^ 2)), lt_min (by positivity)
    (by positivity), fun ρ hρ => ?_⟩
  have hNle : Complex.normSq (gammaOf ρ) ≤ ρ.im ^ 2 + 1 / 4 := by
    have hN : Complex.normSq (gammaOf ρ) = ρ.im ^ 2 + (1 / 2 - ρ.re) ^ 2 := by
      rw [Complex.normSq_apply, Zeta23.WeilEF.gammaOf_re, Zeta23.WeilEF.gammaOf_im]; ring
    nlinarith [hρ.2.1, hρ.2.2]
  have hns : Complex.normSq (s - ρ) = (s.re - ρ.re) ^ 2 + (t - ρ.im) ^ 2 := by
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, ht]; ring
  by_cases hwin : t - 1 < ρ.im ∧ ρ.im ≤ t + 1
  · have h1 : 1 + Complex.normSq (gammaOf ρ) ≤ 5 / 4 + (|t| + 1) ^ 2 := by
      have h : |ρ.im| ≤ |t| + 1 := abs_le.mpr ⟨by linarith [hwin.1, neg_abs_le t], by linarith [hwin.2, le_abs_self t]⟩
      linarith [show ρ.im ^ 2 ≤ (|t| + 1) ^ 2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2]
    exact ((mul_le_mul (min_le_left _ _) h1 (by linarith [Complex.normSq_nonneg (gammaOf ρ)]) (by positivity)).trans_eq
      (by field_simp)).trans (hd ρ ((hmemF ρ).mpr ⟨hρ, hwin⟩))
  · have hfar : 1 ≤ (t - ρ.im) ^ 2 := by rcases not_and_or.mp hwin with h | h <;> (push Not at h; nlinarith)
    have h1 : 1 + Complex.normSq (gammaOf ρ) ≤ (13 / 4 + 2 * t ^ 2) * (t - ρ.im) ^ 2 := by nlinarith [sq_nonneg (ρ.im - 2 * t)]
    exact ((mul_le_mul (min_le_right _ _) h1 (by linarith [Complex.normSq_nonneg (gammaOf ρ)]) (by positivity)).trans_eq
      (show _ = (t - ρ.im) ^ 2 by field_simp)).trans (by rw [hns]; nlinarith)

/-- |wt s ρ| ≤ C_s/(1 + |γ_ρ|²) on the zero set. -/
theorem norm_wt_le_zero {s : ℂ} (hxi : xi s ≠ 0) : ∃ C : ℝ, ∀ ρ : ℂ, IsNontrivialZero ρ →
    ‖wt s ρ‖ ≤ C / (1 + Complex.normSq (gammaOf ρ)) := by
  have hxi' : xi (reflect s) ≠ 0 := by rw [xi_reflect]; exact (map_ne_zero _).mpr hxi
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge hxi
  obtain ⟨c', hc', h'⟩ := exists_normSq_sub_ge hxi'
  refine ⟨‖reflect s - s‖ / 2 * (1 / c + 1 / c'), fun ρ hρ => ?_⟩
  have hz : xi ρ = 0 := (xi_eq_zero_iff ρ).mpr hρ
  have h1 : s - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hxi (e ▸ hz))
  have h2 : reflect s - ρ ≠ 0 := sub_ne_zero.mpr (fun e => hxi' (e ▸ hz))
  set N : ℝ := 1 + Complex.normSq (gammaOf ρ)
  have hN : 0 < N := by linarith [Complex.normSq_nonneg (gammaOf ρ)]
  have ha : c * N ≤ ‖s - ρ‖ ^ 2 := by rw [Complex.sq_norm]; exact h ρ hρ
  have hb : c' * N ≤ ‖reflect s - ρ‖ ^ 2 := by rw [Complex.sq_norm]; exact h' ρ hρ
  have ha0 : 0 < ‖s - ρ‖ := norm_pos_iff.mpr h1
  have hb0 : 0 < ‖reflect s - ρ‖ := norm_pos_iff.mpr h2
  rw [wt_eq s ρ h1 h2, norm_div, norm_mul]
  have key : 1 / (‖s - ρ‖ * ‖reflect s - ρ‖) ≤ (1 / (c * N) + 1 / (c' * N)) / 2 := by
    have hab : 1 / (‖s - ρ‖ * ‖reflect s - ρ‖) ≤ (1 / ‖s - ρ‖ ^ 2 + 1 / ‖reflect s - ρ‖ ^ 2) / 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (‖s - ρ‖ - ‖reflect s - ρ‖), mul_pos ha0 hb0]
    linarith [one_div_le_one_div_of_le (by positivity) ha, one_div_le_one_div_of_le (by positivity) hb]
  exact ((by ring : ‖reflect s - s‖ / (‖s - ρ‖ * ‖reflect s - ρ‖) = ‖reflect s - s‖ * (1 / (‖s - ρ‖ * ‖reflect s - ρ‖))).trans_le
    (mul_le_mul_of_nonneg_left key (norm_nonneg _))).trans_eq (by field_simp)

/-- Σ_ρ m_ρ φ(ρ) converges absolutely whenever |φ(ρ)| ≤ C/(1 + |γ_ρ|²) on the zeros. -/
theorem summable_mult_mul {φ : ℂ → ℂ} {C : ℝ}
    (hφ : ∀ ρ : ℂ, IsNontrivialZero ρ → ‖φ ρ‖ ≤ C / (1 + Complex.normSq (gammaOf ρ))) :
    Summable (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℂ) * φ ρ) :=
  ((Zeta23.WeilEF.zero_sum_inv_sq zetaSeam).mul_left C).of_norm_bounded fun ρ => by
    rw [norm_mul, Complex.norm_natCast]
    have hN : 0 < 1 + Complex.normSq (gammaOf (ρ : ℂ)) := by linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
    exact (mul_le_mul_of_nonneg_left (hφ ρ ρ.2) (Nat.cast_nonneg _)).trans_eq (by field_simp)

/-- the finite zero sums over `{|Im ρ| < R_j}` converge to the tsum (via `WeilEF.zero_sum_limit_of`). -/
theorem zero_sum_limit_gen {φ : ℂ → ℂ}
    (hφ : Summable (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℂ) * φ ρ))
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8) {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * φ ρ) atTop
      (𝓝 (∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℂ) * φ ρ)) :=
  Zeta23.WeilEF.zero_sum_limit_of (Zset := zetaZeroConfig.carrier)
    (fun ρ => (zeroMult ρ : ℂ) * φ ρ) hφ
    (fun i j hij => hij.eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => by
      have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [(hR i).2, (hR j).1])
    (fun j => by linarith [(hR j).1]) hZ

theorem summable_wt {s : ℂ} (hxi : xi s ≠ 0) :
    Summable (fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℂ) * wt s ρ) :=
  let ⟨_, hC⟩ := norm_wt_le_zero hxi; summable_mult_mul hC

/-- **ξ′/ξ(s) − ξ′/ξ(1 − s̄) = Σ'_ρ m_ρ [1/(s−ρ) − 1/(1 − s̄ − ρ)]**  (ξ(s) ≠ 0; the tsum converges
absolutely by summable_wt hxi). -/
theorem logDeriv_xi_sub_reflect {s : ℂ} (hxi : xi s ≠ 0) :
    logDeriv xi s - logDeriv xi (reflect s)
      = ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℂ) * wt s ρ := by
  by_cases hs : s.re = 1 / 2
  · have hsr : reflect s = s := Complex.ext (by simp [reflect, hs]; norm_num) (by simp [reflect])
    simp [hsr, wt]
  obtain ⟨Cg, hCg, R, hR⟩ := Zeta23.WeilEF.good_heights
  have hRb : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 := fun j => ⟨(hR j).1, (hR j).2.1⟩
  have hfin : ∀ j : ℕ, {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j}.Finite := fun j =>
    (zetaSeam.finite_window (-R j) (R j)).subset (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.le⟩)
  let Z : ℕ → Finset ℂ := fun j => (hfin j).toFinset
  have hZ : ∀ j, (Z j : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R j < ρ.im ∧ ρ.im < R j} :=
    fun j => (hfin j).coe_toFinset
  have hev : ∀ᶠ j : ℕ in atTop,
      RectangleIntegral' (fun p => wt s p * logDeriv xi p) (zc (R j)) (wc (R j))
        = (∑ ρ ∈ Z j, (zeroMult ρ : ℂ) * wt s ρ) - logDeriv xi s + logDeriv xi (reflect s) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖s‖)] with j hj
    have hRj : ‖s‖ + 2 ≤ R j := by
      have : (⌈‖s‖⌉₊ : ℝ) ≤ j := by exact_mod_cast hj
      linarith [(hRb j).1, Nat.le_ceil ‖s‖]
    obtain ⟨Z', hZ', hid⟩ := square_identity hxi hs hRj (fun p hp h1 h2 => ((hR j).2.2 p hp h1 h2).1)
    rwa [← Finset.coe_injective (hZ'.trans (hZ j).symm)]
  linear_combination tendsto_nhds_unique
    ((tendsto_rectangleIntegral s hCg hRb (fun j => (hR j).2.2)).congr' hev)
    (((zero_sum_limit_gen (summable_wt hxi) hRb hZ).sub_const _).add_const _)

/-! ## §F. Real parts: the partial-fraction formula for Re ξ′/ξ, and positivity -/

theorem re_one_div (s ρ : ℂ) : ((1 : ℂ) / (s - ρ)).re = (s.re - ρ.re) / Complex.normSq (s - ρ) := by
  rw [one_div, Complex.inv_re, Complex.sub_re]

theorem re_wt (s ρ : ℂ) :
    (wt s ρ).re = ((1 : ℂ) / (s - ρ)).re + ((1 : ℂ) / (s - reflect ρ)).re := by
  have h : reflect s - ρ = -conj (s - reflect ρ) := by
    simp only [reflect, map_sub, map_one, Complex.conj_conj]; ring
  unfold wt
  rw [Complex.sub_re, h, one_div, one_div, one_div, Complex.inv_re, Complex.inv_re, Complex.inv_re,
    Complex.normSq_neg, Complex.normSq_conj, Complex.neg_re, Complex.conj_re]
  ring

theorem summable_re_one_div {s : ℂ} (hxi : xi s ≠ 0) :
    Summable (fun ρ : zetaZeroConfig.carrier =>
      (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ))) := by
  obtain ⟨c, hc, h⟩ := exists_normSq_sub_ge hxi
  refine ((Zeta23.WeilEF.zero_sum_inv_sq zetaSeam).mul_left ((|s.re| + 1) / c)).of_norm_bounded fun ρ => ?_
  set N : ℝ := 1 + Complex.normSq (gammaOf (ρ : ℂ))
  have hN : 0 < N := by linarith [Complex.normSq_nonneg (gammaOf (ρ : ℂ))]
  have hcN : c * N ≤ Complex.normSq (s - ρ) := h ρ ρ.2
  have hnum : |s.re - (ρ : ℂ).re| ≤ |s.re| + 1 := by
    have := abs_sub s.re (ρ : ℂ).re; rw [abs_of_pos ρ.2.2.1] at this; linarith [ρ.2.2.2]
  rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast, abs_div, abs_of_pos (lt_of_lt_of_le (by positivity) hcN)]
  exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity) hcN)
    (Nat.cast_nonneg _)).trans_eq (by field_simp)

/-- the involution ρ ↦ 1 − ρ̄ of the zero set. -/
def reflectEquiv : zetaZeroConfig.carrier ≃ zetaZeroConfig.carrier where
  toFun ρ := ⟨reflect ρ, zetaZeroConfig.reflect_mem ρ ρ.2⟩
  invFun ρ := ⟨reflect ρ, zetaZeroConfig.reflect_mem ρ ρ.2⟩
  left_inv ρ := by ext; simp [reflect]
  right_inv ρ := by ext; simp [reflect]

theorem tsum_re_one_div_reflect (s : ℂ) :
    ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re
      = ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re := by
  rw [← Equiv.tsum_eq reflectEquiv]
  exact tsum_congr fun ρ => by
    simp only [reflectEquiv, Equiv.coe_fn_mk, show zeroMult (reflect (ρ : ℂ)) = zeroMult ρ from zetaZeroConfig.mult_reflect ρ ρ.2]
    rw [show reflect (reflect (ρ : ℂ)) = ρ by simp [reflect]]

/-- **Re ξ′/ξ(s) = Σ'_ρ m_ρ (σ − β)/|s − ρ|²** over the distinct nontrivial zeros ρ = β + iγ of ζ
weighted by their multiplicity, for every s with ξ(s) ≠ 0 — inside the strip too.  The tsum is a
genuine sum, not Lean's junk value 0: summable_re_one_div hxi proves absolute convergence. -/
theorem re_logDeriv_xi_eq_tsum {s : ℂ} (hxi : xi s ≠ 0) :
    (logDeriv xi s).re = ∑' ρ : zetaZeroConfig.carrier,
      (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
  have hmain := congrArg Complex.re (logDeriv_xi_sub_reflect hxi)
  rw [logDeriv_xi_reflect, Complex.sub_re, Complex.neg_re, Complex.conj_re, sub_neg_eq_add,
    Complex.re_tsum (summable_wt hxi)] at hmain
  have hterm : ∀ ρ : zetaZeroConfig.carrier, ((zeroMult ρ : ℂ) * wt s ρ).re
      = (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re + (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re := fun ρ => by
    rw [show (zeroMult (ρ : ℂ) : ℂ) = ((zeroMult (ρ : ℂ) : ℝ) : ℂ) by norm_cast, Complex.re_ofReal_mul, re_wt]; ring
  simp_rw [hterm] at hmain
  have hS1 : Summable fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re :=
    (summable_re_one_div hxi).congr fun ρ => by rw [re_one_div]
  have hS2 : Summable fun ρ : zetaZeroConfig.carrier => (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - reflect ρ)).re :=
    ((Equiv.summable_iff reflectEquiv).mpr hS1).congr fun ρ => by
      simp only [Function.comp_apply, reflectEquiv, Equiv.coe_fn_mk,
        show zeroMult (reflect (ρ : ℂ)) = zeroMult ρ from zetaZeroConfig.mult_reflect ρ ρ.2]
  rw [hS1.tsum_add hS2, tsum_re_one_div_reflect, ← two_mul] at hmain
  exact (show (logDeriv xi s).re = ∑' ρ : zetaZeroConfig.carrier, (zeroMult ρ : ℝ) * ((1 : ℂ) / (s - ρ)).re by
    linarith).trans (tsum_congr fun ρ => by rw [re_one_div])

/-- ζ has a nontrivial zero (Riemann–von Mangoldt: N(T,2T) ≫ T log T). -/
theorem exists_isNontrivialZero : ∃ ρ : ℂ, IsNontrivialZero ρ := by
  obtain ⟨T, hT1, hT2⟩ := ((Zeta23.Assembly.eventually_N_ge zetaZeroConfig
    (Zeta23.RvM.riemannVonMangoldt Zeta23.gammaFacts)).and
    (Zeta23.Assembly.tendsto_Tl_atTop.eventually_gt_atTop (4 * Real.pi))).exists
  have hpos : (0 : ℝ) < (zetaZeroConfig.N T (2 * T) : ℝ) :=
    lt_of_lt_of_le ((lt_div_iff₀ (by positivity)).mpr (by rw [zero_mul]; linarith [Real.pi_pos])) hT1
  have hne : (zetaZeroConfig.window T (2 * T)).Nonempty := by
    by_contra h; simp [ZeroConfig.N, Set.not_nonempty_iff_eq_empty.mp h] at hpos
  exact ⟨hne.choose, hne.choose_spec.1⟩

theorem xi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xi s ≠ 0 := by
  rw [Ne, xi_eq_zero_iff]; rintro ⟨_, _, h⟩; linarith

end ZeroFree

open ZeroFree in
/-- **Re ξ′/ξ(s) > 0 for Re s ≥ 1.** -/
theorem re_logDeriv_xi_pos {s : ℂ} (hs : 1 ≤ s.re) : 0 < (logDeriv xi s).re := by
  have hxi := xi_ne_zero_of_one_le_re hs
  rw [re_logDeriv_xi_eq_tsum hxi]
  have hpos : ∀ ρ : zetaZeroConfig.carrier,
      0 < (zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := fun ρ =>
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp (zetaSeam.one_le_mult ρ ρ.2)))
      (div_pos (by linarith [ρ.2.2.2]) (Complex.normSq_pos.mpr
        (sub_ne_zero.mpr fun h => by rw [h] at hs; linarith [ρ.2.2.2])))
  obtain ⟨ρ₀, hρ₀⟩ := exists_isNontrivialZero
  exact (summable_re_one_div hxi).tsum_pos (fun ρ => (hpos ρ).le) ⟨ρ₀, hρ₀⟩ (hpos _)

theorem xiDeriv_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) : xiDeriv s ≠ 0 := fun h0 => by
  have h := re_logDeriv_xi_pos hs
  simp [logDeriv_apply, show deriv xi s = xiDeriv s from rfl, h0] at h

theorem xiDeriv_ne_zero_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) : xiDeriv s ≠ 0 :=
  neg_ne_zero.mp (by rw [← xiDeriv_one_sub]; exact xiDeriv_ne_zero_of_one_le_re (by simp; linarith))

/-- **(F2), unconditionally**: every zero of ξ′ lies in the open critical strip. -/
theorem xiDerivZerosInStrip_holds : XiDerivZerosInStrip := fun ρ hρ => by
  by_contra h
  exact (not_and_or.mp h).elim (fun h1 => xiDeriv_ne_zero_of_re_nonpos (not_lt.mp h1) hρ)
    (fun h1 => xiDeriv_ne_zero_of_one_le_re (not_lt.mp h1) hρ)

end XiPrime
end Zeta23
