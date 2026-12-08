/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/Generic.lean — unified zero-counting and Riemann–von Mangoldt assembly engine.

Shared across `ζ` (`RvM/{LocalCount,ReZeroCount,MainTerm}`), Dirichlet `L(s, χ)`
(`ThmE/{LocalCountChi,ReZeroCountChi,MainTermChi}`), and `ξ'` (`XiPrime/ZeroCount/GenericRvM`):
  * `DiscCountData` + `DiscCountData.local_count_large` / `local_count_of`:
    Jensen `ZerosBound` (r = 0.84, R = 0.95) + reflection halving for `N(t, t+1] ≪ log(scale·(|t|+3))`.
  * `symFn` + `reZeroCount_of`:
    Jensen `ZerosBound` (r = 0.8, R = 0.9) on `symFn f₁ f₂ T z = (f₁(z+iT) + f₂(z-iT))/2`
    for `#{σ ∈ [1/2, 2] : Re f₁(σ+iT) = 0} ≪ log(scale·(|T|+3))`.
  * `rvM_main_scaled` / `abs_im_halfContour_le`:
    generic Riemann–von Mangoldt main-term assembly for any `ZeroConfig`, `Good`, `Λ`, `μ`, `ell`,
    and `scale ≥ 1`.
-/
import Zeta23.RvM.Defs
import Zeta23.RvM.Halving
import Zeta23.FromPNTPlus.StrongPNTPrefix
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Complex Set Filter Topology Metric MeasureTheory intervalIntegral

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace Zeta23.RvM

/-! ### Shared analyticity, finiteness, and order-transport lemmas -/

/-- Zeros of a function analytic on an open ball are finite in any closed sub-ball, given one
nonvanishing point. -/
lemma finite_zeros_closedBall {f : ℂ → ℂ} {R r : ℝ} (hrR : r < R)
    (hA : AnalyticOnNhd ℂ f (Metric.ball 0 R)) {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball 0 R)
    (hfz₀ : f z₀ ≠ 0) : {z : ℂ | ‖z‖ ≤ r ∧ f z = 0}.Finite := by
  rcases hA.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_ball 0 R).isPreconnected with h0 | hcod
  · exact absurd (h0 hz₀) hfz₀
  rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hrR
  have hloc : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ∃ t ∈ nhds z,
      (t ∩ {x : ℂ | x ∈ Metric.ball (0 : ℂ) R ∧ f x = 0}).Finite := fun z hz => by
    obtain ⟨t, ht, hfin⟩ := hcod z (hsub hz)
    exact ⟨t, ht, hfin.subset fun x ⟨hxt, hxU, hx0⟩ => ⟨hxt, hxU, by simpa using hx0⟩⟩
  choose t ht hfin using hloc
  obtain ⟨I, hcover⟩ := (isCompact_closedBall (0 : ℂ) r).elim_nhds_subcover' t ht
  refine (I.finite_toSet.biUnion fun z _ => hfin z z.2).subset fun x ⟨hxr, hx0⟩ => ?_
  have hxball : x ∈ Metric.closedBall (0 : ℂ) r := by rwa [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨z, hzI, hxz⟩ := Set.mem_iUnion₂.mp (hcover hxball)
  exact Set.mem_iUnion₂.mpr ⟨z, hzI, hxz, hsub hxball, hx0⟩

/-- Order transport for an affine-rescaled analytic function `z ↦ f (s₀ + c * z) * u`. -/
lemma analyticOrderAt_comp_affine_mul {f : ℂ → ℂ} {s₀ c u w : ℂ}
    (hf : AnalyticAt ℂ f (s₀ + c * w)) (hc : c ≠ 0) (hu : u ≠ 0) :
    analyticOrderAt (fun z : ℂ => f (s₀ + c * z) * u) w = analyticOrderAt f (s₀ + c * w) := by
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) w := by fun_prop
  rw [show (fun z ↦ f (s₀ + c * z) * u) = (f ∘ fun z => s₀ + c * z) * fun _ => u from rfl,
    analyticOrderAt_mul (hf.comp_of_eq haff rfl) analyticAt_const,
    analyticAt_const.analyticOrderAt_eq_zero.mpr hu, add_zero]
  exact analyticOrderAt_comp_of_deriv_ne_zero (f := f) haff
    (by rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hc)

/-- Elementary log lower bound: `1 ≤ log (scale * (|t| + 3))` for `1 ≤ scale`. -/
lemma one_le_log_scale_add_three {scale : ℝ} (hscale : 1 ≤ scale) (t : ℝ) :
    1 ≤ Real.log (scale * (|t| + 3)) := by
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9, abs_nonneg t])

/-- Elementary log comparison: `log (scale * (|t| + 6)) ≤ 2 * log (scale * (|t| + 3))`
for `1 ≤ scale`. -/
lemma log_scale_add_six_le {scale : ℝ} (hscale : 1 ≤ scale) (t : ℝ) :
    Real.log (scale * (|t| + 6)) ≤ 2 * Real.log (scale * (|t| + 3)) := by
  rw [← Real.log_rpow (by nlinarith [abs_nonneg t]), Real.rpow_two]
  refine Real.log_le_log (by nlinarith [abs_nonneg t]) ?_
  have ht := abs_nonneg t
  exact (mul_le_mul (by nlinarith : scale ≤ scale ^ 2) (by nlinarith : |t| + 6 ≤ (|t| + 3) ^ 2)
    (by linarith) (by positivity)).trans_eq (by ring)

/-- Combined log-growth bound for `B = M * (scale * (|t| + a))^A` (`0 < a ≤ 6`, `1 ≤ M`). -/
private lemma log_mul_rpow_scale_le {scale M A a : ℝ} (hscale : 1 ≤ scale) (hM1 : 1 ≤ M)
    (hA : 0 ≤ A) (t : ℝ) (ha0 : 0 < a) (ha : a ≤ 6) :
    Real.log (M * (scale * (|t| + a)) ^ A)
      ≤ (Real.log M + 2 * A) * Real.log (scale * (|t| + 3)) := by
  have hbase : 0 < scale * (|t| + a) := by nlinarith [abs_nonneg t]
  rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos hbase _).ne', Real.log_rpow hbase]
  have h1 := le_mul_of_one_le_right (Real.log_nonneg hM1) (one_le_log_scale_add_three hscale t)
  have h2 := mul_le_mul_of_nonneg_left
    ((Real.log_le_log hbase (by nlinarith [abs_nonneg t])).trans (log_scale_add_six_le hscale t)) hA
  linarith

/-- Shared Jensen `ZerosBound` setup for `G w = g(c₀_pt + 1.9·w) · g(c₀_pt)⁻¹`. -/
private lemma jensen_rescaled_zeros_bound {g : ℂ → ℂ} {c₀_pt : ℂ} {r R scale t a c₀ C A : ℝ}
    (hscale : 1 ≤ scale) (hc₀ : 0 < c₀) (hC : 0 < C) (hA : 0 ≤ A) (ha0 : 0 < a) (ha6 : a ≤ 6)
    (hr0 : 0 < r) (hr1 : r < 1) (hrR : r < R) (hR1 : R < 1)
    (hga : AnalyticOnNhd ℂ g (Metric.ball c₀_pt (1.9 * 1.05)))
    (hglow : c₀ ≤ ‖g c₀_pt‖)
    (hgrow : ∀ w : ℂ, ‖w‖ ≤ R → ‖g (c₀_pt + ((19 / 10 : ℝ) : ℂ) * w)‖ ≤ C * (scale * (|t| + a)) ^ A) :
    let G : ℂ → ℂ := fun w => g (c₀_pt + ((19 / 10 : ℝ) : ℂ) * w) * (g c₀_pt)⁻¹
    AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1.05) ∧ G 0 = 1 ∧
    ∃ Z : Finset ℂ, (∀ w, w ∈ Z ↔ ‖w‖ ≤ r ∧ G w = 0) ∧
      ((∑ w ∈ Z, analyticOrderNatAt G w : ℕ) : ℝ)
        ≤ 1 / Real.log (R / r) * (Real.log (max (C / c₀) 1) + 2 * A) * Real.log (scale * (|t| + 3)) := by
  intro G
  set κ : ℂ := ((19 / 10 : ℝ) : ℂ)
  have hnormκ : ‖κ‖ = 1.9 := by simp [κ]; norm_num
  have hg0ne : g c₀_pt ≠ 0 := fun h => by rw [h, norm_zero] at hglow; linarith
  have hGball : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1.05) := fun w hw => by
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact ((hga _ (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]; nlinarith)).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => c₀_pt + κ * w) w) rfl).mul analyticAt_const
  have hG0 : G 0 = 1 := by simp [G, hg0ne]
  have hfin : (SetOfZeros 1 G).Finite := (finite_zeros_closedBall (by norm_num : (1 : ℝ) < 1.05) hGball
    (z₀ := 0) (by simp; norm_num) (by rw [hG0]; exact one_ne_zero)).subset fun _ h => h
  set M : ℝ := max (C / c₀) 1
  have hfz : ∀ w : ℂ, ‖w‖ ≤ R → ‖G w‖ ≤ M * (scale * (|t| + a)) ^ A := fun w hw => by
    have hpow0 : 0 ≤ (scale * (|t| + a)) ^ A := Real.rpow_nonneg (by nlinarith [abs_nonneg t]) _
    calc ‖G w‖ = ‖g (c₀_pt + κ * w)‖ * ‖(g c₀_pt)⁻¹‖ := norm_mul _ _
      _ ≤ (C * (scale * (|t| + a)) ^ A) * c₀⁻¹ :=
          mul_le_mul (hgrow w hw) (by rw [norm_inv]; exact inv_anti₀ hc₀ hglow) (norm_nonneg _) (by positivity)
      _ = (C / c₀) * (scale * (|t| + a)) ^ A := by ring
      _ ≤ M * (scale * (|t| + a)) ^ A := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0
  have hZ : ((∑ w ∈ (finiteSetOfZeros_mono hr1 hfin).toFinset, analyticOrderNatAt G w : ℕ) : ℝ)
      ≤ 1 / Real.log (R / r) * Real.log (M * (scale * (|t| + a)) ^ A) := by
    exact_mod_cast ZerosBound hr0 hr1 hrR hR1 (hGball.mono (Metric.closedBall_subset_ball (by norm_num))) hG0 hfin hfz
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr0).mpr hrR)
  refine ⟨hGball, hG0, (finiteSetOfZeros_mono hr1 hfin).toFinset, fun w => Set.Finite.mem_toFinset _,
    hZ.trans ((mul_le_mul_of_nonneg_left (log_mul_rpow_scale_le hscale (le_max_right _ _) hA t ha0 ha6)
      (by positivity)).trans_eq (by ring))⟩

/-! ### Part 1: Disc-based local zero count (`DiscCountData`) -/

/-- Bundled disc analyticity, centre lower bound, right-half-plane growth, and zero-config linkage
for Jensen's `ZerosBound` local zero count on `r = 0.84, R = 0.95` around `2 + (t + 1/2)i`. -/
structure DiscCountData where
  f : ℂ → ℂ
  Zc : ZeroConfig
  scale : ℝ
  t₀ : ℝ
  c₀ : ℝ
  C : ℝ
  A : ℝ
  hscale : 1 ≤ scale
  ht₀ : 0 ≤ t₀
  hc₀ : 0 < c₀
  hC : 0 < C
  hA : 0 ≤ A
  hfa : ∀ t : ℝ, t₀ ≤ |t| →
    AnalyticOnNhd ℂ f (Metric.ball (2 + (t + 1 / 2 : ℝ) * I) (1.9 * 1.05))
  hlow : ∀ t : ℝ, t₀ ≤ |t| → c₀ ≤ ‖f (2 + (t + 1 / 2 : ℝ) * I)‖
  hgrow : ∀ t : ℝ, t₀ ≤ |t| →
    ∀ s ∈ Metric.closedBall (2 + (t + 1 / 2 : ℝ) * I) (1.9 * 0.95),
      ‖f s‖ ≤ C * (scale * (|t| + 6)) ^ A
  hlink : ∀ ρ ∈ Zc.carrier, 1 / 2 ≤ ρ.re →
    f ρ = 0 ∧ analyticOrderNatAt f ρ = Zc.mult ρ

/-- **Local zero count for `|t| ≥ D.t₀`** (constant independent of `D.scale`). -/
theorem DiscCountData.local_count_large (D : DiscCountData) {t : ℝ} (ht : D.t₀ ≤ |t|) :
    (D.Zc.N t (t + 1) : ℝ) ≤
      (2 / Real.log ((0.95 : ℝ) / 0.84) * (Real.log (max (D.C / D.c₀) 1) + 2 * D.A)) *
        Real.log (D.scale * (|t| + 3)) := by
  set c₀_pt : ℂ := 2 + (t + 1 / 2 : ℝ) * I
  set κ : ℂ := ((19 / 10 : ℝ) : ℂ)
  have hκ0 : κ ≠ 0 := by simp [κ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [κ]; norm_num
  have hu0 : (D.f c₀_pt)⁻¹ ≠ 0 := inv_ne_zero fun h => by have := D.hlow t ht; rw [h, norm_zero] at this; linarith [D.hc₀]
  obtain ⟨_, _, Z, hZmem, hZ⟩ := jensen_rescaled_zeros_bound (g := D.f) (c₀_pt := c₀_pt)
    (r := 0.84) (R := 0.95) (a := 6) D.hscale D.hc₀ D.hC D.hA (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (D.hfa t ht) (D.hlow t ht)
    fun w hw => D.hgrow t ht _ (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]; nlinarith)
  set G : ℂ → ℂ := fun w => D.f (c₀_pt + κ * w) * (D.f c₀_pt)⁻¹
  set W : Set ℂ := D.Zc.window t (t + 1) ∩ {ρ : ℂ | 1 / 2 ≤ ρ.re}
  have hWfin : W.Finite := (D.Zc.window_finite t (t + 1)).subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀_pt) / κ
  have hφinv : ∀ ρ, c₀_pt + κ * φ ρ = ρ := fun ρ => by simp only [φ]; field_simp; ring
  have hφinj : Function.Injective φ := fun a b h => by rw [← hφinv a, ← hφinv b, h]
  have hφnorm : ∀ ρ ∈ W, ‖φ ρ‖ ≤ 0.84 := fun ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩ => by
    simp only [φ, norm_div, hnormκ]; rw [div_le_iff₀ (by norm_num)]
    have hsq : ‖ρ - c₀_pt‖ ^ 2 ≤ (0.84 * 1.9) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [c₀_pt, sub_re, add_re, ofReal_re, mul_re, I_re, I_im,
        ofReal_im, mul_zero, mul_one, sub_self, add_zero, sub_im, add_im, mul_im, zero_add, re_ofNat, im_ofNat]
      have := (D.Zc.strip ρ hρZ).2; have := hρre.out; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
  have hmult : ∀ ρ ∈ W, (D.Zc.mult ρ : ℝ) = (analyticOrderNatAt G (φ ρ) : ℝ) := fun ρ hρ => by
    have hball : c₀_pt + κ * φ ρ ∈ Metric.ball c₀_pt (1.9 * 1.05) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]; linarith [hφnorm ρ hρ]
    have hord : analyticOrderNatAt G (φ ρ) = analyticOrderNatAt D.f ρ := by
      unfold analyticOrderNatAt
      have h1 := congrArg ENat.toNat (analyticOrderAt_comp_affine_mul (D.hfa t ht _ hball) hκ0 hu0)
      rwa [hφinv ρ] at h1
    rw [hord, (D.hlink ρ hρ.1.1 hρ.2).2]
  have hsum : (∑ᶠ ρ ∈ W, (D.Zc.mult ρ : ℝ)) ≤ ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt G w : ℝ)) (fun _ _ _ _ h => hφinj h)]
    push_cast
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) (fun _ _ _ => by positivity)
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
    have hρ' := hWfin.mem_toFinset.mp hρ
    exact (hZmem _).mpr ⟨hφnorm ρ hρ', by simp only [G, hφinv, (D.hlink ρ hρ'.1.1 hρ'.2).1, zero_mul]⟩
  calc (D.Zc.N t (t + 1) : ℝ) ≤ 2 * ∑ᶠ ρ ∈ W, (D.Zc.mult ρ : ℝ) := D.Zc.N_le_two_mul_half t (t + 1)
    _ ≤ 2 * ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) := by linarith
    _ ≤ 2 * (1 / Real.log ((0.95 : ℝ) / 0.84) * (Real.log (max (D.C / D.c₀) 1) + 2 * D.A) * Real.log (D.scale * (|t| + 3))) := by linarith
    _ = _ := by ring

/-- **Two-sided local zero count for all `t : ℝ`** (combines `local_count_large` for `|t| ≥ D.t₀`
with the finite window `(-D.t₀, D.t₀ + 1]` for `|t| < D.t₀`). -/
theorem DiscCountData.local_count_of (D : DiscCountData) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
      (D.Zc.N t (t + 1) : ℝ) ≤ A₀ * Real.log (D.scale * (|t| + 3)) := by
  set A₁ : ℝ := 2 / Real.log ((0.95 : ℝ) / 0.84) * (Real.log (max (D.C / D.c₀) 1) + 2 * D.A)
  set K : ℝ := (D.Zc.N (-D.t₀) (D.t₀ + 1) : ℝ)
  refine ⟨max 1 (max A₁ K), le_max_left _ _, fun t => ?_⟩
  have hlog3 := one_le_log_scale_add_three D.hscale t
  rcases le_or_gt D.t₀ |t| with ht | ht
  · exact (D.local_count_large ht).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by linarith))
  · have ht' := abs_lt.mp ht
    exact (Nat.cast_le.mpr (D.Zc.N_mono ht'.1.le (by linarith))).trans
      ((le_mul_of_one_le_right (Nat.cast_nonneg _) hlog3).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)))

/-! ### Part 2: Symmetrised real-part zero count (`reZeroCount_of`) -/

/-- Symmetrised function `g_T(z) := (f₁(z + iT) + f₂(z - iT)) / 2`, equal to `Re f₁(σ + iT)` on `ℝ`
when `f₂(σ - iT) = conj (f₁(σ + iT))`. -/
def symFn (f₁ f₂ : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  (f₁ (z + T * I) + f₂ (z - T * I)) / 2

section ReZero

variable {f₁ f₂ : ℂ → ℂ} {scale c₀ C A : ℝ}
  (hscale : 1 ≤ scale) (hc₀ : 0 < c₀) (hC : 0 < C) (hA : 0 ≤ A) {T : ℝ}

include hscale hc₀ hC hA in
/-- **Generic Jensen count for real-part zeros on `[1/2, 2]`** (r = 0.8, R = 0.9 around `2`):
constant is explicit and independent of `scale` and `T`. -/
theorem reZeroCount_of
    (hfa : AnalyticOnNhd ℂ (symFn f₁ f₂ T) (Metric.ball (2 : ℂ) (1.9 * 1.05)))
    (hreal : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      symFn f₁ f₂ T (σ : ℂ) = (((f₁ ((σ : ℂ) + T * I)).re : ℝ) : ℂ))
    (hre2 : c₀ ≤ (f₁ (2 + T * I)).re)
    (hgrow : ∀ w : ℂ, ‖w‖ ≤ 0.9 →
      ‖symFn f₁ f₂ T (2 + ((19 / 10 : ℝ) : ℂ) * w)‖ ≤ C * (scale * (|T| + 5)) ^ A) :
    let S := {σ : ℝ | σ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ (f₁ ((σ : ℂ) + T * I)).re = 0}
    S.Finite ∧ (S.ncard : ℝ) ≤
      (1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log (max (C / c₀) 1) + 2 * A)) *
        Real.log (scale * (|T| + 3)) := by
  intro S
  set κ : ℂ := ((19 / 10 : ℝ) : ℂ)
  have hκ0 : κ ≠ 0 := by simp [κ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [κ]; norm_num
  have hglow : c₀ ≤ ‖symFn f₁ f₂ T 2‖ := by
    have hg2 : symFn f₁ f₂ T 2 = (((f₁ ((2 : ℂ) + T * I)).re : ℝ) : ℂ) := by simpa using hreal 2 ⟨by norm_num, le_rfl⟩
    rw [hg2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hre2
  obtain ⟨hGball, hG0, Z, hZmem, hZ⟩ := jensen_rescaled_zeros_bound (g := symFn f₁ f₂ T) (c₀_pt := 2)
    (r := 0.8) (R := 0.9) (a := 5) hscale hc₀ hC hA (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfa hglow hgrow
  set G : ℂ → ℂ := fun w => symFn f₁ f₂ T (2 + κ * w) * (symFn f₁ f₂ T 2)⁻¹
  have horder : ∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt G ρ := fun ρ hρ => by
    obtain ⟨hρr, hρ0⟩ := (hZmem ρ).mp hρ
    have hρball : ρ ∈ Metric.ball (0 : ℂ) 1.05 := by rw [Metric.mem_ball, dist_zero_right]; linarith
    have hne0 : analyticOrderAt G ρ ≠ 0 := (hGball ρ hρball).analyticOrderAt_ne_zero.mpr hρ0
    have hnetop : analyticOrderAt G ρ ≠ ⊤ := hGball.analyticOrderAt_ne_top_of_isPreconnected
      (convex_ball _ _).isPreconnected (x := 0) (by simp; norm_num) hρball <| by
        rw [(hGball 0 (by simp; norm_num)).analyticOrderAt_eq_zero.mpr (by rw [hG0]; exact one_ne_zero)]
        exact ENat.zero_ne_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    unfold analyticOrderNatAt; rw [← hn] at hne0 ⊢; simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢; omega
  set φ : ℝ → ℂ := fun σ => ((σ - 2 : ℝ) : ℂ) / κ
  have hφinj : Set.InjOn φ S := fun a _ b _ h => by
    have h' : ((a - 2 : ℝ) : ℂ) = ((b - 2 : ℝ) : ℂ) := by simpa [φ, div_mul_cancel₀ _ hκ0] using congrArg (· * κ) h
    linarith [Complex.ofReal_inj.mp h']
  have himg : φ '' S ⊆ (↑Z : Set ℂ) := by
    rintro _ ⟨σ, ⟨hσI, hσ0⟩, rfl⟩
    refine Finset.mem_coe.mpr ((hZmem _).mpr ⟨?_, ?_⟩)
    · simp only [φ, norm_div, hnormκ, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr hσI.2)]
      rw [div_le_iff₀ (by norm_num)]; linarith [hσI.1]
    · simp only [G, show (2 : ℂ) + κ * φ σ = (σ : ℂ) by simp only [φ]; field_simp; push_cast; ring,
        hreal σ hσI, hσ0, Complex.ofReal_zero, zero_mul]
  refine ⟨Set.Finite.of_finite_image (Z.finite_toSet.subset himg) hφinj, ?_⟩
  have hcard : (S.ncard : ℝ) ≤ (Z.card : ℝ) := by
    exact_mod_cast hφinj.ncard_image.symm ▸ (Set.ncard_le_ncard himg Z.finite_toSet).trans_eq (Set.ncard_coe_finset Z)
  have hsum : (Z.card : ℝ) ≤ ((∑ ρ ∈ Z, analyticOrderNatAt G ρ : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_ones Z).le.trans (Finset.sum_le_sum horder)
  linarith

include hscale hc₀ hC hA in
/-- **Strip-growth wrapper for `reZeroCount_of`**: given analyticity of `f₁(z + iT)` and
`f₂(z - iT)` on `B(2, 1.9 * 1.05)`, conjugation symmetry on `[1/2, 2]`, `c₀ ≤ Re f₁(2 + iT)`, and
polynomial strip growth `‖f₁ s‖, ‖f₂ s‖ ≤ C * (scale * (|s.im| + 3)) ^ A` for `0.15 ≤ s.re` and
`|s.im ∓ T| ≤ 1.71`, concludes the explicit Jensen count on `[1/2, 2]`. -/
theorem reZeroCount_of_strip_growth
    (hf₁a : ∀ z ∈ Metric.ball (2 : ℂ) (1.9 * 1.05), AnalyticAt ℂ f₁ (z + T * I))
    (hf₂a : ∀ z ∈ Metric.ball (2 : ℂ) (1.9 * 1.05), AnalyticAt ℂ f₂ (z - T * I))
    (hconj : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      f₂ ((σ : ℂ) - T * I) = (starRingEnd ℂ) (f₁ ((σ : ℂ) + T * I)))
    (hre2 : c₀ ≤ (f₁ (2 + T * I)).re)
    (hf₁g : ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → |s.im - T| ≤ 1.71 →
      ‖f₁ s‖ ≤ C * (scale * (|s.im| + 3)) ^ A)
    (hf₂g : ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → |s.im + T| ≤ 1.71 →
      ‖f₂ s‖ ≤ C * (scale * (|s.im| + 3)) ^ A) :
    let S := {σ : ℝ | σ ∈ Set.Icc (1 / 2 : ℝ) 2 ∧ (f₁ ((σ : ℂ) + T * I)).re = 0}
    S.Finite ∧ (S.ncard : ℝ) ≤
      (1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log (max (C / c₀) 1) + 2 * A)) *
        Real.log (scale * (|T| + 3)) :=
  reZeroCount_of (f₂ := f₂) hscale hc₀ hC hA
    (fun z hz =>
      ((show AnalyticAt ℂ (fun w => f₁ (w + T * I)) z from (hf₁a z hz).comp_of_eq (by fun_prop) rfl).add
        (show AnalyticAt ℂ (fun w => f₂ (w - T * I)) z from (hf₂a z hz).comp_of_eq (by fun_prop) rfl)).div_const)
    (fun σ hσ => by unfold symFn; rw [hconj σ hσ, Complex.add_conj]; push_cast; ring)
    hre2 fun w hw => by
      have hwre := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
      have hwim := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
      have h19 : |1.9 * w.im| ≤ 1.71 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.9)]; nlinarith [abs_le.mpr hwim]
      have hpt : ∀ (s : ℂ) (ε : ℝ), ε = 1 ∨ ε = -1 → s.re = 2 + 1.9 * w.re → s.im = 1.9 * w.im + ε * T →
          (0.15 : ℝ) ≤ s.re ∧ |s.im - ε * T| ≤ 1.71 ∧
            C * (scale * (|s.im| + 3)) ^ A ≤ C * (scale * (|T| + 5)) ^ A := fun s ε hε hsre hsim =>
        ⟨by nlinarith, by rw [hsim, add_sub_cancel_right]; exact h19,
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by nlinarith [abs_nonneg s.im]) (by
            have hεT : |ε * T| = |T| := by rcases hε with rfl | rfl <;> simp
            have := abs_add_le (1.9 * w.im) (ε * T); rw [hsim]; nlinarith) hA) hC.le⟩
      obtain ⟨h1re, h1im, h1b⟩ := hpt (2 + ((19 / 10 : ℝ) : ℂ) * w + T * I) 1 (Or.inl rfl) (by simp; norm_num) (by simp; norm_num)
      obtain ⟨h2re, h2im, h2b⟩ := hpt (2 + ((19 / 10 : ℝ) : ℂ) * w - T * I) (-1) (Or.inr rfl) (by simp; norm_num) (by simp; norm_num; ring)
      have ha := (hf₁g _ h1re (by simpa using h1im)).trans h1b
      have hb := (hf₂g _ h2re (by simpa [sub_neg_eq_add] using h2im)).trans h2b
      unfold symFn; rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (f₁ (2 + ((19 / 10 : ℝ) : ℂ) * w + T * I)) (f₂ (2 + ((19 / 10 : ℝ) : ℂ) * w - T * I))]

end ReZero

/-! ### Part 3: Generic Riemann–von Mangoldt main-term assembly -/

/-- Triangle bound on `|(halfContour F T₁ T₂).im|` from horizontal bounds and a vertical `σ = 2`
bound. -/
lemma abs_im_halfContour_le {F : ℂ → ℂ} {T₁ T₂ b₁ b₂ bV : ℝ}
    (h1 : |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₁ * I)).im| ≤ b₁)
    (h2 : |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₂ * I)).im| ≤ b₂)
    (hv : |(∫ t in T₁..T₂, F (2 + t * I) * I).im| ≤ bV) :
    |(halfContour F T₁ T₂).im| ≤ b₁ + bV + b₂ := by
  simp only [halfContour, Complex.add_im, Complex.sub_im, ← intervalIntegral.integral_mul_const]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)

/-- **Generic Riemann–von Mangoldt main-term assembly (scaled by `scale ≥ 1`)**:
unifies `RvM/MainTerm.lean` (`scale = 1`), `ThmE/MainTermChi.lean` (`scale = q`, `q`-uniform),
and `XiPrime/ZeroCount/GenericRvM.lean` (`scale = 1`). -/
theorem rvM_main_scaled (Zc : ZeroConfig) (Good : ℝ → Prop) (Λ : ℂ → ℂ)
    (μ ell : ℝ → ℝ) {scale a₀ CY KY TY A₀ CM Cμ Tμ : ℝ}
    (hscale : 1 ≤ scale) (ha₀ : 0 ≤ a₀)
    (hCY : 0 ≤ CY) (hKY : 0 ≤ KY) (hA₀ : 0 ≤ A₀) (hCM : 0 ≤ CM)
    (hgood : ∀ a : ℝ, a₀ ≤ a → ∃ T ∈ Set.Icc a (a + 1), Good T)
    (hcount : ∀ T₁ T₂ : ℝ, max a₀ 1 ≤ T₁ → T₁ < T₂ → Good T₁ → Good T₂ →
      (Zc.N T₁ T₂ : ℝ) = (1 / Real.pi) * (halfContour (logDeriv Λ) T₁ T₂).im)
    (hres : ∀ T₁ T₂ : ℝ, max (max a₀ 1) TY ≤ T₁ → T₁ < T₂ → Good T₁ → Good T₂ →
      |(halfContour (logDeriv Λ) T₁ T₂).im - Real.pi * ∫ t in T₁..T₂, μ t|
        ≤ CY * Real.log (scale * (|T₁| + 3)) + KY + CY * Real.log (scale * (|T₂| + 3)))
    (hloc : ∀ t : ℝ, (Zc.N t (t + 1) : ℝ) ≤ A₀ * Real.log (scale * (|t| + 3)))
    (hμc : Continuous μ)
    (hμle : ∀ τ : ℝ, 1 ≤ τ → |μ τ| ≤ CM * Real.log (scale * (τ + 3)))
    (hint : ∀ T : ℝ, Tμ ≤ T → |(∫ τ in T..(2 * T), μ τ) - T * ell T / (2 * Real.pi)| ≤ Cμ / T) :
    ∀ T : ℝ, max (max (max (TY + 1) (Tμ + 1)) 4) (a₀ + 1) ≤ T →
      |(Zc.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell T|
        ≤ (4 * CY + KY + 4 * A₀ + 4 * CM + |Cμ|) * Real.log (scale * (T + 2)) := by
  intro T hT'
  have hT := le_trans (le_max_left _ _) hT'
  have hTa₀ : a₀ + 1 ≤ T := le_trans (le_max_right _ _) hT'
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hT
  have hTY : TY + 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTμ : Tμ + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  set L' : ℝ := Real.log (scale * (T + 2)) with hL'def
  have hL'1 : 1 ≤ L' := by
    rw [hL'def, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9])
  have hlog2 : ∀ x : ℝ, 0 < x → x ≤ 2 * T + 4 → Real.log (scale * x) ≤ 2 * L' := fun x hx hxu => by
    have hsq : scale * x ≤ (scale * (T + 2)) ^ 2 :=
      (mul_le_mul (by nlinarith : scale ≤ scale ^ 2) (by nlinarith : x ≤ (T + 2) ^ 2) hx.le (by positivity)).trans_eq (by ring)
    exact (Real.log_le_log (by positivity) hsq).trans_eq (by rw [hL'def, Real.log_pow]; push_cast; ring)
  obtain ⟨T₁, ⟨hT₁a, hT₁b'⟩, hg1⟩ := hgood (T - 1) (by linarith)
  obtain ⟨T₂, ⟨hT₂a, hT₂b⟩, hg2⟩ := hgood (2 * T) (by linarith)
  have hT₁b : T₁ ≤ T := by linarith
  have h1T₁ : 1 ≤ T₁ := by linarith
  have h12 : T₁ < T₂ := by linarith
  have hN := hcount T₁ T₂ (max_le (by linarith) h1T₁) h12 hg1 hg2
  set Rres : ℝ := (halfContour (logDeriv Λ) T₁ T₂).im - Real.pi * ∫ t in T₁..T₂, μ t with hRres
  have hRb := hres T₁ T₂ (max_le (max_le (by linarith) h1T₁) (by linarith)) h12 hg1 hg2
  have hA : |(1 / Real.pi) * Rres| ≤ (4 * CY + KY) * L' := by
    have e1 : Real.log (scale * (|T₁| + 3)) ≤ 2 * L' := by rw [abs_of_pos (by linarith)]; exact hlog2 _ (by linarith) (by linarith)
    have e2 : Real.log (scale * (|T₂| + 3)) ≤ 2 * L' := by rw [abs_of_pos (by linarith)]; exact hlog2 _ (by linarith) (by linarith)
    have hRlog : |Rres| ≤ (4 * CY + KY) * L' := by
      linarith [mul_le_mul_of_nonneg_left e1 hCY, mul_le_mul_of_nonneg_left e2 hCY, le_mul_of_one_le_right hKY hL'1]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three]))).trans hRlog
  have hadd : (Zc.N T₁ T₂ : ℝ) = (Zc.N T₁ T : ℝ) + (Zc.N T (2 * T) : ℝ) + (Zc.N (2 * T) T₂ : ℝ) := by
    rw [Zc.N_add hT₁b (by linarith : T ≤ T₂), Zc.N_add (by linarith : T ≤ 2 * T) hT₂a]; push_cast; ring
  have hwin : ∀ a b : ℝ, 1 ≤ a → b ≤ a + 1 → a ≤ 2 * T → (Zc.N a b : ℝ) ≤ 2 * A₀ * L' := fun a b ha hab ha2T =>
    ((Nat.cast_le.mpr (Zc.N_mono le_rfl hab)).trans (hloc a)).trans
      ((mul_le_mul_of_nonneg_left (show Real.log (scale * (|a| + 3)) ≤ 2 * L' by
        rw [abs_of_pos (by linarith)]; exact hlog2 _ (by linarith) (by linarith)) hA₀).trans_eq (by ring))
  have hw1 := hwin T₁ T h1T₁ (by linarith) (by linarith)
  have hw2 := hwin (2 * T) T₂ (by linarith) hT₂b le_rfl
  have hμsplit : (∫ t in T₁..T₂, μ t)
      = (∫ t in T₁..T, μ t) + (∫ t in T..(2 * T), μ t) + ∫ t in (2 * T)..T₂, μ t := by
    rw [(integral_add_adjacent_intervals (hμc.intervalIntegrable T₁ (2 * T)) (hμc.intervalIntegrable (2 * T) T₂)).symm,
      (integral_add_adjacent_intervals (hμc.intervalIntegrable T₁ T) (hμc.intervalIntegrable T (2 * T))).symm]
  have hμwin : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * T + 1 → b - a ≤ 1 → |∫ t in a..b, μ t| ≤ 2 * CM * L' := fun a b ha hab hb hba => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := CM * (2 * L')) fun t ht => by
      rw [Set.uIoc_of_le hab] at ht; rw [Real.norm_eq_abs]
      exact (hμle t (le_trans ha ht.1.le)).trans (mul_le_mul_of_nonneg_left (hlog2 _ (by linarith [ht.1]) (by linarith [ht.2])) hCM)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hba (by positivity : 0 ≤ CM * (2 * L'))).trans_eq (by ring))
  have hμ1 := hμwin T₁ T h1T₁ hT₁b (by linarith) (by linarith)
  have hμ2 := hμwin (2 * T) T₂ (by linarith) hT₂a (by linarith) (by linarith)
  have hD : |(∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi)| ≤ |Cμ| * L' :=
    ((hint T (by linarith)).trans (div_le_div_of_nonneg_right (le_abs_self _) (by linarith))).trans <|
      ((div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by linarith)).trans_eq (div_one _)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hL'1)
  have h5 : (Zc.N T₁ T₂ : ℝ) = (∫ t in T₁..T₂, μ t) + (1 / Real.pi) * Rres := by
    rw [hN, hRres, mul_sub]; field_simp [Real.pi_ne_zero]; ring
  set x₁ := (1 / Real.pi) * Rres
  set x₂ := ∫ t in T₁..T, μ t
  set x₃ := ∫ t in (2 * T)..T₂, μ t
  set x₄ := (∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi)
  set x₅ := (Zc.N T₁ T : ℝ) + (Zc.N (2 * T) T₂ : ℝ)
  rw [show (Zc.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell T = (x₁ + (x₂ + x₃ + x₄)) - x₅ by
    rw [hμsplit] at h5; rw [show T / (2 * Real.pi) * ell T = T * ell T / (2 * Real.pi) by ring]; dsimp only [x₄, x₅]; linarith]
  have h5abs : |x₅| = (Zc.N T₁ T : ℝ) + (Zc.N (2 * T) T₂ : ℝ) := abs_of_nonneg (by positivity)
  linarith [abs_sub (x₁ + (x₂ + x₃ + x₄)) x₅, abs_add_le x₁ (x₂ + x₃ + x₄), abs_add_le (x₂ + x₃) x₄, abs_add_le x₂ x₃]

end Zeta23.RvM
