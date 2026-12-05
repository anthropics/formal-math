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
  have hU : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball 0 R).isPreconnected
  rcases hA.eqOn_zero_or_eventually_ne_zero_of_preconnected hU with h0 | hcod
  · exact absurd (h0 hz₀) hfz₀
  rw [Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin] at hcod
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 R := Metric.closedBall_subset_ball hrR
  have hloc : ∀ z ∈ Metric.closedBall (0 : ℂ) r, ∃ t ∈ nhds z,
      (t ∩ {x : ℂ | x ∈ Metric.ball (0 : ℂ) R ∧ f x = 0}).Finite := by
    intro z hz
    obtain ⟨t, ht, hfin⟩ := hcod z (hsub hz)
    refine ⟨t, ht, hfin.subset ?_⟩
    rintro x ⟨hxt, hxU, hx0⟩
    exact ⟨hxt, hxU, by simpa using hx0⟩
  choose t ht hfin using hloc
  obtain ⟨I, hcover⟩ := (isCompact_closedBall (0 : ℂ) r).elim_nhds_subcover' t ht
  refine ((I.finite_toSet.biUnion fun z _ => hfin z z.2).subset ?_)
  rintro x ⟨hxr, hx0⟩
  have hxball : x ∈ Metric.closedBall (0 : ℂ) r := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨z, hzI, hxz⟩ := Set.mem_iUnion₂.mp (hcover hxball)
  exact Set.mem_iUnion₂.mpr ⟨z, hzI, hxz, hsub hxball, hx0⟩

/-- Order transport for an affine-rescaled analytic function `z ↦ f (s₀ + c * z) * u`. -/
lemma analyticOrderAt_comp_affine_mul {f : ℂ → ℂ} {s₀ c u w : ℂ}
    (hf : AnalyticAt ℂ f (s₀ + c * w)) (hc : c ≠ 0) (hu : u ≠ 0) :
    analyticOrderAt (fun z : ℂ => f (s₀ + c * z) * u) w = analyticOrderAt f (s₀ + c * w) := by
  have haff : AnalyticAt ℂ (fun z : ℂ => s₀ + c * z) w := by fun_prop
  have hcomp : AnalyticAt ℂ (fun z => f (s₀ + c * z)) w := hf.comp_of_eq haff rfl
  have hmul : (fun z ↦ f (s₀ + c * z) * u) = (fun z => f (s₀ + c * z)) * fun _ => u := rfl
  rw [hmul, analyticOrderAt_mul hcomp analyticAt_const,
    analyticAt_const.analyticOrderAt_eq_zero.mpr hu, add_zero]
  have hderiv : deriv (fun z : ℂ => s₀ + c * z) w ≠ 0 := by
    rw [deriv_const_add, deriv_const_mul _ differentiableAt_id, deriv_id'']; simpa using hc
  simpa [Function.comp_def] using analyticOrderAt_comp_of_deriv_ne_zero (f := f) haff hderiv

/-- Elementary log lower bound: `1 ≤ log (scale * (|t| + 3))` for `1 ≤ scale`. -/
lemma one_le_log_scale_add_three {scale : ℝ} (hscale : 1 ≤ scale) (t : ℝ) :
    1 ≤ Real.log (scale * (|t| + 3)) := by
  rw [← Real.log_exp 1]
  apply Real.log_le_log (Real.exp_pos 1)
  have := Real.exp_one_lt_d9
  nlinarith [abs_nonneg t]

/-- Elementary log comparison: `log (scale * (|t| + 6)) ≤ 2 * log (scale * (|t| + 3))`
for `1 ≤ scale`. -/
lemma log_scale_add_six_le {scale : ℝ} (hscale : 1 ≤ scale) (t : ℝ) :
    Real.log (scale * (|t| + 6)) ≤ 2 * Real.log (scale * (|t| + 3)) := by
  rw [← Real.log_rpow (by nlinarith [abs_nonneg t]), Real.rpow_two]
  apply Real.log_le_log (by nlinarith [abs_nonneg t])
  have ht := abs_nonneg t
  have hs2 : scale ≤ scale ^ 2 := by nlinarith
  have ht2 : |t| + 6 ≤ (|t| + 3) ^ 2 := by nlinarith
  calc scale * (|t| + 6) ≤ scale ^ 2 * (|t| + 3) ^ 2 := mul_le_mul hs2 ht2 (by linarith) (by positivity)
    _ = (scale * (|t| + 3)) ^ 2 := by ring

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
  set r : ℝ := 0.84 with hr
  set R : ℝ := 0.95 with hR
  set c₀_pt : ℂ := 2 + (t + 1 / 2 : ℝ) * I with hc₀
  set κ : ℂ := ((19 / 10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hfc₀ : D.c₀ ≤ ‖D.f c₀_pt‖ := D.hlow t ht
  have hfc₀ne : D.f c₀_pt ≠ 0 := by
    intro h; rw [h, norm_zero] at hfc₀; linarith [D.hc₀]
  set u : ℂ := (D.f c₀_pt)⁻¹ with hu
  have hu0 : u ≠ 0 := inv_ne_zero hfc₀ne
  have hnu : ‖u‖ ≤ D.c₀⁻¹ := by
    rw [hu, norm_inv]; exact inv_anti₀ D.hc₀ hfc₀
  set G : ℂ → ℂ := fun w => D.f (c₀_pt + κ * w) * u with hG
  have hGball : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1.05) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hmem : c₀_pt + κ * w ∈ Metric.ball c₀_pt (1.9 * 1.05) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]
      nlinarith
    exact ((D.hfa t ht _ hmem).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => c₀_pt + κ * w) w) rfl).mul analyticAt_const
  have hfAnalytic : AnalyticOnNhd ℂ G (Metric.closedBall (0 : ℂ) 1) :=
    hGball.mono (Metric.closedBall_subset_ball (by norm_num))
  have hG0 : G 0 = 1 := by simp [hG, hu, hfc₀ne]
  have hfin : (SetOfZeros 1 G).Finite := by
    have h := finite_zeros_closedBall (f := G) (R := 1.05) (r := 1) (by norm_num) hGball
      (z₀ := 0) (by simp; norm_num) (by rw [hG0]; exact one_ne_zero)
    exact h.subset fun _ hz => hz
  set M : ℝ := max (D.C / D.c₀) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMratio : D.C / D.c₀ ≤ M := le_max_left _ _
  set B : ℝ := M * (D.scale * (|t| + 6)) ^ D.A with hB
  have hfz : ∀ z : ℂ, ‖z‖ ≤ R → ‖G z‖ ≤ B := by
    intro z hz
    have hmem : c₀_pt + κ * z ∈ Metric.closedBall c₀_pt (1.9 * 0.95) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ, hR] at *
      nlinarith
    have h1 := D.hgrow t ht _ hmem
    have hpow0 : 0 ≤ (D.scale * (|t| + 6)) ^ D.A :=
      Real.rpow_nonneg (by nlinarith [D.hscale, abs_nonneg t]) _
    calc ‖G z‖ = ‖D.f (c₀_pt + κ * z)‖ * ‖u‖ := by rw [hG]; exact norm_mul _ _
      _ ≤ (D.C * (D.scale * (|t| + 6)) ^ D.A) * D.c₀⁻¹ :=
          mul_le_mul h1 hnu (norm_nonneg _) (mul_nonneg D.hC.le hpow0)
      _ = (D.C / D.c₀) * (D.scale * (|t| + 6)) ^ D.A := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right hMratio hpow0
  have hrlt1 : r < 1 := by norm_num [hr]
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) hrlt1
    (by norm_num [hr, hR]) (by norm_num [hR]) hfAnalytic hG0 hfin hfz
  set Z : Finset ℂ := (finiteSetOfZeros_mono hrlt1 hfin).toFinset with hZdef
  set W : Set ℂ := D.Zc.window t (t + 1) ∩ {ρ : ℂ | 1 / 2 ≤ ρ.re} with hW
  have hWfin : W.Finite := (D.Zc.window_finite t (t + 1)).subset inter_subset_left
  set φ : ℂ → ℂ := fun ρ => (ρ - c₀_pt) / κ with hφ
  have hφinj : Function.Injective φ := by
    intro a b h; simp only [hφ] at h
    have := congrArg (fun w => c₀_pt + κ * w) h
    simpa [mul_div_cancel₀ _ hκ0] using this
  have hφinv : ∀ ρ, c₀_pt + κ * φ ρ = ρ := fun ρ => by simp only [hφ]; field_simp; ring
  have hφnorm : ∀ ρ ∈ W, ‖φ ρ‖ ≤ r := by
    rintro ρ ⟨⟨hρZ, hρt, hρt1⟩, hρre⟩
    have hstrip := D.Zc.strip ρ hρZ
    simp only [hφ, norm_div, hnormκ]
    rw [div_le_iff₀ (by norm_num), hr]
    have hre : (ρ - c₀_pt).re = ρ.re - 2 := by simp [hc₀]
    have him : (ρ - c₀_pt).im = ρ.im - (t + 1 / 2) := by simp [hc₀]
    have hsq : ‖ρ - c₀_pt‖ ^ 2 ≤ (0.84 * 1.9) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
      have := hstrip.2; have := hρre.out; nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
  have hmemS : ∀ ρ ∈ W, φ ρ ∈ Z := by
    intro ρ hρ
    rw [hZdef, Set.Finite.mem_toFinset]
    refine ⟨hφnorm ρ hρ, ?_⟩
    simp only [hG, hφinv, (D.hlink ρ hρ.1.1 hρ.2).1, zero_mul]
  have hmult : ∀ ρ ∈ W, (D.Zc.mult ρ : ℝ) = (analyticOrderNatAt G (φ ρ) : ℝ) := by
    intro ρ hρ
    have hball_ρ : c₀_pt + κ * φ ρ ∈ Metric.ball c₀_pt (1.9 * 1.05) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]
      have := hφnorm ρ hρ; rw [hr] at this; nlinarith
    have hord : analyticOrderNatAt G (φ ρ) = analyticOrderNatAt D.f ρ := by
      unfold analyticOrderNatAt
      have h1 := congrArg ENat.toNat (analyticOrderAt_comp_affine_mul (D.hfa t ht _ hball_ρ) hκ0 hu0)
      rwa [hφinv ρ] at h1
    rw [hord, (D.hlink ρ hρ.1.1 hρ.2).2]
  have hsum : (∑ᶠ ρ ∈ W, (D.Zc.mult ρ : ℝ)) ≤
      ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hWfin,
      Finset.sum_congr rfl (fun ρ hρ => hmult ρ (hWfin.mem_toFinset.mp hρ)),
      ← Finset.sum_image (f := fun w => (analyticOrderNatAt G w : ℝ)) (fun _ _ _ _ h => hφinj h)]
    push_cast
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hw
      exact hmemS ρ (hWfin.mem_toFinset.mp hρ)
    · intros; positivity
  have hlog3 := one_le_log_scale_add_three D.hscale t
  have hlog6 := log_scale_add_six_le D.hscale t
  have hlogB : Real.log B ≤ (Real.log M + 2 * D.A) * Real.log (D.scale * (|t| + 3)) := by
    have hpow_pos : 0 < (D.scale * (|t| + 6)) ^ D.A :=
      Real.rpow_pos_of_pos (by nlinarith [D.hscale, abs_nonneg t]) _
    rw [hB, Real.log_mul (by linarith) hpow_pos.ne',
      Real.log_rpow (by nlinarith [D.hscale, abs_nonneg t])]
    have h1 : Real.log M ≤ Real.log M * Real.log (D.scale * (|t| + 3)) :=
      le_mul_of_one_le_right (Real.log_nonneg hM1) hlog3
    have h2 : D.A * Real.log (D.scale * (|t| + 6))
        ≤ D.A * (2 * Real.log (D.scale * (|t| + 3))) :=
      mul_le_mul_of_nonneg_left hlog6 D.hA
    linarith
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  calc (D.Zc.N t (t + 1) : ℝ)
      ≤ 2 * ∑ᶠ ρ ∈ W, (D.Zc.mult ρ : ℝ) := D.Zc.N_le_two_mul_half t (t + 1)
    _ ≤ 2 * ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) := by linarith [hsum]
    _ ≤ 2 * (1 / Real.log (R / r) * Real.log B) := by
        have h : ((∑ ρ' ∈ Z, analyticOrderNatAt G ρ' : ℕ) : ℝ) ≤
            1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
        linarith
    _ ≤ 2 * (1 / Real.log (R / r) * ((Real.log M + 2 * D.A) * Real.log (D.scale * (|t| + 3)))) := by
        have := mul_le_mul_of_nonneg_left hlogB (by positivity : (0 : ℝ) ≤ 1 / Real.log (R / r))
        linarith
    _ = _ := by rw [hr, hR, hM]; ring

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
    have hmono : D.Zc.N t (t + 1) ≤ D.Zc.N (-D.t₀) (D.t₀ + 1) :=
      D.Zc.N_mono ht'.1.le (by linarith)
    calc (D.Zc.N t (t + 1) : ℝ) ≤ (D.Zc.N (-D.t₀) (D.t₀ + 1) : ℝ) := by exact_mod_cast hmono
      _ ≤ K * Real.log (D.scale * (|t| + 3)) := le_mul_of_one_le_right (Nat.cast_nonneg _) hlog3
      _ ≤ max 1 (max A₁ K) * Real.log (D.scale * (|t| + 3)) :=
          mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by linarith)

/-! ### Part 2: Symmetrised real-part zero count (`reZeroCount_of`) -/

/-- Symmetrised function `g_T(z) := (f₁(z + iT) + f₂(z - iT)) / 2`, equal to `Re f₁(σ + iT)` on `ℝ`
when `f₂(σ - iT) = conj (f₁(σ + iT))`. -/
def symFn (f₁ f₂ : ℂ → ℂ) (T : ℝ) (z : ℂ) : ℂ :=
  (f₁ (z + T * I) + f₂ (z - T * I)) / 2

/-- **Generic Jensen count for real-part zeros on `[1/2, 2]`** (r = 0.8, R = 0.9 around `2`):
constant is explicit and independent of `scale` and `T`. -/
theorem reZeroCount_of {f₁ f₂ : ℂ → ℂ} {scale c₀ C A : ℝ}
    (hscale : 1 ≤ scale) (hc₀ : 0 < c₀) (hC : 0 < C) (hA : 0 ≤ A)
    {T : ℝ}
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
  set r : ℝ := 0.8 with hr
  set R : ℝ := 0.9 with hR
  set κ : ℂ := ((19 / 10 : ℝ) : ℂ) with hκ
  have hκ0 : κ ≠ 0 := by simp [hκ]
  have hnormκ : ‖κ‖ = 1.9 := by simp [hκ]; norm_num
  have hg2 : symFn f₁ f₂ T 2 = (((f₁ ((2 : ℂ) + T * I)).re : ℝ) : ℂ) := by
    simpa using hreal 2 ⟨by norm_num, le_rfl⟩
  have hg2ne : symFn f₁ f₂ T 2 ≠ 0 := by
    rw [hg2]; simp only [ne_eq, Complex.ofReal_eq_zero]; linarith
  set u : ℂ := (symFn f₁ f₂ T 2)⁻¹ with hu
  have hnu : ‖u‖ ≤ c₀⁻¹ := by
    rw [hu, norm_inv, hg2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact inv_anti₀ hc₀ hre2
  set G : ℂ → ℂ := fun w => symFn f₁ f₂ T (2 + κ * w) * u with hG
  have hGball : AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) 1.05) := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hmem : (2 : ℂ) + κ * w ∈ Metric.ball (2 : ℂ) (1.9 * 1.05) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnormκ]
      nlinarith
    exact ((hfa _ hmem).comp_of_eq
      (by fun_prop : AnalyticAt ℂ (fun w : ℂ => (2 : ℂ) + κ * w) w) rfl).mul analyticAt_const
  have hG0 : G 0 = 1 := by simp [hG, hu, hg2ne]
  have hfin : (SetOfZeros 1 G).Finite := by
    have h := finite_zeros_closedBall (f := G) (R := 1.05) (r := 1) (by norm_num) hGball
      (z₀ := 0) (by simp; norm_num) (by rw [hG0]; exact one_ne_zero)
    exact h.subset fun _ hz => hz
  set M : ℝ := max (C / c₀) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMratio : C / c₀ ≤ M := le_max_left _ _
  set B : ℝ := M * (scale * (|T| + 5)) ^ A with hB
  have hfz : ∀ w : ℂ, ‖w‖ ≤ R → ‖G w‖ ≤ B := by
    intro w hw
    have hpow0 : 0 ≤ (scale * (|T| + 5)) ^ A :=
      Real.rpow_nonneg (by nlinarith [abs_nonneg T]) _
    calc ‖G w‖ = ‖symFn f₁ f₂ T (2 + κ * w)‖ * ‖u‖ := by rw [hG]; exact norm_mul _ _
      _ ≤ (C * (scale * (|T| + 5)) ^ A) * c₀⁻¹ :=
          mul_le_mul (hgrow w hw) hnu (norm_nonneg _) (mul_nonneg hC.le hpow0)
      _ = (C / c₀) * (scale * (|T| + 5)) ^ A := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right hMratio hpow0
  have hrlt1 : r < 1 := by norm_num [hr]
  have hZ := ZerosBound (B := B) (r := r) (R := R) (by norm_num [hr]) hrlt1
    (by norm_num [hr, hR]) (by norm_num [hR])
    (hGball.mono (Metric.closedBall_subset_ball (by norm_num))) hG0 hfin hfz
  set Z : Finset ℂ := (finiteSetOfZeros_mono hrlt1 hfin).toFinset with hZdef
  have horder : ∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt G ρ := by
    intro ρ hρ
    rw [hZdef, Set.Finite.mem_toFinset] at hρ
    obtain ⟨hρr, hρ0⟩ := hρ
    have hρr' : ‖ρ‖ ≤ r := hρr
    have han : AnalyticAt ℂ G ρ := hGball ρ (by rw [Metric.mem_ball, dist_zero_right, hr] at *; linarith)
    have hne0 : analyticOrderAt G ρ ≠ 0 := han.analyticOrderAt_ne_zero.mpr hρ0
    have hnetop : analyticOrderAt G ρ ≠ ⊤ := by
      refine hGball.analyticOrderAt_ne_top_of_isPreconnected (convex_ball _ _).isPreconnected
        (x := 0) (by simp; norm_num) (by rw [Metric.mem_ball, dist_zero_right, hr] at *; linarith) ?_
      rw [(hGball 0 (by simp; norm_num)).analyticOrderAt_eq_zero.mpr (by rw [hG0]; exact one_ne_zero)]
      exact ENat.zero_ne_top
    unfold analyticOrderNatAt
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnetop
    rw [← hn] at hne0 ⊢
    simp only [ENat.toNat_natCast, ne_eq, Nat.cast_eq_zero] at hne0 ⊢
    omega
  set φ : ℝ → ℂ := fun σ => ((σ - 2 : ℝ) : ℂ) / κ with hφ
  have hφinj : Set.InjOn φ S := by
    intro a _ b _ h
    simp only [hφ] at h
    have h' : ((a - 2 : ℝ) : ℂ) = ((b - 2 : ℝ) : ℂ) := by
      have := congrArg (fun z => z * κ) h
      simpa [div_mul_cancel₀ _ hκ0] using this
    linarith [Complex.ofReal_inj.mp h']
  have himg : φ '' S ⊆ (↑Z : Set ℂ) := by
    rintro _ ⟨σ, ⟨hσI, hσ0⟩, rfl⟩
    rw [hZdef, Set.Finite.coe_toFinset]
    refine ⟨?_, ?_⟩
    · show ‖((σ - 2 : ℝ) : ℂ) / κ‖ ≤ r
      rw [norm_div, hnormκ, Complex.norm_real, Real.norm_eq_abs, hr,
        abs_of_nonpos (by linarith [hσI.2]), div_le_iff₀ (by norm_num)]
      linarith [hσI.1]
    · show G (φ σ) = 0
      have hfix : (2 : ℂ) + κ * φ σ = (σ : ℂ) := by
        simp only [hφ]; field_simp; push_cast; ring
      simp only [hG, hfix, hreal σ hσI, hσ0, Complex.ofReal_zero, zero_mul]
  have hfinS : S.Finite := Set.Finite.of_finite_image (Z.finite_toSet.subset himg) hφinj
  refine ⟨hfinS, ?_⟩
  have hcard : (S.ncard : ℝ) ≤ (Z.card : ℝ) := by
    have h1 : S.ncard = (φ '' S).ncard := hφinj.ncard_image.symm
    have h2 : (φ '' S).ncard ≤ (↑Z : Set ℂ).ncard := Set.ncard_le_ncard himg Z.finite_toSet
    rw [Set.ncard_coe_finset] at h2
    exact_mod_cast h1 ▸ h2
  have hsum : (Z.card : ℝ) ≤ ((∑ ρ ∈ Z, analyticOrderNatAt G ρ : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_eq_sum_ones Z).le.trans (Finset.sum_le_sum horder)
  have hlog3 := one_le_log_scale_add_three hscale T
  have hlog5 : Real.log (scale * (|T| + 5)) ≤ 2 * Real.log (scale * (|T| + 3)) :=
    (Real.log_le_log (by nlinarith [abs_nonneg T]) (by nlinarith [abs_nonneg T])).trans
      (log_scale_add_six_le hscale T)
  have hlogB : Real.log B ≤ (Real.log M + 2 * A) * Real.log (scale * (|T| + 3)) := by
    rw [hB, Real.log_mul (by linarith) (by positivity),
      Real.log_rpow (by nlinarith [abs_nonneg T])]
    have h1 : Real.log M ≤ Real.log M * Real.log (scale * (|T| + 3)) :=
      le_mul_of_one_le_right (Real.log_nonneg hM1) hlog3
    have h2 : A * Real.log (scale * (|T| + 5)) ≤ A * (2 * Real.log (scale * (|T| + 3))) :=
      mul_le_mul_of_nonneg_left hlog5 hA
    linarith
  have hlogRr : 0 < Real.log (R / r) := Real.log_pos (by norm_num [hr, hR])
  calc (S.ncard : ℝ) ≤ (Z.card : ℝ) := hcard
    _ ≤ _ := hsum
    _ ≤ 1 / Real.log (R / r) * Real.log B := by exact_mod_cast hZ
    _ ≤ 1 / Real.log (R / r) * ((Real.log M + 2 * A) * Real.log (scale * (|T| + 3))) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
    _ = _ := by rw [hr, hR, hM]; ring

/-- **Strip-growth wrapper for `reZeroCount_of`**: given analyticity of `f₁(z + iT)` and
`f₂(z - iT)` on `B(2, 1.9 * 1.05)`, conjugation symmetry on `[1/2, 2]`, `c₀ ≤ Re f₁(2 + iT)`, and
polynomial strip growth `‖f₁ s‖, ‖f₂ s‖ ≤ C * (scale * (|s.im| + 3)) ^ A` for `0.15 ≤ s.re` and
`|s.im ∓ T| ≤ 1.71`, concludes the explicit Jensen count on `[1/2, 2]`. -/
theorem reZeroCount_of_strip_growth {f₁ f₂ : ℂ → ℂ} {scale c₀ C A : ℝ}
    (hscale : 1 ≤ scale) (hc₀ : 0 < c₀) (hC : 0 < C) (hA : 0 ≤ A) {T : ℝ}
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
        Real.log (scale * (|T| + 3)) := by
  have hfa : AnalyticOnNhd ℂ (symFn f₁ f₂ T) (Metric.ball (2 : ℂ) (1.9 * 1.05)) := by
    intro z hz
    have ha : AnalyticAt ℂ (fun w => f₁ (w + T * I)) z :=
      (hf₁a z hz).comp_of_eq (by fun_prop) rfl
    have hb : AnalyticAt ℂ (fun w => f₂ (w - T * I)) z :=
      (hf₂a z hz).comp_of_eq (by fun_prop) rfl
    exact (ha.add hb).div_const
  have hreal : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      symFn f₁ f₂ T (σ : ℂ) = (((f₁ ((σ : ℂ) + T * I)).re : ℝ) : ℂ) := fun σ hσ => by
    unfold symFn; rw [hconj σ hσ, Complex.add_conj]; push_cast; ring
  have hgrow : ∀ w : ℂ, ‖w‖ ≤ 0.9 →
      ‖symFn f₁ f₂ T (2 + ((19 / 10 : ℝ) : ℂ) * w)‖ ≤ C * (scale * (|T| + 5)) ^ A := by
    intro w hw
    have hwre := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
    have hwim := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
    have h19 : |1.9 * w.im| ≤ 1.71 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1.9)]; nlinarith [abs_le.mpr hwim]
    have hpt : ∀ (s : ℂ) (ε : ℝ), ε = 1 ∨ ε = -1 →
        s.re = 2 + 1.9 * w.re → s.im = 1.9 * w.im + ε * T →
        (0.15 : ℝ) ≤ s.re ∧ |s.im - ε * T| ≤ 1.71 ∧
          C * (scale * (|s.im| + 3)) ^ A ≤ C * (scale * (|T| + 5)) ^ A := by
      intro s ε hε hsre hsim
      refine ⟨by nlinarith, by rw [hsim, add_sub_cancel_right]; exact h19, ?_⟩
      have hbase : |s.im| + 3 ≤ |T| + 5 := by
        rw [hsim]
        have hεT : |ε * T| = |T| := by rcases hε with rfl | rfl <;> simp
        linarith [abs_add_le (1.9 * w.im) (ε * T)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by nlinarith [abs_nonneg s.im]) (by nlinarith) hA) hC.le
    obtain ⟨h1re, h1im, h1b⟩ := hpt (2 + ((19 / 10 : ℝ) : ℂ) * w + T * I) 1 (Or.inl rfl)
      (by simp; norm_num) (by simp; norm_num)
    obtain ⟨h2re, h2im, h2b⟩ := hpt (2 + ((19 / 10 : ℝ) : ℂ) * w - T * I) (-1) (Or.inr rfl)
      (by simp; norm_num) (by simp; norm_num; ring)
    have ha := (hf₁g _ h1re (by simpa using h1im)).trans h1b
    have hb := (hf₂g _ h2re (by simpa [sub_neg_eq_add] using h2im)).trans h2b
    unfold symFn; rw [norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (f₁ (2 + ((19 / 10 : ℝ) : ℂ) * w + T * I))
      (f₂ (2 + ((19 / 10 : ℝ) : ℂ) * w - T * I))]
  exact reZeroCount_of hscale hc₀ hC hA hfa hreal hre2 hgrow

/-! ### Part 3: Generic Riemann–von Mangoldt main-term assembly -/

/-- Triangle bound on `|(halfContour F T₁ T₂).im|` from horizontal bounds and a vertical `σ = 2`
bound. -/
lemma abs_im_halfContour_le {F : ℂ → ℂ} {T₁ T₂ b₁ b₂ bV : ℝ}
    (h1 : |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₁ * I)).im| ≤ b₁)
    (h2 : |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₂ * I)).im| ≤ b₂)
    (hv : |(∫ t in T₁..T₂, F (2 + t * I) * I).im| ≤ bV) :
    |(halfContour F T₁ T₂).im| ≤ b₁ + bV + b₂ := by
  unfold halfContour
  have eim : ((∫ σ in (1 / 2 : ℝ)..2, F (σ + T₁ * I))
      + (∫ t in T₁..T₂, F (2 + t * I)) * I
      - ∫ σ in (1 / 2 : ℝ)..2, F (σ + T₂ * I)).im
      = (∫ σ in (1 / 2 : ℝ)..2, F (σ + T₁ * I)).im
        + ((∫ t in T₁..T₂, F (2 + t * I)) * I).im
        - (∫ σ in (1 / 2 : ℝ)..2, F (σ + T₂ * I)).im := by
    simp [Complex.add_im, Complex.sub_im]
  rw [eim]
  have hmulI : ((∫ t in T₁..T₂, F (2 + t * I)) * I).im
      = (∫ t in T₁..T₂, F (2 + t * I) * I).im :=
    congrArg Complex.im (intervalIntegral.integral_mul_const (μ := MeasureTheory.volume) I
      (fun t : ℝ => F (2 + t * I))).symm
  calc |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₁ * I)).im
        + ((∫ t in T₁..T₂, F (2 + t * I)) * I).im
        - (∫ σ in (1 / 2 : ℝ)..2, F (σ + T₂ * I)).im|
      ≤ |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₁ * I)).im|
        + |((∫ t in T₁..T₂, F (2 + t * I)) * I).im|
        + |(∫ σ in (1 / 2 : ℝ)..2, F (σ + T₂ * I)).im| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ b₁ + bV + b₂ := by rw [hmulI]; linarith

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
  have hT : max (max (TY + 1) (Tμ + 1)) 4 ≤ T := le_trans (le_max_left _ _) hT'
  have hTa₀ : a₀ + 1 ≤ T := le_trans (le_max_right _ _) hT'
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hT
  have hTY : TY + 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hTμ : Tμ + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  set L' : ℝ := Real.log (scale * (T + 2)) with hL'def
  have hL'1 : 1 ≤ L' := by
    rw [hL'def, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; nlinarith)
  have hlog2 : ∀ x : ℝ, 0 < x → x ≤ 2 * T + 4 → Real.log (scale * x) ≤ 2 * L' := by
    intro x hx hxu
    have hs2 : scale ≤ scale ^ 2 := by nlinarith
    have hx2 : x ≤ (T + 2) ^ 2 := by nlinarith
    have hsq : scale * x ≤ (scale * (T + 2)) ^ 2 := by
      calc scale * x ≤ scale ^ 2 * (T + 2) ^ 2 := mul_le_mul hs2 hx2 hx.le (by positivity)
        _ = (scale * (T + 2)) ^ 2 := by ring
    calc Real.log (scale * x) ≤ Real.log ((scale * (T + 2)) ^ 2) :=
          Real.log_le_log (by positivity) hsq
      _ = 2 * L' := by rw [hL'def, Real.log_pow]; push_cast; ring
  obtain ⟨T₁, hT₁mem, hg1⟩ := hgood (T - 1) (by linarith)
  obtain ⟨T₂, hT₂mem, hg2⟩ := hgood (2 * T) (by linarith)
  have hT₁a : T - 1 ≤ T₁ := hT₁mem.1
  have hT₁b : T₁ ≤ T := by linarith [hT₁mem.2]
  have hT₂a : 2 * T ≤ T₂ := hT₂mem.1
  have hT₂b : T₂ ≤ 2 * T + 1 := hT₂mem.2
  have h1T₁ : 1 ≤ T₁ := by linarith
  have h12 : T₁ < T₂ := by linarith
  have hN := hcount T₁ T₂ (max_le (by linarith) h1T₁) h12 hg1 hg2
  set Rres : ℝ := (halfContour (logDeriv Λ) T₁ T₂).im - Real.pi * ∫ t in T₁..T₂, μ t with hRres
  have hRb := hres T₁ T₂ (max_le (max_le (by linarith) h1T₁) (by linarith)) h12 hg1 hg2
  have hRlog : |Rres| ≤ (4 * CY + KY) * L' := by
    have e1 : Real.log (scale * (|T₁| + 3)) ≤ 2 * L' := by
      rw [abs_of_pos (by linarith : 0 < T₁)]; exact hlog2 _ (by linarith) (by linarith)
    have e2 : Real.log (scale * (|T₂| + 3)) ≤ 2 * L' := by
      rw [abs_of_pos (by linarith : 0 < T₂)]; exact hlog2 _ (by linarith) (by linarith)
    have h1 := mul_le_mul_of_nonneg_left e1 hCY
    have h2 := mul_le_mul_of_nonneg_left e2 hCY
    have hK := le_mul_of_one_le_right hKY hL'1
    linarith
  have hA : |(1 / Real.pi) * Rres| ≤ (4 * CY + KY) * L' := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have hfrac : (1 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    calc (1 / Real.pi) * |Rres| ≤ 1 * |Rres| := mul_le_mul_of_nonneg_right hfrac (abs_nonneg _)
      _ = |Rres| := one_mul _
      _ ≤ (4 * CY + KY) * L' := hRlog
  have hadd : (Zc.N T₁ T₂ : ℝ) = (Zc.N T₁ T : ℝ) + (Zc.N T (2 * T) : ℝ) + (Zc.N (2 * T) T₂ : ℝ) := by
    rw [Zc.N_add hT₁b (by linarith : T ≤ T₂), Zc.N_add (by linarith : T ≤ 2 * T) hT₂a]
    push_cast; ring
  have hwin : ∀ a b : ℝ, 1 ≤ a → b ≤ a + 1 → a ≤ 2 * T → (Zc.N a b : ℝ) ≤ 2 * A₀ * L' := by
    intro a b ha hab ha2T
    calc (Zc.N a b : ℝ) ≤ (Zc.N a (a + 1) : ℝ) := by exact_mod_cast Zc.N_mono le_rfl hab
      _ ≤ A₀ * Real.log (scale * (|a| + 3)) := hloc a
      _ ≤ A₀ * (2 * L') := by
          refine mul_le_mul_of_nonneg_left ?_ hA₀
          rw [abs_of_pos (by linarith : 0 < a)]; exact hlog2 _ (by linarith) (by linarith)
      _ = 2 * A₀ * L' := by ring
  have hw1 := hwin T₁ T h1T₁ (by linarith) (by linarith)
  have hw2 := hwin (2 * T) T₂ (by linarith) hT₂b le_rfl
  have hμint : ∀ a b : ℝ, IntervalIntegrable μ volume a b := fun a b => hμc.intervalIntegrable a b
  have hμsplit : (∫ t in T₁..T₂, μ t)
      = (∫ t in T₁..T, μ t) + (∫ t in T..(2 * T), μ t) + ∫ t in (2 * T)..T₂, μ t := by
    rw [(integral_add_adjacent_intervals (hμint T₁ (2 * T)) (hμint (2 * T) T₂)).symm,
      (integral_add_adjacent_intervals (hμint T₁ T) (hμint T (2 * T))).symm]
  have hμwin : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 2 * T + 1 → |b - a| ≤ 1 →
      |∫ t in a..b, μ t| ≤ 2 * CM * L' := by
    intro a b ha hab hb hba
    have hbound : ∀ t ∈ Set.uIoc a b, ‖μ t‖ ≤ CM * (2 * L') := by
      intro t ht
      rw [Set.uIoc_of_le hab] at ht
      rw [Real.norm_eq_abs]
      refine (hμle t (le_trans ha ht.1.le)).trans ?_
      exact mul_le_mul_of_nonneg_left (hlog2 _ (by linarith [ht.1]) (by linarith [ht.2])) hCM
    have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at this
    calc |∫ t in a..b, μ t| ≤ CM * (2 * L') * |b - a| := this
      _ ≤ CM * (2 * L') * 1 := mul_le_mul_of_nonneg_left hba (by positivity)
      _ = 2 * CM * L' := by ring
  have hμ1 := hμwin T₁ T h1T₁ hT₁b (by linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hμ2 := hμwin (2 * T) T₂ (by linarith) hT₂a (by linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hD : |(∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi)| ≤ |Cμ| * L' := by
    calc |(∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi)| ≤ Cμ / T := hint T (by linarith)
      _ ≤ |Cμ| / T := by gcongr; exact le_abs_self _
      _ ≤ |Cμ| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by linarith)
      _ = |Cμ| := div_one _
      _ ≤ |Cμ| * L' := le_mul_of_one_le_right (abs_nonneg _) hL'1
  have h5 : (Zc.N T₁ T₂ : ℝ) = (∫ t in T₁..T₂, μ t) + (1 / Real.pi) * Rres := by
    rw [hN, hRres, mul_sub]; field_simp [Real.pi_ne_zero]; ring
  have hkey : (Zc.N T (2 * T) : ℝ) - T * ell T / (2 * Real.pi)
      = (1 / Real.pi) * Rres
        + ((∫ t in T₁..T, μ t) + (∫ t in (2 * T)..T₂, μ t)
        + ((∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi)))
        - ((Zc.N T₁ T : ℝ) + (Zc.N (2 * T) T₂ : ℝ)) := by
    rw [hμsplit] at h5; linarith
  rw [show T / (2 * Real.pi) * ell T = T * ell T / (2 * Real.pi) by ring, hkey]
  have t1 := abs_sub ((1 / Real.pi) * Rres
      + ((∫ t in T₁..T, μ t) + (∫ t in (2 * T)..T₂, μ t)
      + ((∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi))))
    ((Zc.N T₁ T : ℝ) + (Zc.N (2 * T) T₂ : ℝ))
  have t2 := abs_add_le ((1 / Real.pi) * Rres)
    ((∫ t in T₁..T, μ t) + (∫ t in (2 * T)..T₂, μ t)
      + ((∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi)))
  have t3 := abs_add_le ((∫ t in T₁..T, μ t) + (∫ t in (2 * T)..T₂, μ t))
    ((∫ t in T..(2 * T), μ t) - T * ell T / (2 * Real.pi))
  have t4 := abs_add_le (∫ t in T₁..T, μ t) (∫ t in (2 * T)..T₂, μ t)
  have t5 : |(Zc.N T₁ T : ℝ) + (Zc.N (2 * T) T₂ : ℝ)| = (Zc.N T₁ T : ℝ) + (Zc.N (2 * T) T₂ : ℝ) :=
    abs_of_nonneg (by positivity)
  linarith

end Zeta23.RvM
