/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.Assembly.Matrix
import Zeta23.Assembly.Inputs
import Zeta23.Hypotheses
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# §6 Asymptotic wrappers, growth lemmas, and `𝓔_T → 0` (Parts E, F2, F5)

* `EpsLowerBound`, `DyadicLowerBound`, `EpsLowerBoundPair`, `DyadicLowerBoundPair`
  (in `namespace Zeta23`).
* Part E (`Asymptotic`): `o(N)` error ⇒ `ε`-form, `λ → 1⁻` sup wrappers, and dyadic summation.
* Part F2 (`Growth`): growth estimates for `l`, `L`, `X`, `N(T,2T)` under H-RvM, and `N(I′∖I)`.
* Part F5 (`CalE`): `eventually_calE_nonneg`, `X_le_T`, and `calE_tendsto_zero`.
-/

noncomputable section

namespace Zeta23

/-- Reusable asymptotic `ε`-form lower bound for real-valued functions. -/
abbrev EpsLowerBound (c : ℝ) (num denom : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (c - ε) * denom T ≤ num T

/-- Reusable dyadic/cumulative liminf `ε`-form template for `ℕ`-valued counting functions. -/
abbrev DyadicLowerBound (c : ℝ) (num denom : ℝ → ℕ) : Prop :=
  EpsLowerBound c (fun T => (num T : ℝ)) (fun T => (denom T : ℝ))

/-- Reusable paired asymptotic `ε`-form lower bound (simple + distinct). -/
abbrev EpsLowerBoundPair (c₁ c₂ : ℝ) (num₁ num₂ denom : ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀,
    (c₁ - ε) * denom T ≤ num₁ T ∧ (c₂ - ε) * denom T ≤ num₂ T

/-- Reusable paired dyadic/cumulative liminf `ε`-form template. -/
abbrev DyadicLowerBoundPair (c₁ c₂ : ℝ) (num₁ num₂ denom : ℝ → ℕ) : Prop :=
  EpsLowerBoundPair c₁ c₂ (fun T => (num₁ T : ℝ)) (fun T => (num₂ T : ℝ)) (fun T => (denom T : ℝ))

namespace Assembly

/-! ## Part E.  The asymptotic wrappers (the only place filters appear)

E1: the explicit error of Parts C–D is `o(N)` given the growth facts;  E2: `o(N)` error ⇒ `ε`-form;
E3: `λ → 1⁻`;  E4: dyadic summation `N₀*(T,2T) ⇒ N₀*(T)` (paper §6, end of proof of Thm A). -/

section Asymptotic
open Filter Asymptotics Topology

/-- E2. An `o(N)` error term yields the `ε`-form. -/
theorem eps_form_of_isLittleO {H₀ : ℝ} {N lower err : ℝ → ℝ}
    (hmain : ∀ᶠ T in atTop, H₀ * N T - err T ≤ lower T)
    (hN : ∀ᶠ T in atTop, 0 ≤ N T) (herr : err =o[atTop] N) :
    EpsLowerBound (H₀) lower N := fun ε hε =>
  let ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp ((herr.def hε).and (hmain.and hN))
  ⟨T₀, fun T hT => by
    obtain ⟨h1, h2, h3⟩ := hT₀ T hT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h3] at h1
    linarith [(le_abs_self (err T)).trans h1]⟩

/-- E1. The explicit error term of `N0star_lower_H` is `o(N)`, given:
`N → ∞`; `R₁, R₂, N(I′∖I) = o(N)`; `B → 0`; `cλ = 1/λ₁ + λ₁/3` eventually in `[0, K]`. -/
theorem err_isLittleO {N R₁ R₂ NII B cl : ℝ → ℝ} {K : ℝ}
    (hN : Tendsto N atTop atTop)
    (hR₁ : R₁ =o[atTop] N) (hR₂ : R₂ =o[atTop] N) (hNII : NII =o[atTop] N)
    (hB : Tendsto B atTop (𝓝 0))
    (hcl : ∀ᶠ T in atTop, 0 ≤ cl T ∧ cl T ≤ K) :
    (fun T => 4 * R₁ T + R₂ T + 3 * NII T
        + B T * (4 + 2 * Real.sqrt (cl T * N T + R₂ T) + B T)) =o[atTop] N := by
  have hB1 : B =o[atTop] (fun _ => (1:ℝ)) := (isLittleO_one_iff ℝ).2 hB
  have hbr : (fun T => 4 + 2 * Real.sqrt (cl T * N T + R₂ T) + B T) =O[atTop] N := by
    have hK : 0 ≤ K := by obtain ⟨_, hT⟩ := hcl.exists; exact hT.1.trans hT.2
    refine IsBigO.of_bound (7 + 2 * K) ?_
    filter_upwards [hN.eventually_ge_atTop 1, hR₂.def one_pos, hB1.def one_pos, hcl] with T h1 h2 h3 h4
    have hN0 : 0 ≤ N T := by linarith
    simp only [Real.norm_eq_abs, abs_of_nonneg hN0, one_mul, norm_one, mul_one] at h2 h3 ⊢
    have hs : Real.sqrt (cl T * N T + R₂ T) ≤ (K + 1) * N T :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by
        have hKN : 1 ≤ (K + 1) * N T := by nlinarith
        nlinarith [(le_abs_self (R₂ T)).trans h2, mul_le_mul_of_nonneg_right h4.2 hN0]⟩
    exact abs_le.mpr ⟨by nlinarith [Real.sqrt_nonneg (cl T * N T + R₂ T), abs_le.mp h3],
      by nlinarith [abs_le.mp h3]⟩
  exact (((hR₁.const_mul_left 4).add hR₂).add (hNII.const_mul_left 3)).add
    (by simpa using hB1.mul_isBigO hbr)

/-- **sup over λ ∈ [1/2, 1)** (the common `λ → 1⁻` step): if the `ε`-form holds with constant `c(λ)`
for every `λ ∈ [1/2, 1)` and `C − η ≤ c(λ)` for some such `λ`, for every `η > 0`, then it holds with constant `C`. -/
theorem eps_form_sup_half {c : ℝ → ℝ} {C : ℝ}
    (hc : ∀ η > (0:ℝ), ∃ lam : ℝ, 1 / 2 ≤ lam ∧ lam < 1 ∧ C - η ≤ c lam)
    {N lower : ℝ → ℝ} (hN : ∀ T, 0 ≤ N T)
    (h : ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 → EpsLowerBound (c lam) lower N) :
    EpsLowerBound (C) lower N := fun ε hε =>
  let ⟨lam, h0, h1, h2⟩ := hc (ε / 2) (by linarith)
  let ⟨T₀, hT₀⟩ := h lam h0 h1 (ε / 2) (by linarith)
  ⟨T₀, fun T hT => le_trans (mul_le_mul_of_nonneg_right (by linarith) (hN T)) (hT₀ T hT)⟩

/-- Lift a `λ ∈ (0, 1)` family of `DyadicLowerBound`s through a `sup`-rule. -/
theorem dyadic_of_eps_form {c : ℝ → ℝ} {C : ℝ} {num denom : ℝ → ℕ}
    (hsup : (∀ T, 0 ≤ (denom T : ℝ)) →
      (∀ lam, 1 / 2 ≤ lam → lam < 1 → DyadicLowerBound (c lam) num denom) →
      DyadicLowerBound C num denom)
    (h : ∀ lam, 0 < lam → lam < 1 → DyadicLowerBound (c lam) num denom) :
    DyadicLowerBound C num denom :=
  hsup (fun _ => Nat.cast_nonneg _) fun lam hl1 hl2 => h lam (by linarith) hl2

/-- a point of `[1/2, 1)` within `δ` of `1`. -/
lemma exists_lam_near_one {δ : ℝ} (hδ : 0 < δ) : ∃ lam : ℝ, 1 / 2 ≤ lam ∧ lam < 1 ∧ 1 - lam ≤ δ :=
  ⟨max (1 / 2) (1 - δ), le_max_left _ _, max_lt (by norm_num) (by linarith),
    by have := le_max_right (1 / 2) (1 - δ); linarith⟩

/-- E3. The `λ → 1⁻` step: if for every `λ ∈ [1/2, 1)` the `ε`-form holds with
constant `H(λ)`, then it holds with constant `2/3 = sup_{λ<1} H(λ)`. -/
theorem eps_form_twoThirds {N lower : ℝ → ℝ} (hN : ∀ T, 0 ≤ N T)
    (h : ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 →
      EpsLowerBound (Hfun lam) lower N) :
    EpsLowerBound (2 / 3) lower N :=
  eps_form_sup_half (fun η hη => by
    obtain ⟨lam, h1, h2, h3⟩ := exists_lam_near_one (show 0 < 3 * η / 5 by linarith)
    exact ⟨lam, h1, h2, by linarith [Hfun_ge_near_one lam h1 h2.le]⟩) hN h

/-- E4. **Dyadic summation** (the paper §6, end of the proof of Thm A: "the statement for
`N₀*(T)/N(T)` by summing over dyadic intervals: given `ε>0` choose `T₁` with
`N₀*(t,2t) ≥ (2/3−ε)N(t,2t)` for `t ≥ T₁`; for `T ≥ 2T₁` and `J` maximal with `T2^{−J} ≥ T₁`,
`N₀*(T) ≥ Σ_{j=1}^{J} N₀*(T2^{−j},T2^{−j+1}) ≥ (2/3−ε)(N(T)−N(T2^{−J})) ≥ (2/3−ε)N(T) − O_ε(1)`.")
Abstract form: `f, g` interval-additive and nonnegative, `g(0,T) → ∞`. -/
theorem dyadic {f g : ℝ → ℝ → ℝ} {c : ℝ}
    (hf_add : ∀ a b c : ℝ, a ≤ b → b ≤ c → f a c = f a b + f b c)
    (hg_add : ∀ a b c : ℝ, a ≤ b → b ≤ c → g a c = g a b + g b c)
    (hf_nn : ∀ a b, 0 ≤ f a b) (hg_nn : ∀ a b, 0 ≤ g a b)
    (hg_top : Tendsto (fun T => g 0 T) atTop atTop)
    (h : EpsLowerBound c (fun t => f t (2 * t)) (fun t => g t (2 * t))) :
    EpsLowerBound c (fun T => f 0 T) (fun T => g 0 T) := by
  intro ε hε
  by_cases hc : c - ε / 2 < 0
  · exact ⟨0, fun T _ => by nlinarith [hg_nn 0 T, hf_nn 0 T]⟩
  have hc : 0 ≤ c - ε / 2 := not_lt.mp hc
  obtain ⟨T₁', hT₁'⟩ := h (ε / 2) (by linarith)
  set T₁ := max T₁' 1
  have hT₁pos : 0 < T₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have key : ∀ n : ℕ, ∀ t ≥ T₁, (c - ε / 2) * g t (2 ^ n * t) ≤ f t (2 ^ n * t) := fun n => by
    induction n with
    | zero => intro t _; simp [show f t t = 0 by linarith [hf_add t t t le_rfl le_rfl],
        show g t t = 0 by linarith [hg_add t t t le_rfl le_rfl]]
    | succ n ih =>
      intro t ht
      have h2n : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hmid : t ≤ 2 ^ n * t := by nlinarith
      have hmid' : 2 ^ n * t ≤ 2 ^ (n + 1) * t := by rw [pow_succ]; nlinarith
      rw [hf_add t (2 ^ n * t) (2 ^ (n + 1) * t) hmid hmid',
        hg_add t (2 ^ n * t) (2 ^ (n + 1) * t) hmid hmid']
      have hstep := hT₁' (2 ^ n * t) ((le_max_left _ _).trans (ht.trans hmid))
      dsimp only at hstep
      rw [show 2 * (2 ^ n * t) = 2 ^ (n + 1) * t by rw [pow_succ]; ring] at hstep
      linarith [ih t ht]
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp
    (hg_top.eventually_ge_atTop ((c - ε / 2) * g 0 (2 * T₁) * (2 / ε)))
  refine ⟨max T₁ T₂, fun T hT => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hT₁pos).2 ((le_max_left _ _).trans hT)) one_lt_two
  set t := T / 2 ^ n
  have h2n : (0:ℝ) < 2 ^ n := by positivity
  have htT₁ : T₁ ≤ t := (le_div_iff₀ h2n).mpr (by linarith [(le_div_iff₀ hT₁pos).mp hn1])
  have ht2T₁ : t ≤ 2 * T₁ := (div_le_iff₀ h2n).mpr (by rw [div_lt_iff₀ hT₁pos, pow_succ] at hn2; linarith)
  have hTt : 2 ^ n * t = T := by dsimp [t]; field_simp
  have htT : t ≤ T := by rw [← hTt]; nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := n) (by norm_num)]
  have hbig' : (c - ε / 2) * g 0 (2 * T₁) ≤ ε / 2 * g 0 T := by
    have := mul_le_mul_of_nonneg_left (hT₂ T ((le_max_right _ _).trans hT)) (by linarith : 0 ≤ ε / 2)
    rwa [show ε / 2 * ((c - ε / 2) * g 0 (2 * T₁) * (2 / ε)) = (c - ε / 2) * g 0 (2 * T₁) by field_simp] at this
  nlinarith [hTt ▸ key n t htT₁, hf_add 0 t T (hT₁pos.le.trans htT₁) htT, hf_nn 0 t,
    hg_add 0 t T (hT₁pos.le.trans htT₁) htT, hg_add 0 t (2 * T₁) (hT₁pos.le.trans htT₁) ht2T₁, hg_nn t (2 * T₁), hbig']

end Asymptotic

/-! ## Part F2.  Growth lemmas for the explicit functions `l, L, X` and `N(T,2T)` under H-RvM -/

section Growth
open Filter Asymptotics Topology Real

/-- `l(T) = log(T/2π) → ∞`. -/
lemma tendsto_l_atTop : Tendsto l atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))

lemma eventually_l_pos : ∀ᶠ T in atTop, 0 < l T := tendsto_l_atTop.eventually_gt_atTop 0

lemma eventually_one_le_l : ∀ᶠ T in atTop, 1 ≤ l T := tendsto_l_atTop.eventually_ge_atTop 1

/-- `L = λ l → ∞` for `λ > 0`. -/
lemma tendsto_L_atTop (P : Params) (hlam : 0 < P.lam) : Tendsto P.L atTop atTop :=
  tendsto_l_atTop.const_mul_atTop hlam

/-- `log T = l T + log 2π` for `T > 0`. -/
lemma log_eq_l_add {T : ℝ} (hT : 0 < T) : Real.log T = l T + Real.log (2 * π) := by
  rw [l, Real.log_div hT.ne' (by positivity)]; ring

/-- `log T ≤ 2 l T` eventually. -/
lemma eventually_log_le_two_l : ∀ᶠ T in atTop, Real.log T ≤ 2 * l T := by
  filter_upwards [tendsto_l_atTop.eventually_ge_atTop (Real.log (2 * π)), eventually_gt_atTop 0] with T h1 h2
  rw [log_eq_l_add h2]; linarith

lemma eventually_log_nonneg : ∀ᶠ T in atTop, 0 ≤ Real.log T :=
  Real.tendsto_log_atTop.eventually_ge_atTop 0

/-- `T l(T) → ∞`. -/
lemma tendsto_Tl_atTop : Tendsto (fun T => T * l T) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ tendsto_l_atTop

/-- H-RvM ⇒ `N(T,2T) ≥ T l /(4π)` eventually.  ([eq:RvM]: `N = Tℓ₁/2π + O(log T)`, `ℓ₁ ≥ l`.) -/
lemma eventually_N_ge (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ (Z.N T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, h⟩ := hR.main
  filter_upwards [eventually_ge_atTop T₀, eventually_log_le_two_l, eventually_log_nonneg,
    eventually_l_pos, eventually_ge_atTop (16 * π * |C|), eventually_ge_atTop 0]
    with T hT hlog hlog0 hl hTC hT0
  have h2 : C * Real.log T ≤ |C| * (2 * l T) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) hlog0).trans (mul_le_mul_of_nonneg_left hlog (abs_nonneg C))
  have h3 : T / (2 * π) * l T ≤ T / (2 * π) * ell1 T :=
    mul_le_mul_of_nonneg_left (by rw [ell1_eq]; linarith [c₀_pos]) (by positivity)
  have h4 : 2 * |C| * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [abs_nonneg C, Real.pi_pos]
  linarith [(abs_le.mp (h T hT)).1, show T / (2 * π) * l T = 2 * (T * l T / (4 * π)) by ring]

/-- H-RvM ⇒ `N(T,2T) → ∞`. -/
lemma tendsto_N_atTop (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) :
    Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_N_ge Z hR) (tendsto_Tl_atTop.atTop_div_const (by positivity))

private lemma isBigO_of_nonneg {f g : ℝ → ℝ} (C : ℝ)
    (hf : ∀ᶠ T in atTop, 0 ≤ f T) (hg : ∀ᶠ T in atTop, 0 ≤ g T)
    (h : ∀ᶠ T in atTop, f T ≤ C * g T) : f =O[atTop] g :=
  IsBigO.of_bound C <| by
    filter_upwards [hf, hg, h] with T h1 h2 h3
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]

private lemma isLittleO_of_nonneg {f g : ℝ → ℝ}
    (hf : ∀ᶠ T in atTop, 0 ≤ f T) (hg : ∀ᶠ T in atTop, 0 ≤ g T)
    (h : ∀ c > (0 : ℝ), ∀ᶠ T in atTop, f T ≤ c * g T) : f =o[atTop] g :=
  isLittleO_iff.2 fun c hc => by
    filter_upwards [hf, hg, h c hc] with T h1 h2 h3
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg h2]

private lemma eventually_Tl_nonneg : ∀ᶠ T in atTop, 0 ≤ T * l T := by
  filter_upwards [eventually_ge_atTop 0, eventually_l_pos] with T hT hl; positivity

/-- `T l = O(N)` under H-RvM, so `o(T l) ⊆ o(N)`. -/
lemma isLittleO_N_of_isLittleO_Tl (Z : ZeroConfig) (hR : RiemannVonMangoldt Z) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun T => T * l T) : f =o[atTop] fun T => (Z.N T (2 * T) : ℝ) :=
  hf.trans_isBigO <| isBigO_of_nonneg (4 * π) eventually_Tl_nonneg
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    ((eventually_N_ge Z hR).mono fun _ h => by linarith [(div_le_iff₀ (show (0 : ℝ) < 4 * π by positivity)).mp h])

/-- `l = o(T l)`. -/
lemma isLittleO_l_Tl : l =o[atTop] fun T => T * l T :=
  isLittleO_of_nonneg (eventually_l_pos.mono fun _ h => h.le) eventually_Tl_nonneg fun c hc => by
    filter_upwards [eventually_ge_atTop c⁻¹, eventually_l_pos] with T hT hl
    have : 1 ≤ c * T := by simpa [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left hT hc.le
    nlinarith

/-- `log T = o(T l)`. -/
lemma isLittleO_log_Tl : Real.log =o[atTop] fun T => T * l T :=
  (isBigO_of_nonneg 2 eventually_log_nonneg (eventually_l_pos.mono fun _ h => h.le)
    eventually_log_le_two_l).trans_isLittleO isLittleO_l_Tl

/-- `√T · l = o(T l)`. -/
lemma isLittleO_sqrt_mul_l_Tl : (fun T => Real.sqrt T * l T) =o[atTop] fun T => T * l T :=
  isLittleO_of_nonneg (eventually_l_pos.mono fun _ hl => mul_nonneg (Real.sqrt_nonneg _) hl.le)
    eventually_Tl_nonneg fun c hc => by
    filter_upwards [eventually_ge_atTop ((c⁻¹) ^ 2), eventually_l_pos, eventually_gt_atTop 0]
      with T hT hl hT0
    have h1 : 1 ≤ c * Real.sqrt T := by
      simpa [mul_inv_cancel₀ hc.ne'] using mul_le_mul_of_nonneg_left
        ((Real.sqrt_sq (inv_nonneg.2 hc.le)).symm.trans_le (Real.sqrt_le_sqrt hT)) hc.le
    have h3 : Real.sqrt T ≤ c * T := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (Real.sqrt_nonneg T), Real.mul_self_sqrt hT0.le]
    nlinarith [mul_le_mul_of_nonneg_right h3 hl.le]

/-- From `N(I′∖I) ≪ √T · l` and any `o(T l) ⊆ o(N)` bridge: `N(I′∖I) = o(N)`. -/
lemma isLittleO_NII_of (Z : ZeroConfig) {N : ℝ → ℝ}
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) → f =o[atTop] N) :
    (fun T => (NII Z T : ℝ)) =o[atTop] N :=
  let ⟨C, hII⟩ := hNII
  (isBigO_of_nonneg C (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (eventually_l_pos.mono fun _ hl => mul_nonneg (Real.sqrt_nonneg _) hl.le)
    (hII.mono fun _ h => by simpa [mul_assoc] using h)).trans_isLittleO (hoTl _ isLittleO_sqrt_mul_l_Tl)

/-- From `N(I′∖I) ≪ √T · l` and H-RvM: `N(I′∖I) = o(N)`. -/
lemma isLittleO_NII_N (Z : ZeroConfig) (hR : RiemannVonMangoldt Z)
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T) :
    (fun T => (NII Z T : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) :=
  isLittleO_NII_of Z (N := fun T => (Z.N T (2 * T) : ℝ)) hNII
    (fun _ hf => isLittleO_N_of_isLittleO_Tl Z hR hf)

variable (P : Params)

/-- `√X = (T/2π)^{λ/2}` ("`X = e^L = (T/2π)^λ`", §1 Notation). -/
lemma sqrtX_eq {T : ℝ} (hT : 0 < T) :
    Real.sqrt (P.X T) = (T / (2 * π)) ^ (P.lam / 2) := by
  rw [Params.X, ← Real.exp_half, Params.L, l, Real.rpow_def_of_pos (by positivity)]
  congr 1; ring

lemma tendsto_rpow_halflam_sub_one (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
  simpa [neg_sub] using tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 - P.lam / 2 by linarith)

/-- `√X = (T/2π)^{λ/2} = o(T l)` for `λ ≤ 1` (indeed for `λ < 2`). -/
lemma isLittleO_sqrtX_Tl (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    (fun T => Real.sqrt (P.X T)) =o[atTop] fun T => T * l T :=
  isLittleO_of_nonneg (Eventually.of_forall fun _ => Real.sqrt_nonneg _) eventually_Tl_nonneg fun c hc => by
    filter_upwards [(tendsto_rpow_halflam_sub_one P hlam1).eventually (eventually_le_nhds hc),
      eventually_gt_atTop 0, eventually_one_le_l] with T hTc hT hl
    rw [sqrtX_eq P hT]
    have h1 : (T / (2 * π)) ^ (P.lam / 2) ≤ T * T ^ (P.lam / 2 - 1) :=
      (Real.rpow_le_rpow (by positivity) (div_le_self hT.le (by linarith [Real.pi_gt_three])) (by linarith)).trans_eq
        (by nth_rw 1 [show P.lam / 2 = 1 + (P.lam / 2 - 1) by ring]; rw [Real.rpow_add hT, Real.rpow_one])
    exact (h1.trans (mul_le_mul_of_nonneg_left hTc hT.le)).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hc.le hT.le)])

/-- `l · T^{λ/2−1} / L = T^{λ/2−1}/λ → 0` (the size of `θ₀/L`, prop:tail). -/
lemma tendsto_theta_over_L (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    Tendsto (fun T => l T * T ^ (P.lam / 2 - 1) / P.L T) atTop (𝓝 0) :=
  (tendsto_congr' (eventually_l_pos.mono fun T hl => by
    show P.lam⁻¹ * T ^ (P.lam / 2 - 1) = l T * T ^ (P.lam / 2 - 1) / P.L T
    rw [Params.L]; field_simp [hlam.ne', hl.ne'])).mp
    (by simpa using (tendsto_rpow_halflam_sub_one P hlam1).const_mul P.lam⁻¹)

/-- `cλ = 1/λ₁ + λ₁/3` is eventually in `[0, 2/λ + 1/3]` (since `λ/2 ≤ λ₁ ≤ λ ≤ 1` once `l ≥ c₀`). -/
lemma eventually_clam_bounds (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) :
    ∀ᶠ T in atTop, 0 ≤ 1 / P.lam1 T + P.lam1 T / 3 ∧ 1 / P.lam1 T + P.lam1 T / 3 ≤ 2 / P.lam + 1 / 3 := by
  filter_upwards [eventually_one_le_l] with T hl
  have hlpos : 0 < l T := by linarith
  have hl1pos := lam1_pos P T hlam hlpos; have hl1le := lam1_le P T hlam.le hlpos
  have hhalf : P.lam / 2 ≤ P.lam1 T := by rw [lam1_eq, le_div_iff₀ (by linarith [c₀_pos])]; nlinarith [c₀_lt_one]
  exact ⟨by positivity, by linarith [(div_le_div_iff₀ hl1pos hlam).mpr (by linarith : 1 * P.lam ≤ 2 * P.lam1 T)]⟩

/-- `a → 1` from [eq:abdef] `1 − 2w/L ≤ a ≤ 1` and `L → ∞`. -/
lemma tendsto_a_one (hlam : 0 < P.lam)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1) :
    Tendsto P.a atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop (tendsto_L_atTop P hlam)))
    tendsto_const_nhds (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2)

end Growth

/-! ### F5.  `𝓔_T → 0` (paper [thm:traces]: "`𝓔_T ≪_λ w/L + T^{λ−1} log l` (λ<1), `≪ w/L + log l/l` (λ=1)") -/

section CalE
open Filter Topology Real

variable (P : Params)

/-- `𝓔_T ≥ 0` eventually (all three summands are nonnegative once `L > 0`, `l ≥ 1`, `T > 0`). -/
lemma eventually_calE_nonneg (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.calE T := by
  filter_upwards [eventually_one_le_l, eventually_gt_atTop (0:ℝ)] with T hl hT
  have hL : 0 < P.L T := mul_pos hlam (by linarith)
  have hlog : 0 ≤ Real.log (l T) := Real.log_nonneg hl; have hX : 0 < P.X T := Real.exp_pos _
  simp only [Params.calE]; positivity

/-- `X = (T/2π)^λ ≤ T` once `T ≥ 2π` (for `λ ≤ 1`). -/
lemma X_le_T (hlam1 : P.lam ≤ 1) {T : ℝ} (hT : 2 * π ≤ T) : P.X T ≤ T := by
  have hπ : 0 < 2 * π := by positivity
  rw [show P.X T = (T / (2 * π)) ^ P.lam by
    rw [Params.X, Params.L, l, Real.rpow_def_of_pos (div_pos (hπ.trans_le hT) hπ)]; ring_nf]
  exact ((Real.rpow_le_rpow_of_exponent_le ((le_div_iff₀ hπ).mpr (by linarith)) hlam1).trans_eq
    (Real.rpow_one _)).trans (div_le_self (by linarith) (by linarith [Real.pi_gt_three]))

/-- **`𝓔_T → 0`** as `T → ∞`, for fixed `0 < λ ≤ 1` and fixed `w ≥ 0`
(`𝓔_T := w/L + (l²+X) log l/(Tl) + T^{λ/2−1}`, [thm:traces]).  Bound used:
`𝓔_T ≤ w/L + (log T)²/T + log l/l + T^{λ/2−1}` for `T ≥ 2π`, `l ≥ 1`. -/
theorem calE_tendsto_zero (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w) :
    Tendsto P.calE atTop (𝓝 0) := by
  have h1 : Tendsto (fun T => P.w / P.L T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_L_atTop P hlam)
  have h2 : Tendsto (fun T : ℝ => Real.log T ^ 2 / T) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h3 : Tendsto (fun T => Real.log (l T) / l T) atTop (𝓝 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0)).comp tendsto_l_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (h1.add (h2.add h3)).add (tendsto_rpow_halflam_sub_one P hlam1))
    (eventually_calE_nonneg P hlam hw) ?_
  filter_upwards [eventually_one_le_l, eventually_ge_atTop (2 * π)] with T hl hT2π
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT2π
  have hlpos : 0 < l T := by linarith
  have hllog : l T ≤ Real.log T := by
    rw [log_eq_l_add hT]; linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * π by linarith [Real.pi_gt_three])]
  have hmid : (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T)
      ≤ Real.log T ^ 2 / T + Real.log (l T) / l T := by
    rw [show (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T)
        = l T * Real.log (l T) / T + P.X T * Real.log (l T) / (T * l T) by field_simp]
    gcongr ?_ + ?_
    · exact div_le_div_of_nonneg_right (by
        nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_self hlpos.le) hlpos.le,
          mul_nonneg (sub_nonneg.2 hllog) (show 0 ≤ Real.log T + l T by linarith)]) hT.le
    · rw [div_le_div_iff₀ (by positivity) hlpos]
      nlinarith [mul_le_mul_of_nonneg_right (X_le_T P hlam1 hT2π) (mul_nonneg (Real.log_nonneg hl) hlpos.le)]
  simp only [Params.calE]; linarith

end CalE

end Assembly
end Zeta23

end
