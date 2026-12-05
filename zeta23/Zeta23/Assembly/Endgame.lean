/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.Assembly.Growth
import Zeta23.Assembly.Windows
import Zeta23.PrimeSideTemp

/-!
# §6 Endgame: Theorems A, B, C at fixed `λ < 1` for an abstract `ZeroConfig` (Parts F3–F4)

* Part F3 (`Main`): `thmA_abstract_err` and `thmA_abstract`.
* Part F4 (`MainBC`): `thmBC_core_err`, `thmBC_core`, `thmB_abstract`, and `thmC_abstract`.
-/

noncomputable section

open Matrix RHLinalg

namespace Zeta23
namespace Assembly

/-! ### F3.  Theorem A at fixed `λ < 1` for an abstract zero configuration

The theorems are proved over an abstract error function `Err` (only: eventually nonnegative and
`→ 0`) in place of the concrete `Params.calE` — the `_err` versions below — so that alternative
prime-side chains (e.g. an MV-free one with an enlarged error) plug in directly; the
`calE` statements are kept as specializations. -/

section Main
open Filter Asymptotics Topology

-- `TracesBoundsE` (abstract error rate) and `TracesBounds.toE` live in Zeta23/TracesBoundsE.lean

/-- little-o from a factor tending to zero. -/
lemma isLittleO_of_tendsto_zero_mul {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    (fun T => f T * g T) =o[atTop] g := by
  simpa using ((isLittleO_one_iff ℝ).2 hf).mul_isBigO (isBigO_refl g atTop)

/-- `O(1)` from an eventual absolute bound. -/
lemma isBigO_one_of_abs_le {f : ℝ → ℝ} {C : ℝ} (h : ∀ᶠ T in atTop, |f T| ≤ C) :
    f =O[atTop] (fun _ => (1:ℝ)) :=
  IsBigO.of_bound C (by simpa using h)

/-- `O(1) · o(N) = o(N)`. -/
lemma isLittleO_of_bdd_mul {f g N : ℝ → ℝ} (hf : f =O[atTop] (fun _ => (1:ℝ)))
    (hg : g =o[atTop] N) : (fun T => f T * g T) =o[atTop] N := by
  simpa using hf.mul_isLittleO hg

/-- From `1 - 2w/L ≤ a ≤ 1` eventually, deduce `1/2 ≤ a` eventually. -/
lemma eventually_a_ge_half (P : Params) (hP : P.Valid)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1) :
    ∀ᶠ T in atTop, 1 / 2 ≤ P.a T := by
  filter_upwards [ha, (tendsto_L_atTop P hP.lam_pos).eventually_ge_atTop (4 * P.w)] with T h hL4
  have hw := hP.one_le_w
  have hLpos : 0 < P.L T := by linarith
  have : 2 * P.w / P.L T ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
  linarith [h.1]

/-- Shared `R₁ = C₁ * √X / aT = o(N)` helper (reused by `thmA_gen`, `FinalMult`, and `ThmD/Endgame`). -/
lemma isLittleO_sqrtX_div_a (P : Params) (hP : P.Valid) (hlam1 : P.lam ≤ 1)
    {aT N : ℝ → ℝ} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hapos : ∀ᶠ T in atTop, 1 / 2 ≤ aT T)
    (hoN : ∀ {f : ℝ → ℝ}, f =o[atTop] (fun T => T * l T) → f =o[atTop] N) :
    (fun T => C₁ * Real.sqrt (P.X T) / aT T) =o[atTop] N := by
  have hbd : (fun T => C₁ / aT T) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine isBigO_one_of_abs_le (C := 2 * C₁) ?_
    filter_upwards [hapos] with T ha2
    rw [abs_of_nonneg (div_nonneg hC₁.le (by linarith)), div_le_iff₀ (by linarith)]; nlinarith
  exact (isLittleO_of_bdd_mul hbd (hoN (isLittleO_sqrtX_Tl P hP.lam_pos hlam1))).congr_left
    fun T => by ring

/-- Shared `B = θ₀ / (aT * L) → 0` helper (reused by `thmA_gen` and `ThmD/Endgame`). -/
lemma tendsto_theta_div_aL (P : Params) (hP : P.Valid) (hlam1 : P.lam ≤ 1)
    {aT θ₀ : ℝ → ℝ} (hapos : ∀ᶠ T in atTop, 1 / 2 ≤ aT T)
    (hθnn : ∀ᶠ T in atTop, 0 ≤ θ₀ T)
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1)) :
    Tendsto (fun T => θ₀ T / (aT T * P.L T)) atTop (𝓝 0) := by
  obtain ⟨Cθ, hθ⟩ := hθ₀
  have hlam0 := hP.lam_pos
  have hup : Tendsto (fun T => 2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) atTop (𝓝 0) := by
    simpa using (tendsto_theta_over_L P hlam0 hlam1).const_mul (2 * |Cθ|)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hθnn, hapos, eventually_l_pos] with T h0 ha2 hl
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    exact div_nonneg h0 (by nlinarith)
  · filter_upwards [hθnn, hapos, eventually_l_pos, hθ, eventually_gt_atTop (0 : ℝ)]
      with T h0 ha2 hl hθT hT0
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    have hapos' : 0 < aT T := by linarith
    have hq : 0 ≤ l T * T ^ (P.lam / 2 - 1) / P.L T := by positivity
    rw [div_le_iff₀ (mul_pos hapos' hLpos)]
    calc θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1) := hθT
      _ ≤ |Cθ| * l T * T ^ (P.lam / 2 - 1) := by gcongr; exact le_abs_self _
      _ = (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (1 / 2 * P.L T) := by field_simp
      _ ≤ (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (aT T * P.L T) := by gcongr

/-- Shared `R₂ = cl * ((K - 1) * N + K * (|CN| * log T)) = o(N)` helper (reused by `thmA_gen` and
`FinalMult.moments_of_pt`). -/
lemma isLittleO_R2_of_K (P : Params) (hP : P.Valid) {Err cl N : ℝ → ℝ} {C₂ CN : ℝ}
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (hcalE : Tendsto Err atTop (𝓝 0))
    (hclO : cl =O[atTop] (fun _ => (1 : ℝ)))
    (hoN : ∀ {f : ℝ → ℝ}, f =o[atTop] (fun T => T * l T) → f =o[atTop] N) :
    (fun T => cl T * (((1 + C₂ * Err T) / P.a T ^ 2 - 1) * N T
      + (1 + C₂ * Err T) / P.a T ^ 2 * (|CN| * Real.log T))) =o[atTop] N := by
  set K : ℝ → ℝ := fun T => (1 + C₂ * Err T) / P.a T ^ 2
  have hKto : Tendsto K atTop (𝓝 1) := by
    have h1 : Tendsto (fun T => 1 + C₂ * Err T) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hcalE.const_mul C₂)
    have h2 : Tendsto (fun T => P.a T ^ 2) atTop (𝓝 1) := by
      simpa using (tendsto_a_one P hP.lam_pos ha).pow 2
    simpa [K, Pi.div_def] using h1.div h2 one_ne_zero
  have hK1 : Tendsto (fun T => K T - 1) atTop (𝓝 0) := by simpa using hKto.sub_const 1
  have hKO : K =O[atTop] (fun _ => (1 : ℝ)) := by
    refine isBigO_one_of_abs_le (C := 2) ?_
    filter_upwards [hKto.eventually (eventually_ge_nhds (show (0 : ℝ) < 1 by norm_num)),
      hKto.eventually (eventually_le_nhds (show (1 : ℝ) < 2 by norm_num))] with T h1 h2
    rw [abs_of_nonneg h1]; exact h2
  exact isLittleO_of_bdd_mul hclO ((isLittleO_of_tendsto_zero_mul hK1).add
    (isLittleO_of_bdd_mul hKO ((hoN isLittleO_log_Tl).const_mul_left _)))

variable {m : Type*} [Fintype m]

omit [Fintype m] in
/-- A real-scalar multiple of a Hermitian matrix is Hermitian. -/
lemma isHermitian_ofReal_smul {M : Matrix m m ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian at *
  rw [Matrix.conjTranspose_smul, hM]
  simp

/-- The prime-side matrix `G^{prime}_{kl} = ∫ φ̂(τ−τ_k)φ̂(τ−τ_l)ν_X(τ)dτ` is real symmetric, hence Hermitian
(paper [eq:Gdef]: "The second expression shows that `G` is real symmetric"). -/
lemma Gp_isHermitian (P : Params) (T : ℝ) : (P.Gp T).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro k l
  simp only [Params.Gp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj, Params.Gentry]
  congr 1; ext τ; ring

omit [Fintype m] in
lemma isHermitian_tilde (P : Params) (T : ℝ) {M : Matrix m m ℂ} (hM : M.IsHermitian) :
    (P.tilde T M).IsHermitian := by
  rw [tilde_eq]; exact isHermitian_ofReal_smul hM _

/-! ## A common generalization of the ζ- and χ-assemblies

The §6 endgame (`thmA_abstract_err` / `thmBC_core_err`) is identical for the ζ data of
`Zeta23.Assembly` and the χ data of `Zeta23.ThmE.AssemblyQ`; only the prime-side trace data
(`trG`, `trG2`, `mainTr2`), the density log `ℓ₁` and the additive constant `c_q` differ.  The
lemmas below isolate that difference in `TracesBoundsG` and the generic `seamBGen` /
`thmA_gen` / `thmBC_core_gen`, of which the four endgame theorems are one-line instances. -/

/-- **Seam B, prime-side abstractly**: the analogue of `seamB`/`seamBChi` with the trace
identifications supplied as hypotheses. -/
theorem seamBGen {Z : ZeroConfig} {P : Params} {T : ℝ}
    {trG trG2 mainTr2 ell1f : ℝ → ℝ}
    (hmainTr2 : mainTr2 T = T * P.L T / (2 * Real.pi) * (ell1f T ^ 2 + P.L T ^ 2 / 3))
    (hRT : rtrace (P.tilde T (Z.Gz P T)) = trG T)
    (hFR : frobSq (P.tilde T (Z.Gz P T)) = trG2 T)
    (ha : 0 < P.a T) (hL : 0 < P.L T) (hℓ₁ : 0 < ell1f T)
    {C₁ C₂ ET RN : ℝ}
    (htr1 : |trG T - P.a T * P.L T * (Z.N T (2 * T) : ℝ)|
      ≤ C₁ * (P.L T * Real.sqrt (P.X T)))
    (hK : 0 ≤ 1 + C₂ * ET)
    (htr2 : trG2 T - mainTr2 T ≤ C₂ * ET * mainTr2 T)
    (hRvM : T * ell1f T / (2 * Real.pi) ≤ (Z.N T (2 * T) : ℝ) + RN) :
    |rtrace (P.hat T (Z.Gz P T)) - (Z.N T (2 * T) : ℝ)|
        ≤ C₁ * Real.sqrt (P.X T) / P.a T ∧
    frobSq (P.hat T (Z.Gz P T))
      ≤ (1 / (P.L T / ell1f T) + (P.L T / ell1f T) / 3) * (Z.N T (2 * T) : ℝ)
        + (1 / (P.L T / ell1f T) + (P.L T / ell1f T) / 3) * (((1 + C₂ * ET) / P.a T ^ 2 - 1)
            * (Z.N T (2 * T) : ℝ) + (1 + C₂ * ET) / P.a T ^ 2 * RN) := by
  rw [rtrace_hat, frobSq_hat, hRT, hFR]
  have htr2' : trG2 T - T * P.L T / (2 * Real.pi) * (ell1f T ^ 2 + P.L T ^ 2 / 3)
      ≤ C₂ * ET * (T * P.L T / (2 * Real.pi) * (ell1f T ^ 2 + P.L T ^ 2 / 3)) := by
    rw [← hmainTr2]; exact htr2
  refine ⟨trGhat_sub_N_le ha hL htr1, ?_⟩
  have h := frobGhat_le (T := T) (trG2 := trG2 T) (N := (Z.N T (2 * T) : ℝ))
    (ℓ₁ := ell1f T) (C := C₂) (calE := ET) (RN := RN) ha hL hℓ₁ hK htr2' hRvM
  simpa using h

/-- **Theorem A, generalized** (the common core of `thmA_abstract_err` and
`thmE_A_abstract`). -/
theorem thmA_gen (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    {Err trG trG2 mainTr2 ell1f : ℝ → ℝ} {ccoef : ℝ}
    (hTr : TracesBoundsG P Err P.a trG trG2 mainTr2 ell1f (fun T => (Z.N T (2 * T) : ℝ)))
    (hmainTr2 : ∀ T, mainTr2 T = T * P.L T / (2 * Real.pi) * (ell1f T ^ 2 + P.L T ^ 2 / 3))
    (hRvMmain : ∃ CN T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1f T| ≤ CN * Real.log T)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hHerm : ∀ᶠ T in atTop, (P.tilde T (Z.Gz P T)).IsHermitian)
    (hRT : ∀ᶠ T in atTop, rtrace (P.tilde T (Z.Gz P T)) = trG T)
    (hFR : ∀ᶠ T in atTop, frobSq (P.tilde T (Z.Gz P T)) = trG2 T)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (hEllpos : ∀ᶠ T in atTop, 0 < ell1f T)
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoN : ∀ {f : ℝ → ℝ}, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (hclam : ∀ᶠ T in atTop, 0 ≤ 1 / (P.L T / ell1f T) + (P.L T / ell1f T) / 3
      ∧ 1 / (P.L T / ell1f T) + (P.L T / ell1f T) / 3 ≤ 2 / P.lam + 1 / 3)
    (hFge : ∀ᶠ T in atTop, Hfun P.lam - ccoef / (P.lam * l T) ≤ Hfun (P.L T / ell1f T))
    (hcalE : Tendsto Err atTop (𝓝 0)) :
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  obtain ⟨C₁, hC₁, T₁, htr1⟩ := hTr.tr1
  obtain ⟨C₂, hC₂, T₂, htr2⟩ := hTr.tr2
  obtain ⟨CN, T₃, hRvMmain'⟩ := hRvMmain
  obtain ⟨Cθ, hθ⟩ := hθ₀
  obtain ⟨CII, hII⟩ := hNII
  -- the functions of T (abbreviations)
  set N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ) with hNdef
  set cl : ℝ → ℝ := fun T => 1 / (P.L T / ell1f T) + (P.L T / ell1f T) / 3 with hcl
  set K : ℝ → ℝ := fun T => (1 + C₂ * Err T) / P.a T ^ 2 with hK
  set R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / P.a T with hR₁
  set R₂ : ℝ → ℝ := fun T => cl T * ((K T - 1) * N T + K T * (|CN| * Real.log T)) with hR₂
  set B : ℝ → ℝ := fun T => θ₀ T / (P.a T * P.L T) with hBdef
  set err : ℝ → ℝ := fun T => (4 * R₁ T + R₂ T + 3 * (NII Z T : ℝ)
      + B T * (4 + 2 * Real.sqrt (cl T * N T + R₂ T) + B T)) + ccoef / (P.lam * l T) * N T with herr
  have hapos := eventually_a_ge_half P hP ha
  have hcE0 : Tendsto (fun T => C₂ * Err T) atTop (𝓝 0) := by
    simpa using hcalE.const_mul C₂
  -- (1) the main inequality, eventually in T
  have hmain : ∀ᶠ T in atTop, Hfun P.lam * N T - err T ≤ (Z.N0star T (2 * T) : ℝ) := by
    filter_upwards [hBlock, hTail, hHerm, hRT, hFR, hapos, eventually_ge_atTop T₁,
      eventually_ge_atTop T₂, eventually_ge_atTop T₃, eventually_ge_atTop (0:ℝ), eventually_l_pos,
      eventually_log_nonneg, hEllpos, hFge,
      hcE0.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))]
      with T hB hTl hHermT hRTT hFRT ha2 hT₁ hT₂ hT₃ hT0 hl hlog hℓ₁ hFgeT hcE
    have hapos' : 0 < P.a T := by linarith
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    have hKnn : 0 ≤ 1 + C₂ * Err T := by linarith
    have hA := seamA hT0 hB hTl hapos' hLpos
    have htr2' : trG2 T - mainTr2 T ≤ C₂ * Err T * mainTr2 T := by
      have := htr2 T hT₂
      simp only at this
      rw [← mul_assoc] at this
      exact (le_abs_self _).trans this
    have htr1' : |trG T - P.a T * P.L T * (Z.N T (2 * T) : ℝ)|
        ≤ C₁ * (P.L T * Real.sqrt (P.X T)) := by
      have := htr1 T hT₁; simpa only using this
    have hRvM' : T * ell1f T / (2 * Real.pi) ≤ N T + |CN| * Real.log T := by
      have h1 := (abs_le.mp (hRvMmain' T hT₃)).1
      have h2 : CN * Real.log T ≤ |CN| * Real.log T :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hlog
      have h3 : T / (2 * Real.pi) * ell1f T = T * ell1f T / (2 * Real.pi) := by ring
      simp only [hNdef]; linarith
    have hSB := seamBGen (hmainTr2 T) hRTT hFRT hapos' hLpos hℓ₁ htr1' hKnn htr2' hRvM'
    -- combine with N0star_lower_H and H(λ₁) ≥ H(λ) − c/(λ l)
    have hB₀ : 0 ≤ B T := div_nonneg hTl.theta_nonneg (mul_pos hapos' hLpos).le
    have h := N0star_lower_H hB₀ hA hSB.1 hSB.2
    have hN0 : 0 ≤ N T := Nat.cast_nonneg _
    have hHN : (Hfun P.lam - ccoef / (P.lam * l T)) * N T ≤ Hfun (P.L T / ell1f T) * N T :=
      mul_le_mul_of_nonneg_right hFgeT hN0
    simp only [herr, hR₁, hR₂, hBdef, hcl, hK, hNdef] at h hHN ⊢
    linarith
  -- (2) err = o(N)
  have o1 : R₁ =o[atTop] N := isLittleO_sqrtX_div_a P hP hlam1 hC₁ hapos hoN
  have o2 : R₂ =o[atTop] N := isLittleO_R2_of_K P hP ha hcalE
    (isBigO_one_of_abs_le (C := 2 / P.lam + 1 / 3) (hclam.mono fun _ h => by
      rw [abs_of_nonneg h.1]; exact h.2)) hoN
  have o3 : (fun T => (NII Z T : ℝ)) =o[atTop] N :=
    isLittleO_NII_of Z ⟨CII, hII⟩ (fun _ hf => hoN hf)
  have o4 : Tendsto B atTop (𝓝 0) :=
    tendsto_theta_div_aL P hP hlam1 hapos (hTail.mono fun _ h => h.theta_nonneg) ⟨Cθ, hθ⟩
  -- the bracket and the c/(λ l) term
  have o5 := err_isLittleO (R₁ := R₁) (R₂ := R₂) (NII := fun T => (NII Z T : ℝ)) (B := B) (cl := cl)
    hNtop o1 o2 o3 o4 hclam
  have o6 : (fun T => ccoef / (P.lam * l T) * N T) =o[atTop] N := by
    refine isLittleO_of_tendsto_zero_mul ?_
    simpa using tendsto_const_nhds.div_atTop (tendsto_l_atTop.const_mul_atTop hlam0)
  have herr_o : err =o[atTop] N := o5.add o6
  -- (3) conclude
  exact eps_form_of_isLittleO hmain (Eventually.of_forall fun T => Nat.cast_nonneg _) herr_o

/-- **Theorem A at fixed `λ ∈ (0,1)`, for an abstract zero configuration** ([thm:A] with
§6's proof, in `ε`-form):
for every `ε > 0`, `N₀*(T,2T) ≥ (H(λ) − ε) N(T,2T)` for all `T ≥ T₀`.

Genuine hypotheses: the published inputs `H : PaperInputs Z` (only H-RvM is used directly here;
the others enter through the inputs below) and the thm:traces package
`hTr : ThmTracesHyp P Z`.
Named inputs:
`hBlock` (prop:block, ZeroSide), `hTail`/`hθ₀` (prop:tail, Tail), `hNII` (boundary count
`N(I′∖I) ≪ D₀ l`, Tail), `hGzGp` (the H-EF bridge `G^{zero} = G^{prime}`, [eq:Gdef]), `ha` ([eq:abdef],
Taper), `hcalE` (`𝓔_T → 0`, PrimeSideB). -/
theorem thmA_abstract_err (Z : ZeroConfig) (hRvM : RiemannVonMangoldt Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (Err : ℝ → ℝ)
    (hTr : TracesBoundsE P Err P.a P.trGtilde P.trGtildeSq (fun T => (Z.N T (2 * T) : ℝ)))
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (hcalE : Tendsto Err atTop (𝓝 0)) :
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  exact thmA_gen Z P hP hlam hTr (fun _ => rfl)
    hRvM.main hBlock θ₀ hTail hθ₀ hNII
    (hGzGp.mono fun T h => by rw [h]; exact isHermitian_tilde P T (Gp_isHermitian P T))
    (hGzGp.mono fun T h => by rw [h]; exact rtrace_tilde_Gp P T)
    (hGzGp.mono fun T h => by rw [h]; exact frobSq_tilde_Gp P T)
    ha (eventually_l_pos.mono fun T hl => ell1_pos hl)
    (tendsto_N_atTop Z hRvM)
    (fun hf => isLittleO_N_of_isLittleO_Tl Z hRvM hf)
    (eventually_clam_bounds P hlam0 hlam1)
    (eventually_l_pos.mono fun T hl => Hfun_lam1_ge P T hlam0 hl)
    hcalE

/-- **Theorem A at fixed `λ ∈ (0,1)`, abstract zero configuration** — the `Err := P.calE`
specialization of `thmA_abstract_err`. -/
theorem thmA_abstract (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (hTr : ThmTracesHyp P Z)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) :=
  thmA_abstract_err Z H.RvM P hP hlam P.calE hTr hBlock θ₀ hTail hθ₀ hNII hGzGp ha hcalE

end Main

/-! ### F4.  Theorems B and C at fixed `λ < 1` for an abstract zero configuration
(the paper §6, proofs of thm:B and thm:C: [eq:nplus-lower] + [eq:zeroside2]) -/

section MainBC
open Filter Asymptotics Topology


lemma card_fin_d (P : Params) (T : ℝ) : (Fintype.card (Fin (P.d T)) : ℝ) = P.d T := by simp

lemma d_le (P : Params) {T : ℝ} (h : 0 ≤ P.L T * T / (2 * Real.pi)) :
    (P.d T : ℝ) ≤ P.L T * T / (2 * Real.pi) := Nat.floor_le h

/-- `0 ≤ F(x) ≤ 1` for `0 ≤ x ≤ 1` (indeed `F(x) ≤ x`). -/
lemma Ffun_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ffun x ∧ Ffun x ≤ 1 := by
  simp only [Ffun]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]; nlinarith

/-- The algebra of [eq:nplus-lower]: with `Q := (tr G̃)²/tr G̃²` and `x := θ₀ d / tr G̃`,
"`n₊^{θ₀}(G̃) ≥ (tr G̃ − θ₀ d)²/tr G̃² = Q (1 − x)²`" `≥ Q − 2xQ`; combined with [eq:ratio]
`|Q − F(λ₁)N| ≤ C𝓔F(λ₁)N` this gives `n₊^{θ₀}(G̃) ≥ F(λ₁)N − [C𝓔F(λ₁)N + 2x(1+C𝓔)F(λ₁)N]`. -/
theorem nplus_ge_explicit {nplus trG trG2 θd FN CE : ℝ}
    (hCS : (trG - θd) ^ 2 / trG2 ≤ nplus) (htr : 0 < trG) (hθd : 0 ≤ θd) (htrG2 : 0 ≤ trG2)
    (hratio : |trG ^ 2 / trG2 - FN| ≤ CE * FN) :
    FN - (CE * FN + 2 * (θd / trG) * ((1 + CE) * FN)) ≤ nplus := by
  set Q := trG ^ 2 / trG2 with hQ
  set x := θd / trG with hx
  have hx0 : 0 ≤ x := div_nonneg hθd htr.le
  have h1 : Q - 2 * x * Q ≤ (trG - θd) ^ 2 / trG2 := by
    have e : Q - 2 * x * Q = (trG ^ 2 - 2 * θd * trG) / trG2 := by
      simp only [hQ, hx]; field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ htrG2
    nlinarith [sq_nonneg θd]
  have hQlo : FN - CE * FN ≤ Q := by have := (abs_le.mp hratio).1; linarith
  have hQhi : Q ≤ (1 + CE) * FN := by have := (abs_le.mp hratio).2; linarith
  have : 2 * x * Q ≤ 2 * x * ((1 + CE) * FN) := mul_le_mul_of_nonneg_left hQhi (by positivity)
  linarith

/-- **Theorems B and C, generalized** (the common core of `thmBC_core_err` and
`thmE_BC_core`). -/
theorem thmBC_core_gen (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    {Err trG trG2 mainTr2 ell1f : ℝ → ℝ} {ccoef : ℝ}
    (hTr : TracesBoundsG P Err P.a trG trG2 mainTr2 ell1f (fun T => (Z.N T (2 * T) : ℝ)))
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hHerm : ∀ᶠ T in atTop, (P.tilde T (Z.Gz P T)).IsHermitian)
    (hRT : ∀ᶠ T in atTop, rtrace (P.tilde T (Z.Gz P T)) = trG T)
    (hFR : ∀ᶠ T in atTop, frobSq (P.tilde T (Z.Gz P T)) = trG2 T)
    (hNge : ∀ᶠ T in atTop, T * l T / (4 * Real.pi) ≤ (Z.N T (2 * T) : ℝ))
    (hoN : ∀ {f : ℝ → ℝ}, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (hlam1pos : ∀ᶠ T in atTop, 0 < P.L T / ell1f T)
    (hlam1le : ∀ᶠ T in atTop, P.L T / ell1f T ≤ P.lam)
    (hFge : ∀ᶠ T in atTop, Ffun P.lam - ccoef / l T ≤ Ffun (P.L T / ell1f T))
    (hErr0 : ∀ᶠ T in atTop, 0 ≤ Err T)
    (hcalE : Tendsto Err atTop (𝓝 0)) :
    ∃ R : ℝ → ℝ, R =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      ∀ᶠ T in atTop,
        (2 * Ffun P.lam - 1) * (Z.N T (2 * T) : ℝ) - 2 * R T ≤ Z.N0s T (2 * T) ∧
        Ffun P.lam * (Z.N T (2 * T) : ℝ) - R T ≤ Z.Nd T (2 * T) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  obtain ⟨C₃, hC₃, T₃, hratio⟩ := hTr.ratio
  obtain ⟨C₄, hC₄, T₄, htr1'⟩ := hTr.tr1'
  obtain ⟨Cθ, hθ⟩ := hθ₀
  obtain ⟨CII, hII⟩ := hNII
  set N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ) with hNdef
  set x : ℝ → ℝ := fun T => θ₀ T * (P.d T : ℝ) / trG T with hxdef
  set R : ℝ → ℝ := fun T => (C₃ * Err T * (Ffun (P.L T / ell1f T) * N T)
      + 2 * x T * ((1 + C₃ * Err T) * (Ffun (P.L T / ell1f T) * N T)))
      + (NII Z T : ℝ) + ccoef / l T * N T with hRdef
  have hcE0 : Tendsto (fun T => C₃ * Err T) atTop (𝓝 0) := by simpa using hcalE.const_mul C₃
  have hcE4 : Tendsto (fun T => C₄ * Err T) atTop (𝓝 0) := by simpa using hcalE.const_mul C₄
  -- Step 0: eventually tr G̃ ≥ L N / 2 > 0 and x ≤ 8(|Cθ|+1) T^{λ/2−1} (so θ₀ d < tr G̃ and x → 0).
  have hx : ∀ᶠ T in atTop, 0 < trG T ∧ 0 ≤ x T ∧
      x T ≤ 4 * (|Cθ| + 1) * T ^ (P.lam / 2 - 1) ∧ θ₀ T * (P.d T : ℝ) < trG T := by
    filter_upwards [hTail, hθ, eventually_ge_atTop T₄, hNge, eventually_l_pos,
      eventually_gt_atTop (0:ℝ), hcE4.eventually (eventually_lt_nhds (show (0:ℝ) < 1/2 by norm_num)),
      (tendsto_rpow_halflam_sub_one P hlam1).eventually
        (eventually_lt_nhds (show (0:ℝ) < 1 / (8 * (|Cθ| + 1)) by positivity))]
      with T hTl hθT hT₄ hNge hl hT0 hcE hTs
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    have h1 := (abs_le.mp (by simpa only using htr1' T hT₄)).1
    have hLN : 0 < P.L T * N T := by
      have : 0 < T * l T / (4 * Real.pi) := by positivity
      exact mul_pos hLpos (this.trans_le hNge)
    have htrG : P.L T * N T / 2 ≤ trG T := by
      have : C₄ * Err T * (P.L T * N T) ≤ 1 / 2 * (P.L T * N T) :=
        mul_le_mul_of_nonneg_right hcE.le hLN.le
      simp only [hNdef] at this h1 ⊢; linarith
    have htrGpos : 0 < trG T := lt_of_lt_of_le (by positivity) htrG
    have hd : (P.d T : ℝ) ≤ P.L T * T / (2 * Real.pi) := d_le P (by positivity)
    have hθ' : θ₀ T ≤ (|Cθ| + 1) * l T * T ^ (P.lam / 2 - 1) := by
      refine hθT.trans ?_
      have : Cθ ≤ |Cθ| + 1 := by linarith [le_abs_self Cθ]
      gcongr
    have hθ0 := hTl.theta_nonneg
    -- θ₀ d ≤ (|Cθ|+1) l T^s · L T/(2π)  and  tr G̃ ≥ L N/2 ≥ L T l/(8π)
    have hnum : θ₀ T * (P.d T : ℝ) ≤ ((|Cθ| + 1) * l T * T ^ (P.lam / 2 - 1)) * (P.L T * T / (2 * Real.pi)) :=
      mul_le_mul hθ' hd (Nat.cast_nonneg _) (hθ0.trans hθ')
    have hden : P.L T * (T * l T / (4 * Real.pi)) / 2 ≤ trG T :=
      le_trans (by gcongr) htrG
    have hxle : x T ≤ 4 * (|Cθ| + 1) * T ^ (P.lam / 2 - 1) := by
      simp only [hxdef]
      rw [div_le_iff₀ htrGpos]
      calc θ₀ T * (P.d T : ℝ) ≤ ((|Cθ| + 1) * l T * T ^ (P.lam / 2 - 1)) * (P.L T * T / (2 * Real.pi)) := hnum
        _ = 4 * (|Cθ| + 1) * T ^ (P.lam / 2 - 1) * (P.L T * (T * l T / (4 * Real.pi)) / 2) := by ring
        _ ≤ 4 * (|Cθ| + 1) * T ^ (P.lam / 2 - 1) * trG T := by gcongr
    refine ⟨htrGpos, div_nonneg (mul_nonneg hθ0 (Nat.cast_nonneg _)) htrGpos.le, hxle, ?_⟩
    have hx1 : x T < 1 := by
      refine hxle.trans_lt ?_
      have := (lt_div_iff₀ (show (0:ℝ) < 8 * (|Cθ| + 1) by positivity)).mp hTs
      nlinarith [abs_nonneg Cθ, Real.rpow_nonneg hT0.le (P.lam / 2 - 1)]
    simp only [hxdef] at hx1
    rwa [div_lt_one htrGpos] at hx1
  refine ⟨R, ?_, ?_⟩
  -- R = o(N)
  · have hFN : (fun T => Ffun (P.L T / ell1f T) * N T) =O[atTop] N := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [hlam1pos, hlam1le] with T hl1 hl1le
      have hb := Ffun_bounds hl1.le (hl1le.trans hlam1)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hb.2
    have o1 : (fun T => C₃ * Err T * (Ffun (P.L T / ell1f T) * N T)) =o[atTop] N := by
      have := ((isLittleO_one_iff ℝ).2 hcE0).mul_isBigO hFN
      simpa using this
    have hxto : Tendsto x atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using (tendsto_rpow_halflam_sub_one P hlam1).const_mul (4 * (|Cθ| + 1)))
        (hx.mono fun T h => h.2.1) (hx.mono fun T h => h.2.2.1)
    have o2 : (fun T => 2 * x T * ((1 + C₃ * Err T) * (Ffun (P.L T / ell1f T) * N T))) =o[atTop] N := by
      have h2x : Tendsto (fun T => 2 * x T) atTop (𝓝 0) := by simpa using hxto.const_mul 2
      have hK : (fun T => 1 + C₃ * Err T) =O[atTop] (fun _ => (1:ℝ)) := by
        refine isBigO_one_of_abs_le (C := 2) ?_
        filter_upwards [hcE0.eventually (eventually_ge_nhds (show (-1:ℝ) < 0 by norm_num)),
          hcE0.eventually (eventually_le_nhds (show (0:ℝ) < 1 by norm_num))] with T h1 h2
        rw [abs_of_nonneg (by linarith)]; linarith
      have := ((isLittleO_one_iff ℝ).2 h2x).mul_isBigO (hK.mul hFN)
      simpa using this
    have o3 : (fun T => (NII Z T : ℝ)) =o[atTop] N :=
      isLittleO_NII_of Z ⟨CII, hII⟩ (fun _ hf => hoN hf)
    have o4 : (fun T => ccoef / l T * N T) =o[atTop] N :=
      isLittleO_of_tendsto_zero_mul (tendsto_const_nhds.div_atTop tendsto_l_atTop)
    exact ((o1.add o2).add o3).add o4
  -- the inequalities, eventually
  · filter_upwards [hBlock, hTail, hHerm, hRT, hFR, hx, eventually_ge_atTop T₃, eventually_ge_atTop (0:ℝ),
      eventually_l_pos, hErr0, hFge]
      with T hB hTl hHermT hRTT hFRT hxT hT₃ hT0 hl hE0 hFgeT
    have hGt : (P.tilde T (Z.Gz P T)).IsHermitian := hHermT
    -- [eq:zeroside2]
    have hZ := seamA_BC hT0 hB hTl le_rfl hGt
    -- lem:CS, [eq:nplus-lower]
    have hθ0 := hTl.theta_nonneg
    have hrt : rtrace (P.tilde T (Z.Gz P T)) = trG T := hRTT
    have hfr : frobSq (P.tilde T (Z.Gz P T)) = trG2 T := hFRT
    have htr' : θ₀ T * (Fintype.card (Fin (P.d T)) : ℝ) < rtrace (P.tilde T (Z.Gz P T)) := by
      rw [card_fin_d, hrt]; exact hxT.2.2.2
    have hCS := nplus_lower hGt hθ0 htr'
    rw [card_fin_d, hrt, hfr] at hCS
    have hratio' : |trG T ^ 2 / trG2 T - Ffun (P.L T / ell1f T) * N T|
        ≤ C₃ * Err T * (Ffun (P.L T / ell1f T) * N T) := by
      have := hratio T hT₃; simp only at this; rw [← mul_assoc] at this; exact this
    have htrG2 : 0 ≤ trG2 T := by rw [← hfr]; exact frobSq_nonneg _
    have hnp := nplus_ge_explicit hCS hxT.1 (mul_nonneg hθ0 (Nat.cast_nonneg _)) htrG2 hratio'
    -- F(λ₁) ≥ F(λ) − c/l
    have hN0 : 0 ≤ N T := Nat.cast_nonneg _
    have hFN : (Ffun P.lam - ccoef / l T) * N T ≤ Ffun (P.L T / ell1f T) * N T :=
      mul_le_mul_of_nonneg_right hFgeT hN0
    simp only [hRdef, hxdef, hNdef] at hnp hFN hZ ⊢
    constructor <;> nlinarith [hZ.1, hZ.2, hnp, hFN]

/-- **Theorems B and C at fixed `λ ∈ (0,1)`, for an abstract zero configuration — common core.**
There is `R = o(N)` with, eventually in `T`:  `(2F(λ) − 1)N − 2R ≤ N₀ˢ(T,2T)` and
`F(λ)N − R ≤ N_d(T,2T)`  (paper §6, proofs of thm:B, thm:C: prop:tail `θ₀ ≪ lT^{λ/2−1}`, prop:trace
`tr G̃ ≫ dl` hence `tr G̃ > θ₀d`, lem:CS + [eq:ratio] ⇒ [eq:nplus-lower], then [eq:zeroside2] and
`F(λ₁) ≥ F(λ) − 1/l`).  Same displayed inputs as `thmA_abstract` (without `ha`). -/
theorem thmBC_core_err (Z : ZeroConfig) (hRvM : RiemannVonMangoldt Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (Err : ℝ → ℝ)
    (hTr : TracesBoundsE P Err P.a P.trGtilde P.trGtildeSq (fun T => (Z.N T (2 * T) : ℝ)))
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
    (hErr0 : ∀ᶠ T in atTop, 0 ≤ Err T)
    (hcalE : Tendsto Err atTop (𝓝 0)) :
    ∃ R : ℝ → ℝ, R =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      ∀ᶠ T in atTop,
        (2 * Ffun P.lam - 1) * (Z.N T (2 * T) : ℝ) - 2 * R T ≤ Z.N0s T (2 * T) ∧
        Ffun P.lam * (Z.N T (2 * T) : ℝ) - R T ≤ Z.Nd T (2 * T) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  exact thmBC_core_gen Z P hP hlam hTr hBlock θ₀ hTail hθ₀ hNII
    (hGzGp.mono fun T h => by rw [h]; exact isHermitian_tilde P T (Gp_isHermitian P T))
    (hGzGp.mono fun T h => by rw [h]; exact rtrace_tilde_Gp P T)
    (hGzGp.mono fun T h => by rw [h]; exact frobSq_tilde_Gp P T)
    (eventually_N_ge Z hRvM)
    (fun hf => isLittleO_N_of_isLittleO_Tl Z hRvM hf)
    (eventually_l_pos.mono fun T hl => lam1_pos P T hlam0 hl)
    (eventually_l_pos.mono fun T hl => lam1_le P T hlam0.le hl)
    (eventually_l_pos.mono fun T hl => Ffun_lam1_ge P T hlam0 hlam1 hl)
    hErr0 hcalE

/-- `thmBC_core`, the concrete-rate wrapper: `Err := P.calE`
(the `Err`-parametric generalization is `thmBC_core_err` above). -/
theorem thmBC_core (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (hTr : ThmTracesHyp P Z)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    ∃ R : ℝ → ℝ, R =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      ∀ᶠ T in atTop,
        (2 * Ffun P.lam - 1) * (Z.N T (2 * T) : ℝ) - 2 * R T ≤ Z.N0s T (2 * T) ∧
        Ffun P.lam * (Z.N T (2 * T) : ℝ) - R T ≤ Z.Nd T (2 * T) :=
  thmBC_core_err Z H.RvM P hP hlam P.calE hTr hBlock θ₀ hTail hθ₀ hNII hGzGp
    (eventually_calE_nonneg P hP.lam_pos (zero_le_one.trans hP.one_le_w)) hcalE

/-- **Theorem B at fixed `λ ∈ (0,1)`, abstract zero configuration** (the paper [thm:B], `ε`-form):
`N₀ˢ(T,2T) ≥ (2F(λ) − 1 − ε) N(T,2T)` for `T ≥ T₀`. -/
theorem thmB_abstract (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (hTr : ThmTracesHyp P Z)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    DyadicLowerBound (2 * Ffun P.lam - 1) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨R, hR, hev⟩ := thmBC_core Z H P hP hlam hTr hBlock θ₀ hTail hθ₀ hNII hGzGp hcalE
  refine eps_form_of_isLittleO (err := fun T => 2 * R T) (hev.mono fun T h => ?_)
    (Eventually.of_forall fun T => Nat.cast_nonneg _) (hR.const_mul_left 2)
  linarith [h.1]

/-- **Theorem C at fixed `λ ∈ (0,1)`, abstract zero configuration** (the paper [thm:C], `ε`-form):
`N_d(T,2T) ≥ (F(λ) − ε) N(T,2T)` for `T ≥ T₀`. -/
theorem thmC_abstract (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (hTr : ThmTracesHyp P Z)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    DyadicLowerBound (Ffun P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨R, hR, hev⟩ := thmBC_core Z H P hP hlam hTr hBlock θ₀ hTail hθ₀ hNII hGzGp hcalE
  exact eps_form_of_isLittleO (err := R) (hev.mono fun T h => h.2)
    (Eventually.of_forall fun T => Nat.cast_nonneg _) hR

end MainBC

end Assembly
end Zeta23

end
