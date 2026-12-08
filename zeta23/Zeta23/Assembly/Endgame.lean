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
  have : 2 * P.w / P.L T ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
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
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_theta_over_L P hlam0 hlam1).const_mul (2 * |Cθ|)) ?_ ?_
  · filter_upwards [hθnn, hapos, eventually_l_pos] with T h0 ha2 hl
    exact div_nonneg h0 (mul_nonneg (by linarith) (mul_pos hlam0 hl).le)
  · filter_upwards [hθnn, hapos, eventually_l_pos, hθ, eventually_gt_atTop (0 : ℝ)]
      with T h0 ha2 hl hθT hT0
    have hLpos : 0 < P.L T := mul_pos hlam0 hl
    have hq : 0 ≤ l T * T ^ (P.lam / 2 - 1) / P.L T := by positivity
    rw [div_le_iff₀ (mul_pos (by linarith) hLpos)]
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
    simpa [K, Pi.div_def] using
      (show Tendsto (fun T => 1 + C₂ * Err T) atTop (𝓝 1) by
        simpa using tendsto_const_nhds.add (hcalE.const_mul C₂)).div
      (show Tendsto (fun T => P.a T ^ 2) atTop (𝓝 1) by
        simpa using (tendsto_a_one P hP.lam_pos ha).pow 2) one_ne_zero
  have hKO : K =O[atTop] (fun _ => (1 : ℝ)) := isBigO_one_of_abs_le (C := 2) <| by
    filter_upwards [hKto.eventually (eventually_ge_nhds (show (0 : ℝ) < 1 by norm_num)),
      hKto.eventually (eventually_le_nhds (show (1 : ℝ) < 2 by norm_num))] with T h1 h2
    rwa [abs_of_nonneg h1]
  exact isLittleO_of_bdd_mul hclO ((isLittleO_of_tendsto_zero_mul (by simpa using hKto.sub_const 1)).add
    (isLittleO_of_bdd_mul hKO ((hoN isLittleO_log_Tl).const_mul_left _)))

variable {m : Type*}

/-- A real-scalar multiple of a Hermitian matrix is Hermitian. -/
lemma isHermitian_ofReal_smul {M : Matrix m m ℂ} (hM : M.IsHermitian) (c : ℝ) :
    ((c : ℂ) • M).IsHermitian := by
  unfold Matrix.IsHermitian at *; rw [Matrix.conjTranspose_smul, hM]; simp

/-- The prime-side matrix `G^{prime}_{kl} = ∫ φ̂(τ−τ_k)φ̂(τ−τ_l)ν_X(τ)dτ` is real symmetric, hence Hermitian
(paper [eq:Gdef]: "The second expression shows that `G` is real symmetric"). -/
lemma Gp_isHermitian (P : Params) (T : ℝ) : (P.Gp T).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro k l
  simp only [Params.Gp, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj, Params.Gentry]
  congr 1; ext τ; ring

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
  exact ⟨trGhat_sub_N_le ha hL htr1, by
    simpa using frobGhat_le (T := T) (trG2 := trG2 T) (N := (Z.N T (2 * T) : ℝ))
      (ℓ₁ := ell1f T) (C := C₂) (calE := ET) (RN := RN) ha hL hℓ₁ hK (hmainTr2 ▸ htr2) hRvM⟩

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
  have hlam0 := hP.lam_pos; have hlam1 : P.lam ≤ 1 := hlam.le
  obtain ⟨C₁, hC₁, T₁, htr1⟩ := hTr.tr1; obtain ⟨C₂, hC₂, T₂, htr2⟩ := hTr.tr2
  obtain ⟨CN, T₃, hRvMmain'⟩ := hRvMmain; obtain ⟨Cθ, hθ⟩ := hθ₀; obtain ⟨CII, hII⟩ := hNII
  set N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ) with hNdef
  set cl : ℝ → ℝ := fun T => 1 / (P.L T / ell1f T) + (P.L T / ell1f T) / 3 with hcl
  set K : ℝ → ℝ := fun T => (1 + C₂ * Err T) / P.a T ^ 2 with hK
  set R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / P.a T with hR₁
  set R₂ : ℝ → ℝ := fun T => cl T * ((K T - 1) * N T + K T * (|CN| * Real.log T)) with hR₂
  set B : ℝ → ℝ := fun T => θ₀ T / (P.a T * P.L T) with hBdef
  set err : ℝ → ℝ := fun T => (4 * R₁ T + R₂ T + 3 * (NII Z T : ℝ)
      + B T * (4 + 2 * Real.sqrt (cl T * N T + R₂ T) + B T)) + ccoef / (P.lam * l T) * N T with herr
  have hapos := eventually_a_ge_half P hP ha
  have hcE0 : Tendsto (fun T => C₂ * Err T) atTop (𝓝 0) := by simpa using hcalE.const_mul C₂
  -- (1) the main inequality, eventually in T
  have hmain : ∀ᶠ T in atTop, Hfun P.lam * N T - err T ≤ (Z.N0star T (2 * T) : ℝ) := by
    filter_upwards [hBlock, hTail, hHerm, hRT, hFR, hapos, eventually_ge_atTop T₁,
      eventually_ge_atTop T₂, eventually_ge_atTop T₃, eventually_ge_atTop (0:ℝ), eventually_l_pos,
      eventually_log_nonneg, hEllpos, hFge,
      hcE0.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))]
      with T hB hTl hHermT hRTT hFRT ha2 hT₁ hT₂ hT₃ hT0 hl hlog hℓ₁ hFgeT hcE
    have hapos' : 0 < P.a T := by linarith
    have hLpos : 0 < P.L T := mul_pos hlam0 hl
    have hRvM' : T * ell1f T / (2 * Real.pi) ≤ N T + |CN| * Real.log T := by
      have h1 := (abs_le.mp (hRvMmain' T hT₃)).1
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self CN) hlog
      have h3 : T / (2 * Real.pi) * ell1f T = T * ell1f T / (2 * Real.pi) := by ring
      simp only [hNdef]; linarith
    have hSB := seamBGen (hmainTr2 T) hRTT hFRT hapos' hLpos hℓ₁ (htr1 T hT₁)
      (by linarith : 0 ≤ 1 + C₂ * Err T)
      ((le_abs_self _).trans (by simpa only [mul_assoc] using htr2 T hT₂)) hRvM'
    have h := N0star_lower_H (div_nonneg hTl.theta_nonneg (mul_pos hapos' hLpos).le)
      (seamA hT0 hB hTl hapos' hLpos) hSB.1 hSB.2
    have hHN := mul_le_mul_of_nonneg_right hFgeT (Nat.cast_nonneg (Z.N T (2 * T)))
    simp only [herr, hR₁, hR₂, hBdef, hcl, hK, hNdef] at h hHN ⊢; linarith
  -- (2) err = o(N)
  have o5 := err_isLittleO (R₁ := R₁) (R₂ := R₂) (NII := fun T => (NII Z T : ℝ)) (B := B) (cl := cl)
    hNtop (isLittleO_sqrtX_div_a P hP hlam1 hC₁ hapos hoN)
    (isLittleO_R2_of_K P hP ha hcalE (isBigO_one_of_abs_le (C := 2 / P.lam + 1 / 3)
      (hclam.mono fun _ h => by rw [abs_of_nonneg h.1]; exact h.2)) hoN)
    (isLittleO_NII_of Z ⟨CII, hII⟩ (fun _ hf => hoN hf))
    (tendsto_theta_div_aL P hP hlam1 hapos (hTail.mono fun _ h => h.theta_nonneg) ⟨Cθ, hθ⟩) hclam
  exact eps_form_of_isLittleO hmain (Eventually.of_forall fun _ => Nat.cast_nonneg _)
    (o5.add (isLittleO_of_tendsto_zero_mul (by
      simpa using tendsto_const_nhds.div_atTop (tendsto_l_atTop.const_mul_atTop hlam0))))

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
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) :=
  thmA_gen Z P hP hlam hTr (fun _ => rfl)
    hRvM.main hBlock θ₀ hTail hθ₀ hNII
    (hGzGp.mono fun T h => by rw [h]; exact isHermitian_tilde P T (Gp_isHermitian P T))
    (hGzGp.mono fun T h => by rw [h]; exact rtrace_tilde_Gp P T)
    (hGzGp.mono fun T h => by rw [h]; exact frobSq_tilde_Gp P T)
    ha (eventually_l_pos.mono fun T hl => ell1_pos hl)
    (tendsto_N_atTop Z hRvM)
    (fun hf => isLittleO_N_of_isLittleO_Tl Z hRvM hf)
    (eventually_clam_bounds P hP.lam_pos hlam.le)
    (eventually_l_pos.mono fun T hl => Hfun_lam1_ge P T hP.lam_pos hl)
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

end Assembly
end Zeta23

end
