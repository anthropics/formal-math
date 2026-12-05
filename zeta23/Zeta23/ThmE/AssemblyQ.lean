/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/AssemblyQ.lean — the §6 assembly generalized to conductor q.

Everything ζ-free in Zeta23/Assembly.lean that mentioned ℓ₁ = l + (2log2−1) is reproved here with
ℓ_{1,χ} = l + c_q, c_q := log q + 2log2 − 1 ([thm:E] proof (iii): "ℓ₁ replaced by ℓ_{1,χ} :=
log(qT/2π) + 2log2 − 1, and λ₁ = L/ℓ_{1,χ} → λ as q is fixed").  The matrix-level parts
(seamA, seamA_BC, BlockInputs, TailInputs), the H/F algebra and the ε-machinery of Zeta23/Assembly.lean
are reused verbatim — only the λ₁/ℓ₁-dependent steps and the prime-side identification change.
Every constant below may depend on q (q fixed; recorded for [rem:otherL](i)).
-/
import Zeta23.Assembly
import Zeta23.ThmE.Hypotheses

open Filter Asymptotics Topology Real

noncomputable section

namespace Zeta23
namespace ThmE

open Assembly

/-! ## Q1. Scalars: ℓ_{1,χ} = l + c_q and λ_{1,χ} -/

/-- `c_q := log q + 2 log 2 − 1`; `c_1 = c₀`. -/
def cq (q : ℕ) : ℝ := Real.log q + Assembly.c₀

lemma cq_pos {q : ℕ} (hq : 1 ≤ q) : 0 < cq q :=
  add_pos_of_nonneg_of_pos (Real.log_nonneg (by exact_mod_cast hq)) c₀_pos

/-- `ℓ_{1,χ}(T) = l(T) + c_q` for `T > 0`. -/
lemma ell1q_eq {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) : ell1q q T = l T + cq q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  unfold ell1q cq Assembly.c₀ l
  rw [show (q : ℝ) * T / (2 * Real.pi) = (q : ℝ) * (T / (2 * Real.pi)) by ring,
    Real.log_mul hq0.ne' (by positivity)]
  ring

lemma ell1q_pos {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) (hl : 0 < l T) : 0 < ell1q q T := by
  rw [ell1q_eq hq hT]; linarith [cq_pos hq]

lemma lam1q_eq (P : Params) {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) :
    lam1q P q T = P.lam * l T / (l T + cq q) := by
  unfold lam1q Params.L
  rw [ell1q_eq hq hT]

section Lam1q
variable (P : Params) {q : ℕ} {T : ℝ}

lemma lam1q_le (hq : 1 ≤ q) (hT : 0 < T) (hlam : 0 ≤ P.lam) (hl : 0 < l T) :
    lam1q P q T ≤ P.lam := by
  rw [lam1q_eq P hq hT]
  have hc := cq_pos hq
  rw [div_le_iff₀ (by linarith)]
  nlinarith

lemma sub_lam1q_le (hq : 1 ≤ q) (hT : 0 < T) (hlam : 0 ≤ P.lam) (hl : 0 < l T) :
    P.lam - lam1q P q T ≤ P.lam * cq q / l T := by
  rw [lam1q_eq P hq hT]
  have hc := cq_pos hq
  have h1 : P.lam - P.lam * l T / (l T + cq q) = P.lam * cq q / (l T + cq q) := by
    field_simp; ring
  rw [h1]
  apply div_le_div_of_nonneg_left (by positivity) hl
  linarith

lemma lam1q_pos (hq : 1 ≤ q) (hT : 0 < T) (hlam : 0 < P.lam) (hl : 0 < l T) :
    0 < lam1q P q T := by
  rw [lam1q_eq P hq hT]; have hc := cq_pos hq; positivity

/-- `H(λ_{1,χ}) ≥ H(λ) − c_q/(λ l)` (the §6 step "H(λ₁) ≥ H(λ) − 1/(λl)" with c₀ → c_q; exact
identity `H(λ) − H(λ₁) = c_q/(λl) − (λ−λ₁)/3`). -/
theorem Hfun_lam1q_ge (hq : 1 ≤ q) (hT : 0 < T) (hlam : 0 < P.lam) (hl : 0 < l T) :
    Hfun P.lam - cq q / (P.lam * l T) ≤ Hfun (lam1q P q T) := by
  have hc := cq_pos hq
  have hl1 : 0 < l T + cq q := by linarith
  have key : Hfun P.lam - Hfun (lam1q P q T)
      = cq q / (P.lam * l T) - (P.lam - lam1q P q T) / 3 := by
    rw [lam1q_eq P hq hT]
    simp only [Hfun]
    field_simp
    ring
  have hle := lam1q_le P hq hT hlam.le hl
  linarith

/-- `F(λ_{1,χ}) ≥ F(λ) − c_q/l`. -/
theorem Ffun_lam1q_ge (hq : 1 ≤ q) (hT : 0 < T) (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1)
    (hl : 0 < l T) :
    Ffun P.lam - cq q / l T ≤ Ffun (lam1q P q T) := by
  have hle := lam1q_le P hq hT hlam.le hl
  have hpos := lam1q_pos P hq hT hlam hl
  have hsub := sub_lam1q_le P hq hT hlam.le hl
  have h1 := Ffun_sub_le (lam1q P q T) P.lam hpos.le hle hlam1
  have h2 : P.lam * cq q / l T ≤ 1 * cq q / l T := by
    apply div_le_div_of_nonneg_right _ hl.le
    nlinarith [cq_pos hq]
  have h3 : (1 : ℝ) * cq q / l T = cq q / l T := by ring
  linarith

end Lam1q

/-! ## Q2. Growth under H-RvM(χ) -/

section GrowthQ
variable (q : ℕ) (Z : ZeroConfig)

/-- H-RvM(χ) ⇒ `N_χ(T,2T) ≥ T l /(4π)` eventually. -/
lemma eventually_N_ge_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ (Z.N T (2 * T) : ℝ) := by
  obtain ⟨C, T₀, h⟩ := hR.main
  filter_upwards [eventually_ge_atTop T₀, eventually_log_le_two_l, eventually_log_nonneg,
    eventually_l_pos, eventually_ge_atTop (16 * π * |C|), eventually_gt_atTop 0]
    with T hT hlog hlog0 hl hTC hT0
  have h1 := (abs_le.mp (h T hT)).1
  have hc := cq_pos hq
  have hℓ : l T ≤ ell1q q T := by rw [ell1q_eq hq hT0]; linarith
  have h2 : -(C * Real.log T) ≥ -(|C| * (2 * l T)) := by
    have : C * Real.log T ≤ |C| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self C) hlog0
    nlinarith [abs_nonneg C]
  have h3 : T / (2 * π) * l T ≤ T / (2 * π) * ell1q q T :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h4 : 2 * |C| * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [abs_nonneg C, Real.pi_pos]
  have h5 : T / (2 * π) * l T = 2 * (T * l T / (4 * π)) := by ring
  linarith

lemma tendsto_N_atTop_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) :
    Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_N_ge_chi q Z hq hR)
    (tendsto_Tl_atTop.atTop_div_const (by positivity))

lemma isLittleO_N_of_isLittleO_Tl_chi (hq : 1 ≤ q) (hR : RiemannVonMangoldtChi q Z) {f : ℝ → ℝ}
    (hf : f =o[atTop] fun T => T * l T) : f =o[atTop] fun T => (Z.N T (2 * T) : ℝ) := by
  refine hf.trans_isBigO (IsBigO.of_bound (4 * π) ?_)
  filter_upwards [eventually_N_ge_chi q Z hq hR, eventually_ge_atTop 0, eventually_l_pos]
    with T h hT hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)]
  have := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4 * π)
  calc T * l T = 4 * π * (T * l T / (4 * π)) := by field_simp
    _ ≤ 4 * π * (Z.N T (2 * T) : ℝ) := this

/-- `cλ_χ = 1/λ_{1,χ} + λ_{1,χ}/3` eventually in `[0, 2/λ + 1/3]`. -/
lemma eventually_clam_bounds_chi (P : Params) (hq : 1 ≤ q) (hlam : 0 < P.lam)
    (hlam1 : P.lam ≤ 1) :
    ∀ᶠ T in atTop,
      0 ≤ 1 / lam1q P q T + lam1q P q T / 3 ∧
        1 / lam1q P q T + lam1q P q T / 3 ≤ 2 / P.lam + 1 / 3 := by
  filter_upwards [tendsto_l_atTop.eventually_ge_atTop (max 1 (cq q)), eventually_gt_atTop 0]
    with T hl hT0
  have hl1 : (1:ℝ) ≤ l T := le_trans (le_max_left _ _) hl
  have hlc : cq q ≤ l T := le_trans (le_max_right _ _) hl
  have hlpos : 0 < l T := by linarith
  have hc := cq_pos hq
  have hpos := lam1q_pos P hq hT0 hlam hlpos
  have hle := (lam1q_le P hq hT0 hlam.le hlpos).trans hlam1
  have hhalf : P.lam / 2 ≤ lam1q P q T := by
    rw [lam1q_eq P hq hT0, le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨by positivity, ?_⟩
  have h1 : 1 / lam1q P q T ≤ 2 / P.lam := by
    rw [div_le_div_iff₀ hpos hlam]; linarith
  linarith

end GrowthQ

/-! ## Q3. The prime-side identification and seam B for L(s,χ) -/

section UnitsChi
open Assembly

variable (P : Params) (κ q : ℕ) (c : ℕ → ℂ)

/-- The prime-side matrix for L(s,χ) ([eq:Gdef] second expression with ν_{X,χ}), as a complex
matrix (entries real). -/
def GpChi (T : ℝ) : Matrix (Fin (P.d T)) (Fin (P.d T)) ℂ :=
  fun k l => (GentryChi P κ q c T (k : ℤ) (l : ℤ) : ℂ)

lemma GpChi_isHermitian (T : ℝ) : (GpChi P κ q c T).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro k l
  simp only [GpChi, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_inj, GentryChi]
  congr 1; ext τ; ring

lemma rtrace_tilde_GpChi (T : ℝ) :
    RHLinalg.rtrace (P.tilde T (GpChi P κ q c T)) = trGtildeChi P κ q c T := by
  rw [Assembly.tilde_eq, Assembly.rtrace_smul_ofReal]
  simp [trGtildeChi, RHLinalg.rtrace, Matrix.trace, GpChi]

lemma frobSq_tilde_GpChi (T : ℝ) :
    RHLinalg.frobSq (P.tilde T (GpChi P κ q c T)) = trGtildeSqChi P κ q c T := by
  rw [Assembly.tilde_eq, Assembly.frobSq_smul_ofReal, Assembly.frobSq_eq_sum_norm_sq]
  simp [trGtildeSqChi, GpChi, sq_abs]

/-- **Seam B for L(s,χ)** (mirror of `Assembly.seamB` with ℓ₁ → ℓ_{1,χ}, λ₁ → λ_{1,χ}): given the
bridge `Z.Gz P T = GpChi`, [eq:tr1]/[eq:tr2]-χ at height T and RvM(χ) in the form
`T ℓ_{1,χ}/2π ≤ N + RN`:  `|tr Ĝ − N| ≤ C₁√X/a` and the ‖Ĝ‖_F² bound with `cλ = 1/λ_{1,χ} + λ_{1,χ}/3`. -/
theorem seamBChi {Z : ZeroConfig} {T : ℝ} (hGzGp : Z.Gz P T = GpChi P κ q c T)
    (ha : 0 < P.a T) (hL : 0 < P.L T) (hℓ₁ : 0 < ell1q q T)
    {C₁ C₂ ET RN : ℝ}
    (htr1 : |trGtildeChi P κ q c T - P.a T * P.L T * (Z.N T (2 * T) : ℝ)|
      ≤ C₁ * (P.L T * Real.sqrt (P.X T)))
    (hK : 0 ≤ 1 + C₂ * ET)
    (htr2 : trGtildeSqChi P κ q c T - mainTr2Chi P q T ≤ C₂ * ET * mainTr2Chi P q T)
    (hRvM : T * ell1q q T / (2 * Real.pi) ≤ (Z.N T (2 * T) : ℝ) + RN) :
    |RHLinalg.rtrace (P.hat T (Z.Gz P T)) - (Z.N T (2 * T) : ℝ)|
        ≤ C₁ * Real.sqrt (P.X T) / P.a T ∧
    RHLinalg.frobSq (P.hat T (Z.Gz P T))
      ≤ (1 / lam1q P q T + lam1q P q T / 3) * (Z.N T (2 * T) : ℝ)
        + (1 / lam1q P q T + lam1q P q T / 3) * (((1 + C₂ * ET) / P.a T ^ 2 - 1)
            * (Z.N T (2 * T) : ℝ) + (1 + C₂ * ET) / P.a T ^ 2 * RN) := by
  rw [hGzGp, Assembly.rtrace_hat, Assembly.frobSq_hat, rtrace_tilde_GpChi, frobSq_tilde_GpChi]
  refine ⟨Assembly.trGhat_sub_N_le ha hL htr1, ?_⟩
  have h := Assembly.frobGhat_le (T := T) (trG2 := trGtildeSqChi P κ q c T)
    (N := (Z.N T (2 * T) : ℝ)) (ℓ₁ := ell1q q T) (C := C₂) (calE := ET) (RN := RN)
    ha hL hℓ₁ hK (by simpa [mainTr2Chi] using htr2) hRvM
  simpa [lam1q] using h

end UnitsChi

/-! ## Q4. Theorem E at fixed `λ < 1`, abstract zero configuration (mirror of Assembly Part F3/F4) -/

section MainChi
open Assembly Filter Asymptotics Topology

/-- **Theorem E first bound at fixed `λ ∈ (0,1)`, abstract zero configuration** ([thm:E] with §6's
proof; mirror of `Assembly.thmA_abstract` with ℓ₁ → ℓ_{1,χ}, λ₁ → λ_{1,χ}, ν_X → ν_{X,χ}).  Same
abstract inputs; all constants may depend on q. -/
theorem thmE_A_abstract (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (hRvM : RiemannVonMangoldtChi q Z)
    (hTr : ThmTracesHypChi P κ q cf Z)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = GpChi P κ q cf T)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  exact Assembly.thmA_gen Z P hP hlam hTr (fun _ => rfl)
    hRvM.main hBlock θ₀ hTail hθ₀ hNII
    (hGzGp.mono fun T h => by rw [h]; exact isHermitian_tilde P T (GpChi_isHermitian P κ q cf T))
    (hGzGp.mono fun T h => by
      rw [h]; exact rtrace_tilde_GpChi P κ q cf T)
    (hGzGp.mono fun T h => by
      rw [h]; exact frobSq_tilde_GpChi P κ q cf T)
    ha ((eventually_gt_atTop 0).and eventually_l_pos |>.mono fun T ⟨hT, hl⟩ =>
          ell1q_pos hq hT hl)
    (tendsto_N_atTop_chi q Z hq hRvM)
    (fun hf => isLittleO_N_of_isLittleO_Tl_chi q Z hq hRvM hf)
    (eventually_clam_bounds_chi q P hq hlam0 hlam1)
    ((eventually_gt_atTop 0).and eventually_l_pos |>.mono fun T ⟨hT, hl⟩ =>
          Hfun_lam1q_ge P hq hT hlam0 hl)
    hcalE

end MainChi

/-! ## Q5. Theorem E bounds 2 and 3 (mirror of Assembly Part F4) -/

section MainBCChi
open Assembly Filter Asymptotics Topology

/-- **Theorems E.B / E.C core at fixed `λ ∈ (0,1)`, abstract zero configuration** (mirror of
`Assembly.thmBC_core` with the χ-scalars). -/
theorem thmE_BC_core (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (hRvM : RiemannVonMangoldtChi q Z)
    (hTr : ThmTracesHypChi P κ q cf Z)
    (hBlock : ∀ᶠ T in atTop, BlockInputs Z P T)
    (θ₀ : ℝ → ℝ) (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = GpChi P κ q cf T)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    ∃ R : ℝ → ℝ, R =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) ∧
      ∀ᶠ T in atTop,
        (2 * Ffun P.lam - 1) * (Z.N T (2 * T) : ℝ) - 2 * R T ≤ Z.N0s T (2 * T) ∧
        Ffun P.lam * (Z.N T (2 * T) : ℝ) - R T ≤ Z.Nd T (2 * T) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  exact Assembly.thmBC_core_gen Z P hP hlam hTr hBlock θ₀ hTail hθ₀ hNII
    (hGzGp.mono fun T h => by rw [h]; exact isHermitian_tilde P T (GpChi_isHermitian P κ q cf T))
    (hGzGp.mono fun T h => by
      rw [h]; exact rtrace_tilde_GpChi P κ q cf T)
    (hGzGp.mono fun T h => by
      rw [h]; exact frobSq_tilde_GpChi P κ q cf T)
    (eventually_N_ge_chi q Z hq hRvM)
    (fun hf => isLittleO_N_of_isLittleO_Tl_chi q Z hq hRvM hf)
    ((eventually_gt_atTop 0).and eventually_l_pos |>.mono fun T ⟨hT, hl⟩ =>
          lam1q_pos P hq hT hlam0 hl)
    ((eventually_gt_atTop 0).and eventually_l_pos |>.mono fun T ⟨hT, hl⟩ =>
          lam1q_le P hq hT hlam0.le hl)
    ((eventually_gt_atTop 0).and eventually_l_pos |>.mono fun T ⟨hT, hl⟩ =>
          Ffun_lam1q_ge P hq hT hlam0 hlam1 hl)
    (eventually_calE_nonneg P hlam0 (zero_le_one.trans hP.one_le_w))
    hcalE

end MainBCChi

end ThmE
end Zeta23
