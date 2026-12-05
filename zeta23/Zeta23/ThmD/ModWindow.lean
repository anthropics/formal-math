/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/ModWindow.lean — a MODULATED ramp taper is an admissible window, with generic
moment, sharp-cutoff, autocorrelation, and C¹-autocorrelation estimates.

For the tree's ramp taper φ = Taper.phi ϱ L w and a modulating factor f : ℝ → ℝ that is even,
nonnegative, ≤ 1 and nonincreasing on the core [0, L/2], C² on a neighbourhood of [−L/2, L/2],
with |f′| ≤ A/L and |f″| ≤ B/L² on [−L/2, L/2], the window
    φ_f(u) := f(u) · φ(u)
satisfies Zeta23.AdmWindow (φ_f) L w (cMod ϱ A B), cMod := cRho ϱ + A + A² + B (needs 1 ≤ w, 8w ≤ L).
Both ThmD's Montgomery–Taylor window (`f u = √(cos(√2 λ u/L))`, Zeta23/ThmD/Window.lean) and the ξ′
quartic window (`f u = √(max 0 (vQuartic(u/L)))`, Zeta23/XiPrime/QuarticWindow/Quartic.lean) are
instances.
-/
import Zeta23.ThmD.WindowCore

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Zeta23

/-- hypotheses on a modulating factor (already in the u-variable, i.e. f u = m(u/L)). -/
structure ModFactor (f : ℝ → ℝ) (L A B : ℝ) : Prop where
  A_nonneg : 0 ≤ A
  B_nonneg : 0 ≤ B
  even : ∀ u, f (-u) = f u
  nonneg : ∀ u, 0 ≤ f u
  le_one : ∀ u, |u| ≤ L / 2 → f u ≤ 1
  antitone : AntitoneOn f (Icc 0 (L / 2))
  smooth : ∃ δ : ℝ, 0 < δ ∧ ContDiffOn ℝ 2 f (Ioo (-(L / 2 + δ)) (L / 2 + δ))
  deriv_le : ∀ u, |u| ≤ L / 2 → |deriv f u| ≤ A / L
  deriv2_le : ∀ u, |u| ≤ L / 2 → |deriv (deriv f) u| ≤ B / L ^ 2

/-- the modulated window φ_f := f · φ. -/
def phiM (f : ℝ → ℝ) (ϱ : ℝ → ℝ) (L w : ℝ) (u : ℝ) : ℝ := f u * Taper.phi ϱ L w u

/-- its window constant. -/
def cMod (ϱ : ℝ → ℝ) (A B : ℝ) : ℝ := Taper.cRho ϱ + A + A ^ 2 + B

variable {f : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w A B : ℝ}

/-! ### pointwise / support facts -/

theorem phiM_even (hf : ModFactor f L A B) (u : ℝ) : phiM f ϱ L w (-u) = phiM f ϱ L w u := by
  simp only [phiM, hf.even, Taper.phi_even]

theorem phiM_nonneg (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (u : ℝ) : 0 ≤ phiM f ϱ L w u :=
  mul_nonneg (hf.nonneg u) (Taper.phi_nonneg hϱ u)

theorem phiM_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiM f ϱ L w u = 0 := by
  simp only [phiM, Taper.phi_eq_zero hϱ hw hu, mul_zero]

theorem phiM_le_one (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) :
    phiM f ϱ L w u ≤ 1 := by
  rcases le_or_gt (L / 2) |u| with hu | hu
  · rw [phiM_eq_zero hϱ hw hu]; exact zero_le_one
  · calc phiM f ϱ L w u ≤ 1 * 1 :=
          mul_le_mul (hf.le_one u hu.le) (Taper.phi_le_one hϱ u) (Taper.phi_nonneg hϱ u) zero_le_one
      _ = 1 := mul_one 1

/-- φ_f is C² (f is C² near the core; beyond the core φ_f vanishes identically). -/
theorem phiM_contDiff (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (phiM f ϱ L w) := by
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  rw [contDiff_iff_contDiffAt]
  intro u
  rcases lt_or_ge |u| (L / 2 + δ) with hu | hu
  · have hmem : u ∈ Ioo (-(L / 2 + δ)) (L / 2 + δ) := by
      constructor <;> linarith [neg_abs_le u, le_abs_self u]
    have hfu : ContDiffAt ℝ 2 f u := hsm.contDiffAt (isOpen_Ioo.mem_nhds hmem)
    exact hfu.mul ((Taper.phi_contDiff hϱ hw hwL).of_le (by norm_num)).contDiffAt
  · have hopen : IsOpen {v : ℝ | L / 2 < |v|} := continuous_abs.isOpen_preimage _ isOpen_Ioi
    have hmem : u ∈ {v : ℝ | L / 2 < |v|} := by
      simp only [Set.mem_ofPred_eq]; linarith
    refine ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := 0)) ?_
    filter_upwards [hopen.mem_nhds hmem] with v hv
    exact phiM_eq_zero hϱ hw hv.le

/-- the ramp taper is nonincreasing on [0, ∞). -/
theorem phi_antitoneOn (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    AntitoneOn (Taper.phi ϱ L w) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold Taper.phi
  apply hϱ.monotone
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  gcongr

/-- φ_f is nonincreasing on [0, ∞). -/
theorem phiM_antitoneOn (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    AntitoneOn (phiM f ϱ L w) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  rcases le_or_gt (L / 2) y with hyL | hyL
  · rw [phiM_eq_zero hϱ hw (by rwa [abs_of_nonneg hy])]
    exact phiM_nonneg hf hϱ x
  · unfold phiM
    refine mul_le_mul (hf.antitone ⟨hx, by linarith⟩ ⟨hy, hyL.le⟩ hxy)
      (phi_antitoneOn hϱ hw hx hy hxy) (Taper.phi_nonneg hϱ y) (hf.nonneg x)

/-! ### total variation of a unimodal function -/

/-- an even C¹ function, nonincreasing on [0,∞), with values ≤ 1 and support in [−M, M], has ∫|f'| ≤ 2. -/
theorem integral_abs_deriv_le_two {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hg : ContDiff ℝ 1 g) (heven : ∀ x, g (-x) = g x) (hanti : AntitoneOn g (Set.Ici 0))
    (h1 : ∀ x, g x ≤ 1) (hsupp : ∀ x, M ≤ |x| → g x = 0) :
    ∫ u, |deriv g u| ≤ 2 := by
  have hnonpos : ∀ u : ℝ, 0 < u → deriv g u ≤ 0 := fun u hu => by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hu)]
    exact hanti.derivWithin_nonpos
  rw [Taper.integral_abs_deriv_eq_two_mul hM hg heven hnonpos hsupp]
  linarith [h1 0]

/-! ### first-derivative norms -/

theorem integral_abs_deriv_phiM_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |deriv (phiM f ϱ L w) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  exact integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    ((phiM_contDiff hf hϱ hw hwL).of_le (by norm_num)) (phiM_even hf)
    (phiM_antitoneOn hf hϱ hw) (phiM_le_one hf hϱ hw) (fun x hx => phiM_eq_zero hϱ hw hx)

theorem integral_abs_deriv_phiM_sq_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w)
    (hwL : 2 * w ≤ L) : ∫ u, |deriv (fun u => phiM f ϱ L w u ^ 2) u| ≤ 2 := by
  have hL : 0 < L := by linarith
  refine integral_abs_deriv_le_two (by positivity : (0:ℝ) < L / 2)
    (((phiM_contDiff hf hϱ hw hwL).pow 2).of_le (by norm_num)) ?_ ?_ ?_ ?_
  · intro x; rw [phiM_even hf]
  · intro x hx y hy hxy
    exact pow_le_pow_left₀ (phiM_nonneg hf hϱ y) (phiM_antitoneOn hf hϱ hw hx hy hxy) 2
  · intro x
    calc phiM f ϱ L w x ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (phiM_nonneg hf hϱ x) (phiM_le_one hf hϱ hw x) 2
      _ = 1 := one_pow 2
  · intro x hx
    rw [phiM_eq_zero hϱ hw hx, zero_pow two_ne_zero]

/-! ### second derivatives of products (the factor C² only near the core) -/

/-- product rule, twice, on an open set where both factors are C². -/
theorem deriv2_mul_eq {F G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hG : ContDiffOn ℝ 2 G U) {u : ℝ} (hu : u ∈ U) :
    deriv (deriv (fun v => F v * G v)) u
      = deriv (deriv F) u * G u + 2 * (deriv F u * deriv G u) + F u * deriv (deriv G) u := by
  have hFd : ∀ v ∈ U, DifferentiableAt ℝ F v := fun v hv =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hv)
  have hGd : ∀ v ∈ U, DifferentiableAt ℝ G v := fun v hv =>
    (hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hv)
  have hF' : ContDiffOn ℝ 1 (deriv F) U := hF.deriv_of_isOpen hU (by norm_num)
  have hG' : ContDiffOn ℝ 1 (deriv G) U := hG.deriv_of_isOpen hU (by norm_num)
  have hF'd : DifferentiableAt ℝ (deriv F) u :=
    (hF'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
  have hG'd : DifferentiableAt ℝ (deriv G) u :=
    (hG'.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
  have h1 : deriv (fun v => F v * G v) =ᶠ[nhds u] fun v => deriv F v * G v + F v * deriv G v := by
    filter_upwards [hU.mem_nhds hu] with v hv
    exact deriv_mul (hFd v hv) (hGd v hv)
  rw [h1.deriv_eq]
  have hA : HasDerivAt (fun v => deriv F v * G v) (deriv (deriv F) u * G u + deriv F u * deriv G u) u :=
    hF'd.hasDerivAt.mul (hGd u hu).hasDerivAt
  have hB : HasDerivAt (fun v => F v * deriv G v) (deriv F u * deriv G u + F u * deriv (deriv G) u) u :=
    (hFd u hu).hasDerivAt.mul hG'd.hasDerivAt
  have hAB : HasDerivAt (fun v => deriv F v * G v + F v * deriv G v)
      ((deriv (deriv F) u * G u + deriv F u * deriv G u)
        + (deriv F u * deriv G u + F u * deriv (deriv G) u)) u := hA.add hB
  rw [hAB.deriv]; ring

/-- first product rule on the open set. -/
theorem deriv_mul_eq {F G : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hG : ContDiffOn ℝ 2 G U) {u : ℝ} (hu : u ∈ U) :
    deriv (fun v => F v * G v) u = deriv F u * G u + F u * deriv G u :=
  deriv_mul ((hF.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu))
    ((hG.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu))

/-- a function vanishing on an open set has vanishing first and second derivatives there. -/
theorem deriv2_eq_zero_of_eqOn {H : ℝ → ℝ} {V : Set ℝ} (hV : IsOpen V) (hz : ∀ v ∈ V, H v = 0)
    {u : ℝ} (hu : u ∈ V) : deriv H u = 0 ∧ deriv (deriv H) u = 0 := by
  have hd : ∀ v ∈ V, deriv H v = 0 := by
    intro v hv
    have : H =ᶠ[nhds v] fun _ => (0:ℝ) := by
      filter_upwards [hV.mem_nhds hv] with x hx using hz x hx
    rw [this.deriv_eq, deriv_const]
  refine ⟨hd u hu, ?_⟩
  have : deriv H =ᶠ[nhds u] fun _ => (0:ℝ) := by
    filter_upwards [hV.mem_nhds hu] with x hx using hd x hx
  rw [this.deriv_eq, deriv_const]

/-- integrability of |h| for a continuous compactly supported h. -/
theorem integrable_abs_of_cs {h : ℝ → ℝ} (hc : Continuous h) (hcs : HasCompactSupport h) :
    Integrable (fun u => |h u|) :=
  (hc.abs).integrable_of_hasCompactSupport (hcs.comp_left (g := fun t => |t|) abs_zero)

/-- **‖(F·G)″‖₁ ≤ B′‖G‖₁ + 2A′‖G′‖₁ + ‖G″‖₁** for G ∈ C_c²[−L/2, L/2] and F C² near [−L/2, L/2] with
|F| ≤ 1, |F′| ≤ A′, |F″| ≤ B′ there. -/
theorem integral_abs_deriv2_mul_le {F G : ℝ → ℝ} {L δ A' B' : ℝ} (hδ : 0 < δ)
    (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (hF : ContDiffOn ℝ 2 F (Ioo (-(L / 2 + δ)) (L / 2 + δ)))
    (hF0 : ∀ u, |u| ≤ L / 2 → |F u| ≤ 1) (hF1 : ∀ u, |u| ≤ L / 2 → |deriv F u| ≤ A')
    (hF2 : ∀ u, |u| ≤ L / 2 → |deriv (deriv F) u| ≤ B')
    (hG : ContDiff ℝ 2 G) (hGcs : HasCompactSupport G) (hGzero : ∀ u, L / 2 < |u| → G u = 0)
    (hH : ContDiff ℝ 2 (fun u => F u * G u)) (hHcs : HasCompactSupport (fun u => F u * G u)) :
    ∫ u, |deriv (deriv (fun u => F u * G u)) u|
      ≤ B' * (∫ u, |G u|) + 2 * A' * (∫ u, |deriv G u|) + ∫ u, |deriv (deriv G) u| := by
  set U : Set ℝ := Ioo (-(L / 2 + δ)) (L / 2 + δ) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  set H : ℝ → ℝ := fun u => F u * G u with hHdef
  have hpt : ∀ u, |deriv (deriv H) u| ≤ B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u| := by
    intro u
    rcases le_or_gt |u| (L / 2) with hu | hu
    · have huU : u ∈ U := by
        simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
      rw [deriv2_mul_eq hU hF hG.contDiffOn huU]
      have h0 := hF0 u hu; have h1 := hF1 u hu; have h2 := hF2 u hu
      calc |deriv (deriv F) u * G u + 2 * (deriv F u * deriv G u) + F u * deriv (deriv G) u|
          ≤ |deriv (deriv F) u * G u| + |2 * (deriv F u * deriv G u)| + |F u * deriv (deriv G) u| :=
            abs_add_three _ _ _
        _ ≤ B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
            have hg0 := abs_nonneg (G u); have hg1 := abs_nonneg (deriv G u)
            have hg2 := abs_nonneg (deriv (deriv G) u)
            have e1 : |deriv (deriv F) u| * |G u| ≤ B' * |G u| := mul_le_mul_of_nonneg_right h2 hg0
            have e2 : 2 * (|deriv F u| * |deriv G u|) ≤ 2 * A' * |deriv G u| := by
              nlinarith [mul_le_mul_of_nonneg_right h1 hg1]
            have e3 : |F u| * |deriv (deriv G) u| ≤ |deriv (deriv G) u| := by
              nlinarith [mul_le_mul_of_nonneg_right h0 hg2]
            linarith
    · have hV : IsOpen {v : ℝ | L / 2 < |v|} := continuous_abs.isOpen_preimage _ isOpen_Ioi
      have hz : ∀ v ∈ {v : ℝ | L / 2 < |v|}, H v = 0 := fun v hv => by
        simp only [hHdef, hGzero v hv, mul_zero]
      rw [(deriv2_eq_zero_of_eqOn hV hz hu).2, abs_zero]
      positivity
  have hH2c : Continuous (deriv (deriv H)) := (hH.deriv' (n := 1)).continuous_deriv le_rfl
  have hG1c : Continuous (deriv G) := (hG.deriv' (n := 1)).continuous
  have hG2c : Continuous (deriv (deriv G)) := (hG.deriv' (n := 1)).continuous_deriv le_rfl
  have iH : Integrable (fun u => |deriv (deriv H) u|) := integrable_abs_of_cs hH2c hHcs.deriv.deriv
  have iG : Integrable (fun u => |G u|) := integrable_abs_of_cs hG.continuous hGcs
  have iG1 : Integrable (fun u => |deriv G u|) := integrable_abs_of_cs hG1c hGcs.deriv
  have iG2 : Integrable (fun u => |deriv (deriv G) u|) := integrable_abs_of_cs hG2c hGcs.deriv.deriv
  have iR : Integrable (fun u => B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u|) :=
    ((iG.const_mul B').add (iG1.const_mul (2 * A'))).add iG2
  calc ∫ u, |deriv (deriv H) u|
      ≤ ∫ u, (B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u|) := integral_mono iH iR hpt
    _ = B' * (∫ u, |G u|) + 2 * A' * (∫ u, |deriv G u|) + ∫ u, |deriv (deriv G) u| := by
        have s1 : ∫ u, (B' * |G u| + 2 * A' * |deriv G u| + |deriv (deriv G) u|)
            = (∫ u, (B' * |G u| + 2 * A' * |deriv G u|)) + ∫ u, |deriv (deriv G) u| :=
          integral_add ((iG.const_mul B').add (iG1.const_mul (2 * A'))) iG2
        have s2 : ∫ u, (B' * |G u| + 2 * A' * |deriv G u|)
            = (∫ u, B' * |G u|) + ∫ u, 2 * A' * |deriv G u| :=
          integral_add (iG.const_mul B') (iG1.const_mul (2 * A'))
        rw [s1, s2, integral_const_mul, integral_const_mul]

/-! ### the L¹ size of the taper and its square -/

theorem integral_abs_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |Taper.phi ϱ L w u| ≤ L := by
  have hL : 0 < L := by linarith
  have heq : ∫ u, |Taper.phi ϱ L w u| = ∫ u in Icc (-(L / 2)) (L / 2), |Taper.phi ϱ L w u| := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    have habs : L / 2 ≤ |u| := by
      rcases hu with h | h
      · linarith [neg_le_abs u]
      · linarith [le_abs_self u]
    rw [Taper.phi_eq_zero hϱ hw habs, abs_zero]
  rw [heq]
  calc ∫ u in Icc (-(L / 2)) (L / 2), |Taper.phi ϱ L w u|
      ≤ ∫ u in Icc (-(L / 2)) (L / 2), (1:ℝ) := by
        refine setIntegral_mono_on ?_ (by simp) measurableSet_Icc fun u _ => ?_
        · exact ((Taper.phi_continuous hϱ hw hwL).abs.integrableOn_Icc)
        · rw [abs_of_nonneg (Taper.phi_nonneg hϱ u)]; exact Taper.phi_le_one hϱ u
    _ = L := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith)]
        ring

theorem integral_abs_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |Taper.phi ϱ L w u ^ 2| ≤ L := by
  have hL : 0 < L := by linarith
  have ha := Taper.aConst_le_one hϱ hw hwL
  unfold Taper.aConst at ha
  have habs : (fun u => |Taper.phi ϱ L w u ^ 2|) = fun u => Taper.phi ϱ L w u ^ 2 :=
    funext fun u => abs_of_nonneg (sq_nonneg _)
  rw [habs]
  rwa [inv_mul_le_iff₀ hL, mul_one] at ha

/-! ### second-derivative norms of φ_f and φ_f² -/

theorem l1Deriv2_nonneg' (ϱ : ℝ → ℝ) : 0 ≤ Taper.l1Deriv2 ϱ := integral_nonneg fun _ => abs_nonneg _

theorem phiM_hasCompactSupport (hϱ : TaperProfile ϱ) (hw : 0 < w) : HasCompactSupport (phiM f ϱ L w) :=
  (Taper.phi_hasCompactSupport hϱ (L := L) hw).mul_left

/-- |f| ≤ 1 on the core. -/
theorem ModFactor.abs_le_one (hf : ModFactor f L A B) (u : ℝ) (hu : |u| ≤ L / 2) : |f u| ≤ 1 := by
  rw [abs_of_nonneg (hf.nonneg u)]; exact hf.le_one u hu

/-- **‖φ_f″‖₁ ≤ cMod/w.** -/
theorem integral_abs_deriv2_phiM_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) : ∫ u, |deriv (deriv (phiM f ϱ L w)) u| ≤ cMod ϱ A B / w := by
  have hw0 : 0 < w := by linarith
  have h2wL : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  have hmain := integral_abs_deriv2_mul_le (F := f) (G := Taper.phi ϱ L w) (L := L) hδ
    (div_nonneg hf.A_nonneg hL.le) (div_nonneg hf.B_nonneg (sq_nonneg L)) hsm hf.abs_le_one hf.deriv_le
    hf.deriv2_le ((Taper.phi_contDiff hϱ hw0 h2wL).of_le (by norm_num)) (Taper.phi_hasCompactSupport hϱ hw0)
    (fun u hu => Taper.phi_eq_zero hϱ hw0 hu.le) (phiM_contDiff hf hϱ hw0 h2wL)
    (phiM_hasCompactSupport hϱ hw0)
  have hI0 := integral_abs_phi_le hϱ hw0 h2wL
  have hI1 : ∫ u, |deriv (Taper.phi ϱ L w) u| = 2 := Taper.integral_abs_deriv_phi hϱ hw0 h2wL
  have hI2 : ∫ u, |deriv (deriv (Taper.phi ϱ L w)) u| = 2 * Taper.l1Deriv2 ϱ / w :=
    Taper.integral_abs_deriv2_phi hϱ hw0 h2wL
  rw [hI1, hI2] at hmain
  have hc := Taper.two_mul_l1Deriv2_le_cRho hϱ
  have hA := hf.A_nonneg; have hB := hf.B_nonneg
  refine hmain.trans ?_
  have e1 : B / L ^ 2 * ∫ u, |Taper.phi ϱ L w u| ≤ B / w := by
    calc B / L ^ 2 * ∫ u, |Taper.phi ϱ L w u| ≤ B / L ^ 2 * L := by gcongr
      _ = B / L := by field_simp
      _ ≤ B / w := div_le_div_of_nonneg_left hB hw0 (by linarith)
  have e2 : 2 * (A / L) * 2 ≤ A / w := by
    rw [show 2 * (A / L) * 2 = 4 * A / L by ring, div_le_div_iff₀ hL hw0]; nlinarith
  have e3 : 2 * Taper.l1Deriv2 ϱ / w ≤ Taper.cRho ϱ / w := div_le_div_of_nonneg_right hc hw0.le
  have e4 : 0 ≤ A ^ 2 / w := by positivity
  calc B / L ^ 2 * (∫ u, |Taper.phi ϱ L w u|) + 2 * (A / L) * 2 + 2 * Taper.l1Deriv2 ϱ / w
      ≤ B / w + A / w + Taper.cRho ϱ / w + A ^ 2 / w := by linarith
    _ = cMod ϱ A B / w := by simp only [cMod]; ring

/-- φ_f² as a product of the squared factor and the squared taper. -/
theorem phiM_sq_eq : (fun u => phiM f ϱ L w u ^ 2) = fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2) := by
  funext u; simp only [phiM]; ring

/-- **‖(φ_f²)″‖₁ ≤ cMod/w.** -/
theorem integral_abs_deriv2_phiM_sq_le (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) : ∫ u, |deriv (deriv (fun u => phiM f ϱ L w u ^ 2)) u| ≤ cMod ϱ A B / w := by
  have hw0 : 0 < w := by linarith
  have h2wL : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  obtain ⟨δ, hδ, hsm⟩ := hf.smooth
  set U : Set ℝ := Ioo (-(L / 2 + δ)) (L / 2 + δ) with hUdef
  have hU : IsOpen U := isOpen_Ioo
  have hcore : ∀ u, |u| ≤ L / 2 → u ∈ U := fun u hu => by
    simp only [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hsm2 : ContDiffOn ℝ 2 (fun u => f u * f u) U := hsm.mul hsm
  have hA := hf.A_nonneg; have hB := hf.B_nonneg
  have hF0 : ∀ u, |u| ≤ L / 2 → |f u * f u| ≤ 1 := fun u hu => by
    rw [abs_mul]; have := hf.abs_le_one u hu; nlinarith [abs_nonneg (f u)]
  have hF1 : ∀ u, |u| ≤ L / 2 → |deriv (fun u => f u * f u) u| ≤ 2 * A / L := fun u hu => by
    rw [deriv_mul_eq hU hsm hsm (hcore u hu)]
    have h0 := hf.abs_le_one u hu; have h1 := hf.deriv_le u hu
    calc |deriv f u * f u + f u * deriv f u| = 2 * (|f u| * |deriv f u|) := by
          rw [show deriv f u * f u + f u * deriv f u = 2 * (f u * deriv f u) by ring, abs_mul, abs_mul,
            abs_two]
      _ ≤ 2 * (1 * (A / L)) := by gcongr
      _ = 2 * A / L := by ring
  have hF2 : ∀ u, |u| ≤ L / 2 → |deriv (deriv (fun u => f u * f u)) u| ≤ (2 * B + 2 * A ^ 2) / L ^ 2 :=
    fun u hu => by
    rw [deriv2_mul_eq hU hsm hsm (hcore u hu)]
    have h0 := hf.abs_le_one u hu; have h1 := hf.deriv_le u hu; have h2 := hf.deriv2_le u hu
    calc |deriv (deriv f) u * f u + 2 * (deriv f u * deriv f u) + f u * deriv (deriv f) u|
        ≤ |deriv (deriv f) u * f u| + |2 * (deriv f u * deriv f u)| + |f u * deriv (deriv f) u| :=
          abs_add_three _ _ _
      _ = 2 * (|deriv (deriv f) u| * |f u|) + 2 * (|deriv f u| * |deriv f u|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]; ring
      _ ≤ 2 * (B / L ^ 2 * 1) + 2 * (A / L * (A / L)) := by gcongr
      _ = (2 * B + 2 * A ^ 2) / L ^ 2 := by field_simp
  have hφ := Taper.phi_contDiff hϱ hw0 h2wL
  have hG : ContDiff ℝ 2 (fun u => Taper.phi ϱ L w u ^ 2) := (hφ.pow 2).of_le (by norm_num)
  have hGcs : HasCompactSupport (fun u => Taper.phi ϱ L w u ^ 2) :=
    (Taper.phi_hasCompactSupport hϱ (L := L) hw0).comp_left (g := fun t => t ^ 2) (by norm_num)
  have hGzero : ∀ u, L / 2 < |u| → Taper.phi ϱ L w u ^ 2 = 0 := fun u hu => by
    rw [Taper.phi_eq_zero hϱ hw0 hu.le, zero_pow two_ne_zero]
  have hH : ContDiff ℝ 2 (fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2)) := by
    rw [← phiM_sq_eq]; exact (phiM_contDiff hf hϱ hw0 h2wL).pow 2
  have hHcs : HasCompactSupport (fun u => (f u * f u) * (Taper.phi ϱ L w u ^ 2)) := by
    rw [← phiM_sq_eq]; exact (phiM_hasCompactSupport hϱ hw0).comp_left (g := fun t => t ^ 2) (by norm_num)
  have hmain := integral_abs_deriv2_mul_le (F := fun u => f u * f u) (G := fun u => Taper.phi ϱ L w u ^ 2)
    (L := L) hδ (by positivity : (0:ℝ) ≤ 2 * A / L) (by positivity : (0:ℝ) ≤ (2 * B + 2 * A ^ 2) / L ^ 2)
    hsm2 hF0 hF1 hF2 hG hGcs hGzero hH hHcs
  rw [phiM_sq_eq]
  have hI0 := integral_abs_phi_sq_le hϱ hw0 h2wL
  have hI1 : ∫ u, |deriv (fun u => Taper.phi ϱ L w u ^ 2) u| = 2 := Taper.integral_abs_deriv_phi_sq hϱ hw0 h2wL
  have hI2 : ∫ u, |deriv (deriv (fun u => Taper.phi ϱ L w u ^ 2)) u| ≤ Taper.cRho ϱ / w :=
    Taper.integral_abs_deriv2_phi_sq_le hϱ hw h2wL
  rw [hI1] at hmain
  refine hmain.trans ?_
  have e1 : (2 * B + 2 * A ^ 2) / L ^ 2 * ∫ u, |Taper.phi ϱ L w u ^ 2| ≤ (B + A ^ 2) / w := by
    calc (2 * B + 2 * A ^ 2) / L ^ 2 * ∫ u, |Taper.phi ϱ L w u ^ 2|
        ≤ (2 * B + 2 * A ^ 2) / L ^ 2 * L := by gcongr
      _ = (2 * B + 2 * A ^ 2) / L := by field_simp
      _ ≤ (B + A ^ 2) / w := by rw [div_le_div_iff₀ hL hw0]; nlinarith
  have e2 : 2 * (2 * A / L) * 2 ≤ A / w := by
    rw [show 2 * (2 * A / L) * 2 = 8 * A / L by ring, div_le_div_iff₀ hL hw0]; nlinarith
  calc (2 * B + 2 * A ^ 2) / L ^ 2 * (∫ u, |Taper.phi ϱ L w u ^ 2|) + 2 * (2 * A / L) * 2
        + ∫ u, |deriv (deriv (fun u => Taper.phi ϱ L w u ^ 2)) u|
      ≤ (B + A ^ 2) / w + A / w + Taper.cRho ϱ / w := by linarith
    _ = cMod ϱ A B / w := by simp only [cMod]; ring

/-! ### the admissible-window instance -/

theorem four_le_cMod (hϱ : TaperProfile ϱ) (hA : 0 ≤ A) (hB : 0 ≤ B) : 4 ≤ cMod ϱ A B := by
  have := Taper.four_le_cRho hϱ
  simp only [cMod]; nlinarith [sq_nonneg A]

/-- **A modulated ramp taper is an admissible window.** -/
theorem admWindow_phiM (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    AdmWindow (phiM f ϱ L w) L w (cMod ϱ A B) where
  one_le_w := hw
  w8 := hwL
  four_le_c := four_le_cMod hϱ hf.A_nonneg hf.B_nonneg
  even := phiM_even hf
  nonneg := phiM_nonneg hf hϱ
  le_one := phiM_le_one hf hϱ (by linarith)
  contDiff := phiM_contDiff hf hϱ (by linarith) (by linarith)
  support := fun _ hu => phiM_eq_zero hϱ (by linarith) hu
  l1_deriv := integral_abs_deriv_phiM_le hf hϱ (by linarith) (by linarith)
  l1_deriv_sq := integral_abs_deriv_phiM_sq_le hf hϱ (by linarith) (by linarith)
  l1_deriv2 := integral_abs_deriv2_phiM_le hf hϱ hw hwL
  l1_deriv2_sq := integral_abs_deriv2_phiM_sq_le hf hϱ hw hwL

/-! ### generic edge estimate, moments, and sharp-cutoff autocorrelation -/

/-- The two-ramp indicator majorant on `[−L/2, −L/2+w]` and `[L/2−w, L/2]`. -/
private def rampMaj (L w : ℝ) (u : ℝ) : ℝ :=
  (Icc (-(L / 2)) (-(L / 2) + w)).indicator (1 : ℝ → ℝ) u
    + (Icc (L / 2 - w) (L / 2)).indicator (1 : ℝ → ℝ) u

private lemma rampMaj_nonneg (L w u : ℝ) : 0 ≤ rampMaj L w u :=
  add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) u)
    (indicator_nonneg (fun _ _ => zero_le_one) u)

private lemma rampMaj_integrable (L w : ℝ) : Integrable (rampMaj L w) :=
  Integrable.add
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))
    ((integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)))

private lemma integral_rampMaj {L w : ℝ} (hw : 0 ≤ w) : ∫ u, rampMaj L w u = 2 * w := by
  have hi : ∀ a b : ℝ, Integrable ((Icc a b).indicator (1 : ℝ → ℝ)) := fun a b =>
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  unfold rampMaj
  rw [MeasureTheory.integral_add (hi _ _) (hi _ _),
    integral_indicator_one measurableSet_Icc, integral_indicator_one measurableSet_Icc,
    measureReal_def, measureReal_def, Real.volume_Icc, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

private lemma one_le_rampMaj {L w u : ℝ} (hin : |u| ≤ L / 2) (hedge : L / 2 - w < |u|) :
    1 ≤ rampMaj L w u := by
  unfold rampMaj
  have h0l := indicator_nonneg (s := Icc (-(L / 2)) (-(L / 2) + w)) (f := (1 : ℝ → ℝ))
    (fun _ _ => zero_le_one) u
  have h0r := indicator_nonneg (s := Icc (L / 2 - w) (L / 2)) (f := (1 : ℝ → ℝ))
    (fun _ _ => zero_le_one) u
  rcases le_or_gt u 0 with hneg | hpos
  · have hu : u ∈ Icc (-(L / 2)) (-(L / 2) + w) := by
      rw [abs_of_nonpos hneg] at hin hedge; exact ⟨by linarith, by linarith⟩
    rw [indicator_of_mem hu, Pi.one_apply]; linarith
  · have hu : u ∈ Icc (L / 2 - w) (L / 2) := by
      rw [abs_of_pos hpos] at hin hedge; exact ⟨by linarith, by linarith⟩
    rw [indicator_of_mem hu, Pi.one_apply]; linarith

/-- substitution: ∫_{−L/2..L/2} g(u/L) du = L · ∫_{−1/2..1/2} g. -/
theorem integral_scale {g : ℝ → ℝ} {L : ℝ} (hL : 0 < L) :
    ∫ u in (-(L / 2))..(L / 2), g (u / L) = L * ∫ s in (-(1 : ℝ) / 2)..(1 / 2), g s := by
  rw [intervalIntegral.integral_comp_div (f := g) hL.ne', smul_eq_mul,
    show -(L / 2) / L = -(1 : ℝ) / 2 by field_simp,
    show L / 2 / L = (1 : ℝ) / 2 by field_simp]

/-- shared edge estimate: for `|h| ≤ 1` continuous on `[−L/2, L/2]` and a continuous plateau
`0 ≤ p ≤ 1` with `p = 1` on `[−L/2+w, L/2−w]` and `p = 0` off `[−L/2, L/2]`,
`|∫ h·p − ∫_{[−L/2,L/2]} h| ≤ 2w`. -/
theorem edge_estimate {h p : ℝ → ℝ} {L w : ℝ} (_hL : 0 < L) (hw0 : 0 < w)
    (_hwL : 2 * w ≤ L) (hh : ∀ u ∈ Icc (-(L / 2)) (L / 2), |h u| ≤ 1)
    (hp0 : ∀ u, 0 ≤ p u) (hp1 : ∀ u, p u ≤ 1)
    (hpl : ∀ u : ℝ, |u| ≤ L / 2 - w → p u = 1) (hsupp : ∀ u : ℝ, L / 2 ≤ |u| → p u = 0)
    (hpc : Continuous p) (hhc : ContinuousOn h (Icc (-(L / 2)) (L / 2))) :
    |(∫ u, h u * p u) - ∫ u in Icc (-(L / 2)) (L / 2), h u| ≤ 2 * w := by
  have hrestr : ∫ u, h u * p u = ∫ u in Icc (-(L / 2)) (L / 2), h u * p u := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    have : L / 2 ≤ |x| := by
      rcases hx with hc | hc
      · linarith [neg_le_abs x]
      · linarith [le_abs_self x]
    rw [hsupp x this, mul_zero]
  have hIhp : IntegrableOn (fun u => h u * p u) (Icc (-(L / 2)) (L / 2)) :=
    (hhc.mul hpc.continuousOn).integrableOn_compact isCompact_Icc
  have hIh : IntegrableOn h (Icc (-(L / 2)) (L / 2)) := hhc.integrableOn_compact isCompact_Icc
  rw [hrestr, ← MeasureTheory.integral_sub hIhp hIh]
  have hptw : ∀ u ∈ Icc (-(L / 2)) (L / 2), |h u * p u - h u| ≤ rampMaj L w u := by
    intro u hu
    rcases le_or_gt |u| (L / 2 - w) with hpl' | hedge
    · rw [hpl u hpl', mul_one, sub_self, abs_zero]; exact rampMaj_nonneg L w u
    · have hbound : |h u * p u - h u| ≤ 1 := by
        rw [show h u * p u - h u = h u * (p u - 1) by ring, abs_mul]
        calc |h u| * |p u - 1| ≤ 1 * 1 :=
              mul_le_mul (hh u hu) (abs_le.mpr ⟨by linarith [hp0 u], by linarith [hp1 u]⟩)
                (abs_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      exact hbound.trans (one_le_rampMaj (abs_le.mpr ⟨hu.1, hu.2⟩) hedge)
  calc |∫ u in Icc (-(L / 2)) (L / 2), (h u * p u - h u)|
      ≤ ∫ u in Icc (-(L / 2)) (L / 2), |h u * p u - h u| := abs_integral_le_integral_abs
    _ ≤ ∫ u in Icc (-(L / 2)) (L / 2), rampMaj L w u :=
        setIntegral_mono_on (((hhc.mul hpc.continuousOn).sub hhc).abs.integrableOn_compact isCompact_Icc)
          (rampMaj_integrable L w).integrableOn measurableSet_Icc hptw
    _ ≤ ∫ u, rampMaj L w u :=
        setIntegral_le_integral (rampMaj_integrable L w) (ae_of_all _ (rampMaj_nonneg L w))
    _ = 2 * w := integral_rampMaj hw0.le

/-- **Generic moment comparison for a modulated ramp taper:**
`|L⁻¹ ∫ φ_f^{2k} − ∫_{-1/2}^{1/2} v(s)^k ds| ≤ 2w/L` whenever `f(u)² = v(u/L)` on `[−L/2, L/2]`,
with `|v| ≤ 1` continuous on `[−1/2, 1/2]`. -/
theorem mod_moment_close {f v : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w : ℝ} {k : ℕ}
    (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (hk : 0 < k)
    (hf2 : ∀ u ∈ Icc (-(L / 2)) (L / 2), f u ^ 2 = v (u / L))
    (hv_cont : ContinuousOn v (Icc (-(1 / 2 : ℝ)) (1 / 2)))
    (hv_abs : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), |v s| ≤ 1) :
    |L⁻¹ * (∫ u, phiM f ϱ L w u ^ (2 * k)) - ∫ s in (-(1 : ℝ) / 2)..(1 / 2), v s ^ k|
      ≤ 2 * w / L := by
  have hL : 0 < L := by linarith
  have hmap : ∀ u ∈ Icc (-(L / 2)) (L / 2), u / L ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun u hu => by
    constructor
    · rw [le_div_iff₀ hL]; linarith [hu.1]
    · rw [div_le_iff₀ hL]; linarith [hu.2]
  have hsub : ∫ s in (-(1 : ℝ) / 2)..(1 / 2), v s ^ k
      = L⁻¹ * ∫ u in Icc (-(L / 2)) (L / 2), v (u / L) ^ k := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2),
      integral_scale (g := fun s => v s ^ k) hL]
    field_simp
  have hwin : ∫ u, phiM f ϱ L w u ^ (2 * k)
      = ∫ u, v (u / L) ^ k * Taper.phi ϱ L w u ^ (2 * k) := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
    · simp only [phiM, mul_pow, pow_mul, hf2 u hu]
    · rw [mem_Icc, not_and_or, not_le, not_le] at hu
      have habs : L / 2 ≤ |u| := by
        rcases hu with h | h
        · linarith [neg_le_abs u]
        · linarith [le_abs_self u]
      have hz := Taper.phi_eq_zero hϱ hw habs
      simp only [phiM, hz, mul_zero, zero_pow (by omega : 2 * k ≠ 0)]
  rw [hwin, hsub]
  have hcore := edge_estimate (h := fun u => v (u / L) ^ k) (p := fun u => Taper.phi ϱ L w u ^ (2 * k))
    hL hw hwL
    (fun u hu => by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hv_abs _ (hmap u hu)) k).trans_eq (one_pow k))
    (fun u => pow_nonneg (Taper.phi_nonneg hϱ u) _)
    (fun u => (pow_le_pow_left₀ (Taper.phi_nonneg hϱ u) (Taper.phi_le_one hϱ u) _).trans_eq (one_pow _))
    (fun u hu => by simp only [Taper.phi_eq_one hϱ hw hu, one_pow])
    (fun u hu => by simp only [Taper.phi_eq_zero hϱ hw hu, zero_pow (by omega : 2 * k ≠ 0)])
    ((Taper.phi_continuous hϱ hw hwL).pow (2 * k))
    ((hv_cont.comp (continuousOn_id.div_const L) hmap).pow k)
  rw [show L⁻¹ * (∫ u, v (u / L) ^ k * Taper.phi ϱ L w u ^ (2 * k))
      - L⁻¹ * ∫ u in Icc (-(L / 2)) (L / 2), v (u / L) ^ k
      = L⁻¹ * ((∫ u, v (u / L) ^ k * Taper.phi ϱ L w u ^ (2 * k))
        - ∫ u in Icc (-(L / 2)) (L / 2), v (u / L) ^ k) by ring,
    abs_mul, abs_of_pos (inv_pos.mpr hL)]
  calc L⁻¹ * |(∫ u, v (u / L) ^ k * Taper.phi ϱ L w u ^ (2 * k))
        - ∫ u in Icc (-(L / 2)) (L / 2), v (u / L) ^ k|
      ≤ L⁻¹ * (2 * w) := mul_le_mul_of_nonneg_left hcore (inv_nonneg.mpr hL.le)
    _ = 2 * w / L := by rw [div_eq_inv_mul]

/-- the sharp cutoff `1_{[−L/2,L/2]} · m`. -/
def sharpMod (m : ℝ → ℝ) (L : ℝ) (u : ℝ) : ℝ :=
  (Icc (-(L / 2)) (L / 2)).indicator m u

/-- Autocorrelation of a sharp indicator `1_{[−L/2,L/2]}·v(·/L)`: the full-line integral
equals the overlap integral. -/
theorem integral_sharp_autocorr {v : ℝ → ℝ} {L y : ℝ} (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    ∫ u, sharpMod (fun u => v (u / L)) L u * sharpMod (fun u => v (u / L)) L (u + y)
      = ∫ u in (-(L / 2))..(L / 2 - y), v (u / L) * v ((u + y) / L) := by
  have hind : ∀ u : ℝ,
      sharpMod (fun u => v (u / L)) L u * sharpMod (fun u => v (u / L)) L (u + y)
        = (Icc (-(L / 2)) (L / 2 - y)).indicator (fun u => v (u / L) * v ((u + y) / L)) u := by
    intro u
    unfold sharpMod
    by_cases hu : u ∈ Icc (-(L / 2)) (L / 2 - y)
    · have hu1 : u ∈ Icc (-(L / 2)) (L / 2) := ⟨hu.1, by linarith [hu.2]⟩
      have hu2 : u + y ∈ Icc (-(L / 2)) (L / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [indicator_of_mem hu, indicator_of_mem hu1, indicator_of_mem hu2]
    · rw [indicator_of_notMem hu]
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu
      · rw [indicator_of_notMem (s := Icc (-(L / 2)) (L / 2)) (a := u)
          (by rw [mem_Icc]; push Not; intro h; linarith), zero_mul]
      · rw [indicator_of_notMem (s := Icc (-(L / 2)) (L / 2)) (a := u + y)
          (by rw [mem_Icc]; push Not; intro h; linarith), mul_zero]
  rw [integral_congr_ae (ae_of_all _ hind), integral_indicator measurableSet_Icc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2 - y)]

/-- **L¹ comparison of `φ_f²` with `sharpMod (v(·/L)) L`:** `∫ |φ_f² − sharpMod| ≤ 2w`. -/
theorem integral_abs_phiMsq_sub_sharpMod {f v : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w A B : ℝ}
    (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
    (hf2 : ∀ u ∈ Icc (-(L / 2)) (L / 2), f u ^ 2 = v (u / L))
    (hv0 : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ v s)
    (hv1 : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), v s ≤ 1) :
    ∫ u, |phiM f ϱ L w u ^ 2 - sharpMod (fun u => v (u / L)) L u| ≤ 2 * w := by
  have hL : 0 < L := by linarith
  have hmap : ∀ u ∈ Icc (-(L / 2)) (L / 2), u / L ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun u hu => by
    constructor
    · rw [le_div_iff₀ hL]; linarith [hu.1]
    · rw [div_le_iff₀ hL]; linarith [hu.2]
  have hpt : ∀ u : ℝ, |phiM f ϱ L w u ^ 2 - sharpMod (fun u => v (u / L)) L u| ≤ rampMaj L w u := by
    intro u
    rcases le_or_gt |u| (L / 2 - w) with hpl | hedge
    · have huIcc : u ∈ Icc (-(L / 2)) (L / 2) := by
        rw [abs_le] at hpl; exact ⟨by linarith [hpl.1], by linarith [hpl.2]⟩
      simp only [phiM, sharpMod, Taper.phi_eq_one hϱ hw hpl, mul_one,
        hf2 u huIcc, indicator_of_mem huIcc, sub_self, abs_zero]
      exact rampMaj_nonneg L w u
    · rcases le_or_gt |u| (L / 2) with hin | hout
      · have huIcc : u ∈ Icc (-(L / 2)) (L / 2) := abs_le.mp hin
        have h2' : phiM f ϱ L w u ^ 2 ≤ 1 :=
          (pow_le_pow_left₀ (phiM_nonneg hf hϱ u) (phiM_le_one hf hϱ hw u) 2).trans_eq (one_pow 2)
        have hs0 : 0 ≤ sharpMod (fun u => v (u / L)) L u := by
          unfold sharpMod; rw [indicator_of_mem huIcc]; exact hv0 _ (hmap u huIcc)
        have hs1 : sharpMod (fun u => v (u / L)) L u ≤ 1 := by
          unfold sharpMod; rw [indicator_of_mem huIcc]; exact hv1 _ (hmap u huIcc)
        have hbound : |phiM f ϱ L w u ^ 2 - sharpMod (fun u => v (u / L)) L u| ≤ 1 :=
          abs_le.mpr ⟨by linarith [sq_nonneg (phiM f ϱ L w u)], by linarith⟩
        exact hbound.trans (one_le_rampMaj hin hedge)
      · have hnot : u ∉ Icc (-(L / 2)) (L / 2) := fun hm => by linarith [abs_le.mpr ⟨hm.1, hm.2⟩]
        simp only [phiM_eq_zero hϱ hw hout.le, zero_pow two_ne_zero, sharpMod,
          indicator_of_notMem hnot, sub_self, abs_zero]
        exact rampMaj_nonneg L w u
  calc ∫ u, |phiM f ϱ L w u ^ 2 - sharpMod (fun u => v (u / L)) L u|
      ≤ ∫ u, rampMaj L w u :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (rampMaj_integrable L w)
          (ae_of_all _ hpt)
    _ = 2 * w := integral_rampMaj hw.le

/-- **Autocorrelation stability**: if `h` and `k` are bounded by `1`, `∫ |h − k| ≤ 2w`,
and `∫ k(u)k(u+y) = c`, then `|autocorr h y − c| ≤ 4w`. -/
theorem autocorr_close {h k : ℝ → ℝ} {c w y : ℝ}
    (hh1 : ∀ u, |h u| ≤ 1) (hk_meas : Measurable k) (hk1 : ∀ u, |k u| ≤ 1)
    (hint_h : Integrable h) (hint_k : Integrable k)
    (hCk : ∫ u, k u * k (u + y) = c)
    (hd2w : ∫ u, |h u - k u| ≤ 2 * w) :
    |Params.autocorr h y - c| ≤ 4 * w := by
  have hint_d : Integrable (fun u => h u - k u) := hint_h.sub hint_k
  have hint_hy : Integrable (fun u => h (u + y)) := hint_h.comp_add_right y
  have hint_ky : Integrable (fun u => k (u + y)) := hint_k.comp_add_right y
  have hint_dy : Integrable (fun u => h (u + y) - k (u + y)) := hint_hy.sub hint_ky
  have hmeas_hy := hint_hy.aestronglyMeasurable
  have hint_p1 : Integrable (fun u => (h u - k u) * h (u + y)) :=
    (hint_d.bdd_mul (c := 1) hmeas_hy (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hh1 (u + y))).congr
      (ae_of_all _ fun u => by ring)
  have hint_p2 : Integrable (fun u => k u * (h (u + y) - k (u + y))) :=
    hint_dy.bdd_mul (c := 1) hk_meas.aestronglyMeasurable (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hk1 u)
  have hint_hh : Integrable (fun u => h u * h (u + y)) :=
    (hint_h.bdd_mul (c := 1) hmeas_hy (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hh1 (u + y))).congr
      (ae_of_all _ fun u => by ring)
  have hint_kk : Integrable (fun u => k u * k (u + y)) :=
    hint_ky.bdd_mul (c := 1) hk_meas.aestronglyMeasurable (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hk1 u)
  have hdecomp : Params.autocorr h y - c
      = (∫ u, (h u - k u) * h (u + y)) + ∫ u, k u * (h (u + y) - k (u + y)) := by
    have e1 : Params.autocorr h y - c = ∫ u, (h u * h (u + y) - k u * k (u + y)) := by
      rw [show Params.autocorr h y = ∫ u, h u * h (u + y) from rfl, ← hCk, integral_sub hint_hh hint_kk]
    rw [e1, ← integral_add hint_p1 hint_p2]
    exact integral_congr_ae (ae_of_all _ fun u => by ring)
  have hb1 : |∫ u, (h u - k u) * h (u + y)| ≤ 2 * w :=
    calc |∫ u, (h u - k u) * h (u + y)| ≤ ∫ u, |(h u - k u) * h (u + y)| := abs_integral_le_integral_abs
      _ ≤ ∫ u, |h u - k u| := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint_d.abs
            (ae_of_all _ fun u => by
              dsimp only; rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hh1 (u + y)) (abs_nonneg _)).trans_eq (mul_one _))
      _ ≤ 2 * w := hd2w
  have hb2 : |∫ u, k u * (h (u + y) - k (u + y))| ≤ 2 * w :=
    calc |∫ u, k u * (h (u + y) - k (u + y))|
        ≤ ∫ u, |k u * (h (u + y) - k (u + y))| := abs_integral_le_integral_abs
      _ ≤ ∫ u, |h (u + y) - k (u + y)| := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint_dy.abs
            (ae_of_all _ fun u => by
              dsimp only; rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hk1 u) (abs_nonneg _)).trans_eq (one_mul _))
      _ = ∫ u, |h u - k u| := integral_add_right_eq_self (fun u => |h u - k u|) y
      _ ≤ 2 * w := hd2w
  rw [hdecomp]
  exact (abs_add_le _ _).trans (by linarith)

/-- **Generic autocorrelation comparison for a modulated ramp taper:**
`|autocorr(φ_f², y) − c| ≤ 4w` for `y ∈ [0, L]`, where `c` is the sharp overlap integral. -/
theorem autocorr_phiMsq_close {f v : ℝ → ℝ} {ϱ : ℝ → ℝ} {L w A B y c : ℝ}
    (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
    (hf2 : ∀ u ∈ Icc (-(L / 2)) (L / 2), f u ^ 2 = v (u / L))
    (hv_cont : Continuous v)
    (hv0 : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), 0 ≤ v s)
    (hv1 : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), v s ≤ 1)
    (hy0 : 0 ≤ y) (hyL : y ≤ L)
    (hC : ∫ u in (-(L / 2))..(L / 2 - y), v (u / L) * v ((u + y) / L) = c) :
    |Params.autocorr (fun u => phiM f ϱ L w u ^ 2) y - c| ≤ 4 * w := by
  have hL : 0 < L := by linarith
  have hmap : ∀ u ∈ Icc (-(L / 2)) (L / 2), u / L ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := fun u hu => by
    constructor
    · rw [le_div_iff₀ hL]; linarith [hu.1]
    · rw [div_le_iff₀ hL]; linarith [hu.2]
  have hh1 : ∀ u, |phiM f ϱ L w u ^ 2| ≤ 1 := fun u => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (phiM_nonneg hf hϱ u) (phiM_le_one hf hϱ hw u) 2).trans_eq (one_pow 2)
  have hk_meas : Measurable (sharpMod (fun u => v (u / L)) L) :=
    Measurable.indicator (hv_cont.comp (continuous_id.div_const L)).measurable measurableSet_Icc
  have hk1 : ∀ u, |sharpMod (fun u => v (u / L)) L u| ≤ 1 := fun u => by
    unfold sharpMod
    by_cases hm : u ∈ Icc (-(L / 2)) (L / 2)
    · rw [indicator_of_mem hm, abs_of_nonneg (hv0 _ (hmap u hm))]; exact hv1 _ (hmap u hm)
    · rw [indicator_of_notMem hm, abs_zero]; exact zero_le_one
  have hint_h : Integrable (fun u => phiM f ϱ L w u ^ 2) :=
    ((phiM_contDiff hf hϱ hw hwL).pow 2).continuous.integrable_of_hasCompactSupport
      ((phiM_hasCompactSupport hϱ hw).comp_left (g := fun t => t ^ 2) (by norm_num))
  have hint_k : Integrable (sharpMod (fun u => v (u / L)) L) :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (((hv_cont.comp (continuous_id.div_const L)).continuousOn).integrableOn_compact isCompact_Icc)
  have hCk : ∫ u, sharpMod (fun u => v (u / L)) L u * sharpMod (fun u => v (u / L)) L (u + y) = c :=
    (integral_sharp_autocorr hy0 hyL).trans hC
  exact autocorr_close hh1 hk_meas hk1 hint_h hint_k hCk
    (integral_abs_phiMsq_sub_sharpMod hf hϱ hw hwL hf2 hv0 hv1)

/-! ### C¹ facts for autocorrelations -/

section AutocorrC1
open scoped Convolution

private theorem autocorr_eq_conv {h : ℝ → ℝ} (heven : ∀ x : ℝ, h (-x) = h x) :
    Params.autocorr h = h ⋆[ContinuousLinearMap.mul ℝ ℝ] h := by
  funext y
  show ∫ u, h u * h (u + y) = ∫ t, h t * h (y - t)
  have e1 : ∫ u, h u * h (u + y) = ∫ t, h (t - y) * h t := by
    rw [← integral_add_right_eq_self (μ := volume) (fun t => h (t - y) * h t) y]
    exact integral_congr_ae (ae_of_all _ fun u => by simp only [add_sub_cancel_right])
  rw [e1]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only; rw [show t - y = -(y - t) by ring, heven, mul_comm]

theorem autocorr_deriv_facts {h : ℝ → ℝ} (hC : ContDiff ℝ 1 h) (hcs : HasCompactSupport h)
    (heven : ∀ x : ℝ, h (-x) = h x) (hb : ∀ u : ℝ, |h u| ≤ 1)
    (hI : ∫ u, |deriv h u| ≤ 2) :
    Differentiable ℝ (Params.autocorr h) ∧ Continuous (deriv (Params.autocorr h))
      ∧ ∀ y : ℝ, |deriv (Params.autocorr h) y| ≤ 2 := by
  have hloc : LocallyIntegrable h volume :=
    (hC.continuous.integrable_of_hasCompactSupport hcs).locallyIntegrable
  have hD : ∀ y : ℝ, HasDerivAt (Params.autocorr h)
      ((h ⋆[ContinuousLinearMap.mul ℝ ℝ] deriv h) y) y := fun y => by
    rw [autocorr_eq_conv heven]
    exact HasCompactSupport.hasDerivAt_convolution_right _ hloc hcs hC y
  have hderiv_eq : deriv (Params.autocorr h) = h ⋆[ContinuousLinearMap.mul ℝ ℝ] deriv h :=
    funext fun y => (hD y).deriv
  have hcs' : HasCompactSupport (deriv h) := hcs.deriv
  have hcont' : Continuous (deriv h) := hC.continuous_deriv le_rfl
  refine ⟨fun y => (hD y).differentiableAt, hderiv_eq ▸ hcs'.continuous_convolution_right _ hloc hcont', ?_⟩
  intro y
  rw [hderiv_eq]
  show |∫ t, h t * deriv h (y - t)| ≤ 2
  have hint' : Integrable (fun t => deriv h (y - t)) :=
    (hcont'.integrable_of_hasCompactSupport hcs').comp_sub_left y
  calc |∫ t, h t * deriv h (y - t)| ≤ ∫ t, |h t * deriv h (y - t)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |deriv h (y - t)| := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hint'.abs
          (ae_of_all _ fun t => by
            dsimp only; rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (hb t) (abs_nonneg _)).trans_eq (one_mul _))
    _ = ∫ t, |deriv h t| := integral_sub_left_eq_self (fun t => |deriv h t|) (μ := volume) y
    _ ≤ 2 := hI

/-- C¹ facts for `autocorr (φ_f²)`. -/
theorem phiM_sq_deriv_facts (hf : ModFactor f L A B) (hϱ : TaperProfile ϱ)
    (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Differentiable ℝ (Params.autocorr (fun u => phiM f ϱ L w u ^ 2))
      ∧ Continuous (deriv (Params.autocorr (fun u => phiM f ϱ L w u ^ 2)))
      ∧ ∀ y : ℝ, |deriv (Params.autocorr (fun u => phiM f ϱ L w u ^ 2)) y| ≤ 2 :=
  autocorr_deriv_facts
    (((phiM_contDiff hf hϱ hw hwL).pow 2).of_le (by norm_num))
    ((phiM_hasCompactSupport hϱ hw).comp_left (g := fun t => t ^ 2) (by norm_num))
    (fun x => by rw [phiM_even hf])
    (fun u => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (phiM_nonneg hf hϱ u) (phiM_le_one hf hϱ hw u) 2).trans_eq (one_pow 2))
    (integral_abs_deriv_phiM_sq_le hf hϱ hw hwL)

end AutocorrC1

end Zeta23

end
