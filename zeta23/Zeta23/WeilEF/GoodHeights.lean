/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/GoodHeights.lean — good horizontal heights for the EF contour: for every j ≥ 7 a height
R ∈ [j, j+1] avoiding the ordinates of all ζ-zeros near heights ±j by ≥ 1/(2(n+1)) (n ≪ log j of them;
pigeonhole over n+1 cell midpoints), whence on Im s = ±R, 1/2 ≤ Re s ≤ 2:  ζ(s) ≠ 0 and
‖ζ'/ζ(s)‖ ≤ C log²(j+3), by the partial fraction Zeta23.WeilEF.zeta_logDeriv_partial_fraction (with its
multiplicity-sum conjunct) and the proved local zero count Zeta23.RvM.zetaZeroConfig_local_count
(via Zeta23.Tail.LocalCount).  Statement shape (consumed by Contour.lean horizontal_vanish):
j ≥ 7, σ ∈ [1/2, 2], bound in log((j:ℝ)+3).
-/
import Zeta23.WeilEF.Landau
import Zeta23.RvM.LocalCount
import Zeta23.Tail

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Set Filter Finset

/-! ### Gap / pigeonhole lemma -/

/-- For a finite set S of reals and any a, some R ∈ [a, a+1] stays at distance ≥ 1/(2(|S|+1)) from S:
among the |S|+1 equally spaced cell midpoints of [a,a+1], each point of S is δ-close to at most one. -/
lemma exists_far_point (S : Finset ℝ) (a : ℝ) :
    ∃ R : ℝ, a ≤ R ∧ R ≤ a + 1 ∧ ∀ y ∈ S, 1 / (2 * ((S.card : ℝ) + 1)) ≤ |R - y| := by
  classical
  set n : ℕ := S.card with hn
  set δ : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδn : 2 * ((n : ℝ) + 1) * δ = 1 := by rw [hδ]; field_simp
  set cand : ℕ → ℝ := fun k => a + (2 * (k : ℝ) + 1) * δ with hcand
  by_contra hcon; push Not at hcon
  have hbad : ∀ k ∈ Finset.range (n + 1), ∃ y ∈ S, |cand k - y| < δ := fun k hk => by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact hcon (cand k) (by simp only [hcand]; nlinarith)
      (by simp only [hcand]; nlinarith [show (2 * (k : ℝ) + 1) * δ ≤ (2 * (n : ℝ) + 1) * δ by gcongr])
  choose! f hf using hbad
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simp [hn]) (fun k hk => (hf k hk).1)
  have hdist : |cand x - cand y| = 2 * |(x : ℝ) - y| * δ := by
    simp only [hcand]
    rw [show a + (2 * (x:ℝ) + 1) * δ - (a + (2 * (y:ℝ) + 1) * δ) = (2 * δ) * ((x:ℝ) - y) by ring,
      abs_mul, abs_of_pos (by positivity)]; ring
  have hxy1 : (1 : ℝ) ≤ |(x : ℝ) - y| := by
    rcases Nat.lt_or_gt_of_ne hxy with h | h
    · rw [abs_of_nonpos (by linarith [show (x : ℝ) + 1 ≤ y by exact_mod_cast h])]; linarith [show (x : ℝ) + 1 ≤ y by exact_mod_cast h]
    · rw [abs_of_nonneg (by linarith [show (y : ℝ) + 1 ≤ x by exact_mod_cast h])]; linarith [show (y : ℝ) + 1 ≤ x by exact_mod_cast h]
  have htri := (abs_sub (cand x - f y) (cand y - f y)).trans_lt (add_lt_add (hfxy ▸ (hf x hx).2) (hf y hy).2)
  rw [show (cand x - f y) - (cand y - f y) = cand x - cand y by ring, hdist] at htri; nlinarith

/-! ### Elementary facts used below -/

lemma abs_im_sub_le_norm_sub (s ρ : ℂ) : |s.im - ρ.im| ≤ ‖s - ρ‖ := by
  rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _

/-- a zero of ζ in the closed ball of radius r₀ < 2 about 2 + t i is a nontrivial zero. -/
lemma isNontrivialZero_of_mem_closedBall {t r : ℝ} (hr : r < 2) {ρ : ℂ}
    (hρ : ρ ∈ Metric.closedBall (2 + t * I) r) (hz : riemannZeta ρ = 0) : IsNontrivialZero ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hρ
  have hre : |ρ.re - 2| ≤ r := by have := Complex.abs_re_le_norm (ρ - (2 + t * I)); simp at this; linarith
  exact ⟨hz, by rw [abs_le] at hre; linarith,
    not_le.mp fun h => riemannZeta_ne_zero_of_one_le_re h hz⟩

lemma im_mem_of_mem_closedBall {t r : ℝ} {ρ : ℂ} (hρ : ρ ∈ Metric.closedBall (2 + t * I) r) :
    |ρ.im - t| ≤ r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hρ
  have := Complex.abs_im_le_norm (ρ - (2 + t * I)); simp at this; linarith

/-- a finite set of nontrivial zeros with ordinates in (a, a+6] has total multiplicity
≤ 6 A₀ log(|a|+9) (six unit windows of the local count). -/
lemma sum_mult_six_windows (ZC : ZeroConfig) {A₀ : ℝ}
    (hLC : Tail.LocalCount (fun ρ : ZC.carrier => (ρ : ℂ).im)
      (fun ρ : ZC.carrier => ZC.mult ρ) A₀)
    {a : ℤ} (F : Finset ZC.carrier)
    (hF : ∀ ρ ∈ F, (a : ℝ) < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ (a : ℝ) + 6) :
    ∑ ρ ∈ F, (ZC.mult ρ : ℝ) ≤ 6 * (A₀ * Real.log (|(a : ℝ)| + 9)) := by
  classical
  set key : ZC.carrier → ℕ := fun ρ => (⌈(ρ : ℂ).im⌉ - a - 1).toNat with hkey
  have hkey_spec : ∀ ρ ∈ F, ((a : ℝ) + key ρ < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ (a : ℝ) + key ρ + 1) ∧ key ρ < 6 := fun ρ hρ => by
    obtain ⟨h1, h2⟩ := hF ρ hρ
    have hc1 := Int.le_ceil (ρ : ℂ).im; have hc2 := Int.ceil_lt_add_one (ρ : ℂ).im
    have hlo : a + 1 ≤ ⌈(ρ : ℂ).im⌉ := by have : a < ⌈(ρ : ℂ).im⌉ := (by exact_mod_cast h1.trans_le hc1); omega
    have hhi : ⌈(ρ : ℂ).im⌉ ≤ a + 6 := by have : ⌈(ρ : ℂ).im⌉ < a + 6 + 1 := (by exact_mod_cast (by linarith : (⌈(ρ : ℂ).im⌉ : ℝ) < (a : ℝ) + 6 + 1)); omega
    have hk : ((key ρ : ℕ) : ℤ) = ⌈(ρ : ℂ).im⌉ - a - 1 := by simp only [hkey]; exact Int.toNat_of_nonneg (by omega)
    have hkR : ((key ρ : ℕ) : ℝ) = (⌈(ρ : ℂ).im⌉ : ℝ) - a - 1 := by exact_mod_cast hk
    exact ⟨⟨by linarith, by linarith⟩, by exact_mod_cast (by omega : ((key ρ : ℕ) : ℤ) < 6)⟩
  simpa using Tail.sum_mult_le_of_windows F (fun ρ => ZC.mult ρ) key 6
    (C := A₀ * Real.log (|(a : ℝ)| + 9)) (fun ρ hρ => (hkey_spec ρ hρ).2) fun k hk => by
      refine (hLC.window ((a : ℝ) + k) (F.filter fun ρ => key ρ = k) fun ρ hρ => by
        simp only [Finset.mem_filter] at hρ; exact hρ.2 ▸ (hkey_spec ρ hρ.1).1).trans
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hLC.A₀_pos.le)
      have hk6 : (k : ℝ) < 6 := by exact_mod_cast hk
      linarith [(abs_add_le (a : ℝ) k).trans_eq (by rw [Nat.abs_cast])]

/-- card ≤ total multiplicity (each nontrivial zero has multiplicity ≥ 1). -/
lemma card_le_sum_mult (ZC : ZeroConfig) (F : Finset ZC.carrier) :
    (F.card : ℝ) ≤ ∑ ρ ∈ F, (ZC.mult ρ : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum fun ρ _ => by exact_mod_cast ZC.one_le_mult ρ ρ.2

/-! ### good heights -/

private lemma sum_mult_six_le_twelve {ZC : ZeroConfig} {A₀ : ℝ}
    (hLC : Tail.LocalCount (fun ρ : ZC.carrier => (ρ : ℂ).im)
      (fun ρ : ZC.carrier => ZC.mult ρ) A₀)
    {j : ℕ} {qscale : ℝ} (hq1 : 1 ≤ qscale)
    {a : ℤ} (F : Finset ZC.carrier)
    (hF : ∀ ρ ∈ F, (a : ℝ) < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ (a : ℝ) + 6)
    (ha : |(a : ℝ)| + 9 ≤ ((j : ℝ) + 3) ^ 2) :
    ∑ ρ ∈ F, (ZC.mult ρ : ℝ) ≤ 12 * A₀ * Real.log (qscale * ((j : ℝ) + 3)) := by
  have hlog : Real.log (|(a : ℝ)| + 9) ≤ 2 * Real.log (qscale * ((j : ℝ) + 3)) := by
    have h1 : Real.log (|(a : ℝ)| + 9) ≤ 2 * Real.log ((j : ℝ) + 3) :=
      (Real.log_le_log (by positivity) ha).trans_eq (by rw [Real.log_pow]; push_cast; ring)
    rw [Real.log_mul (by linarith) (by positivity)]; linarith [Real.log_nonneg hq1]
  exact (sum_mult_six_windows ZC hLC F hF).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hLC.A₀_pos.le) (by norm_num)).trans_eq (by ring))

private lemma good_heights_pf_bound {f : ℂ → ℂ} {s : ℂ} {Z : Finset ℂ} {B δ : ℝ}
    (hδ : 0 < δ)
    (hZsum : (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ B)
    (hZpf : ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ B)
    (hdist : ∀ ρ ∈ Z, δ ≤ ‖s - ρ‖) :
    ‖logDeriv f s‖ ≤ B + B * (1 / δ) := by
  have hsumZ : ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤ B * (1 / δ) :=
    (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun ρ hρ => by
      rw [norm_div, Complex.norm_natCast, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hδ (hdist ρ hρ)) (Nat.cast_nonneg _)).trans <|
      (Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right hZsum (by positivity))
  linarith [norm_le_norm_sub_add (logDeriv f s) (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ))]

/-- Generic good-heights theorem with arbitrary threshold `t₁` and starting integer `j₀ ≥ 4`
(`t₁ ≤ j₀`), for any zero configuration `ZC` and analytic function `f` with a partial-fraction
bound scaled by `qscale ≥ 1`, a local zero count, and ball-zero membership in `ZC.carrier` for
`|t| ≥ j₀`. Shared by `riemannZeta` (`qscale = 1`), primitive `L(s, χ)` (`qscale = q`), and
`XiPrime` two-line functions (`ξ'/Γℝ`, `hardyW`). -/
theorem good_heights_of_threshold (ZC : ZeroConfig) (f : ℂ → ℂ) (qscale : ℝ) (hq1 : 1 ≤ qscale)
    {t₁ : ℝ} {j₀ : ℕ} (hj₀4 : 4 ≤ j₀) (ht₁j₀ : t₁ ≤ j₀)
    {C : ℝ} (hC : 0 < C)
    (hpf : ∀ t : ℝ, t₁ ≤ |t| → ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ C * Real.log (qscale * (|t| + 3))) ∧
      ∀ s ∈ Metric.closedBall (2 + t * I) (3/2), f s ≠ 0 →
        ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log (qscale * (|t| + 3)))
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (ZC.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (hball_mem : ∀ {t : ℝ} {ρ : ℂ}, (j₀ : ℝ) ≤ |t| →
      ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) → f ρ = 0 → ρ ∈ ZC.carrier) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ j : ℕ, j₀ ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      f s ≠ 0 ∧ ‖logDeriv f s‖ ≤ C' * (Real.log (qscale * ((j : ℝ) + 3))) ^ 2 := by
  classical
  have hLC := Tail.LocalCount.ofWindowCount ZC hA₀ hloc
  refine ⟨2 * C * (48 * A₀ + 3), by positivity, fun j hj => ?_⟩
  have hj4 : (4 : ℝ) ≤ j := by exact_mod_cast hj₀4.trans hj
  have hjj₀ : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
  set Lg : ℝ := Real.log (qscale * ((j : ℝ) + 3)) with hLg
  have hLg1 : 1 ≤ Lg := by
    rw [hLg, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9])
  set Fp : Finset ZC.carrier :=
    ((ZC.finite_window ((j : ℝ) - 3) ((j : ℝ) + 3)).preimage Subtype.val_injective.injOn).toFinset
  set Fm : Finset ZC.carrier :=
    ((ZC.finite_window (-(j : ℝ) - 4) (-(j : ℝ) + 2)).preimage Subtype.val_injective.injOn).toFinset
  set S : Finset ℝ := Fp.image (fun ρ : ZC.carrier => (ρ : ℂ).im)
    ∪ Fm.image (fun ρ : ZC.carrier => -(ρ : ℂ).im)
  have hcountp := sum_mult_six_le_twelve hLC hq1 (a := (j : ℤ) - 3) Fp
    (fun ρ hρ => by have := ((Set.Finite.mem_toFinset _).mp hρ).2; push_cast; constructor <;> linarith [this.1, this.2])
    (by push_cast; rw [abs_of_nonneg (by linarith)]; nlinarith)
  have hcountm := sum_mult_six_le_twelve hLC hq1 (a := -(j : ℤ) - 4) Fm
    (fun ρ hρ => by have := ((Set.Finite.mem_toFinset _).mp hρ).2; push_cast; constructor <;> linarith [this.1, this.2])
    (by push_cast; rw [abs_of_nonpos (by linarith)]; nlinarith)
  have hcard : (S.card : ℝ) ≤ 24 * A₀ * Lg := by
    linarith [card_le_sum_mult ZC Fp, card_le_sum_mult ZC Fm,
      show (S.card : ℝ) ≤ Fp.card + Fm.card by
        exact_mod_cast (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)]
  obtain ⟨R, hR1, hR2, hfar⟩ := exists_far_point S j
  set δ : ℝ := 1 / (2 * ((S.card : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := by rw [hδ]; positivity
  refine ⟨R, hR1, hR2, fun s hs hσ1 hσ2 => ?_⟩
  have hsabs : |s.im| = R := by rcases hs with h | h <;> simp [h, abs_of_nonneg (by linarith : (0:ℝ) ≤ R)]
  have hsj₀ : (j₀ : ℝ) ≤ |s.im| := by linarith
  have hsball : s ∈ Metric.closedBall (2 + s.im * I) (3 / 2) := by
    rw [Metric.mem_closedBall, dist_eq_norm,
      show s - (2 + s.im * I) = ((s.re - 2 : ℝ) : ℂ) by apply Complex.ext <;> simp,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have hordS : ∀ ρ : ℂ, ρ ∈ Metric.closedBall (2 + s.im * I) (22/25 * (91/50)) →
      f ρ = 0 → δ ≤ ‖s - ρ‖ := fun ρ hρ hz => by
    have hρc : ρ ∈ ZC.carrier := hball_mem hsj₀ hρ hz
    have him := abs_le.mp (im_mem_of_mem_closedBall hρ)
    refine le_trans ?_ (abs_im_sub_le_norm_sub s ρ)
    rcases hs with hsR | hsR
    · have hmem : (⟨ρ, hρc⟩ : ZC.carrier) ∈ Fp :=
        (Set.Finite.mem_toFinset _).mpr ⟨hρc, by rw [hsR] at him; nlinarith, by rw [hsR] at him; nlinarith⟩
      simpa [hsR] using hfar _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
    · have hmem : (⟨ρ, hρc⟩ : ZC.carrier) ∈ Fm :=
        (Set.Finite.mem_toFinset _).mpr ⟨hρc, by rw [hsR] at him; nlinarith, by rw [hsR] at him; nlinarith⟩
      rw [hsR, show |(-R) - ρ.im| = |R - (-ρ.im)| by rw [← abs_neg]; ring_nf]
      exact hfar _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩))
  have hζ : f s ≠ 0 := fun hz => by
    have h0 := hordS s (Metric.closedBall_subset_closedBall (by norm_num) hsball) hz; simp at h0; linarith
  refine ⟨hζ, ?_⟩
  obtain ⟨Z, hZ, hZsum, hZpf⟩ := hpf s.im (ht₁j₀.trans hsj₀)
  have hlogt : Real.log (qscale * (|s.im| + 3)) ≤ 2 * Lg := by
    rw [hsabs, hLg, Real.log_mul (by linarith) (by linarith), Real.log_mul (by linarith) (by positivity)]
    linarith [Real.log_nonneg hq1,
      (Real.log_le_log (by linarith : (0 : ℝ) < R + 3) (by nlinarith : R + 3 ≤ ((j : ℝ) + 3) ^ 2)).trans_eq
        (show Real.log (((j : ℝ) + 3) ^ 2) = 2 * Real.log ((j : ℝ) + 3) by rw [Real.log_pow]; norm_num)]
  have hmain := good_heights_pf_bound (B := C * (2 * Lg)) hδpos
    (hZsum.trans (mul_le_mul_of_nonneg_left hlogt hC.le))
    ((hZpf s hsball hζ).trans (mul_le_mul_of_nonneg_left hlogt hC.le))
    (fun ρ hρ => by have h' : ρ ∈ (↑Z : Set ℂ) := hρ; rw [hZ] at h'; exact hordS ρ h'.1 h'.2)
  refine hmain.trans ?_
  rw [hδ, one_div_one_div]
  nlinarith [mul_nonneg (show 0 ≤ 2 * C * Lg by positivity)
    (show 0 ≤ (48 * A₀ + 3) * Lg - (2 * (S.card : ℝ) + 3) by nlinarith)]

/-- Generic good-heights theorem at standard threshold `t₁ = 6, j₀ = 7` (shared by `riemannZeta`
and primitive `L(s, χ)`). -/
theorem good_heights_of (ZC : ZeroConfig) (f : ℂ → ℂ) (qscale : ℝ) (hq1 : 1 ≤ qscale)
    {C : ℝ} (hC : 0 < C)
    (hpf : ∀ t : ℝ, 6 ≤ |t| → ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) | f ρ = 0}) ∧
      ((∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) ≤ C * Real.log (qscale * (|t| + 3))) ∧
      ∀ s ∈ Metric.closedBall (2 + t * I) (3/2), f s ≠ 0 →
        ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
          ≤ C * Real.log (qscale * (|t| + 3)))
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (ZC.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (hball_mem : ∀ {t : ℝ} {ρ : ℂ}, ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) →
      f ρ = 0 → ρ ∈ ZC.carrier) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ j : ℕ, 7 ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      f s ≠ 0 ∧ ‖logDeriv f s‖ ≤ C' * (Real.log (qscale * ((j : ℝ) + 3))) ^ 2 :=
  good_heights_of_threshold ZC f qscale hq1 (by omega) (by norm_num) hC hpf hA₀ hloc
    (fun _ hρ hz => hball_mem hρ hz)

/-- Good heights directly from `TwoLineLandauData` + a local zero count and ball-zero membership. -/
theorem TwoLineLandauData.good_heights_of (D : TwoLineLandauData) (ZC : ZeroConfig)
    {j₀ : ℕ} (hj₀4 : 4 ≤ j₀) (ht₀j₀ : D.t₀ ≤ j₀)
    {A₀ : ℝ} (hA₀ : 1 ≤ A₀)
    (hloc : ∀ t : ℝ, (ZC.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (hball_mem : ∀ {t : ℝ} {ρ : ℂ}, (j₀ : ℝ) ≤ |t| →
      ρ ∈ Metric.closedBall (2 + t * I) (22/25 * (91/50)) → D.f ρ = 0 → ρ ∈ ZC.carrier) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ j : ℕ, j₀ ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      D.f s ≠ 0 ∧ ‖logDeriv D.f s‖ ≤ C' * (Real.log (D.scale * ((j : ℝ) + 3))) ^ 2 := by
  obtain ⟨C, hC, hpf⟩ := D.logDeriv_partial_fraction_of
  exact good_heights_of_threshold ZC D.f D.scale D.hscale hj₀4 ht₀j₀ hC
    (fun t ht => (hpf t ht).2) hA₀ hloc hball_mem

/-- **Good heights**: for every j ≥ 7 there is R ∈ [j, j+1] such that on both horizontal segments
Im s = ±R, 1/2 ≤ Re s ≤ 2, ζ(s) ≠ 0 and ‖ζ'/ζ(s)‖ ≤ C log²(j+3). -/
theorem good_heights_at : ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 7 ≤ j →
    ∃ R : ℝ, (j : ℝ) ≤ R ∧ R ≤ (j : ℝ) + 1 ∧
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ C * (Real.log ((j : ℝ) + 3)) ^ 2 := by
  obtain ⟨C, hC, hpf⟩ := zeta_logDeriv_partial_fraction
  obtain ⟨A₀, hA₀, hloc⟩ := Zeta23.RvM.zetaZeroConfig_local_count
  simpa [one_mul] using good_heights_of zetaZeroConfig riemannZeta 1 le_rfl hC
    (by simpa [one_mul] using hpf) hA₀ hloc
    (fun hρ hz => by rw [zetaZeroConfig_carrier]; exact isNontrivialZero_of_mem_closedBall (by norm_num) hρ hz)

/-- **Good heights**, in the consumed shape: a height function `R_j ∈ [j+7, j+8]` (all `j : ℕ`) with
ζ ≠ 0 and `‖ζ'/ζ‖ ≤ C_g log²(j+10)` on both horizontal lines `im = ±R_j`, `1/2 ≤ re ≤ 2`
(`good_heights_at` re-indexed by `j ↦ j + 7` and a choice function). -/
theorem good_heights : ∃ Cg : ℝ, 0 < Cg ∧ ∃ R : ℕ → ℝ, ∀ j : ℕ,
    (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 ∧
    ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2 := by
  obtain ⟨C, hC, h⟩ := good_heights_at
  choose R hR using fun j : ℕ => h (j + 7) (by omega)
  refine ⟨C, hC, R, fun j => ?_⟩
  obtain ⟨hs1, hs2, hs3⟩ := hR j
  push_cast at hs1 hs2 hs3
  exact ⟨hs1, by linarith, fun s him h1 h2 => by simpa [add_assoc, show (7 : ℝ) + 3 = 10 by norm_num] using hs3 s him h1 h2⟩


end WeilEF
end Zeta23
