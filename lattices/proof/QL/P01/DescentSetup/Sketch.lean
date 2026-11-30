/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.DescentSetup.Calculus
public import QL.P01.DescentSetup.Signs
public import QL.P01.Data.Apps
public import QL.P01.Data.Check.Plain
import QL.Num.Logs.Basic
import QL.P01.DescentSetup.Forms
import QL.P01.DescentSetup.Tables
import Mathlib.Algebra.Order.Chebyshev
import QL.Text.Alg.Ask.Sampling
import QL.P01.Round.Rounding
import QL.P01.Major.Normal
import QL.LinAlg.Positive.Sup
import QL.LinAlg.Positive.NormLe

/-! # Random low-rank approximation modulo `𝒮^{e_*}` (Lemma 22.18) -/

public section

namespace QL.Descent

open Real Matrix NumberField Alg
open scoped MatrixOrder ENNReal

/-! ## The lower bounds for `Θ` (Definition 22.2)

`Small.large` derives the lower bounds `Large` from `Θ ≥ Δ¹⁵²`. -/

/-- The small numbers of Section 22 other than `a₀` are bounded by powers of `Δ`. -/
@[sign] structure Small (N t R nZ : ℕ) (cStar Δ : ℝ) : Prop where
  le_Δ : 32 ≤ Δ
  one_le_N : 1 ≤ N
  one_le_nZ : 1 ≤ nZ
  one_le_R : 1 ≤ R
  N_le : (N : ℝ) ≤ Δ
  le_cStar : (2 : ℝ) ^ (2 * t) ≤ cStar
  cStar_le : cStar ≤ Δ ^ 10
  log_mul_le : log (N * nZ) ≤ Δ ^ 3
  log_R_le : log R ≤ Δ ^ 3

namespace Small

variable {N t R nZ : ℕ} {cStar Θ Δ : ℝ} (h : Small N t R nZ cStar Δ)
include h

@[sign] private theorem cStar_pos : 0 < cStar := h.le_cStar.trans_lt' (by positivity)

private theorem one_le : 1 ≤ Δ := le_trans (by norm_num) h.le_Δ

/-- Powers of two are bounded by powers of `Δ ≥ 32`. -/
private theorem two_pow_le {n : ℕ} (m : ℕ) (le : n ≤ 5 * m := by norm_num) : (2 : ℝ) ^ n ≤ Δ ^ m :=
  calc (2 : ℝ) ^ n ≤ 2 ^ (5 * m) := pow_le_pow_right₀ one_le_two le
    _ = 32 ^ m := by rw [pow_mul]; norm_num
    _ ≤ Δ ^ m := by gcongr; exact h.le_Δ

/-- `2^{2t} ≤ c_* ≤ Δ¹⁰`. -/
private theorem four_pow_le : (2 : ℝ) ^ (2 * t) ≤ Δ ^ 10 := h.le_cStar.trans h.cStar_le

private theorem log_le {c : ℝ} (hc : 0 < c) (le : c ≤ 80) : log (c * N * nZ) ≤ 2 * Δ ^ 3 := by
  have c_le : c ≤ Δ ^ 3 := le.trans (le_trans (by norm_num) (h.two_pow_le (n := 7) 3))
  calc log (c * N * nZ) = log c + log (N * nZ) := by rw [mul_assoc, log_mul hc.ne' (by positivity)]
    _ ≤ Δ ^ 3 + Δ ^ 3 := add_le_add ((log_le_self hc.le).trans c_le) h.log_mul_le
    _ = _ := (two_mul _).symm

theorem Theta0_le : Theta0 N nZ ≤ Δ ^ 4 := by
  have le_Δ := h.le_Δ
  have root_le : √(log (2 * N * nZ)) ≤ Δ ^ 2 := sqrt_le_iff.2 ⟨by positivity,
    calc _ ≤ 2 * Δ ^ 3 := h.log_le two_pos (by norm_num)
      _ ≤ Δ * Δ ^ 3 := by gcongr; linarith
      _ = _ := by ring⟩
  calc Theta0 N nZ ≤ Δ * Δ * Δ ^ 2 := by
        unfold Theta0
        gcongr
        exacts [by linarith, h.N_le]
    _ = _ := by ring

variable (hΘ : Δ ^ 152 ≤ Θ)
include hΘ

private theorem pow_le {n : ℕ} (le : n ≤ 152 := by norm_num) : Δ ^ n ≤ Θ := (pow_le_pow_right₀ h.one_le le).trans hΘ

private theorem pow_le_sqrt {n : ℕ} (le : n ≤ 76 := by norm_num) : Δ ^ n ≤ √Θ :=
  le_sqrt_of_sq_le ((pow_mul ..).ge.trans (h.pow_le hΘ (by omega)))

/-- `Θ^{1/4} ≥ Δ³⁸`. -/
private theorem pow_le_sqrt_sqrt : Δ ^ 38 ≤ √√Θ := le_sqrt_of_sq_le ((pow_mul ..).ge.trans (h.pow_le_sqrt hΘ))

private theorem field : 2 ^ 32 * (N : ℝ) ^ 2 ≤ Θ :=
  calc _ ≤ Δ ^ 7 * Δ ^ 2 := by gcongr; exacts [h.two_pow_le 7, h.N_le]
    _ = Δ ^ 9 := by ring
    _ ≤ Θ := h.pow_le hΘ

private theorem tail : 2 ^ (2 * t) * log (80 * N * nZ) * N * (2 ^ 7 * N) ≤ Θ :=
  calc _ ≤ Δ ^ 10 * (2 * Δ ^ 3) * Δ * (2 ^ 7 * Δ) := by
        have log_nonneg : 0 ≤ log (80 * N * nZ) := by logs [h.one_le_N, h.one_le_nZ]
        gcongr
        exacts [h.four_pow_le, h.log_le (by norm_num) le_rfl, h.N_le, h.N_le]
    _ = 2 ^ 8 * Δ ^ 15 := by ring
    _ ≤ Δ ^ 2 * Δ ^ 15 := by gcongr; exact h.two_pow_le 2
    _ = Δ ^ 17 := by ring
    _ ≤ Θ := h.pow_le hΘ

private theorem chi : 4 * 2 ^ t * Theta0 N nZ ≤ Θ :=
  calc _ ≤ Δ * 2 ^ (2 * t) * Theta0 N nZ := by
        unfold Theta0
        gcongr
        exacts [by linarith [h.le_Δ], one_le_two, by omega]
    _ ≤ Δ * Δ ^ 10 * Δ ^ 4 := by
        have Theta0_nonneg : 0 ≤ Theta0 N nZ := by unfold Theta0; positivity
        gcongr
        exacts [h.four_pow_le, h.Theta0_le]
    _ = Δ ^ 15 := by ring
    _ ≤ Θ := h.pow_le hΘ

private theorem proj : 64 * cStar ≤ Θ :=
  calc _ ≤ Δ ^ 2 * Δ ^ 10 := by gcongr; exacts [le_trans (by norm_num) (h.two_pow_le (n := 6) 2), h.cStar_le]
    _ = Δ ^ 12 := by ring
    _ ≤ Θ := h.pow_le hΘ

private theorem rounds : 100 * logb 2 (4 * Θ * R) ≤ √Θ := by
  have Θ_pos : 0 < Θ := lt_of_lt_of_le (by positivity) hΘ
  have large : 2 ^ 10 ≤ √√Θ := (h.two_pow_le 38).trans (h.pow_le_sqrt_sqrt hΘ)
  have log_Θ : log Θ ≤ 4 * √√Θ := by
    linarith [log_le_self (sqrt_nonneg √Θ), log_sqrt Θ_pos.le, log_sqrt (sqrt_nonneg Θ)]
  have log_R : log R ≤ √√Θ :=
    h.log_R_le.trans ((pow_le_pow_right₀ h.one_le (by norm_num)).trans (h.pow_le_sqrt_sqrt hΘ))
  have log_four : log 4 ≤ √√Θ := (log_le_self (by norm_num)).trans (by linarith)
  have log_le : log (4 * Θ * R) ≤ 6 * √√Θ := by
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) Θ_pos.ne']
    linarith
  calc 100 * logb 2 (4 * Θ * R) ≤ 100 * (6 * √√Θ / (2 / 3)) := by
        unfold logb
        gcongr
        exact le_trans (by norm_num) log_two_gt_d9.le
    _ ≤ 2 ^ 10 * √√Θ := by linarith [sqrt_nonneg √Θ]
    _ ≤ √√Θ * √√Θ := by gcongr
    _ = √Θ := mul_self_sqrt (sqrt_nonneg Θ)

section Signs

variable {n : ℕ} (hn : Δ ^ 38 ≤ n)
omit hΘ
include hn

/-- The first term of the probability in Step 3 of the proof of Lemma 22.18. -/
private theorem values_le : 2 * N * nZ * n * exp (-n / 2 ^ (2 * t + 6)) ≤ 1 / 4 := by
  have n_pos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have le_root : Δ ^ 19 ≤ √n := le_sqrt_of_sq_le ((pow_mul ..).ge.trans hn)
  have log_n : log n ≤ 2 * √n := by linarith [log_le_self (sqrt_nonneg n), log_sqrt n_pos.le]
  have log_mul_le : log (8 * N * nZ) ≤ √n :=
    calc _ ≤ 2 ^ 1 * Δ ^ 3 := (h.log_le (by norm_num) (by norm_num)).trans_eq (by ring)
      _ ≤ Δ ^ 16 * Δ ^ 3 := by gcongr; exact h.two_pow_le 16
      _ ≤ √n := (pow_add ..).ge.trans le_root
  have exponent : 3 * √n ≤ n / 2 ^ (2 * t + 6) := (le_div_iff₀ (by positivity)).2 <|
    calc _ ≤ √n * (2 ^ 8 * 2 ^ (2 * t)) := by rw [pow_add]; nlinarith [show 0 ≤ √n * 2 ^ (2 * t) by positivity]
      _ ≤ √n * (Δ ^ 9 * Δ ^ 10) := by gcongr; exacts [h.two_pow_le 9, h.four_pow_le]
      _ ≤ √n * √n := by gcongr; exact (pow_add ..).ge.trans le_root
      _ = n := mul_self_sqrt n_pos.le
  calc _ ≤ 2 * N * nZ * n * exp (-(log (8 * N * nZ) + log n)) := by gcongr; rw [neg_div]; linarith
    _ = 1 / 4 := by
      rw [exp_neg, exp_add, exp_log (by positivity), exp_log n_pos]
      field_simp
      norm_num

/-- The second term of that probability. -/
private theorem means_le : 4 * N * nZ * exp (-(epsSk cStar ^ 2 * n) / 32) ≤ 1 / 4 := by
  have exponent : 2 * Δ ^ 3 ≤ epsSk cStar ^ 2 * n / 32 := by
    rw [epsSk, div_pow, one_pow, one_div_mul_eq_div, div_div, le_div_iff₀ (by positivity)]
    calc _ = 2 ^ 20 * cStar ^ 2 * Δ ^ 3 := by ring
      _ ≤ Δ ^ 15 * (Δ ^ 10) ^ 2 * Δ ^ 3 := by gcongr; exacts [h.two_pow_le 15, h.cStar_le]
      _ ≤ n := le_of_eq_of_le (by ring) hn
  calc _ ≤ 4 * N * nZ * exp (-log (16 * N * nZ)) := by
        gcongr
        rw [neg_div]
        exact neg_le_neg ((h.log_le (by norm_num) (by norm_num)).trans exponent)
    _ = 1 / 4 := by
      rw [exp_neg, exp_log (by positivity)]
      field_simp
      norm_num

end Signs

/-- The text after Definition 22.2: the lower bounds hold if also `Θ ≥ a₀ ≥ 1`. -/
theorem large {a₀ : ℝ} (pow : IsPow2 Θ) (one_le_a₀ : 1 ≤ a₀) (a₀_le : a₀ ≤ Θ) : Large N t R nZ cStar a₀ Θ where
  pow := pow
  one_le_a₀ := one_le_a₀
  a₀_le := a₀_le
  field := h.field hΘ
  tail := h.tail hΘ
  round := h.Theta0_le.trans (h.pow_le_sqrt hΘ)
  chi := h.chi hΘ
  proj := h.proj hΘ
  rounds := h.rounds hΘ
  signs n hn := by
    have root_eq : √√Θ = Θ ^ (1 / 4 : ℝ) := by rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul pow.pos.le]; norm_num
    have le_n : Δ ^ 38 ≤ n := (h.pow_le_sqrt_sqrt hΘ).trans (root_eq.trans_le hn)
    linarith [h.values_le le_n, h.means_le le_n]

end Small

theorem Large.pos {N t R nZ : ℕ} {cStar a₀ Θ : ℝ} (h : Large N t R nZ cStar a₀ Θ) : 0 < Θ := h.pow.pos

theorem Large.two_pow_le {k t R nZ : ℕ} {cStar a₀ Θ : ℝ} (h : Large (2 ^ k) t R nZ cStar a₀ Θ) : 2 ^ 32 ≤ Θ := by
  logs [h.field]

theorem Large.one_le {k t R nZ : ℕ} {cStar a₀ : ℝ} {Θ : ℚ} (h : Large (2 ^ k) t R nZ cStar a₀ Θ) : 1 ≤ Θ := by
  have : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h.two_pow_le
  exact_mod_cast this

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι']

/-! ## The tests and their probability -/

/-- `f̂_v = ∑ s_l h_{l,v}^{1/2} u_{l,v}`, for the diagonalization of `B` along the list `l` of all indices. -/
@[expose]
noncomputable def hatFun (l : List ι) (B : Matrix ι ι (EN k)) (v : Place (EN k)) (s : Fin l.length → Bool) : ι → ℝ :=
  signedFun (fun j => √(v (diagCoef l B j)) • atPlace v (diagFun l B j)) s

section
omit [DecidableEq ι]

omit [Fintype ι] in
theorem map_meanSq {n : ℕ} (f : Fin n → ι → EN k) (v : Place (EN k)) :
    (meanSq f).map v = (n : ℝ)⁻¹ • ∑ i, sqf (atPlace v (f i)) := by
  ext a a'
  simp [meanSq, Matrix.sum_apply, vecMulVec_apply]

theorem meanSq_nonneg {n : ℕ} (f : Fin n → ι → EN k) : TotLe 0 (meanSq f) := fun v => by
  rw [map_meanSq, Matrix.map_zero _ (map_zero v)]
  exact smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (posSemidef_sqf _).nonneg)

/-- `B_v = ∑ (h_{l,v}^{1/2} u_{l,v})²`. -/
private theorem sum_sqf_diag {l : List ι} {B : Matrix ι ι (EN k)} (lo : TotLe 0 B) (hl : ∀ a, a ∈ l)
    (v : Place (EN k)) :
    ∑ j, sqf (√(v (diagCoef l B j)) • atPlace v (diagFun l B j)) = B.map v := by
  have hB : (B.map v).PosSemidef := by simpa [le_iff] using lo v
  conv_rhs => rw [← sum_diag hB hl]
  ext a a'
  simp [Matrix.sum_apply, vecMulVec_apply, ← mul_assoc, Real.mul_self_sqrt (diagCoef_pos hB _).le]

end

private theorem card_fin_length {l : List ι} (hl : ∀ a, a ∈ l) (hl' : l.Nodup) :
    Fintype.card (Fin l.length) = Fintype.card ι := Fintype.card_congr (hl'.getEquivOfForallMemList l hl)

/-- Step 1: the absolute values of the coordinates of a unit vector add up to at most `(R/τ₀)^{1/2}`. -/
private theorem sum_norm_le {T : Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ) (hT : τ • (1 : Matrix ι ι ℝ) ≤ T) {z : ι → ℂ}
    (hz : hermitianProduct T z = 1) : ∑ a, ‖z a‖ ≤ √(Fintype.card ι / τ) := by
  refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [← hermitianProduct_one (𝕜 := ℝ), Finset.card_univ, div_eq_mul_one_div]
  gcongr
  exact (le_div_iff₀' hτ).2 (by simpa [hz] using hermitianProduct_mono hT z)

/-- A functional with small values at the basis vectors is small at unit vectors. -/
private theorem norm_complexValue_le {T : Matrix ι ι ℝ} {τ ε b : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε) (hb : 0 ≤ b)
    (hT : τ • (1 : Matrix ι ι ℝ) ≤ T) {d : ι → ℝ} (hd : ∀ a, |d a| ≤ ε * √(b * τ) / (3 * Fintype.card ι)) {z : ι → ℂ}
    (hz : hermitianProduct T z = 1) : ‖complexValue d z‖ ≤ ε / 3 * √(b / Fintype.card ι) :=
  calc _ ≤ ∑ a, ε * √(b * τ) / (3 * Fintype.card ι) * ‖z a‖ :=
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun a _ => by
        rw [norm_mul, castVec_apply, norm_algebraMap', Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hd a) (norm_nonneg _)
    _ ≤ ε * √(b * τ) / (3 * Fintype.card ι) * √(Fintype.card ι / τ) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_norm_le hτ hT hz) (by positivity)
    _ = _ := by logs

/-- The second inequality of (22.3), for numbers. -/
private theorem norm_mul_sub_le {y y' w w' : ℂ} {ε b R : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hb : 0 ≤ b) (hR : 1 ≤ R)
    (h : ‖y - w‖ ≤ ε / 3 * √(b / R)) (h' : ‖y' - w'‖ ≤ ε / 3 * √(b / R)) (hw : ‖w‖ ^ 2 ≤ R * b)
    (hw' : ‖w'‖ ^ 2 ≤ R * b) : ‖y * y' - w * w'‖ ≤ ε * b := by
  have roots : √(b / R) * √(R * b) = b := by
    rw [← sqrt_mul (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity), sqrt_mul_self hb]
  have error_le : ε / 3 * √(b / R) ≤ √(R * b) := (mul_le_of_le_one_left (sqrt_nonneg _) (by linarith)).trans
    (sqrt_le_sqrt ((div_le_self hb hR).trans (le_mul_of_one_le_left hb hR)))
  have hw := Real.le_sqrt_of_sq_le hw
  have hw' := Real.le_sqrt_of_sq_le hw'
  calc _ = ‖(y - w) * (y' - w') + (y - w) * w' + (y' - w') * w‖ := by congr 1; ring
    _ ≤ ‖y - w‖ * ‖y' - w'‖ + ‖y - w‖ * ‖w'‖ + ‖y' - w'‖ * ‖w‖ := norm_add₃_le.trans_eq (by simp only [norm_mul])
    _ ≤ ε / 3 * √(b / R) * √(R * b) + ε / 3 * √(b / R) * √(R * b) + ε / 3 * √(b / R) * √(R * b) := by
        gcongr
        exact h'.trans error_le
    _ = ε * b := by rw [mul_assoc, roots]; ring

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ)

/-- The tests in Step 1 of the proof of Lemma 22.18. -/
@[expose] def SketchTest {n : ℕ} (b ρ₀ : ℚ) (B : Matrix ι ι (EN k)) (f : Fin n → ι → EN k) : Prop :=
  AbsLe (C.proj (B - meanSq f)) (((b / 2 ^ 5 : ℚ) : EN k) • C.L.T) ∧ ∀ i, AbsLe (C.lift₀ (f i)) ((ρ₀ : EN k) • C.L'.T)

/-- The lower bounds for `Θ` of Definition 22.2, for the numbers of `C`. -/
abbrev Large (a₀ Θ : ℚ) : Prop := Descent.Large (2 ^ k) C.t (Fintype.card ι) C.nZ C.cStar a₀ Θ

variable {C} {n : ℕ} {a₀ Θ b ρ₀ : ℚ} {B : Matrix ι ι (EN k)}

/-- Proof of Lemma 22.18, the output: functionals that pass the tests are as asserted. The second test gives
`‖f_i‖_P² ≤ ϱ_0² ≤ n b` by (21.3). -/
theorem Valid.isSketch (h : C.Valid) (hρ : ρ₀ ^ 2 ≤ n * b) {f : Fin n → ι → EN k}
    (hf : C.SketchTest b ρ₀ B f) : C.IsSketch b B f := by
  have hρ' : (ρ₀ : ℝ) ^ 2 ≤ n * b := by exact_mod_cast hρ
  have hb : (0 : ℝ) ≤ n * b := (sq_nonneg _).trans hρ'
  refine ⟨fun v => supForm_le hb fun p hp => ?_, fun v => ?_⟩
  · have sq_le (i : Fin n) : ‖complexValue (atPlace v (f i)) p‖ ^ 2 ≤ n * b :=
      (pow_le_pow_left₀ (norm_nonneg _) ((le_supFun (C.L.compact v) _ hp).trans (h.supFun_le (hf.2 i) v)) 2).trans
        hρ'
    rw [map_meanSq, hermitianProduct_smul, map_sum, Finset.sum_apply]
    refine inv_mul_le_of_le_mul₀ n.cast_nonneg hb ?_
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => sq_le i
  · simpa using (absLe_iff_normLe C.L.totPos (h.mem_space.1 (h.proj_mem _))).1 hf.1 v

/-- Proof of Lemma 22.18, Step 3: `ε ≤ 2^{-δ²} ≤ 2^{-t_g-2}`. -/
theorem Valid.epsSk_le (h : C.Valid) : epsSk C.cStar ≤ 1 / 2 ^ Fintype.card υ ^ 2 ∧
    (1 / 2 ^ Fintype.card υ ^ 2 : ℝ) ≤ 1 / 2 ^ (C.t + 2) := by
  have le_cStar : (2 : ℝ) ^ Fintype.card υ ^ 2 ≤ C.cStar := mod_cast h.two_pow_le
  refine ⟨one_div_le_one_div_of_le (by positivity) (le_cStar.trans ?_), by gcongr; exacts [one_le_two, h.t_le]⟩
  exact le_mul_of_one_le_left C.cStar.cast_nonneg (by norm_num)

/-- Proof of Lemma 22.18, Step 1: the values of `f` at the basis vectors are within `ε (b τ₀)^{1/2}/(3R)` of those of
`f̂`. -/
structure Accurate (C : Calculus (EN k) ι ι' υ 𝒜 κ) (b : ℚ) (B : Matrix ι ι (EN k)) (τ₀ : ℝ) (l : List ι)
    (f : (Fin l.length → Bool) → ι → EN k) : Prop where
  b_pos : 0 < b
  nonneg : TotLe 0 B
  le : TotLe B ((b : EN k) • C.L.T)
  τ_pos : 0 < τ₀
  le_T : ∀ v : Place (EN k), τ₀ • (1 : Matrix ι ι ℝ) ≤ C.L.T.map v
  complete : ∀ a, a ∈ l
  nodup : l.Nodup
  close : ∀ s v a, |v (f s a) - hatFun l B v s a| ≤ epsSk C.cStar * √(b * τ₀) / (3 * Fintype.card ι)

private theorem Valid.eps_mem (h : C.Valid) : 0 < epsSk C.cStar ∧ epsSk C.cStar ≤ 1 :=
  ⟨by unfold epsSk; positivity, h.epsSk_le.1.trans (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity))⟩

/-- Proof of Lemma 22.18, Step 3, the end: `3 c_* ε b ≤ 2⁻⁵ b`. -/
private theorem Valid.cStar_mul_le (h : C.Valid) {b : ℝ} (hb : 0 ≤ b) :
    C.cStar * (3 * epsSk C.cStar * b) ≤ b / 2 ^ 5 :=
  calc _ = 3 / 2 ^ 7 * b := by unfold epsSk; field_simp
    _ ≤ _ := by linarith

namespace Accurate

variable {τ₀ : ℝ} {l : List ι} {f : (Fin l.length → Bool) → ι → EN k} (h : C.Valid) (hf : C.Accurate b B τ₀ l f)
  {v : Place (EN k)} {z z' : ι → ℂ}

omit [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι'] in
include hf in
private theorem sum_le (v : Place (EN k)) :
    ∑ j, sqf (√(v (diagCoef l B j)) • atPlace v (diagFun l B j)) ≤ (b : ℝ) • C.L.T.map v :=
  (sum_sqf_diag hf.nonneg hf.complete v).trans_le (totLe_smul_iff.1 hf.le v)

include h hf

/-- Proof of Lemma 22.18, Step 1: the first inequality of (22.3). -/
private theorem norm_sub_le (hz : hermitianProduct (C.L.T.map v) z = 1) (s) :
    ‖complexValue (atPlace v (f s)) z - complexValue (hatFun l B v s) z‖ ≤
      epsSk C.cStar / 3 * √(b / Fintype.card ι) := by
  rw [← Pi.sub_apply, ← map_sub]
  exact Descent.norm_complexValue_le hf.τ_pos h.eps_mem.1.le (mod_cast hf.b_pos.le) (hf.le_T v) (hf.close s v) hz

/-- Proof of Lemma 22.18, Step 1: the second inequality of (22.3). -/
private theorem norm_mul_le (hz : hermitianProduct (C.L.T.map v) z = 1)
    (hz' : hermitianProduct (C.L.T.map v) z' = 1) (s) :
    ‖complexValue (atPlace v (f s)) z * complexValue (atPlace v (f s)) z' -
      complexValue (hatFun l B v s) z * complexValue (hatFun l B v s) z'‖ ≤ epsSk C.cStar * b := by
  obtain ⟨ε_pos, ε_le⟩ := h.eps_mem
  have sq_le {y} (hy : hermitianProduct (C.L.T.map v) y = 1) :
      ‖complexValue (hatFun l B v s) y‖ ^ 2 ≤ Fintype.card ι * b := by
    simpa only [hatFun, card_fin_length hf.complete hf.nodup, hy, mul_one] using normSq_signedFun_le (hf.sum_le v) y s
  exact norm_mul_sub_le ε_pos.le ε_le (mod_cast hf.b_pos.le) (mod_cast one_le_two.trans h.two_le_card)
    (hf.norm_sub_le h hz s) (hf.norm_sub_le h hz' s) (sq_le hz) (sq_le hz')

/-- The same, averaged over `i`. -/
private theorem norm_mean_le (hz : hermitianProduct (C.L.T.map v) z = 1) (hz' : hermitianProduct (C.L.T.map v) z' = 1)
    (s : Fin n → Fin l.length → Bool) :
    ‖complexBilin ((n : ℝ)⁻¹ • ∑ i, (sqf (atPlace v (f (s i))) - sqf (hatFun l B v (s i)))) z z'‖ ≤
      epsSk C.cStar * b := by
  have b_pos : (0 : ℝ) < b := mod_cast hf.b_pos
  have ε_pos := h.eps_mem.1
  rw [map_smul, map_sum, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, Finset.sum_apply, norm_smul, norm_inv,
    Real.norm_natCast]
  refine inv_mul_le_of_le_mul₀ n.cast_nonneg (by positivity) ((norm_sum_le _ _).trans ?_)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hf.norm_mul_le h hz hz' (s i)

/-- Step 3: `|(B - A)(z, z')| ≤ 3 ε b` if the mean of the `f̂_i²` is within `√2 ε b` of `B` at `(z, z')`. -/
private theorem norm_complexBilin_le (hz : hermitianProduct (C.L.T.map v) z = 1)
    (hz' : hermitianProduct (C.L.T.map v) z' = 1) {s : Fin n → Fin l.length → Bool}
    (mean : ‖complexBilin ((n : ℝ)⁻¹ • ∑ i, sqf (hatFun l B v (s i)) - B.map v) z z'‖ ≤
      √2 * epsSk C.cStar * b) : ‖complexBilin ((B - meanSq fun i => f (s i)).map v) z z'‖ ≤ 3 * epsSk C.cStar * b := by
  have split : (B - meanSq fun i => f (s i)).map v = (-1 : ℝ) • (((n : ℝ)⁻¹ • ∑ i, sqf (hatFun l B v (s i)) - B.map v) +
      (n : ℝ)⁻¹ • ∑ i, (sqf (atPlace v (f (s i))) - sqf (hatFun l B v (s i)))) := by
    rw [Matrix.map_sub _ (map_sub v), map_meanSq, Finset.sum_sub_distrib]
    module
  rw [split, map_smul, map_add, Pi.smul_apply, Pi.smul_apply, Pi.add_apply, Pi.add_apply, norm_smul]
  calc _ ≤ 1 * (√2 * epsSk C.cStar * b + epsSk C.cStar * b) := by
        gcongr
        exacts [by simp, (norm_add_le _ _).trans (add_le_add mean (hf.norm_mean_le h hz hz' s))]
    _ = (√2 + 1) * epsSk C.cStar * b := by ring
    _ ≤ _ := by
        gcongr
        exacts [mod_cast hf.b_pos.le, h.eps_mem.1.le, by linarith [sqrt_two_lt_three_halves]]

/-- Step 3: `|f_i(z)| ≤ 2^{-t-1} (n b)^{1/2}` if `|f̂_i(z)|² ≤ 2^{-2t-4} n b`. -/
private theorem norm_complexValue_le (hn : 0 < n) (hz : hermitianProduct (C.L.T.map v) z = 1) {s}
    (small : ‖complexValue (hatFun l B v s) z‖ ^ 2 ≤ n * b / 2 ^ (2 * C.t + 4)) :
    ‖complexValue (atPlace v (f s)) z‖ ≤ √(n * b) / 2 ^ (C.t + 1) := by
  have b_pos : (0 : ℝ) < b := mod_cast hf.b_pos
  have ε_le : epsSk C.cStar / 3 ≤ 1 / 2 ^ (C.t + 2) := by linarith [h.eps_mem.1, h.epsSk_le.1, h.epsSk_le.2]
  have b_le : (b : ℝ) / Fintype.card ι ≤ n * b :=
    (div_le_self b_pos.le (mod_cast one_le_two.trans h.two_le_card)).trans
      (le_mul_of_one_le_left b_pos.le (mod_cast hn))
  have hat_le : ‖complexValue (hatFun l B v s) z‖ ≤ √(n * b) / 2 ^ (C.t + 2) := le_of_sq_le_sq
    (small.trans_eq (by rw [div_pow, sq_sqrt (by positivity), ← pow_mul, add_mul, mul_comm C.t])) (by positivity)
  calc _ ≤ ‖complexValue (atPlace v (f s)) z - complexValue (hatFun l B v s) z‖ +
        ‖complexValue (hatFun l B v s) z‖ := norm_le_norm_sub_add ..
    _ ≤ epsSk C.cStar / 3 * √(b / Fintype.card ι) + √(n * b) / 2 ^ (C.t + 2) :=
        add_le_add (hf.norm_sub_le h hz s) hat_le
    _ ≤ 1 / 2 ^ (C.t + 2) * √(n * b) + √(n * b) / 2 ^ (C.t + 2) := by gcongr
    _ = _ := by field

/-- Proof of Lemma 22.18, Step 3: the functionals `f_i` fail the tests with probability at most `1/2`. -/
theorem pr_not_sketchTest (hΘ : C.Large a₀ Θ) (hn : (Θ : ℝ) ^ (1 / 4 : ℝ) ≤ n) (h0 : 0 < ρ₀) (hρ : n * b / 4 < ρ₀ ^ 2) :
    (PMF.uniformOfFintype (Fin n → Fin l.length → Bool)).prob {s | ¬C.SketchTest b ρ₀ B fun i => f (s i)} ≤ 1 / 2 := by
  have b_pos : (0 : ℝ) < b := mod_cast hf.b_pos
  have n_pos : 0 < n := mod_cast (Real.rpow_pos_of_pos hΘ.pos _).trans_le hn
  obtain ⟨ε_pos, ε_le⟩ := h.eps_mem
  obtain ⟨Z, hZ, net⟩ := h.net.exists_points
  choose Z₂ card₂ unit₂ low using h.low
  have unit (v) (z) (hz : z ∈ Z v) := C.L.unit v z ((hZ v).1 hz)
  have bad := pr_signedFun_bad b_pos hf.sum_le ε_pos (ε_le.trans (by norm_num)) n_pos (fun v => mod_cast (hZ v).2)
    card₂ unit unit₂ (n * b / 2 ^ (2 * C.t + 4))
  have exponent : -(n * b / 2 ^ (2 * C.t + 4) : ℝ) / (4 * b) = -n / 2 ^ (2 * C.t + 6) := by field
  rw [exponent] at bad
  refine le_trans (le_trans (PMF.pr_mono _ fun s => mt fun ⟨small, mean⟩ => ⟨?_, fun i => ?_⟩) bad)
    (by simpa [card_place] using hΘ.signs n hn)
  · refine (absLe_iff_normLe C.L.totPos (h.mem_space.1 (h.proj_mem _))).2 fun v => ?_
    have symm := (hf.nonneg.isSymm_of_nonneg v).sub ((meanSq_nonneg fun i => f (s i)).isSymm_of_nonneg v)
    refine (low v _ (h.mem_space.2 symm) (3 * epsSk C.cStar * b) (by positivity) fun z hz =>
      hf.norm_complexBilin_le h (unit₂ v z hz).1 (unit₂ v z hz).2
      (sum_sqf_diag hf.nonneg hf.complete v ▸ mean v z hz)).mono ?_
    simpa using h.cStar_mul_le b_pos.le
  · have half_le : √(n * b) / 2 ^ (C.t + 1) * 2 ^ C.t ≤ ρ₀ :=
      calc _ = √(n * b) / 2 := by field
        _ ≤ ρ₀ := le_of_sq_le_sq (by rw [div_pow, sq_sqrt (by positivity)]; norm_num; exact_mod_cast hρ.le)
            (mod_cast h0.le)
    exact net _ ρ₀ _ (by positivity) half_le fun v z hz => hf.norm_complexValue_le h n_pos (unit v z hz)
      (small v i z hz)

end Accurate

omit [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι'] in
/-- Proof of Lemma 22.18, for the bit length: `f̂_v(e_a)² ≤ R b T_v(e_a, e_a)`. -/
theorem hatFun_sq_le (lo : TotLe 0 B) (hi : TotLe B ((b : EN k) • C.L.T)) {l : List ι} (hl : ∀ a, a ∈ l)
    (hl' : l.Nodup) (v : Place (EN k)) (s : Fin l.length → Bool) (a : ι) :
    hatFun l B v s a ^ 2 ≤ Fintype.card ι * b * v (C.L.T a a) := by
  have := normSq_signedFun_le ((sum_sqf_diag lo hl v).trans_le (totLe_smul_iff.1 hi v)) (Pi.single a 1) s
  simpa [hatFun, card_fin_length hl hl', complexValue_apply, hermitianProduct_apply, sesq_apply, castVec_single,
    mul_assoc] using this

variable (C b) in
/-- The number `ℓ` for the `τ_0` of Lemma C.4 (b). -/
noncomputable abbrev precOf : ℕ := C.prec b (tau0 C.L.T)

omit [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] in
/-- PAPER. Proof of Lemma 22.18, Step 1: `ℓ ≥ 0` is the least integer with `2^{1-ℓ} N ≤ ε (b τ_0)^{1/2}/(3R)`. -/
theorem prec_le_iff_of_pos {τ₀ : ℚ} (hc : 0 < C.cStar) (hR : 0 < Fintype.card ι) (hb : 0 < b) (hτ : 0 < τ₀) {l : ℕ} :
    C.prec b τ₀ ≤ l ↔ (2 * 2 ^ k / 2 ^ l : ℝ) ≤ epsSk C.cStar * √(b * τ₀) / (3 * Fintype.card ι) := by
  have pos : (0 : ℝ) < b * τ₀ := mod_cast mul_pos hb hτ
  set x : ℝ := 6 * 2 ^ k * Fintype.card ι * (2 ^ 7 * C.cStar) with hx
  calc C.prec b τ₀ ≤ l ↔ x ^ 2 / (b * τ₀) ≤ 4 ^ l := by
        rw [prec, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le, hx]
        norm_cast
    _ ↔ x ^ 2 ≤ (2 ^ l * √(b * τ₀)) ^ 2 := by
        rw [div_le_iff₀ pos, mul_pow (2 ^ l), sq_sqrt pos.le, pow_right_comm]
        norm_num
    _ ↔ x ≤ 2 ^ l * √(b * τ₀) := sq_le_sq₀ (by positivity) (by positivity)
    _ ↔ _ := by
        rw [epsSk, one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (√_), hx]
        exact iff_of_eq (congrArg (· ≤ _) (by ring))

theorem prec_le_iff (h : C.Valid) (hb : 0 < b) {l : ℕ} : C.precOf b ≤ l ↔
    (2 * 2 ^ k / 2 ^ l : ℝ) ≤ epsSk C.cStar * √(b * tau0 C.L.T) / (3 * Fintype.card ι) :=
  prec_le_iff_of_pos h.one_le_cStar (two_pos.trans_le h.two_le_card) hb (tau0_pos C.L.T)

end Calculus

/-! ## The algorithm -/

/-- PAPER. Proof of Lemma 22.18, Step 1: `ϱ_0` is the power of two with `n b/4 < ϱ_0² ≤ n b`. -/
theorem isPow2_sketchBound {n : ℕ} {b : ℚ} (h : 0 < n * b) :
    IsPow2 (sketchBound n b) ∧ n * b / 4 < sketchBound n b ^ 2 ∧ sketchBound n b ^ 2 ≤ n * b := by
  have sq_eq : sketchBound n b ^ 2 = (4 : ℕ) ^ Int.log 4 (n * b) := by
    rw [sketchBound, sq, ← mul_zpow]
    norm_num
  have lt := Int.lt_zpow_succ_log_self (b := 4) (by norm_num) (n * b)
  rw [zpow_add_one₀ (by norm_num), ← sq_eq] at lt
  exact ⟨⟨_, by rw [sketchBound, Rat.cast_zpow, Rat.cast_ofNat]⟩, (div_lt_iff₀ four_pos).2 lt,
    sq_eq ▸ Int.zpow_log_le_self (by norm_num) h⟩

theorem sketchBound_spec {n : ℕ} {b : ℚ} (h : 0 < n * b) :
    0 < sketchBound n b ∧ n * b / 4 < sketchBound n b ^ 2 ∧ sketchBound n b ^ 2 ≤ n * b :=
  (isPow2_sketchBound h).imp_left fun pow => Rat.cast_pos.1 pow.pos

variable [Enumeration ι] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

theorem near_numSk {Θ : ℚ} (h : 1 ≤ Θ) : Near (numSk Θ) ((Θ : ℝ) ^ (1 / 4 : ℝ)) := by
  have root : ratRoot 4 Θ = (Θ : ℝ) ^ (1 / 4 : ℝ) := by rw [ratRoot_eq 4 (one_pos.trans_le h), Nat.cast_ofNat]
  exact root ▸ simNat_spec (root ▸ Real.one_le_rpow (mod_cast h) (by norm_num))

omit [DecidableEq ι] [Pow2Rule] [Pow2Rule.Sound] in
theorem abs_sketchFun_sub_le {B : Matrix ι ι (EN k)} (ℓ : ℕ) (s : Fin (Enumeration.list : List ι).length → Bool)
    (v : Place (EN k)) (a : ι) :
    |v (sketchFun ℓ (diagPairs B) s a) - hatFun Enumeration.list B v s a| ≤ 2 * 2 ^ k / 2 ^ ℓ := by
  have e : hatFun Enumeration.list B v s a =
      (2 ^ ℓ)⁻¹ * ∑ l, sgn (s l) * (2 ^ ℓ * (√(v (diagPairs B l).1) * v ((diagPairs B l).2 a))) := by
    simp only [hatFun, signedFun, diagPairs, Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul,
      atPlace_apply]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [e, sketchFun, rounded, map_mul, map_inv₀, map_pow, map_ofNat, ← mul_sub, abs_mul, abs_of_pos (by positivity),
    inv_mul_eq_div, abs_sub_comm]
  gcongr
  exact abs_sub_round_approx_le (abs_coord_sub_le_half ℓ (diagPairs B) s a) v

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ) (n : ℕ) (b : ℚ) (B : Matrix ι ι (EN k))
  [Enc ι] [Enumeration ι'] [Enc ι']

omit [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [Pow2Rule] [Pow2Rule.Sound] in
/-- Proof of Lemma 22.18: there are no calls to the oracles; only random bits are drawn. -/
theorem sketch_asks : Asks ⊤ (C.sketch n b B) (· = .inr (n * (Enumeration.list : List ι).length)) :=
  .step_bind <| (plain_tauText _).asks_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    .retry <| .bind (asks_coins (by rfl)) fun _ _ => .step_bind <| .step_bind <| .step_bind <| .step_bind <|
      (Test.plain_absLe₁ ..).asks_bind <| (Test.plain_absLe ..).asks_bind .step

variable {C n b B} {a₀ Θ : ℚ}

/-- What bounds the bit length of the `f_i` independently of `B` (Lemma 22.18, last sentence). -/
@[expose]
def Short (C : Calculus (EN k) ι ι' υ 𝒜 κ) (b : ℚ) (f : ι → EN k) : Prop := ∀ a, IsIntegral ℤ (2 ^ C.precOf b * f a) ∧
  ∀ v : Place (EN k), |v (f a)| ≤ √(Fintype.card ι * b * v (C.L.T a a)) + 2 * 2 ^ k

omit [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [Enc ι] [Enc ι'] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] in
/-- C.4 (a) decides the tests, as the forms are symmetric. -/
theorem sketchTest_iff {ρ₀ : ℚ} {f : Fin n → ι → EN k} (symm : (C.proj (B - meanSq f)).IsSymm)
    (symm' : ∀ u, (C.lift₀ u).IsSymm) :
    Test.AbsPasses (C.proj (B - meanSq f)) (((b / 2 ^ 5 : ℚ) : EN k) • C.L.T) ∧
      (∀ i, Test.AbsPasses (C.lift₀ (f i)) ((ρ₀ : EN k) • C.L'.T)) ↔ C.SketchTest b ρ₀ B f :=
  and_congr (Test.absPasses_iff symm (C.L.totPos.isSymm.smul _))
    (forall_congr' fun _ => Test.absPasses_iff (symm' _) (C.L'.totPos.isSymm.smul _))

omit [Pow2Rule] [Pow2Rule.Sound] in
/-- Proof of Lemma 22.18: the output, in every execution. -/
theorem Valid.sketch_sure (h : C.Valid) (hn : 0 < n) (hb : 0 < b) (lo : TotLe 0 B) (hi : TotLe B ((b : EN k) • C.L.T)) :
    Sure ⊤ (C.sketch n b B) fun o =>
      (C.IsSketch b B o.1 ∧ o.2 = (meanSq o.1, C.proj (B - meanSq o.1))) ∧ ∀ i, C.Short b (o.1 i) := by
  refine .step_bind <| (plain_tauText _).sure_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <|
    .step_bind <| .retry fun f ⟨s, _, e⟩ => ?_
  simp only [bind_eq, out_bind, out_step, (Test.plain_absLe₁ ..).out, (Test.plain_absLe ..).out, exists_eq_left,
    Bool.and_eq_true] at e
  split_ifs at e with ht
  simp only [decide_eq_true_eq, sketchTest_iff (h.mem_space.1 (h.proj_mem _)) h.net.symm] at ht
  obtain rfl := Option.some.inj e
  have hs := sketchBound_spec (n := n) (b := b) (by positivity)
  refine ⟨⟨h.isSketch hs.2.2 ht, rfl⟩, fun i a => ⟨?_, fun v => ?_⟩⟩ <;> dsimp only
  · rw [rounded, mul_inv_cancel_left₀ (by simp)]
    exact isIntegral_iff_coord.2 fun j => ⟨_, by rw [coord_ofCoord]⟩
  · set signs := fun j => s (finProdFinEquiv (i, j))
    have error := (abs_sketchFun_sub_le (B := B) (C.precOf b) signs v a).trans (show _ ≤ 2 * 2 ^ k by logs)
    have size := Real.abs_le_sqrt (hatFun_sq_le lo hi Enumeration.complete Enumeration.nodup v signs a)
    exact sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub ..).trans error) |>.trans (add_le_add_left size _)

variable (h : C.Valid) (hΘ : C.Large a₀ Θ) (hb : 0 < b) (lo : TotLe 0 B) (hi : TotLe B ((b : EN k) • C.L.T))
  (hn : (Θ : ℝ) ^ (1 / 4 : ℝ) ≤ n)
include h hΘ hb lo hi hn

omit [Pow2Rule] [Pow2Rule.Sound] in
/-- Proof of Lemma 22.18: an iteration fails with probability at most `1/2`. -/
theorem Valid.sketchTry_prob :
    let m := digits (C.precOf b) (diagPairs B)
    let g := terms (C.precOf b) (diagPairs B) (basisTable k m) fun l => rootRow m (diagPairs B l).1
    (C.sketchTry n b B (basisTable k m) g (C.precOf b) (sketchBound n b)).prob gauss (· = none) ≤ 2⁻¹ := by
  intro m g
  have h0 : 0 < n := by exact_mod_cast (Real.rpow_pos_of_pos hΘ.pos _).trans_le hn
  have hs := sketchBound_spec (n := n) (b := b) (by positivity)
  have accurate : C.Accurate b B (tau0 C.L.T) Enumeration.list (sketchFun (C.precOf b) (diagPairs B)) :=
    ⟨hb, lo, hi, mod_cast tau0_pos C.L.T, tau0_le C.L.totPos, Enumeration.complete, Enumeration.nodup,
      fun s v a => (abs_sketchFun_sub_le _ s v a).trans ((prec_le_iff h hb).1 le_rfl)⟩
  have k := accurate.pr_not_sketchTest h hΘ hn hs.1 hs.2.1
  rw [← PMF.map_uniform_equiv ((finProdFinEquiv.symm.arrowCongr (.refl Bool)).trans (.curry ..)), PMF.pr_map] at k
  refine (wp_coins_le (p := 0) (τ := 0) (x := 1) (y := 0) k
    (fun y _ => ?_) fun y hy => ?_).trans (by simp [ENNReal.ofReal_inv_of_pos])
  all_goals simp only [bind_eq, wp_bind, wp_step, (Test.plain_absLe₁ ..).wp, (Test.plain_absLe ..).wp]
  · split_ifs <;> simp
  have hy' := (sketchTest_iff (f := fun i => sketchFun (C.precOf b) (diagPairs B) fun j => y (finProdFinEquiv (i, j)))
    (h.mem_space.1 (h.proj_mem _)) h.net.symm).2 (not_not.1 hy)
  simp only [sketchFun] at hy'
  simp only [m, g, hy'.1, hy'.2, implies_true, decide_true, Bool.and_self, ite_true]
  simp

omit [Pow2Rule] [Pow2Rule.Sound] in
/-- Proof of Lemma 22.18: the expected number of iterations is at most two (`p = 0`, `τ = 1`). -/
theorem Valid.sketch_wp (p : SamplingAndCoins.Query → ℝ≥0∞) (τ : ℝ≥0∞) :
    (C.sketch n b B).wp (gauss.fn p) τ 0 ≤ 2 * (τ + p (.inr (n * (Enumeration.list : List ι).length))) := by
  refine ((plain_tauText C.L.T).wp ..).trans_le ?_
  rw [add_comm]
  refine (Spends.retry (ans := ⊤) (P := ⊤) ((Spends.of_cost ?_).imp fun o _ => by cases o <;> trivial)
    (h.sketchTry_prob hΘ hb lo hi hn)).cost
  simp [sketchTry, wp_coins, Laws.fn, (Test.plain_absLe₁ ..).wp, (Test.plain_absLe ..).wp]

end Calculus

end QL.Descent
