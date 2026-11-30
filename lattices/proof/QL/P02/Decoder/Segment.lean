/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Lwe.Score
import QL.Prob.Measure.Kernel
import QL.Num.Special.Exp
import QL.Analysis.Matrix.OpNorm
import QL.P02.Cut.Filtration
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Inequalities
import QL.Prob.Measure.Interval
import QL.LinAlg.Euclid.Norm

/-! # Paper 2, Section 21.1: segments of parameter triples

The numbers `χ₀` and `h` are those of Convention 21.1 up to a rounding error `η` (Appendix B.2); `η = 0` is the printed
case. -/

public section

namespace QL.P02

open Euclid Real Submodule MeasureTheory Matrix

variable {n k m q p : ℕ} [NeZero q]

attribute [sign] Conv

/-- PAPER. P02 Convention 21.1: the printed numbers are the case `η = 0`. -/
theorem Conv.exact {α δ ε : ℝ} (hm : 1 ≤ m) (hn : 16 ≤ n) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hε : 0 < ε) (hε' : ε ≤ epsMax n m δ α) : Conv n m α δ ε 0 (α / √2) (lenH m δ α) :=
  ⟨hm, hn, hα, hα', hδ, hδ', hε, hε', le_rfl, hε.le, le_rfl, by simp, by simp, by simp⟩

variable {α δ ε η χ₀ h : ℝ}

/-- PAPER. P02 Section 21: the logarithms of two numbers in `(0, 1]` differ by at least as much as the numbers. -/
theorem abs_sub_le_abs_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ 1) (hb' : b ≤ 1) :
    |a - b| ≤ |log a - log b| := by
  wlog le : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (log a)]
    exact this hb ha hb' ha' (le_of_not_ge le)
  have log_le : log a - log b ≤ (a - b) / b := by logs [log_le_sub_one_of_pos (div_pos ha hb)]
  have div_le : (a - b) / b ≤ a - b := by
    rw [div_le_iff₀ hb]
    nlinarith
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith

section
variable (hm : 1 ≤ m) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
include hm hα hα' hδ hδ'

theorem two_le_alphaUp : 2 ≤ alphaUp m δ α := by logs [alphaUp, 1 ≤ log (4 * m / (δ * α))]

/-- There is room for rounding in `h ≥ 1`. -/
theorem le_lenH : 1.01 ≤ lenH m δ α := by logs [lenH, two_le_alphaUp hm hα hα' hδ hδ']

end

/-- PAPER. P02 Convention 21.1: `h ≥ 1`. -/
theorem one_le_lenH (hm : 1 ≤ m) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) : 1 ≤ lenH m δ α :=
  (le_lenH hm hα hα' hδ hδ').trans' (by norm_num)

/-- PAPER. P02 Section 21: for `ς ≥ α⁺` the acceptance probability is within `δ/1000` of that for uniform samples. -/
theorem abs_aT_sub_aTop_le_div {q : ℕ} [NeZero q] (hm : 1 ≤ m) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (T : Test k m q p) {ς : ℝ} (hς : alphaUp m δ α ≤ ς) :
    |aT T ς - aTop T| ≤ δ / 1000 := by
  have up := two_le_alphaUp hm hα hα' hδ hδ'
  have four_le : 4 ≤ 4 * m / (δ * α) := by logs
  have sq_le : 4 * log (4 * m / (δ * α)) ≤ ς ^ 2 := by logs [alphaUp, 1 ≤ log (4 * m / (δ * α))]
  calc |aT T ς - aTop T| ≤ 1.01 * m * exp (-π * ς ^ 2) := abs_aT_sub_aTop_le T (by linarith)
    _ ≤ 1.01 * m * (4 * m / (δ * α)) ^ (-4 * π) := by logs
    _ ≤ δ / 1000 := by logs

/-- The margin in (21.1) (proof of Proposition B.2). -/
theorem varpi_lt (hδ : 0 < δ) : varpi δ < 0.999 * δ / 2 := by unfold varpi; linarith

/-- PAPER. P02 (21.1). -/
theorem sensitive {q : ℕ} [NeZero q] (hm : 1 ≤ m) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (T : Test k m q p) (hT : IsDist T α δ) :
    (∀ ς ≥ alphaUp m δ α, 0.999 * δ / 2 ≤ |log (F0 T α) - log (F0 T ς)|) ∧
      0.999 * δ / 2 ≤ |log (F0 T α) - log ((1 + aTop T) / 2)| ∧ varpi δ ≤ 0.999 * δ / 2 := by
  have dist : δ ≤ |aT T α - aTop T| := hT
  have apart {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (far : 0.999 * δ ≤ |aT T α - a|) :
      0.999 * δ / 2 ≤ |log (F0 T α) - log ((1 + a) / 2)| := by
    have mem := F0_mem T α
    refine le_trans ?_ (abs_sub_le_abs_log_sub (by linarith [mem.1]) (by linarith [ha.1]) mem.2 (by linarith [ha.2]))
    rw [F0, ← sub_div, add_sub_add_left_eq_sub, abs_div, abs_two]
    linarith
  refine ⟨fun ς hς => apart ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩ ?_,
    apart ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩ (by linarith), (varpi_lt hδ).le⟩
  linarith [abs_sub_le (aT T α) (aT T ς) (aTop T), abs_aT_sub_aTop_le_div hm hα hα' hδ hδ' T hς]

namespace Conv

variable (hc : Conv n m α δ ε η χ₀ h)
include hc

@[sign] theorem n_real : (16 : ℝ) ≤ n := mod_cast hc.n_ge

@[sign] theorem m_real : (1 : ℝ) ≤ m := mod_cast hc.m_pos

@[sign] theorem two_le_alphaUp : 2 ≤ alphaUp m δ α := P02.two_le_alphaUp hc.m_pos hc.α_pos hc.α_lt hc.δ_pos hc.δ_le

theorem one_le_lenH : 1 ≤ lenH m δ α := P02.one_le_lenH hc.m_pos hc.α_pos hc.α_lt hc.δ_pos hc.δ_le

@[sign] theorem χ_pos : 0 < χ₀ :=
  pos_of_mul_pos_right ((div_pos hc.α_pos (by positivity)).trans_le hc.le_χ) (by linarith [hc.η_nonneg])

@[sign] theorem varpi_pos : 0 < varpi δ := mul_pos (by norm_num) hc.δ_pos

theorem varpi_le_one : varpi δ ≤ 1 := (mul_le_of_le_one_left hc.δ_pos.le (by norm_num)).trans hc.δ_le

theorem eps_mul_lenH_le : ε * (2 * 10 ^ 5 * n ^ 3 * m * lenH m δ α) ≤ varpi δ :=
  (le_div_iff₀ (by positivity [hc.n_real, hc.m_real, hc.one_le_lenH])).1 hc.ε_le

theorem eps_mul_le : ε * (2 * 10 ^ 5 * n ^ 3 * m) ≤ varpi δ := by logs [hc.eps_mul_lenH_le, hc.one_le_lenH]

theorem lenH_le_inv : lenH m δ α ≤ ε⁻¹ := by logs [hc.eps_mul_lenH_le, hc.varpi_le_one, hc.one_le_lenH]

theorem eps'_mul_le : ((1 + ε) ^ n - 1) * (10 ^ 5 * n ^ 2 * m * lenH m δ α) ≤ varpi δ := by
  have small : n * ε ≤ 1 := by logs [hc.eps_mul_le, hc.varpi_le_one]
  have one_le := hc.one_le_lenH
  grw [one_add_pow_sub_one_le hc.ε_pos.le small]
  logs [hc.eps_mul_lenH_le]

omit hc in
/-- PAPER. P02 Convention 21.1: the bound for `ε'`. -/
theorem eps'_le (hc : Conv n m α δ ε η χ₀ h) :
    (1 + ε) ^ n - 1 ≤ varpi δ / (10 ^ 5 * n ^ 2 * m * lenH m δ α) :=
  (le_div_iff₀ (by positivity [hc.n_real, hc.m_real, hc.one_le_lenH])).2 hc.eps'_mul_le

theorem eps_le_eps' : ε ≤ (1 + ε) ^ n - 1 := by
  nlinarith [one_add_mul_le_pow (a := ε) (by linarith [hc.ε_pos]) n, hc.ε_pos, hc.n_real]

theorem eps'_pos : 0 < (1 + ε) ^ n - 1 := hc.ε_pos.trans_le hc.eps_le_eps'

theorem eps'_mul_sq_le : m * ((1 + ε) ^ n - 1) * (10 ^ 5 * n ^ 2) ≤ varpi δ := by
  logs [hc.eps'_pos, hc.one_le_lenH, hc.eps'_mul_le]

theorem mul_eps'_le : 10 ^ 5 * (m * ((1 + ε) ^ n - 1)) ≤ varpi δ := by logs [hc.eps'_pos, hc.eps'_mul_sq_le]

theorem eps'_le_small : (1 + ε) ^ n - 1 ≤ 1 / 10 ^ 5 := by logs [hc.mul_eps'_le, hc.varpi_le_one, hc.eps'_pos]

theorem eps_le_small : ε ≤ 1 / 10 ^ 5 := hc.eps_le_eps'.trans hc.eps'_le_small

theorem η_le_small : η ≤ 1 / 10 ^ 5 := hc.η_le.trans hc.eps_le_small

@[sign] theorem one_le_h : 1 ≤ h := by
  linarith [hc.le_h, hc.η_le_small, le_lenH hc.m_pos hc.α_pos hc.α_lt hc.δ_pos hc.δ_le]

@[sign] theorem h_pos : 0 < h := one_pos.trans_le hc.one_le_h

theorem theta0_pos : 0 < theta0 δ h := pow_pos (div_pos hc.varpi_pos (by linarith [hc.h_pos])) 2

theorem sqrt_theta0 : √(theta0 δ h) = varpi δ / (2 * h) :=
  sqrt_sq (div_pos hc.varpi_pos (by linarith [hc.h_pos])).le

theorem h_le_mul : h ≤ 1.01 * lenH m δ α := by linarith [hc.h_le, hc.η_le_small, hc.one_le_lenH]

end Conv

/-- The margin in the proof of Lemma 21.3 (a) (proof of Proposition B.2). -/
theorem read_margin : 1 / 8 + √2 / 32 < 0.17 ∧ (0.17 : ℝ) < 1 / 4 * (31 / 32) := by interval

/-! ## Segments -/

variable {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (T : Test k m q p) (χ₀ h) (σ₀ : ℝ) (u : Vec (Fin n))

/-- The matrix `G_μ` of the proof of Proposition 21.12, for the width `σ` at `λ = 0` and the error width `χ`. -/
@[expose] noncomputable def pathG (σ χ H : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => ∫ l in (0 : ℝ)..H, ((matJ u.ofLp)ᵀ * gam O T ⟨exp l * σ, u, χ⟩ * matK n : Matrix (Fin n) (Fin n) ℝ) i j

theorem isProbabilityMeasure_unifSeg {h : ℝ} (hh : 0 < h) : IsProbabilityMeasure (unifSeg h) :=
  ⟨by simp [unifSeg, ENNReal.inv_mul_cancel, hh]⟩

theorem measurePreserving_unifSeg {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (h * ·) (volume.restrict (Set.Icc 0 1)) (unifSeg h) := by
  have pre : (h * ·) ⁻¹' Set.Icc 0 h = Set.Icc 0 1 := by simp [Set.preimage_const_mul_Icc₀ _ _ hh, hh.ne']
  refine ⟨measurable_const_mul h, ?_⟩
  rw [← pre, ← Measure.restrict_map (measurable_const_mul h) measurableSet_Icc, map_volume_mul_left hh.ne', unifSeg,
    Measure.restrict_smul, abs_of_pos (inv_pos.2 hh), ENNReal.ofReal_inv_of_pos hh]

theorem integral_unifSeg {h : ℝ} (hh : 0 < h) (f : ℝ → ℝ) : ∫ t, f t ∂unifSeg h = 1 / h * ∫ t in (0 : ℝ)..h, f t := by
  rw [unifSeg, integral_smul_measure, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hh.le]
  simp [hh.le]

/-- The Cauchy-Schwarz inequality. -/
private theorem integral_abs_le {t : ℝ → ℝ} (ht : Continuous t) {h : ℝ} (hh : 0 < h) :
    ∫ μ in (0 : ℝ)..h, |t μ| ≤ h * √(1 / h * ∫ μ in (0 : ℝ)..h, t μ ^ 2) := by
  have := isProbabilityMeasure_unifSeg hh
  have L2 : MemLp t 2 (unifSeg h) := (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).2
    ((ht.pow 2).integrableOn_Icc.smul_measure (by simp [hh]))
  have := integral_abs_le_sqrt L2
  rwa [integral_unifSeg hh, integral_unifSeg hh, one_div h, inv_mul_le_iff₀ hh, ← one_div] at this

/-- A linear map commutes with the entrywise integral of a continuous family of matrices. -/
theorem map_of_intervalIntegral {a b V : Type} [Fintype a] [Fintype b] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (L : Matrix a b ℝ →ₗ[ℝ] V) {f : ℝ → Matrix a b ℝ} (hf : Continuous f) (x y : ℝ) :
    L (of fun i j => ∫ t in x..y, f t i j) = ∫ t in x..y, L (f t) := by
  have half (x y) := (map_meanMat (continuous_ofMat.comp hf).integrableOn_Ioc (μ := volume.restrict (.Ioc x y)) L).2
  exact (L.map_sub (meanMat _ f) (meanMat _ f)).trans (congrArg₂ _ (half x y) (half y x))

/-- A family of parameter triples whose score matrices depend measurably on the parameter. -/
structure IsCurve (C : ℝ → Conf n) : Prop where
  valid : ∀ t, (C t).Valid X
  meas : Measurable fun t => accLaw O T (C t)

namespace IsCurve

variable {O T} {C : ℝ → Conf n} (hC : IsCurve O T C)
include hC

theorem measurable_pi (c : ℕ) : Measurable fun t => Measure.pi fun _ : Fin c => accLaw O T (C t) :=
  measurable_measure_pi fun _ => hC.meas

theorem isProbabilityMeasure_copyLaw {h : ℝ} (hh : 0 < h) (c : ℕ) : IsProbabilityMeasure (copyLaw h O T c C) :=
  have := isProbabilityMeasure_unifSeg hh
  Measure.isProbabilityMeasure_bind_of_measurable (hC.measurable_pi c)

/-- The moments of a function of the score matrices of a copy, from those for a fixed parameter. -/
theorem moments_copyLaw {h : ℝ} (hh : 0 < h) {c : ℕ} {a b : Type} [Fintype a] [Fintype b]
    {Z : (Fin c → EMat n) → Matrix a b ℝ} (hZ : Measurable Z) {v : ℝ}
    (mom : ∀ t, Integrable (fun A => frob (Z A) ^ 2) (Measure.pi fun _ => accLaw O T (C t)) ∧
      ∫ A, frob (Z A) ^ 2 ∂(Measure.pi fun _ => accLaw O T (C t)) ≤ v) :
    (∀ i j, meanMat (copyLaw h O T c C) Z i j =
      1 / h * ∫ t in (0 : ℝ)..h, meanMat (Measure.pi fun _ => accLaw O T (C t)) Z i j) ∧
      Integrable (fun A => frob (Z A) ^ 2) (copyLaw h O T c C) ∧ ∫ A, frob (Z A) ^ 2 ∂copyLaw h O T c C ≤ v := by
  have := isProbabilityMeasure_unifSeg hh
  have : IsProbabilityMeasure ((unifSeg h).bind _) := hC.isProbabilityMeasure_copyLaw hh c
  have sq := Measure.integrable_bind (μ := unifSeg h) (hC.measurable_pi c) ((measurable_frob hZ).pow_const 2)
    (fun _ => sq_nonneg _) mom
  refine ⟨fun i j => ?_, sq⟩
  exact (Measure.integral_bind_eq (hC.measurable_pi c) (integrable_entry hZ sq.1 i j)).2.trans (integral_unifSeg hh _)

end IsCurve

/-! ## The triples of a segment and the matrix `𝔔` -/

variable {O χ₀ h σ₀ u}

/-- PAPER. P02 Section 21: the noise rate equals `α` at `μ₀`. -/
theorem rate_start (hα : 0 < α) : (segConf (α / √2) σ₀ u (log (√2 / cOf u))).rate = α := by
  simp only [segConf, Conf.rate]
  rw [exp_log (by positivity)]
  field_simp

/-- PAPER. P02 Section 21: `ς_h ≥ α⁺`. -/
theorem Conv.alphaUp_le_rate (hc : Conv n m α δ ε η χ₀ h) {μ : ℝ} (hμ : lenH m δ α ≤ μ) :
    alphaUp m δ α ≤ (segConf (α / √2) σ₀ u μ).rate := by
  logs [segConf, Conf.rate, lenH, one_le_cOf u]

namespace IsSeg

variable (hs : IsSeg X σ₀ u)
include hs

theorem valid (hχ : 0 < χ₀) (μ : ℝ) : (segConf χ₀ σ₀ u μ).Valid X :=
  ⟨mul_pos (exp_pos _) hs.pos, hs.mem, mul_pos (exp_pos _) hχ⟩

theorem cOf_sq_le : cOf u ^ 2 ≤ 2 := by nlinarith [cOf_sq u, hs.le, norm_nonneg u]

omit hs in
/-- PAPER. P02 Section 21: `μ₀ ∈ [0, ln √2]`. -/
theorem start_mem (hs : IsSeg X σ₀ u) : log (√2 / cOf u) ∈ Set.Icc 0 (log √2) := by
  constructor <;> logs [one_le_cOf u, cOf_le hs.le]

omit hs in
/-- PAPER. P02 Section 21: the noise rate increases along the segment, from at most `α` (to at least `α⁺`:
`Conv.alphaUp_le_rate`). -/
theorem rate_zero_le (hs : IsSeg X σ₀ u) (hα : 0 < α) :
    (StrictMono fun μ => (segConf (α / √2) σ₀ u μ).rate) ∧
    (segConf (α / √2) σ₀ u 0).rate ≤ α := by
  have mono : StrictMono fun μ => (segConf (α / √2) σ₀ u μ).rate := fun μ μ' lt => by
    simp only [segConf, Conf.rate]
    gcongr
  exact ⟨mono, (mono.monotone hs.start_mem.1).trans_eq (rate_start hα)⟩

theorem start_le_half : log (√2 / cOf u) ≤ 1 / 2 := hs.start_mem.2.trans (by interval)

/-- The hypothesis of Proposition 20.9 (b) on the width, for `s = σ₀/2`. -/
theorem width_le {κ φ : ℝ} (hκ : 0 ≤ κ) (le : κ ≤ φ) : √2 * κ * cOf u * (σ₀ / 2) ≤ φ * σ₀ :=
  have := hs.pos
  calc √2 * κ * cOf u * (σ₀ / 2) ≤ √2 * φ * √2 * (σ₀ / 2) := by grw [le, cOf_le hs.le]; positivity [hκ.trans le]
    _ = √2 ^ 2 / 2 * (φ * σ₀) := by ring
    _ = φ * σ₀ := by simp

theorem norm_matJ_le (w : Vec (Fin n)) : ‖lin (matJ u) w‖ ≤ √2 * ‖w‖ :=
  (norm_matJ_mem u w).2.trans (mul_le_mul_of_nonneg_right (cOf_le hs.le) (norm_nonneg w))

theorem frob_matJ_le {a : Type} [Fintype a] (A : Matrix (Fin (n + 1)) a ℝ) : frob ((matJ u)ᵀ * A) ≤ √2 * frob A :=
  (frob_matJ_transpose_mul_le u A).trans (mul_le_mul_of_nonneg_right (cOf_le hs.le) (norm_nonneg _))

end IsSeg

variable (hX : IsDiscreteLattice X) (hs : IsSeg X σ₀ u)
include hs

section
variable (hχ : 0 < χ₀)
include hχ

theorem continuous_gam_seg : Continuous fun μ => gam O T (segConf χ₀ σ₀ u μ) :=
  continuous_gam_ray T (c := ⟨σ₀, u, χ₀⟩) ⟨hs.pos, hs.mem, hχ⟩

theorem isCurve_seg : IsCurve O T (segConf χ₀ σ₀ u) where
  valid := hs.valid hχ
  meas := measurable_accLaw T (by fun_prop) (by fun_prop)
    (fun μ => ⟨(hs.valid hχ μ).σ_pos, (hs.valid hχ μ).χ_pos⟩) u

theorem isCurve_path : IsCurve O T fun l => ⟨exp l * σ₀, u, χ₀⟩ where
  valid _ := ⟨mul_pos (exp_pos _) hs.pos, hs.mem, hχ⟩
  meas := measurable_accLaw T (χ := fun _ => χ₀) (by fun_prop) (by fun_prop)
    (fun _ => ⟨mul_pos (exp_pos _) hs.pos, hχ⟩) u

theorem isSymm_segQ : (segQ χ₀ h O T σ₀ u).IsSymm := by
  ext i j
  simp only [segQ, transpose_apply, of_apply, (isSymm_gam T (hs.valid hχ _)).apply]

private theorem map_segQ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (L : EMat n →ₗ[ℝ] V) :
    L (segQ χ₀ h O T σ₀ u) =
      (1 / h) • ∫ μ in (0 : ℝ)..h, (gam O T (segConf χ₀ σ₀ u μ)).trace • L (gam O T (segConf χ₀ σ₀ u μ)) := by
  have cont := continuous_gam_seg (O := O) T hs hχ
  simp only [← map_smul]
  rw [← map_of_intervalIntegral L (cont.matrix_trace.fun_smul cont), ← map_smul]
  rfl

omit hX hs hχ in
/-- PAPER. P02 Definition 21.2: `Θ` is the mean of `t²`. -/
theorem trace_segQ {q : ℕ} [NeZero q] {O : Over X k q} (T : Test k m q p) (_hX : IsDiscreteLattice X)
    (hs : IsSeg X σ₀ u) (hχ : 0 < χ₀) :
    (segQ χ₀ h O T σ₀ u).trace = 1 / h * ∫ μ in (0 : ℝ)..h, (gam O T (segConf χ₀ σ₀ u μ)).trace ^ 2 := by
  simpa [sq] using map_segQ T hs hχ (traceLinearMap _ ℝ ℝ)

private theorem lin_segQ (v : Vec (Fin (n + 1))) : lin (segQ χ₀ h O T σ₀ u) v =
    (1 / h) • ∫ μ in (0 : ℝ)..h, (gam O T (segConf χ₀ σ₀ u μ)).trace • lin (gam O T (segConf χ₀ σ₀ u μ)) v :=
  map_segQ T hs hχ (LinearMap.applyₗ v ∘ₗ toEuclideanLin.toLinearMap)

omit hX hs hχ in
/-- PAPER. P02 (21.2). -/
theorem segQ_trace_eq {q : ℕ} [NeZero q] {O : Over X k q} (T : Test k m q p) (_hX : IsDiscreteLattice X)
    (hs : IsSeg X σ₀ u) (hχ : 0 < χ₀) :
    let Q := segQ χ₀ h O T σ₀ u
    zPart (Q.col (.last n)) - Q (.last n) (.last n) • u = WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col (.last n)) ∧
      Q.trace = cOf u ^ 2 * Q (.last n) (.last n) + u ⬝ᵥ ((matJ u.ofLp)ᵀ * Q).col (.last n) +
        ((matJ u.ofLp)ᵀ * Q * matK n).trace := by
  obtain ⟨col, trace⟩ := regression (isSymm_segQ (O := O) T hs hχ) u
  exact ⟨by ext i; simp [zPart, col i], trace⟩

omit hX hs hχ in
/-- PAPER. P02 Section 21: if `y_e ≠ 0`, then `y_z / y_e - ū` is the last column of `Jᵀ 𝔔`, divided by `y_e`. -/
theorem zPart_div_sub {q : ℕ} [NeZero q] {O : Over X k q} (T : Test k m q p) (hX : IsDiscreteLattice X)
    (hs : IsSeg X σ₀ u) (hχ : 0 < χ₀) :
    let Q := segQ χ₀ h O T σ₀ u
    Q (.last n) (.last n) ≠ 0 → (Q (.last n) (.last n))⁻¹ • zPart (Q.col (.last n)) - u =
      (Q (.last n) (.last n))⁻¹ • WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col (.last n)) := fun ne => by
  rw [← (segQ_trace_eq T hX hs hχ).1, smul_sub, inv_smul_smul₀ ne]

private theorem log_accProb_sub (a b : ℝ) :
    log (accProb O T (segConf χ₀ σ₀ u b)) - log (accProb O T (segConf χ₀ σ₀ u a)) =
      ∫ μ in a..b, (gam O T (segConf χ₀ σ₀ u μ)).trace :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun μ => log (accProb O T (segConf χ₀ σ₀ u μ)))
    (fun μ _ => hasDerivAt_log_accProb_ray T (c := ⟨σ₀, u, χ₀⟩) ⟨hs.pos, hs.mem, hχ⟩ μ)
    ((continuous_trace_gam_ray T (c := ⟨σ₀, u, χ₀⟩) ⟨hs.pos, hs.mem, hχ⟩).intervalIntegrable _ _)).symm

/-- `𝔔 J` vanishes on the orthogonal complement of `V`. -/
private theorem lin_segQ_matJ_eq_zero {w} (hw : w ∈ (linearSpan X)ᗮ) :
    lin (segQ χ₀ h O T σ₀ u) (lin (matJ u) w) = 0 := by
  have zero (μ) : lin (gam O T (segConf χ₀ σ₀ u μ)) (lin (matJ u) w) = 0 := by
    set Γ := gam O T (segConf χ₀ σ₀ u μ)
    have symm : Γ.IsSymm := isSymm_gam T (hs.valid hχ μ)
    ext i
    have col : lin ((matJ u)ᵀ * Γ) (EuclideanSpace.single i 1) ∈ linearSpan X := by
      convert sub_mem (gam_mem (O := O) T (hs.valid hχ μ) i) (smul_mem _ (Γ (.last n) i) hs.mem) using 1
      ext j
      rw [lin_single]
      exact matJ_transpose_mul_apply ..
    have entry := hw _ col
    rwa [inner_lin, transpose_mul, transpose_transpose, symm.eq, lin_mul, EuclideanSpace.inner_single_left,
      map_one, one_mul] at entry
  simp [lin_segQ T hs hχ, zero]

variable (hh : 0 < h)
include hh

omit hX hs hχ hh in
/-- PAPER. P02 Section 21: `Θ` vanishes only if `t` vanishes identically. -/
theorem trace_eq_zero_of_trace_segQ {q : ℕ} [NeZero q] {O : Over X k q} (T : Test k m q p) (hX : IsDiscreteLattice X)
    (hs : IsSeg X σ₀ u) (hχ : 0 < χ₀) (hh : 0 < h)
    (zero : (segQ χ₀ h O T σ₀ u).trace = 0) {μ : ℝ} (hμ : μ ∈ Set.Icc 0 h) :
    (gam O T (segConf χ₀ σ₀ u μ)).trace = 0 := by
  by_contra ne
  have cont := (continuous_gam_seg (O := O) T hs hχ).matrix_trace.pow 2
  have pos := intervalIntegral.integral_pos hh cont.continuousOn (fun _ _ => sq_nonneg _)
    ⟨μ, hμ, pow_two_pos_of_ne_zero ne⟩
  rw [trace_segQ T hX hs hχ] at zero
  exact (mul_pos (one_div_pos.2 hh) pos).ne' zero

include hX in
/-- The mean of `|t|` is at most `√Θ`. -/
private theorem integral_abs_trace_le :
    ∫ μ in (0 : ℝ)..h, |(gam O T (segConf χ₀ σ₀ u μ)).trace| ≤ h * √(segQ χ₀ h O T σ₀ u).trace := by
  rw [trace_segQ T hX hs hχ]
  exact integral_abs_le (continuous_gam_seg (O := O) T hs hχ).matrix_trace hh

omit hX hs hχ hh in
/-- PAPER. P02 Section 21: the matrix `tr(Ξ) Ξ'` has mean `𝔔`, and the mean of the square of its norm is at most
`K₀²`. -/
theorem moments_copyLaw_seg {q : ℕ} [NeZero q] {O : Over X k q} (T : Test k m q p) (_hX : IsDiscreteLattice X)
    (hs : IsSeg X σ₀ u) (hχ : 0 < χ₀) (hh : 0 < h) :
    meanMat (copyLaw h O T 2 (segConf χ₀ σ₀ u)) (fun A => (A 0).trace • A 1) = segQ χ₀ h O T σ₀ u ∧
      Integrable (fun A => frob ((A 0).trace • A 1) ^ 2) (copyLaw h O T 2 (segConf χ₀ σ₀ u)) ∧
      ∫ A, frob ((A 0).trace • A 1) ^ 2 ∂copyLaw h O T 2 (segConf χ₀ σ₀ u) ≤ K0 m n ^ 2 := by
  have hC := isCurve_seg (O := O) T hs hχ
  let ν (μ : ℝ) := accLaw O T (segConf χ₀ σ₀ u μ)
  have indep (μ) (f g : EMat n → ℝ) :
      ∫ A : Fin 2 → EMat n, f (A 0) * g (A 1) ∂(Measure.pi fun _ => ν μ) = (∫ A, f A ∂ν μ) * ∫ A, g A ∂ν μ := by
    simpa using integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => ν μ) ![f, g]
  have second (μ) : Integrable (fun A : Fin 2 → EMat n => frob ((A 0).trace • A 1) ^ 2) (Measure.pi fun _ => ν μ) ∧
      ∫ A : Fin 2 → EMat n, frob ((A 0).trace • A 1) ^ 2 ∂(Measure.pi fun _ => ν μ) ≤ K0 m n ^ 2 := by
    obtain ⟨⟨int_frob, frob_le⟩, int_trace, trace_le⟩ := moments_accLaw (O := O) T (hs.valid hχ μ)
    simp only [frob_smul, mul_pow, sq_abs]
    constructor
    · simpa using Integrable.fintype_prod (μ := fun _ : Fin 2 => ν μ)
        (f := ![fun A : EMat n => A.trace ^ 2, fun A => frob A ^ 2]) (Fin.forall_fin_two.2 ⟨int_trace, int_frob⟩)
    · rw [indep μ (·.trace ^ 2) (frob · ^ 2), sq (K0 m n : ℝ)]
      exact mul_le_mul trace_le frob_le (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  obtain ⟨mean, sq⟩ := hC.moments_copyLaw hh (by fun_prop) second
  refine ⟨Matrix.ext fun a b => (mean a b).trans ?_, sq⟩
  congr 2
  funext μ
  rw [trace_gam T (hs.valid hχ μ)]
  exact indep μ trace (· a b)

/-- The matrix `h Jᵀ Ξ K` has mean `G`, and the mean of the square of its norm is at most `2 h² K₀`. -/
theorem moments_copyLaw_path :
    meanMat (copyLaw h O T 1 fun l => ⟨exp l * σ₀, u, χ₀⟩) (fun A => h • ((matJ u)ᵀ * A 0 * matK n)) =
      pathG O T u σ₀ χ₀ h ∧
      Integrable (fun A => frob (h • ((matJ u)ᵀ * A 0 * matK n)) ^ 2) (copyLaw h O T 1 fun l => ⟨exp l * σ₀, u, χ₀⟩) ∧
      ∫ A, frob (h • ((matJ u)ᵀ * A 0 * matK n)) ^ 2 ∂(copyLaw h O T 1 fun l => ⟨exp l * σ₀, u, χ₀⟩) ≤
        2 * h ^ 2 * K0 m n := by
  have hC := isCurve_path (O := O) T hs hχ
  let ν (l : ℝ) := accLaw O T ⟨exp l * σ₀, u, χ₀⟩
  let M (A : EMat n) : Matrix (Fin n) (Fin n) ℝ := h • ((matJ u.ofLp)ᵀ * A * matK n)
  have entry (A a b) : M A a b = h * (A a.castSucc b.castSucc - A (.last n) b.castSucc * u a) := by
    simp only [M, Matrix.smul_apply, mul_matK_apply, matJ_transpose_mul_apply, smul_eq_mul]
  have meas : Measurable M := by fun_prop
  have norm_le (A) : frob (M A) ^ 2 ≤ 2 * h ^ 2 * frob A ^ 2 :=
    calc frob (M A) ^ 2 = h ^ 2 * frob ((matJ u.ofLp)ᵀ * A * matK n) ^ 2 := by rw [frob_smul, mul_pow, sq_abs]
      _ ≤ h ^ 2 * (cOf u * frob A) ^ 2 := by
        gcongr
        exact (frob_mul_matK_le _).trans (frob_matJ_transpose_mul_le u A)
      _ ≤ _ := by logs [hs.cOf_sq_le]
  have eval (l) := measurePreserving_eval (fun _ : Fin 1 => ν l) 0
  have second (l) : Integrable (fun A : Fin 1 → EMat n => frob (M (A 0)) ^ 2) (Measure.pi fun _ => ν l) ∧
      ∫ A : Fin 1 → EMat n, frob (M (A 0)) ^ 2 ∂(Measure.pi fun _ => ν l) ≤ 2 * h ^ 2 * K0 m n := by
    obtain ⟨⟨int_frob, frob_le⟩, -⟩ := moments_accLaw (O := O) T (hC.valid l)
    have int : Integrable (fun A => frob (M A) ^ 2) (ν l) :=
      (int_frob.const_mul (2 * h ^ 2)).mono' ((measurable_frob meas).pow_const 2).aestronglyMeasurable
        (.of_forall fun A => (abs_of_nonneg (sq_nonneg _)).trans_le (norm_le A))
    refine ⟨(eval l).integrable_comp_of_integrable int, ?_⟩
    calc _ = ∫ A, frob (M A) ^ 2 ∂ν l := (eval l).hasLaw.integral_comp int.1
      _ ≤ ∫ A, 2 * h ^ 2 * frob A ^ 2 ∂ν l := integral_mono int (int_frob.const_mul _) norm_le
      _ ≤ _ := by rw [integral_const_mul]; gcongr
  obtain ⟨mean, sq⟩ := hC.moments_copyLaw hh (meas.comp (measurable_pi_apply (0 : Fin 1))) second
  refine ⟨Matrix.ext fun a b => (mean a b).trans ?_, sq⟩
  rw [pathG, of_apply, one_div, inv_mul_eq_iff_eq_mul₀ hh.ne', ← intervalIntegral.integral_const_mul]
  congr 1
  funext l
  have int := integrable_entry (M := fun A : EMat n => A) measurable_id (moments_accLaw (O := O) T (hC.valid l)).1.1
  refine ((eval l).hasLaw.integral_comp (by fun_prop : Measurable fun A => M A a b).aestronglyMeasurable).trans ?_
  simp only [entry, mul_matK_apply, matJ_transpose_mul_apply]
  rw [integral_const_mul, integral_sub (int _ _) ((int _ _).mul_const _), integral_mul_const]
  rfl

end

/-! ## Lemma 21.3 -/

variable (hc : Conv n m α δ ε η χ₀ h)
include hX hc

omit hX hs hc in
/-- P02 Lemma 21.3 (a), also for rounded `χ₀` and `h` (Appendix B.2, (iii)). -/
theorem Decodable.read (hs : IsSeg X σ₀ u) (hc : Conv n m α δ ε η χ₀ h)
    (hd : Decodable χ₀ h O T σ₀ u δ) {y : Fin (n + 1) → ℝ}
    (hy : ‖WithLp.toLp 2 (y - (segQ χ₀ h O T σ₀ u).col (.last n))‖ ≤ theta0 δ h / 80) :
    0 < y (.last n) ∧ ‖(y (.last n))⁻¹ • zPart y - u‖ < 1 / 4 := by
  obtain ⟨large, aligned⟩ := hd
  set y₀ := (segQ χ₀ h O T σ₀ u).col (.last n)
  set Δz := ‖zPart (y - y₀)‖
  set Δe := |y (.last n) - y₀ (.last n)|
  have hθ : 0 < theta0 δ h := hc.theta0_pos
  have pyth : ‖WithLp.toLp 2 (y - y₀)‖ ^ 2 = Δz ^ 2 + Δe ^ 2 := by
    simp [Δz, Δe, zPart, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  have norm_le : theta0 δ h / 80 ≤ y₀ (.last n) / 32 := by linarith
  have small : Δz ^ 2 + Δe ^ 2 ≤ (y₀ (.last n) / 32) ^ 2 := by
    rw [← pyth]
    gcongr
    exact hy.trans norm_le
  have last_le : Δe ≤ y₀ (.last n) / 32 := le_of_sq_le_sq (by nlinarith [sq_nonneg Δz]) (by linarith)
  have last_pos : 0 < y₀ (.last n) := by linarith
  have sum_le : Δz + Δe ≤ √2 * (y₀ (.last n) / 32) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt zero_le_two]
    nlinarith [sq_nonneg (Δz - Δe)]
  have lower : 31 / 32 * y₀ (.last n) ≤ y (.last n) := by linarith [(abs_le.1 last_le).1]
  have pos : 0 < y (.last n) := by linarith
  have split : zPart y - y (.last n) • u =
      zPart y₀ - y₀ (.last n) • u + zPart (y - y₀) - (y (.last n) - y₀ (.last n)) • u := by
    ext i
    simp [zPart]
    ring
  have close : ‖zPart y - y (.last n) • u‖ ≤ 1 / 8 * y₀ (.last n) + Δz + Δe := by
    rw [split]
    refine norm_sub_le_of_le (norm_add_le_of_le aligned le_rfl) ?_
    rw [norm_smul]
    exact mul_le_of_le_one_right (abs_nonneg _) hs.le
  refine ⟨pos, ?_⟩
  rw [← inv_smul_smul₀ pos.ne' u, ← smul_sub, norm_smul, norm_inv, norm_of_nonneg pos.le, inv_mul_lt_iff₀ pos]
  calc _ ≤ (1 / 8 + √2 / 32) * y₀ (.last n) := by linarith
    _ < 1 / 4 * (31 / 32) * y₀ (.last n) := mul_lt_mul_of_pos_right (read_margin.1.trans read_margin.2) last_pos
    _ ≤ y (.last n) * (1 / 4) := by linarith

omit hX hs hc in
/-- P02 Lemma 21.3 (b), also for rounded `χ₀` and `h`. -/
theorem decodable_or (hX : IsDiscreteLattice X) (hs : IsSeg X σ₀ u) (hc : Conv n m α δ ε η χ₀ h) :
    Decodable χ₀ h O T σ₀ u δ ∨ (segQ χ₀ h O T σ₀ u).trace < theta0 δ h ∨
    (segQ χ₀ h O T σ₀ u).trace / (40 * √n) < frob ((matJ u)ᵀ * segQ χ₀ h O T σ₀ u) := by
  rw [or_iff_not_imp_right, not_or, not_lt, not_lt]
  rintro ⟨large, flat⟩
  obtain ⟨col_eq, trace_eq⟩ := segQ_trace_eq (O := O) (h := h) T hX hs hc.χ_pos
  unfold Decodable
  generalize segQ χ₀ h O T σ₀ u = Q at *
  set c : Vec (Fin n) := WithLp.toLp 2 (((matJ u.ofLp)ᵀ * Q).col (.last n))
  have hθ : 0 < theta0 δ h := hc.theta0_pos
  have block : |((matJ u.ofLp)ᵀ * Q * matK n).trace| ≤ Q.trace / 40 :=
    calc _ ≤ √n * frob ((matJ u.ofLp)ᵀ * Q * matK n) := (abs_trace_le_frob _).trans_eq (by rw [Fintype.card_fin])
      _ ≤ √n * (Q.trace / (40 * √n)) := by gcongr; exact (frob_mul_matK_le _).trans flat
      _ = Q.trace / 40 := by field_simp
  have column : ‖c‖ ≤ Q.trace / 160 := ((norm_col_le_frob _ _).trans flat).trans (by logs)
  have inner : |u.ofLp ⬝ᵥ c.ofLp| ≤ ‖c‖ := by
    rw [← EuclideanSpace.inner_eq_dot]
    exact (abs_real_inner_le_norm u c).trans (mul_le_of_le_one_left (norm_nonneg _) hs.le)
  have weighted : 0.96875 * Q.trace ≤ cOf u ^ 2 * Q (.last n) (.last n) := by
    linarith [(abs_le.1 block).2, (abs_le.1 inner).2]
  have last_pos : 0 < Q (.last n) (.last n) := pos_of_mul_pos_right (by linarith) (sq_nonneg (cOf u))
  have last_ge : 0.484 * Q.trace ≤ Q (.last n) (.last n) := by nlinarith [hs.cOf_sq_le]
  have large_last : 0.484 * Q.trace ≥ 0.4 * theta0 δ h := by linarith
  have aligned : Q.trace / 160 ≤ 1 / 8 * Q (.last n) (.last n) := by linarith
  simp only [col_apply, col_eq]
  exact ⟨large_last.trans last_ge, column.trans aligned⟩

/-- The first half of the proof of Lemma 21.3 (c): the Cauchy-Schwarz inequality and Proposition 20.9 (a). -/
private theorem change_lt (lt : (segQ χ₀ h O T σ₀ u).trace < theta0 δ h) {μ₁ : ℝ} (hμ : μ₁ ∈ Set.Icc 0 h) :
    |log (accProb O T (segConf χ₀ σ₀ u h)) - log (accProb O T (segConf χ₀ σ₀ u μ₁))| < varpi δ / 2 := by
  have cont := (continuous_gam_seg (O := O) T hs hc.χ_pos).matrix_trace
  have hh : 0 < h := hc.h_pos
  rw [log_accProb_sub T hs hc.χ_pos]
  calc _ ≤ ∫ μ in μ₁..h, |(gam O T (segConf χ₀ σ₀ u μ)).trace| := intervalIntegral.abs_integral_le_integral_abs hμ.2
    _ ≤ ∫ μ in (0 : ℝ)..h, |(gam O T (segConf χ₀ σ₀ u μ)).trace| := intervalIntegral.integral_mono_interval hμ.1 hμ.2
        le_rfl (.of_forall fun _ => abs_nonneg _) (cont.abs.intervalIntegrable _ _)
    _ ≤ h * √(segQ χ₀ h O T σ₀ u).trace := integral_abs_trace_le T hX hs hc.χ_pos hh
    _ < h * √(theta0 δ h) :=
        mul_lt_mul_of_pos_left ((sqrt_lt_sqrt_iff_of_pos hc.theta0_pos).2 lt) hh
    _ = varpi δ / 2 := by rw [hc.sqrt_theta0]; field_simp

omit hc hX hs in
/-- P02 Lemma 21.3 (c). -/
theorem flat_segment_exact (hX : IsDiscreteLattice X) (hs : IsSeg X σ₀ u)
    (hc : Conv n m α δ ε 0 (α / √2) (lenH m δ α)) (hT : IsDist T α δ)
    (lt : (segQ (α / √2) (lenH m δ α) O T σ₀ u).trace < theta0 δ (lenH m δ α)) :
    ∃ μ ∈ ({log (√2 / cOf u), lenH m δ α} : Set ℝ), varpi δ / 4 ≤
      |log (accProb O T (segConf (α / √2) σ₀ u μ)) - log (F0 T (segConf (α / √2) σ₀ u μ).rate)| := by
  by_contra! close
  have start := abs_lt.1 (close _ (.inl rfl))
  have stop := abs_lt.1 (close _ (.inr rfl))
  rw [rate_start hc.α_pos] at start
  have change := abs_lt.1 (change_lt T hX hs hc lt ⟨hs.start_mem.1, by linarith [hs.start_le_half, hc.one_le_h]⟩)
  obtain ⟨far, -, varpi_le⟩ := sensitive hc.m_pos hc.α_pos hc.α_lt hc.δ_pos hc.δ_le T hT
  rcases le_abs.1 (varpi_le.trans (far _ (hc.alphaUp_le_rate (σ₀ := σ₀) (u := u) le_rfl))) with _ | _ <;> linarith

section
omit hX hs

/-- Rounding of the parameters: noise rates whose logarithms differ by at most `3 η` differ by a factor in
`[1 - 4η, 1 + 4η]`. -/
private theorem Conv.abs_log_F0_sub_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (le : |log (a / b)| ≤ 3 * η) :
    |log (F0 T a) - log (F0 T b)| ≤ √m * (16 * η) := by
  have small := hc.η_le_small
  have hη := hc.η_nonneg
  have lower : 1 - 4 * η ≤ a / b := by linarith [log_le_sub_one_of_pos (div_pos ha hb), (abs_le.1 le).1]
  have upper : a / b ≤ 1 + 4 * η :=
    calc a / b ≤ exp (3 * η) := (log_le_iff_le_exp (div_pos ha hb)).1 (abs_le.1 le).2
      _ ≤ 1 + 3 * η + (3 * η) ^ 2 := by
        linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le (x := 3 * η) (abs_le.2 ⟨by linarith, by linarith⟩))).2]
      _ ≤ 1 + 4 * η := by nlinarith
  exact P02.abs_log_F0_sub_le T hb (by linarith) ⟨(le_div_iff₀ hb).1 lower, (div_le_iff₀ hb).1 upper⟩

private theorem Conv.log_chi_mem : log (χ₀ / (α / √2)) ∈ Set.Icc (-η) 0 := by
  constructor <;> logs [hc.χ_le, hc.le_χ]

/-- The roundings change the three logarithms by at most `δ/10` together. -/
private theorem Conv.rounding_le : √(K0 m n) * η + 2 * (√m * (16 * η)) ≤ 0.1 * δ := by
  have count : √(K0 m n) + 32 * √m ≤ 103 * (n ^ 3 * m) := by logs [K0]
  calc _ = (√(K0 m n) + 32 * √m) * η := by ring
    _ ≤ 103 * (n ^ 3 * m) * ε := by gcongr; exact hc.η_le
    _ ≤ 0.1 * δ := by linarith [hc.eps_mul_le, hc.δ_pos, show varpi δ = 3 / 8 * δ from rfl]

end

/-- Lemma 21.3 (c) with rounded numbers (proof of Proposition B.2), for all `μ₁ ≥ 0`, `μ₂` within `η` of
`μ₀ = ln (√2 / c_ū)` and `h`; for `η = 0` this is `flat_segment_exact`. -/
theorem flat_segment (hT : IsDist T α δ) (lt : (segQ χ₀ h O T σ₀ u).trace < theta0 δ h) {μ₁ μ₂ : ℝ}
    (h₀ : 0 ≤ μ₁) (h₁ : |μ₁ - log (√2 / cOf u)| ≤ η) (h₂ : |μ₂ - h| ≤ η) :
    ∃ μ ∈ ({μ₁, μ₂} : Set ℝ), varpi δ / 4 ≤
      |log (accProb O T (segConf χ₀ σ₀ u μ)) - log (F0 T (segConf χ₀ σ₀ u μ).rate)| := by
  by_contra! close
  have start := abs_lt.1 (close μ₁ (.inl rfl))
  have stop := abs_lt.1 (close μ₂ (.inr rfl))
  have hχ := hc.χ_pos
  have hα := hc.α_pos
  have chi := hc.log_chi_mem
  obtain ⟨le_μ₁, μ₁_le⟩ := abs_le.1 h₁
  have change := abs_lt.1 (change_lt T hX hs hc lt ⟨h₀, by linarith [hs.start_le_half, hc.η_le_small, hc.one_le_h]⟩)
  have beyond : |log (accProb O T (segConf χ₀ σ₀ u μ₂)) - log (accProb O T (segConf χ₀ σ₀ u h))| ≤ √(K0 m n) * η := by
    refine (abs_log_accProb_ray_sub_le T (c := ⟨σ₀, u, χ₀⟩) ⟨hs.pos, hs.mem, hχ⟩ h μ₂).trans ?_
    gcongr
  have rate₁ : |log (F0 T (segConf χ₀ σ₀ u μ₁).rate) - log (F0 T α)| ≤ √m * (16 * η) := by
    have ratio : (segConf χ₀ σ₀ u μ₁).rate / α = exp μ₁ * (χ₀ / (α / √2)) / (√2 / cOf u) := by
      simp only [segConf, Conf.rate]
      field_simp
    refine hc.abs_log_F0_sub_le T (by simp only [segConf, Conf.rate]; positivity) hα (ratio ▸ abs_le.2 ?_)
    have := zero_lt_one.trans_le (one_le_cOf u)
    rw [log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp]
    constructor <;> linarith [chi.1, chi.2, hc.η_nonneg]
  have rate₂ : |log (F0 T (segConf χ₀ σ₀ u μ₂).rate) - log (F0 T (segConf (α / √2) σ₀ u (lenH m δ α)).rate)| ≤
      √m * (16 * η) := by
    have ratio : (segConf χ₀ σ₀ u μ₂).rate / (segConf (α / √2) σ₀ u (lenH m δ α)).rate =
        exp μ₂ * (χ₀ / (α / √2)) / exp (lenH m δ α) := by
      simp only [segConf, Conf.rate]
      field_simp
    refine hc.abs_log_F0_sub_le T (by simp only [segConf, Conf.rate]; positivity)
      (by simp only [segConf, Conf.rate]; positivity) ?_
    rw [ratio, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp, log_exp]
    exact abs_le.2 ⟨by linarith [chi.1, (abs_le.1 h₂).1, hc.le_h], by linarith [chi.2, (abs_le.1 h₂).2, hc.h_le]⟩
  have far := (sensitive hc.m_pos hα hc.α_lt hc.δ_pos hc.δ_le T hT).1 _ (hc.alphaUp_le_rate (σ₀ := σ₀) (u := u) le_rfl)
  rw [varpi] at start stop change
  rw [abs_le] at beyond rate₁ rate₂
  rcases le_abs.1 far with _ | _ <;> linarith [hc.δ_pos, hc.rounding_le]

/-- `X_(σ₀/2)` is the largest sublattice that is `σ₀/2`-smooth. -/
theorem isGreatest_smoothTerm_half : IsGreatest {X' | X' ≤ X ∧ IsSmooth ε (σ₀ / 2) X'} (smoothTerm ε X (σ₀ / 2)) :=
  isGreatest_smoothTerm hc.ε_pos hX (half_pos hs.pos)

/-- Proposition 20.9 (b) for `s = σ₀/2`, at a width `φ σ₀` with `φ ≥ κ`. -/
theorem norm_gam_matJ_le_of_seg {κ φ χ : ℝ} (hκ : 1 ≤ κ) (le : κ ≤ φ) (hχ : 0 < χ) {w}
    (hw : w ∈ linearSpan (smoothTerm ε X (σ₀ / 2))) :
    ‖lin (gam O T ⟨φ * σ₀, u, χ⟩) (lin (matJ u) w)‖ ≤ 30 * m * ‖w‖ * ((1 + ε) ^ n - 1) ^ κ ^ 2 := by
  have hε : 0 < (1 + ε) ^ n - 1 := hc.eps'_pos
  have valid : Conf.Valid ⟨φ * σ₀, u, χ⟩ X := ⟨mul_pos (by linarith) hs.pos, hs.mem, hχ⟩
  obtain ⟨sub, smooth⟩ := (isGreatest_smoothTerm_half hX hs hc).1
  calc _ ≤ 21 * m * ((1 + ε) ^ n - 1) ^ κ ^ 2 * ‖lin (matJ u) w‖ :=
        norm_gam_matJ_le T hX valid hc.ε_pos (by linarith [hc.eps'_le_small]) hκ (half_pos hs.pos)
          (hs.width_le (zero_le_one.trans hκ) le) sub smooth hw
    _ ≤ 21 * m * ((1 + ε) ^ n - 1) ^ κ ^ 2 * (√2 * ‖w‖) := by grw [hs.norm_matJ_le w]
    _ = 21 * √2 * m * ‖w‖ * ((1 + ε) ^ n - 1) ^ κ ^ 2 := by ring
    _ ≤ _ := by grw [show 21 * √2 ≤ 30 by interval]

omit hX hs hc in
/-- P02 Lemma 21.3 (d), also for rounded `χ₀` and `h`. -/
theorem norm_segQ_matJ_le (hX : IsDiscreteLattice X) (hs : IsSeg X σ₀ u) (hc : Conv n m α δ ε η χ₀ h)
    {w} (hw : w ∈ linearSpan (smoothTerm ε X (σ₀ / 2))) : ‖lin (segQ χ₀ h O T σ₀ u) (lin (matJ u) w)‖ ≤
    30 * m * ((1 + ε) ^ n - 1) * √(segQ χ₀ h O T σ₀ u).trace * ‖w‖ := by
  have hh : 0 < h := hc.h_pos
  have hε : 0 < (1 + ε) ^ n - 1 := hc.eps'_pos
  have cont := (continuous_gam_seg (O := O) T hs hc.χ_pos).matrix_trace
  set b := 30 * m * ((1 + ε) ^ n - 1) * ‖w‖ with hb
  have blind (μ) (hμ : 0 ≤ μ) : ‖lin (gam O T (segConf χ₀ σ₀ u μ)) (lin (matJ u) w)‖ ≤ b :=
    (norm_gam_matJ_le_of_seg T hX hs hc le_rfl (one_le_exp hμ) (hs.valid hc.χ_pos μ).χ_pos hw).trans_eq
      (by rw [one_pow, rpow_one, mul_right_comm])
  have pointwise : ∀ᵐ μ, μ ∈ Set.Ioc 0 h → ‖(gam O T (segConf χ₀ σ₀ u μ)).trace •
      lin (gam O T (segConf χ₀ σ₀ u μ)) (lin (matJ u) w)‖ ≤ |(gam O T (segConf χ₀ σ₀ u μ)).trace| * b :=
    .of_forall fun μ hμ => (norm_smul ..).trans_le (mul_le_mul_of_nonneg_left (blind μ hμ.1.le) (norm_nonneg _))
  rw [lin_segQ T hs hc.χ_pos, norm_smul, norm_of_nonneg (by positivity)]
  calc _ ≤ 1 / h * ∫ μ in (0 : ℝ)..h, |(gam O T (segConf χ₀ σ₀ u μ)).trace| * b := by
        gcongr
        exact intervalIntegral.norm_integral_le_of_norm_le hh.le pointwise
          ((cont.abs.mul continuous_const).intervalIntegrable _ _)
    _ ≤ 1 / h * (h * √(segQ χ₀ h O T σ₀ u).trace * b) := by
        rw [intervalIntegral.integral_mul_const]
        gcongr
        exact integral_abs_trace_le T hX hs hc.χ_pos hh
    _ = _ := by rw [hb]; field_simp

/-- The first step of the proof of Lemma 21.3 (e): `Θ ≥ θ₀`. -/
private theorem le_trace_of_isSmooth (hT : IsDist T α δ) (sm : IsSmooth ε (σ₀ / 2) X) :
    theta0 δ h ≤ (segQ χ₀ h O T σ₀ u).trace := by
  by_contra! lt
  obtain ⟨μ, hμ, far⟩ := flat_segment T hX hs hc hT lt hs.start_mem.1 (μ₂ := h) (by simpa using hc.η_nonneg)
    (by simpa using hc.η_nonneg)
  have start : 0 ≤ μ := by
    rcases hμ with rfl | rfl
    exacts [hs.start_mem.1, hc.h_pos.le]
  have width : σ₀ / 2 ≤ exp μ * σ₀ / cOf u := by logs [hs.pos, cOf_le hs.le, one_le_cOf u]
  have close : |log (accProb O T (segConf χ₀ σ₀ u μ)) - log (F0 T (segConf χ₀ σ₀ u μ).rate)| ≤
      3 * m * ((1 + ε) ^ n - 1) := abs_log_accProb_sub_le T hX (hs.valid hc.χ_pos μ) hc.ε_pos
        (by linarith [hc.eps'_le_small]) (half_pos hs.pos) width sm
  have small : 3 * m * ((1 + ε) ^ n - 1) < varpi δ / 4 := by linarith [hc.mul_eps'_le, hc.varpi_pos]
  exact (close.trans_lt small).not_ge far

/-- The second step of the proof of Lemma 21.3 (e). -/
private theorem frob_matJ_segQ_le (sm : IsSmooth ε (σ₀ / 2) X) : frob ((matJ u)ᵀ * segQ χ₀ h O T σ₀ u) ≤
    √n * (30 * m * ((1 + ε) ^ n - 1) * √(segQ χ₀ h O T σ₀ u).trace) := by
  have hε : 0 < (1 + ε) ^ n - 1 := hc.eps'_pos
  have whole : smoothTerm ε X (σ₀ / 2) = X :=
    (smoothTerm_le ..).antisymm ((isGreatest_smoothTerm_half hX hs hc).2 ⟨le_rfl, sm⟩)
  rw [← frob_transpose, transpose_mul, transpose_transpose, (isSymm_segQ T hs hc.χ_pos).eq]
  refine le_of_le_of_eq (frob_le_of_lin _ ?_ fun w => ?_) (by rw [Fintype.card_fin])
  · positivity
  have proj :=
    lin_segQ_matJ_eq_zero (O := O) (h := h) T hs hc.χ_pos ((linearSpan X).sub_starProjection_mem_orthogonal w)
  rw [map_sub, map_sub, sub_eq_zero] at proj
  rw [lin_mul, proj]
  refine (norm_segQ_matJ_le T hX hs hc (whole.symm ▸ (linearSpan X).starProjection_apply_mem w)).trans ?_
  gcongr
  exact (linearSpan X).norm_starProjection_apply_le w

omit hX hs hc in
/-- P02 Lemma 21.3 (e), also for rounded `χ₀` and `h`. -/
theorem decodable_of_isSmooth (hX : IsDiscreteLattice X) (hs : IsSeg X σ₀ u) (hc : Conv n m α δ ε η χ₀ h)
    (hT : IsDist T α δ) (sm : IsSmooth ε (σ₀ / 2) X) : Decodable χ₀ h O T σ₀ u δ := by
  have hε : 0 < (1 + ε) ^ n - 1 := hc.eps'_pos
  have large := le_trace_of_isSmooth (O := O) T hX hs hc hT sm
  refine (decodable_or T hX hs hc).resolve_right (not_or.2 ⟨large.not_gt, not_lt.2 ?_⟩)
  refine (frob_matJ_segQ_le T hX hs hc sm).trans ?_
  set Θ := (segQ χ₀ h O T σ₀ u).trace
  have small : 1200 * n * m * ((1 + ε) ^ n - 1) ≤ varpi δ / (2 * h) := by
    logs [hc.h_le_mul, hc.eps'_mul_le, hc.one_le_lenH]
  have root : varpi δ / (2 * h) ≤ √Θ := hc.sqrt_theta0 ▸ sqrt_le_sqrt large
  have n_pos : 0 < √n := by positivity
  calc √n * (30 * m * ((1 + ε) ^ n - 1) * √Θ) = 1200 * √n ^ 2 * m * ((1 + ε) ^ n - 1) * √Θ / (40 * √n) := by field
    _ ≤ √Θ * √Θ / (40 * √n) := by grw [sq_sqrt n.cast_nonneg, small.trans root]
    _ = Θ / (40 * √n) := by rw [mul_self_sqrt (hc.theta0_pos.le.trans large)]

omit hX hs hc in
/-- PAPER. P02 Lemma 21.3, parts (a) to (e), with the numbers of Convention 21.1. -/
theorem segment_properties {q : ℕ} [NeZero q] {O : Over X k q} (T : Test k m q p) (hX : IsDiscreteLattice X)
    (hs : IsSeg X σ₀ u) (hc : Conv n m α δ ε 0 (α / √2) (lenH m δ α)) (hT : IsDist T α δ) :
    let χ₀ := α / √2
    let h := lenH m δ α
    let Q := segQ χ₀ h O T σ₀ u
    (Decodable χ₀ h O T σ₀ u δ → ∀ y, ‖WithLp.toLp 2 (y - Q.col (.last n))‖ ≤ theta0 δ h / 80 →
      0 < y (.last n) ∧ ‖(y (.last n))⁻¹ • zPart y - u‖ < 1 / 4) ∧
    (Decodable χ₀ h O T σ₀ u δ ∨ Q.trace < theta0 δ h ∨ Q.trace / (40 * √n) < frob ((matJ u)ᵀ * Q)) ∧
    (Q.trace < theta0 δ h → ∃ μ ∈ ({log (√2 / cOf u), h} : Set ℝ),
      varpi δ / 4 ≤ |log (accProb O T (segConf χ₀ σ₀ u μ)) - log (F0 T (segConf χ₀ σ₀ u μ).rate)|) ∧
    (∀ w ∈ linearSpan (smoothTerm ε X (σ₀ / 2)),
      ‖lin Q (lin (matJ u) w)‖ ≤ 30 * m * ((1 + ε) ^ n - 1) * √Q.trace * ‖w‖) ∧
    (IsSmooth ε (σ₀ / 2) X → Decodable χ₀ h O T σ₀ u δ) :=
  ⟨fun hd _ => hd.read T hs hc, decodable_or T hX hs hc, flat_segment_exact T hX hs hc hT,
    fun _ => norm_segQ_matJ_le T hX hs hc, decodable_of_isSmooth T hX hs hc hT⟩

end QL.P02
