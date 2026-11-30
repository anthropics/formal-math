/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Sis.Gauss
public import QL.P02.Cut.Dilation
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.OpNorm
import QL.Analysis.Measure.Inequalities

/-! # Paper 2, proof of Proposition 7.2: the matrix `R` at a fixed width, its expectation and its truncation -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory Matrix

variable {n m : ℕ} {Z Tr : Type}

/-- `|wᵀ A v| ≤ c` for all unit vectors `w ∈ W` and `v`. -/
@[expose] def Blind (W : Submodule ℝ (Vec (Fin n))) (c : ℝ) (A : Pts n n) : Prop :=
  ∀ w ∈ W, ‖w‖ = 1 → ∀ v, ‖v‖ = 1 → |⟪tmul w v, A⟫_ℝ| ≤ c

theorem Blind.norm_transp_le {W c} {A : Pts n n} (h : Blind W c A) (hc : 0 ≤ c) {w} (hw : w ∈ W) :
    ‖A.transp w‖ ≤ c * ‖w‖ := by
  rw [← ofMat_mat A, transp_ofMat]
  refine norm_map_le_of_inner _ hc (fun x mem hx v hv => ?_) hw
  rw [← transp_ofMat, ofMat_mat, ← inner_tmul_eq_transp]
  exact le_of_abs_le (h x mem hx v hv)

theorem Blind.mono {W c c'} {A : Pts n n} (h : Blind W c A) (le : c ≤ c') : Blind W c' A :=
  fun w hw h₁ v h₂ => (h w hw h₁ v h₂).trans le

/-- It suffices to consider the unit vectors `v ∈ V`, if `wᵀ A v = 0` for `v ⊥ V`. -/
theorem Blind.of_orthogonal {W V : Submodule ℝ (Vec (Fin n))} {c} {A : Pts n n} (hc : 0 ≤ c)
    (inside : ∀ w ∈ W, ‖w‖ = 1 → ∀ v ∈ V, ‖v‖ = 1 → |⟪tmul w v, A⟫_ℝ| ≤ c)
    (outside : ∀ w ∈ W, ∀ v ∈ Vᗮ, ⟪tmul w v, A⟫_ℝ = 0) : Blind W c A := by
  intro w hw unit_w v unit_v
  simp only [inner_tmul_eq_transp] at *
  have mem : A.transp w ∈ V := V.orthogonal_orthogonal.le fun u hu => inner_eq_zero_symm.1 (outside w hw u hu)
  have norm_le : ‖A.transp w‖ ≤ c := by
    obtain zero | ne := eq_or_ne (A.transp w) 0
    · rwa [zero, norm_zero]
    · have along := inside w hw unit_w _ (V.smul_mem ‖A.transp w‖⁻¹ mem) (norm_smul_inv_norm ne)
      rwa [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 ne),
        abs_norm] at along
  grw [abs_real_inner_le_norm, unit_v, mul_one, norm_le]

/-- `X Xᵀ` -/
@[expose] def square (X : Pts n m) : Pts n n := ofMat (X.mat * X.matᵀ)

theorem norm_square_le (X : Pts n m) : ‖square X‖ ≤ ‖X‖ ^ 2 := norm_ofMat_mul_transpose_le X

/-- `wᵀ X Xᵀ v = ∑_l ⟨w ⊗ e_l, X⟩ ⟨v ⊗ e_l, X⟩` -/
theorem inner_tmul_square (w v : Vec (Fin n)) (X : Pts n m) : ⟪tmul w v, square X⟫_ℝ =
    ∑ l, ⟪tmul w (EuclideanSpace.single l 1), X⟫_ℝ * ⟪tmul v (EuclideanSpace.single l 1), X⟫_ℝ := by
  simp only [square, ofMat_mul_transpose, inner_sum, inner_tmul, inner_tmul_single]

theorem inner_one_square (X : Pts n m) : ⟪ofMat 1, square X⟫_ℝ = ‖X‖ ^ 2 := by
  rw [square, inner_ofMat_one, ← real_inner_self_eq_norm_sq, ← ofMat_mat X, inner_ofMat, mat_ofMat, trace_mul_comm]

theorem ofMat_projL_mul (B : List (QVec n)) (A : Matrix (Fin n) (Fin n) ℝ) (j) :
    ofMat (matR (projL B) * A) j = (spanL B).starProjection (ofMat A j) := (act_projL ..).symm ▸ rfl

/-- The Cauchy-Schwarz inequality for an event. -/
private theorem setIntegral_le {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (E : Set Ω) {g : Ω → ℝ} (hg : Integrable (fun w => g w ^ 2) μ) :
    ∫ w in E, g w ∂μ ≤ √(∫ w, g w ^ 2 ∂μ) * √(μ.real E) := by
  rw [← sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
  exact le_sqrt_of_sq_le
    (sq_setIntegral_le ((memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2 hg) E)

/-- The constant in the definition of `T` is large enough. -/
private theorem tail_le {y : ℕ} {x T : ℝ} (hy : 2 ≤ y) (hx : 1 ≤ x) (hT : 19 * (y + log x) ≤ T) :
    2 * (√2 ^ y * exp (-(π * T / 2))) ≤ (1e-5 / (y ^ 4 * x)) ^ 2 := by
  have root_le : √2 ^ y ≤ exp y := by logs
  have exp_le : exp (-(π * T / 2)) ≤ exp (-(28 * y)) / x ^ 2 := by logs
  have small : 2 * (exp y * exp (-(28 * y))) ≤ (1e-5 / y ^ 4) ^ 2 := by logs
  calc _ ≤ 2 * (exp y * (exp (-(28 * y)) / x ^ 2)) := by gcongr
    _ = 2 * (exp y * exp (-(28 * y))) / x ^ 2 := by ring
    _ ≤ (1e-5 / y ^ 4) ^ 2 / x ^ 2 := by gcongr
    _ = _ := by rw [← div_pow, div_div]

namespace Params

variable {h ε δ Υ C : ℝ} {b P η : ℚ} (hp : Params n m h ε δ b P η)
include hp

theorem two_le_mul : 2 ≤ n * m := by simpa using Nat.mul_le_mul hp.two_le hp.one_le

theorem le_cutoff (hΥ : 0 ≤ Υ) (hC : cT ≤ C) : 40 ≤ cutoff C n m δ Υ := by
  logs [cutoff, cT, hp.delta_le, 0 ≤ log (n * m * (Υ + 1) / δ)]

end Params

namespace Scheme

variable {S : Scheme n m Z} {B : List (QVec n)} {run : (Fin m → QVec n) → PMF (Option Z)} {h ε δ N σ μ Υ T C : ℝ}
  {b P η rs s : ℚ} {K : (Fin m → QVec n) → PMF Tr} {res : Tr → Option Z} {per : Tr → Fin m → Vec (Fin m)}
  {w : Raw n m (Option Z)} {y : Fin m → QVec n} {z : Z} {bit : Bool}

/-! ## What holds in every run -/

theorem matrix_none (e : w.o = none) : S.matrix B Υ σ bit w = 0 := by simp only [matrix, e]

theorem matrix_true (e : w.o = some z) : S.matrix B Υ σ true w =
    (2 * π * Υ) • ((S.pt σ w.y).mat * (S.pt σ w.y).matᵀ - (S.pt σ w.y').mat * (S.pt σ w.y').matᵀ) := by
  simp only [matrix, e, ite_true]

theorem matrix_false (e : w.o = some z) : S.matrix B Υ σ false w = (1.6 / n : ℝ) •
    ((2 * π) • vecMulVec (S.uhat σ z w.y).ofLp (S.uhat σ z w.y).ofLp - matR (projL B * S.sig z)) := by
  simp only [matrix, e, Bool.false_eq_true, ite_false]
  rfl

theorem inner_matrix_true (c : Pts n n) : ⟪c, ofMat (S.matrix B Υ σ true w)⟫_ℝ = 2 * π * Υ *
    (chi w.o * ⟪c, square (S.pt σ w.y)⟫_ℝ -
      chi w.o * ⟪c, square (S.pt σ w.y')⟫_ℝ) := by
  rcases e : w.o with _ | z
  · simp [matrix_none e, chi, ofMat_zero]
  · simp [matrix_true e, chi, square, ofMat_smul, ofMat_sub, inner_smul_right, inner_sub_right]

/-- `uᵀ χ (2π û ûᵀ - Σ) v`, where `Σ` is `Id` in Section 7 and `Σ_z / ‖z‖²` in Section 10. -/
@[expose] noncomputable def form (S : Scheme n m Z) (σ : ℝ) (u v : Vec (Fin n)) (w : Raw n m (Option Z)) : ℝ :=
  w.o.elim 0 fun z => 2 * π * (⟪u, S.uhat σ z w.y⟫_ℝ * ⟪v, S.uhat σ z w.y⟫_ℝ) - ⟪u, lin (matR (S.sig z)) v⟫_ℝ

theorem inner_matrix_false {u : Vec (Fin n)} (hu : u ∈ spanL B) (v) :
    ⟪tmul u v, ofMat (S.matrix B Υ σ false w)⟫_ℝ = 1.6 / n * S.form σ u v w := by
  unfold form
  rcases e : w.o with _ | z
  · simp [matrix_none e, ofMat_zero]
  · rw [matrix_false e, ofMat_smul, ofMat_sub, ofMat_smul, ofMat_vecMulVec, real_inner_smul_right, inner_sub_right,
      real_inner_smul_right, inner_tmul, inner_tmul_left, evalAt_ofMat, matR, Matrix.map_mul, lin_mul, act_projL,
      ← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hu, Option.elim_some]

theorem norm_matrix_true_le (hΥ : 0 ≤ Υ) :
    ‖ofMat (S.matrix B Υ σ true w)‖ ≤ 2 * π * Υ * (‖S.pt σ w.y‖ ^ 2 + ‖S.pt σ w.y'‖ ^ 2) := by
  rcases e : w.o with _ | z
  · rw [matrix_none e, ofMat_zero, norm_zero]; positivity
  · rw [matrix_true e, ofMat_smul, ofMat_sub, norm_smul, norm_of_nonneg (by positivity)]
    gcongr
    exact (norm_sub_le ..).trans (add_le_add (norm_ofMat_mul_transpose_le _) (norm_ofMat_mul_transpose_le _))

theorem vector_eq_some {u} : S.vector b s bit w = some u ↔
    bit = false ∧ ∃ z, w.o = some z ∧ u = S.comb z w.y ∧ normSq u ≤ (b * s) ^ 2 := by
  rw [vector, Option.filter_eq_some_iff, formed]
  cases w.o <;> cases bit <;> simp [eq_comm]

/-- The sure event. -/
theorem Hides.sure (hk : S.Hides B run K res per) {τ} (hτ : S.Occurs B K y τ) (ne : res τ ≠ none) (z : Z) :
    S.Hides B (fun _ => .pure (some z)) (fun _ => .pure ()) (fun _ => some z) fun _ => per τ where
  run_eq _ _ := (PMF.pure_map (fun _ => some z) ()).symm
  indep _ _ := hk.indep hτ ne
  le _ _ := hk.le hτ ne
  inv _ _ _ _ _ := rfl

private theorem ae_chi_pure_mul {ψ : Raw n m (Option Z) → ℝ} :
    (fun w => chi w.o * ψ w) =ᵐ[S.law B (fun _ => .pure (some z)) σ] ψ := PMF.ae_of_support _ fun w hw => by
  have outcome : w.o ∈ ((S.draw B σ).bind fun _ => .pure (some z)).support :=
    map_o_raw _ ▸ (PMF.mem_support_map_iff ..).2 ⟨w, hw, rfl⟩
  have answered : w.o = some z := by simpa using outcome
  simp [answered, chi]

private theorem succ_pure : S.succ B (fun _ => .pure (some z)) σ = 1 := by simp [succ, PMF.prob]

theorem Sound.valid (hs : S.Sound B run N h) (hw : S.Occurs B run w.y w.o) (hw' : S.Sample B w.y') : S.Valid B N w :=
  ⟨hw.sample, hw', fun _ e => hs.answer (e ▸ hw)⟩

namespace Answer

variable (hz : S.Answer B N y z)
include hz

theorem uhat_mem : S.uhat σ z y ∈ spanL B := smul_mem _ _ (mem_spanQ.1 (spanZ_le_spanQ hz.mem))

theorem norm_uhat_sq : ‖S.uhat σ z y‖ ^ 2 = normSq (S.comb z y) / (σ ^ 2 * S.nsq z) := by
  have : (0 : ℝ) < S.nsq z := mod_cast hz.nsq_pos
  rw [uhat, norm_smul, mul_pow, norm_vecR_sq, norm_eq_abs, sq_abs, inv_pow, mul_pow, sq_sqrt this.le, div_eq_inv_mul]

theorem norm_uhat_le (hσ : 0 < σ) : ‖S.uhat σ z y‖ ^ 2 ≤ N * ‖S.pt σ y‖ ^ 2 := by
  rw [hz.norm_uhat_sq, div_le_iff₀ (by positivity), pt, norm_smul, mul_pow, norm_eq_abs, sq_abs]
  refine hz.norm.trans_eq ?_
  field_simp

end Answer

/-- `‖û‖ = ‖u‖ / (s ‖z‖) > b / β ≥ √n` if `‖u‖ > b s`. -/
theorem Sound.sqrt_lt_norm_uhat (hs : S.Sound B run N h) (hn : S.Numbers B h ε δ b P η rs s)
    (hz : S.Occurs B run y (some z)) (long : (b * s) ^ 2 < normSq (S.comb z y)) : √n < ‖S.uhat s z y‖ := by
  have nsq_pos : (0 : ℝ) < S.nsq z := mod_cast (hs.answer hz).nsq_pos
  have bound_nonneg : (0 : ℝ) ≤ b * s := (mul_pos (one_pos.trans_le hn.one_le_b) hn.s_pos).le
  have norm_le : √(S.nsq z) ≤ h := sqrt_le_iff.2 ⟨zero_le_one.trans hn.one_le_h, hs.nsq_le hz⟩
  have lt_norm : b * s < ‖toSpace (S.comb z y)‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by
    rw [norm_vecR_sq]
    exact_mod_cast long)
  calc √n ≤ b / h := (le_div_iff₀' (one_pos.trans_le hn.one_le_h)).2 hn.le_b
    _ = b * s / (s * h) := by field
    _ ≤ b * s / (s * √(S.nsq z)) := by gcongr
    _ < ‖toSpace (S.comb z y)‖ / (s * √(S.nsq z)) := by gcongr
    _ = _ := by rw [uhat, norm_smul, norm_of_nonneg (by positivity), div_eq_inv_mul]

/-- The matrix for `𝔟 = 0` and `χ = 1` has the trace `1.6 (2π ‖û‖² - k) / n`. -/
theorem Sound.trace_matrix_false (hs : S.Sound B run N h) (hw : S.Occurs B run w.y w.o) (e : w.o = some z) :
    (S.matrix B Υ σ false w).trace = 1.6 / n * (2 * π * ‖S.uhat σ z w.y‖ ^ 2 - B.length) := by
  have sig : (matR (projL B * S.sig z)).trace = B.length := by
    rw [← AddMonoidHom.map_trace, hs.trace_sig (e ▸ hw), map_natCast]
  simp only [matrix_false e, trace_smul, trace_sub, sig, trace_vecMulVec, smul_eq_mul, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

namespace Valid

variable (hw : S.Valid B N w)
include hw

/-- The matrix for `𝔟 = 0` as it is written in Algorithm 10.9, with the factor `π_V` in front; `π_V û = û`. -/
theorem matrix_false_eq (e : w.o = some z) : S.matrix B Υ σ false w = (1.6 / n : ℝ) •
    (matR (projL B) * ((2 * π) • vecMulVec (S.uhat σ z w.y).ofLp (S.uhat σ z w.y).ofLp - matR (S.sig z))) := by
  have fixed : matR (projL B) *ᵥ (S.uhat σ z w.y).ofLp = (S.uhat σ z w.y).ofLp :=
    congrArg WithLp.ofLp ((act_projL ..).trans (starProjection_eq_self_iff.2 (hw.answer z e).uhat_mem))
  rw [matrix_false e, Matrix.mul_sub, Matrix.mul_smul, mul_vecMulVec, fixed, matR, Matrix.map_mul]

theorem norm_col_matrix_false_le (hN : 0 ≤ N) (hσ : 0 < σ) (j) :
    ‖ofMat (S.matrix B Υ σ false w) j‖ ≤ 1.6 / n * (N * (2 * π * ‖S.pt σ w.y‖ ^ 2 + 1)) := by
  rcases e : w.o with _ | z
  · rw [matrix_none e]
    exact norm_zero.trans_le (by positivity)
  have outer_le : ‖tmul (S.uhat σ z w.y) (S.uhat σ z w.y) j‖ ≤ N * ‖S.pt σ w.y‖ ^ 2 := by
    grw [PiLp.norm_apply_le, norm_tmul, ← sq, (hw.answer z e).norm_uhat_le hσ]
  have sig_le : ‖ofMat (matR (projL B * S.sig z)) j‖ ≤ N := by
    rw [matR, Matrix.map_mul, ofMat_projL_mul]
    exact (norm_starProjection_apply_le ..).trans
      ((Matrix.norm_col_le (matR (S.sig z)) j).trans (hw.answer z e).opNorm_sig)
  rw [matrix_false e, ofMat_smul, ofMat_sub, ofMat_smul, ofMat_vecMulVec, PiLp.smul_apply, norm_smul,
    norm_of_nonneg (by positivity)]
  gcongr
  grw [PiLp.sub_apply, norm_sub_le, PiLp.smul_apply, norm_smul, norm_of_nonneg two_pi_pos.le, outer_le, sig_le]
  exact le_of_eq (by ring)

/-- (Boundedness): the entries of `R` are bounded through `‖X‖²` and `‖X'‖²`, here at most `1.03 T`. -/
theorem abs_matrix_le (hn : 2 ≤ n) (hN : 1 ≤ N) (hσ : 0 < σ) (hΥ : 0 ≤ Υ) (hT : 40 ≤ T)
    (first : ‖S.pt σ w.y‖ ^ 2 ≤ 1.03 * T) (second : ‖S.pt σ w.y'‖ ^ 2 ≤ 1.03 * T) (i j) :
    |S.matrix B Υ σ bit w i j| ≤ N * (13 * (Υ + 1) * T) := by
  have two_le : (2 : ℝ) ≤ n := mod_cast hn
  have pi_le : π ≤ 3.15 := pi_lt_d2.le
  cases bit
  · calc _ ≤ 1.6 / n * (N * (2 * π * ‖S.pt σ w.y‖ ^ 2 + 1)) :=
          (PiLp.norm_apply_le (ofMat _ j) i).trans (hw.norm_col_matrix_false_le (by linarith) hσ j)
      _ ≤ 1.6 / 2 * (N * (2 * 3.15 * (1.03 * T) + 1)) := by gcongr
      _ = N * (0.8 * (6.489 * T + 1)) := by ring
      _ ≤ N * (13 * (0 + 1) * T) := by gcongr _ * ?_; linarith
      _ ≤ _ := by gcongr
  · calc _ ≤ 2 * π * Υ * (‖S.pt σ w.y‖ ^ 2 + ‖S.pt σ w.y'‖ ^ 2) :=
          (abs_apply_le_norm_ofMat ..).trans (norm_matrix_true_le hΥ)
      _ ≤ 2 * 3.15 * (Υ + 1) * (1.03 * T + 1.03 * T) := by gcongr; linarith
      _ = 1 * (12.978 * (Υ + 1) * T) := by ring
      _ ≤ _ := by gcongr; norm_num

theorem norm_matrix_le (hn : 2 ≤ n) (hN : 1 ≤ N) (hσ : 0 < σ) (hΥ : 0 ≤ Υ) :
    ‖ofMat (S.matrix B Υ σ bit w)‖ ≤ 8 * N * (Υ + 1) * S.size σ w := by
  cases bit
  · refine (PiLp.norm_le_sqrt_card_mul (by positivity) (hw.norm_col_matrix_false_le (by linarith) hσ)).trans ?_
    rw [Fintype.card_fin]
    logs [size, √n * (1.6 / n) ≤ 1.2]
  · exact (norm_matrix_true_le hΥ).trans (by logs [size])

/-- The vector that is returned lies in `M` and has norm at most `b s`. -/
theorem vector_mem (hbs : (0 : ℝ) ≤ b * s) {u} (e : S.vector b s bit w = some u) :
    toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ b * s := by
  obtain ⟨-, z, hz, rfl, le⟩ := vector_eq_some.1 e
  refine ⟨mem_spanZ.1 (hw.answer z hz).mem, le_of_sq_le_sq ?_ hbs⟩
  rw [norm_vecR_sq]
  exact_mod_cast le

end Valid

namespace Numbers

variable (hn : S.Numbers B h ε δ b P η rs s)
include hn

theorem mul_s_nonneg : (0 : ℝ) ≤ b * s := (mul_pos (one_pos.trans_le hn.one_le_b) hn.s_pos).le

/-- The columns of `R` lie in `V`. -/
theorem matrix_mem (hw : S.Valid B N w) : ofMat (S.matrix B Υ σ bit w) ∈ subTensor (spanL B) (Fin n) := by
  rcases e : w.o with _ | z
  · exact matrix_none e ▸ zero_mem _
  cases bit
  · rw [hw.matrix_false_eq e, ofMat_smul]
    exact smul_mem _ _ <| mem_subTensor.2 fun j => ofMat_projL_mul .. ▸ starProjection_apply_mem ..
  · rw [matrix_true e, ofMat_smul, ofMat_sub, ofMat_mul_transpose, ofMat_mul_transpose]
    exact smul_mem _ _ (sub_mem (sum_mem fun l _ => tmul_mem_subTensor (mem_subTensor.1 (hn.pt_mem hw.sample σ) l) _)
      (sum_mem fun l _ => tmul_mem_subTensor (mem_subTensor.1 (hn.pt_mem hw.sample' σ) l) _))

variable (hs : S.Sound B run N h)
include hs

theorem integrable_matrix (hσ : 0 < σ) (hΥ : 0 ≤ Υ) :
    Integrable (fun w => ofMat (S.matrix B Υ σ bit w)) (S.law B run σ) :=
  hn.integrable_of_le_size hσ _ fun _ hw hw' => (hs.valid hw hw').norm_matrix_le hn.two_le hs.one_le hσ hΥ

/-! ## The expectation of `R` -/

theorem inner_mean (hσ : 0 < σ) (hΥ : 0 ≤ Υ) (c : Pts n n) :
    ⟪c, S.mean B run Υ σ bit⟫_ℝ = ∫ w, ⟪c, ofMat (S.matrix B Υ σ bit w)⟫_ℝ ∂S.law B run σ :=
  (integral_inner (hn.integrable_matrix hs hσ hΥ) c).symm

omit hs in
private theorem integrable_chi_mul {run : (Fin m → QVec n) → PMF (Option Z)} (hσ : 0 < σ) (c : Pts n n) :
    Integrable (fun w => chi w.o * ⟪c, square (S.pt σ w.y)⟫_ℝ) (S.law B run σ) ∧
      Integrable (fun w => chi w.o * ⟪c, square (S.pt σ w.y')⟫_ℝ) (S.law B run σ) := by
  have le (o : Option Z) (X : Pts n m) : ‖chi o * ⟪c, square X⟫_ℝ‖ ≤ ‖c‖ * ‖X‖ ^ 2 := by
    rw [norm_mul, norm_of_nonneg (chi_mem o).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (chi_mem o).2).trans ((norm_inner_le_norm ..).trans ?_)
    grw [norm_square_le]
  constructor <;> refine hn.integrable_of_le_size hσ ‖c‖ fun w _ _ => (le ..).trans ?_
  · grw [(norm_sq_le_size w).1]
  · grw [(norm_sq_le_size w).2]

/-- The mean for `𝔟 = 1` is `Υ G(σ)` with `G(σ) = 2π (E[χ X Xᵀ] - F(σ) E[X Xᵀ])`, since `X'` is an independent copy
of `X`. -/
theorem inner_mean_true (hσ : 0 < σ) (hΥ : 0 ≤ Υ) (c : Pts n n) : ⟪c, S.mean B run Υ σ true⟫_ℝ = Υ * (2 * π *
    (∫ w, chi w.o * ⟪c, square (S.pt σ w.y)⟫_ℝ ∂S.law B run σ -
      S.succ B run σ * ∫ w, ⟪c, square (S.pt σ w.y)⟫_ℝ ∂S.law B run σ)) := by
  obtain ⟨first, second⟩ := integrable_chi_mul hn (run := run) hσ c
  simp only [hn.inner_mean hs hσ hΥ, inner_matrix_true, integral_const_mul]
  rw [integral_sub first second, integral_chi_mul_y' (ψ := fun y => ⟪c, square (S.pt σ y)⟫_ℝ) second]
  ring

/-- The derivative: `σ F'(σ) = tr G(σ)`. -/
theorem hasDerivAt_succ (l : ℝ) :
    HasDerivAt (fun l => S.succ B run (s * exp l)) ⟪ofMat 1, S.mean B run 1 (s * exp l) true⟫_ℝ l := by
  have hσ : 0 < s * exp l := mul_pos hn.s_pos (exp_pos l)
  have first := (integrable_chi_mul hn (run := run) hσ (ofMat 1)).1
  rw [hn.inner_mean_true hs hσ zero_le_one, one_mul,
    integral_chi_mul_y (ψ := fun y => ⟪ofMat 1, square (S.pt (s * exp l) y)⟫_ℝ) first]
  simp only [inner_one_square, succ, PMF.pr_bind]
  rw [integral_y fun y => ‖S.pt (s * exp l) y‖ ^ 2]
  exact hn.hasDerivAt_ex_draw hn.s_pos (fun y => ⟨PMF.pr_nonneg .., PMF.pr_le_one ..⟩) l

omit hs in
/-- `|wᵀ E[χ (2π X Xᵀ - m Id)] v| ≤ 9 m ε̄`, by Lemma 5.5 for `w ⊗ e_l` and `v ⊗ e_l`. -/
private theorem abs_integral_chi_mul_le [Countable Tr] (hk : S.Hides B run K res per) (hμ : 1 ≤ μ) {u v : Vec (Fin n)}
    (hu : u ∈ smoothSpan ε B s P) (h₁ : ‖u‖ = 1) (h₂ : ‖v‖ = 1) :
    |2 * π * ∫ w, chi w.o * ⟪tmul u v, square (S.pt (μ * s) w.y)⟫_ℝ ∂S.law B run (μ * s) -
      m * ⟪u, v⟫_ℝ * S.succ B run (μ * s)| ≤ 9 * m * epsBar n m ε ^ (μ ^ 2) := by
  have hσ : 0 < μ * s := hn.mul_s_pos hμ
  have he : 0 ≤ epsBar n m ε ^ (μ ^ 2) := rpow_nonneg hn.epsBar_nonneg _
  let col (x : Vec (Fin n)) (l : Fin m) : Pts n m := tmul x (EuclideanSpace.single l 1)
  let term (l) := S.pairing (μ * s) (fun _ => col u l) fun _ => col v l
  have norm_mul_mem (l) : ‖col u l‖ * ‖col v l‖ ∈ Set.Ioc 0 1 := by simp [col, norm_tmul, h₁, h₂]
  have column (l) : |∫ w, term l w ∂S.law B run (μ * s)| ≤ 2 * π * epsBar n m ε ^ (μ ^ 2) * 1 * (1 + 0.4) := by
    let p := (subTensor (smoothSpan ε B s P) (Fin m))ᗮ.starProjection (col v l)
    have norm_le : ‖p‖ ≤ 1 := (norm_starProjection_apply_le ..).trans_eq ((norm_tmul_single ..).trans h₂)
    have inner_le (X) : |⟪p, X⟫_ℝ| ≤ ‖X‖ :=
      (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_left (norm_nonneg _) norm_le)
    refine (hn.stein_sum hk hμ _ _ (g := fun X => |⟪p, X⟫_ℝ|) (fun _ => abs_nonneg _) inner_le zero_le_one
      fun _ _ _ => ⟨tmul_mem_subTensor hu _, norm_mul_mem l, fun X => ?_⟩).trans (mul_le_mul_of_nonneg_left
        (hn.integral_one_add_le hσ (fun X => (abs_abs _).trans_le (inner_le X)) (by norm_num) ?_) (by positivity))
    · rw [norm_tmul_single, h₂, one_mul, inner_starProjection_left_eq_right]
    · simp only [sq_abs]
      calc _ ≤ ‖p‖ ^ 2 / (2 * π) := (hn.gaussSample_y hσ).integral_inner_sq_le p
        _ ≤ 1 ^ 2 / (2 * π) := by gcongr
        _ ≤ 0.4 ^ 2 := by logs
  have sum_eq (w : Raw n m (Option Z)) : ∑ l, term l w = 2 * π * (chi w.o *
      ⟪tmul u v, square (S.pt (μ * s) w.y)⟫_ℝ) - m * ⟪u, v⟫_ℝ * chi w.o := by
    cases e : w.o <;> simp [term, pairing, col, e, chi, inner_tmul_square, inner_tmul, Finset.mul_sum]
  rw [succ_eq_integral, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((integrable_chi_mul hn hσ _).1.const_mul _) (integrable_chi.const_mul _)]
  simp only [← sum_eq]
  rw [integral_finsetSum _ fun l _ => hn.integrable_pairing hσ zero_le_one fun _ _ _ => (norm_mul_mem l).2]
  calc _ ≤ ∑ _l : Fin m, 2 * π * epsBar n m ε ^ (μ ^ 2) * 1 * (1 + 0.4) :=
        (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => column l)
    _ = 2 * π * m * 1.4 * epsBar n m ε ^ (μ ^ 2) := by simp; ring
    _ ≤ 9 * m * epsBar n m ε ^ (μ ^ 2) := by logs

/-- (Orthogonality) for `Υ G`. -/
theorem blind_mean_true [Countable Tr] (hk : S.Hides B run K res per) (hμ : 1 ≤ μ) (hΥ : 0 ≤ Υ) :
    Blind (smoothSpan ε B s P) (Υ * (18 * m * epsBar n m ε ^ (μ ^ 2))) (S.mean B run Υ (μ * s) true) := by
  intro u hu h₁ v h₂
  have hσ : 0 < μ * s := hn.mul_s_pos hμ
  have he : 0 ≤ epsBar n m ε ^ (μ ^ 2) := rpow_nonneg hn.epsBar_nonneg _
  have event := abs_integral_chi_mul_le hn hk hμ hu h₁ h₂
  rw [hn.inner_mean_true hs hσ hΥ, abs_mul, abs_of_nonneg hΥ]
  gcongr
  by_cases occurs : ∃ y τ, S.Occurs B K y τ ∧ res τ ≠ none
  · obtain ⟨y, τ, hτ, ne⟩ := occurs
    obtain ⟨z, -⟩ := Option.ne_none_iff_exists.1 ne
    have sure := abs_integral_chi_mul_le hn (hk.sure hτ ne z) hμ hu h₁ h₂
    simp only [integral_congr_ae ae_chi_pure_mul, succ_pure, mul_one] at sure
    rw [integral_y fun y => ⟪tmul u v, square (S.pt (μ * s) y)⟫_ℝ] at sure ⊢
    generalize (integral (S.law B run (μ * s)) _ : ℝ) = a at event ⊢
    generalize (S.draw B (μ * s)).expectation _ = a' at sure ⊢
    calc _ = |(2 * π * a - m * ⟪u, v⟫_ℝ * S.succ B run (μ * s)) -
          S.succ B run (μ * s) * (2 * π * a' - m * ⟪u, v⟫_ℝ)| := by congr 1; ring
      _ ≤ 9 * m * epsBar n m ε ^ (μ ^ 2) + 1 * (9 * m * epsBar n m ε ^ (μ ^ 2)) := by
          grw [abs_sub, abs_mul, event, sure, abs_of_nonneg succ_mem.1, succ_mem.2]
      _ = _ := by ring
  · have never : ∀ᵐ w ∂S.law B run (μ * s), chi w.o = 0 := (hn.ae_law hσ).mono fun w hw => by
      obtain ⟨τ, hτ, e⟩ := (PMF.mem_support_map_iff ..).1 (hk.run_eq _ hw.1.sample ▸ hw.1.mem)
      rw [← e, not_not.1 fun ne => occurs ⟨_, τ, ⟨hw.1.sample, hτ⟩, ne⟩, chi, Option.elim_none]
    rw [succ_eq_integral, integral_congr_ae never,
      integral_congr_ae (g := fun _ => 0) (never.mono fun w e => by simp [e])]
    simp only [integral_zero, zero_mul, sub_zero, mul_zero, abs_zero]
    positivity

theorem inner_mean_false (hσ : 0 < σ) {u : Vec (Fin n)} (hu : u ∈ spanL B) (v) :
    ⟪tmul u v, S.mean B run 0 σ false⟫_ℝ = 1.6 / n * ∫ w, S.form σ u v w ∂S.law B run σ := by
  simp only [hn.inner_mean hs hσ le_rfl, inner_matrix_false hu, integral_const_mul]

/-- (Orthogonality) for `𝔟 = 0`: Lemma 5.5 for tensors `f`, `f'` with `⟨u, û⟩ = ⟨f, X⟩` and `⟨v, û⟩ = ⟨f', X⟩`. -/
theorem abs_integral_form_le [Countable Tr] (hk : S.Hides B run K res per) (hμ : 1 ≤ μ) {u v : Vec (Fin n)}
    (f f' : Z → Pts n m) {g : Pts n m → ℝ} (g_nonneg : ∀ X, 0 ≤ g X) (g_le : ∀ X, g X ≤ ‖X‖)
    (hf : ∀ y z, S.Occurs B run y (some z) → f z ∈ subTensor (smoothSpan ε B s P) (Fin m) ∧
      ‖f z‖ * ‖f' z‖ ∈ Set.Ioc 0 N ∧
      ∀ X, |⟪f' z, (subTensor (smoothSpan ε B s P) (Fin m))ᗮ.starProjection X⟫_ℝ| ≤ ‖f' z‖ * g X)
    (inner : ∀ y z, S.Occurs B run y (some z) → ⟪u, S.uhat (μ * s) z y⟫_ℝ = ⟪f z, S.pt (μ * s) y⟫_ℝ ∧
      ⟪v, S.uhat (μ * s) z y⟫_ℝ = ⟪f' z, S.pt (μ * s) y⟫_ℝ ∧ ⟪u, lin (matR (S.sig z)) v⟫_ℝ = ⟪f z, f' z⟫_ℝ) :
    |∫ w, S.form (μ * s) u v w ∂S.law B run (μ * s)| ≤
      2 * π * epsBar n m ε ^ (μ ^ 2) * N * ∫ w, 1 + g (S.pt (μ * s) w.y) ∂S.law B run (μ * s) := by
  have entry : S.form (μ * s) u v =ᵐ[S.law B run (μ * s)] S.pairing (μ * s) f f' := by
    refine (hn.ae_law (hn.mul_s_pos hμ)).mono fun w hw => ?_
    rw [form, pairing]
    rcases e : w.o with _ | z
    · rfl
    · obtain ⟨first, second, third⟩ := inner _ z (e ▸ hw.1)
      simp only [Option.elim_some, first, second, third]
  rw [integral_congr_ae entry]
  exact hn.stein_sum hk hμ f f' g_nonneg g_le (zero_le_one.trans hs.one_le) hf

/-! ## The truncation -/

omit hs in
/-- `Pr[ℰ] ≤ 2 · 2^(m n / 2) e^(-π T / 2)` -/
theorem real_large_le (hσ : 0 < σ) (T : ℝ) :
    (S.law B run σ).real {w | S.Large T σ w} ≤ 2 * (√2 ^ (n * m) * exp (-(π * T / 2))) :=
  (measureReal_union_le _ _).trans <| (add_le_add ((hn.gaussSample_y hσ).real_lt_norm_sq_le T)
    ((hn.gaussSample_y' hσ).real_lt_norm_sq_le T)).trans_eq (two_mul _).symm

omit hs in
private theorem integral_size_sq_le (hσ : 0 < σ) : Integrable (fun w => S.size σ w ^ 2) (S.law B run σ) ∧
    ∫ w, S.size σ w ^ 2 ∂S.law B run σ ≤ (1.5 * (n * m)) ^ 2 := by
  have first := hn.gaussSample_y (K := run) hσ
  have second := hn.gaussSample_y' (K := run) hσ
  have part : Integrable (fun w => 1 + ‖S.pt σ w.y‖ ^ 4) (S.law B run σ) :=
    (integrable_const 1).add (first.integrable_norm_pow 4)
  have bound : Integrable (fun w => 3 * (1 + ‖S.pt σ w.y‖ ^ 4 + ‖S.pt σ w.y'‖ ^ 4)) (S.law B run σ) :=
    (part.add (second.integrable_norm_pow 4)).const_mul 3
  have le (w : Raw n m (Option Z)) : S.size σ w ^ 2 ≤ 3 * (1 + ‖S.pt σ w.y‖ ^ 4 + ‖S.pt σ w.y'‖ ^ 4) := by
    unfold size
    nlinarith [sq_nonneg (1 - ‖S.pt σ w.y‖ ^ 2), sq_nonneg (1 - ‖S.pt σ w.y'‖ ^ 2),
      sq_nonneg (‖S.pt σ w.y‖ ^ 2 - ‖S.pt σ w.y'‖ ^ 2)]
  have int : Integrable (fun w => S.size σ w ^ 2) (S.law B run σ) := bound.mono'
    Measurable.of_discrete.aestronglyMeasurable (ae_of_all _ fun w => (norm_of_nonneg (sq_nonneg _)).trans_le (le w))
  refine ⟨int, (integral_mono int bound le).trans ?_⟩
  have two_le : (2 : ℝ) ≤ (n * m : ℕ) := mod_cast hn.two_le_mul
  rw [integral_const_mul, integral_add part (second.integrable_norm_pow 4),
    integral_add (integrable_const _) (first.integrable_norm_pow 4), ← Nat.cast_mul]
  grw [first.integral_norm_pow_four_le, second.integral_norm_pow_four_le]
  have four_le : (2 : ℝ) ^ 2 ≤ (n * m : ℕ) ^ 2 := by gcongr
  simp only [integral_const, probReal_univ, one_smul]
  linarith

/-- `E ‖R‖_F² ≤ C (Υ + 1)² (m n)²`, with `C = 144 N²`. -/
theorem integral_norm_matrix_sq_le (hσ : 0 < σ) (hΥ : 0 ≤ Υ) :
    Integrable (fun w => ‖ofMat (S.matrix B Υ σ bit w)‖ ^ 2) (S.law B run σ) ∧
      ∫ w, ‖ofMat (S.matrix B Υ σ bit w)‖ ^ 2 ∂S.law B run σ ≤ (12 * N * (Υ + 1) * (n * m)) ^ 2 := by
  obtain ⟨size_int, size_le⟩ := integral_size_sq_le hn (run := run) hσ
  have le : ∀ᵐ w ∂S.law B run σ, ‖ofMat (S.matrix B Υ σ bit w)‖ ^ 2 ≤ (8 * N * (Υ + 1)) ^ 2 * S.size σ w ^ 2 :=
    (hn.ae_law hσ).mono fun w hw => (pow_le_pow_left₀ (norm_nonneg _)
      ((hs.valid hw.1 hw.2).norm_matrix_le hn.two_le hs.one_le hσ hΥ) 2).trans_eq (mul_pow ..)
  have int : Integrable (fun w => ‖ofMat (S.matrix B Υ σ bit w)‖ ^ 2) (S.law B run σ) :=
    (size_int.const_mul _).mono' Measurable.of_discrete.aestronglyMeasurable
      (le.mono fun w hw => (norm_of_nonneg (sq_nonneg _)).trans_le hw)
  refine ⟨int, (integral_mono_ae int (size_int.const_mul _) le).trans ?_⟩
  grw [integral_const_mul, size_le]
  exact le_of_eq (by ring)

/-- At every width, step 5 changes the expected matrix by a matrix of Frobenius norm at most `10⁻⁴ δ / n²`. -/
theorem norm_mean_sub_le (hσ : 0 < σ) (hΥ : 0 ≤ Υ) (hC : cT ≤ C) (hT : cutoff C n m δ Υ / 1.03 ≤ T) :
    ‖S.mean B run Υ σ bit - ∫ w, ofMat (S.out B b s Υ T σ bit w).1 ∂S.law B run σ‖ ≤ 1e-4 * δ / n ^ 2 := by
  have int : Integrable (fun w => ofMat (S.matrix B Υ σ bit w)) (S.law B run σ) := hn.integrable_matrix hs hσ hΥ
  have out_eq (w) : ofMat (S.out B b s Υ T σ bit w).1 =
      {w | S.Large T σ w}ᶜ.indicator (fun w => ofMat (S.matrix B Υ σ bit w)) w := by
    by_cases hw : S.Large T σ w <;> simp [out, hw, ofMat_zero]
  have arg : 1 ≤ n * m * (Υ + 1) / δ := by logs [hn.two_le, hn.one_le, hn.delta_pos, hn.delta_le]
  have cutoff_ge : 19 * ((n * m : ℕ) + log (n * m * (Υ + 1) / δ)) ≤ T := by
    logs [cutoff, cT, log_nonneg arg]
  have tail : (S.law B run σ).real {w | S.Large T σ w} ≤ (1e-5 / ((n * m : ℕ) ^ 4 * (n * m * (Υ + 1) / δ))) ^ 2 :=
    (hn.real_large_le hσ T).trans (tail_le hn.two_le_mul arg cutoff_ge)
  obtain ⟨sq_int, sq_le⟩ := hn.integral_norm_matrix_sq_le hs hσ hΥ (bit := bit)
  simp only [out_eq, integral_indicator MeasurableSet.of_discrete]
  rw [mean, ← integral_add_compl (s := {w | S.Large T σ w}) .of_discrete int, add_sub_cancel_right]
  calc _ ≤ ∫ w in {w | S.Large T σ w}, ‖ofMat (S.matrix B Υ σ bit w)‖ ∂S.law B run σ := norm_integral_le_integral_norm _
    _ ≤ √_ * √_ := setIntegral_le _ sq_int
    _ ≤ 12 * N * (Υ + 1) * (n * m) * (1e-5 / ((n * m : ℕ) ^ 4 * (n * m * (Υ + 1) / δ))) := by
        grw [sq_le, tail, sqrt_sq (by positivity), sqrt_sq (by positivity)]
    _ = 1.2e-4 * N * δ / (n * m) ^ 4 := by push_cast; field
    _ ≤ 1e-4 * δ / n ^ 2 := by logs [hs.le, hn.two_le, hn.one_le, hn.delta_pos]

end Numbers

end Scheme

end QL.P02
