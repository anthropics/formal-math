/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Sis.Scheme
import QL.Num.Logs.Basic
import QL.P02.Hidden
import QL.Lattice.Gauss.Tail.Width
import QL.Gauss.Family.Score
import QL.Prob.Measure.Bounded
import QL.Analysis.Measure.Inequalities
public import QL.Prob.Pmf.TwoSteps
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Prob.Distance.Rules
import QL.Prob.Distance.Score

/-! # Paper 2, proof of Proposition 7.2: moments, sums over the transcripts, the derivative in the width -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule MeasureTheory

/-! ## General facts on integrals -/

section
variable {Ω α : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

/-- A bound on every fiber of a map to a countable set is summed. -/
theorem abs_integral_le_of_fibres [DiscreteMeasurableSpace Ω] [Countable α] (φ : Ω → α) (hf : Integrable f μ)
    (hg : Integrable g μ)
    (h : ∀ a, |∫ w in {w | φ w = a}, f w ∂μ| ≤ ∫ w in {w | φ w = a}, g w ∂μ) : |∫ w, f w ∂μ| ≤ ∫ w, g w ∂μ := by
  have sum {f : Ω → ℝ} (hf : Integrable f μ) : HasSum (fun a => ∫ w in {w | φ w = a}, f w ∂μ) (∫ w, f w ∂μ) := by
    have cover : ⋃ a, {w | φ w = a} = Set.univ := Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 ⟨φ w, rfl⟩
    rw [← setIntegral_univ, ← cover]
    exact hasSum_integral_iUnion (fun _ => .of_discrete)
      (fun a a' ne => Set.disjoint_left.2 fun w e e' => ne (e.symm.trans e')) hf.integrableOn
  exact abs_le.2 ⟨hasSum_le (fun a => (abs_le.1 (h a)).1) (sum hg).neg (sum hf),
    hasSum_le (fun a => (abs_le.1 (h a)).2) (sum hf) (sum hg)⟩

/-- `E g ≤ γ` if `E g² ≤ γ²`. -/
theorem integral_le_of_sq_le [IsProbabilityMeasure μ] {γ : ℝ} (hγ : 0 < γ) (hg : Integrable g μ)
    (hg' : Integrable (fun w => g w ^ 2) μ) (le : ∫ w, g w ^ 2 ∂μ ≤ γ ^ 2) : ∫ w, g w ∂μ ≤ γ :=
  (integral_mono hg hg.abs fun _ => le_abs_self _).trans
    ((integral_abs_le_sqrt ((memLp_two_iff_integrable_sq hg.1).2 hg')).trans (sqrt_le_iff.2 ⟨hγ.le, le⟩))

/-- The expectation along two steps. -/
theorem integral_toMeasure_bind (ν : PMF α) (κ : α → PMF Ω) (hf : Integrable f (ν.bind κ).toMeasure) :
    ∫ w, f w ∂(ν.bind κ).toMeasure = ν.expectation fun a => ∫ w, f w ∂(κ a).toMeasure := by
  rw [← PMF.mix_toMeasure] at hf ⊢
  exact PMF.integral_mix _ _ hf

end

/-! ## Samples from a discrete Gaussian -/

section
variable {Ω F : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [NormedAddCommGroup F] {P : PMF Ω} {X : Ω → F}
  {r : ℕ}

/-- `X` is a sample from `D_Γ` for a lattice `Γ` of rank at most `r`. -/
@[expose] def GaussSample (P : PMF Ω) (X : Ω → F) (r : ℕ) : Prop :=
  ∃ Γ, IsDiscreteLattice Γ ∧ latticeRank Γ ≤ r ∧ P.map X = cosetLaw Γ 1 0

namespace GaussSample

private theorem integral_eq {Γ} (e : P.map X = cosetLaw Γ 1 0) (f : F → ℝ) :
    ∫ w, f (X w) ∂P.toMeasure = (cosetLaw Γ 1 0).expectation f := by rw [← e, PMF.ex_map_eq, PMF.integral_eq_ex]

private theorem integrable_comp {Γ} (e : P.map X = cosetLaw Γ 1 0) {f : F → ℝ} (hf : (cosetLaw Γ 1 0).HasEx f) :
    Integrable (fun w => f (X w)) P.toMeasure := (PMF.integrable_iff_summable _).2 (PMF.HasEx.map_iff.1 (e ▸ hf))

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (h : GaussSample P X r)
include h

theorem integrable_norm_pow (k : ℕ) : Integrable (fun w => ‖X w‖ ^ k) P.toMeasure := by
  obtain ⟨Γ, hΓ, -, e⟩ := h
  exact integrable_comp (f := (‖·‖ ^ k)) e ((Mild.id.norm.pow k).summable_cosetLaw hΓ one_pos 0)

/-- Fact 2.3 (c): `E ⟨p, X⟩² ≤ ‖p‖² / 2π`. -/
theorem integral_inner_sq_le (p : F) : ∫ w, ⟪p, X w⟫_ℝ ^ 2 ∂P.toMeasure ≤ ‖p‖ ^ 2 / (2 * π) := by
  obtain ⟨Γ, hΓ, -, e⟩ := h
  rw [integral_eq e fun x => ⟪p, x⟫_ℝ ^ 2]
  simpa [real_inner_comm p] using (cosetLaw_ex_pow hΓ one_pos p).1

/-- Fact 2.3 (c): `E ‖X‖² ≤ r / 2π`. -/
theorem integral_norm_sq_le : ∫ w, ‖X w‖ ^ 2 ∂P.toMeasure ≤ r / (2 * π) := by
  obtain ⟨Γ, hΓ, hr, e⟩ := h
  obtain ⟨-, -, second_moment, -⟩ := cosetLaw_ex_pow hΓ one_pos 0
  grw [integral_eq e fun x => ‖x‖ ^ 2, second_moment, one_pow, mul_one, hr]

/-- Fact 2.3 (c): `E ‖X‖⁴ ≤ 0.235 r²`. -/
theorem integral_norm_pow_four_le : ∫ w, ‖X w‖ ^ 4 ∂P.toMeasure ≤ 0.235 * r ^ 2 := by
  obtain ⟨Γ, hΓ, hr, e⟩ := h
  obtain ⟨-, -, -, fourth_moment⟩ := cosetLaw_ex_pow hΓ one_pos 0
  grw [integral_eq e fun x => ‖x‖ ^ 4, fourth_moment, one_pow, mul_one, hr]

/-- Fact 2.3 (c) and Markov's inequality: `Pr[‖X‖² > T] ≤ 2^(r / 2) e^(-π T / 2)`. -/
theorem real_lt_norm_sq_le (T : ℝ) : P.toMeasure.real {w | T < ‖X w‖ ^ 2} ≤ √2 ^ r * exp (-(π * T / 2)) := by
  obtain ⟨Γ, hΓ, hr, e⟩ := h
  obtain ⟨-, -, summable, moment⟩ := cosetLaw_ex_exp hΓ one_pos 0
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]
  calc _ ≤ exp (π * T / 2) * P.toMeasure.real {w | exp (π * T / 2) ≤ exp (π * ‖X w‖ ^ 2 / (2 * 1 ^ 2))} := by
        refine mul_le_mul_of_nonneg_left (measureReal_mono fun w hw => ?_) (exp_pos _).le
        simp only [Set.mem_ofPred_eq, one_pow, mul_one] at hw ⊢
        gcongr
    _ ≤ ∫ w, exp (π * ‖X w‖ ^ 2 / (2 * 1 ^ 2)) ∂P.toMeasure :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (exp_pos _).le) (integrable_comp e summable) _
    _ ≤ √2 ^ latticeRank Γ := (integral_eq e _).trans_le moment
    _ ≤ √2 ^ r := pow_le_pow_right₀ (by simp) hr

end GaussSample

end

/-- Lemma 5.5 for `p / ‖p‖` and `p' / ‖p'‖`, multiplied by `2π ‖p‖ ‖p'‖`. -/
theorem CondGauss.stein_mul {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {N : Submodule ℤ V} {ν : Measure V} [IsFiniteMeasure ν]
    (hN : IsDiscreteLattice N) (h : CondGauss N ν) (mom : Integrable (fun x => ‖x‖ ^ 2) ν) {e : ℝ}
    (he : gaussianMass √2 ((dual N : Set V) \ {0}) ≤ e) (he' : e ≤ 1 / 2) {p p' : V} (hp : p ∈ linearSpan N)
    (ne : p ≠ 0) (ne' : p' ≠ 0) :
    |∫ g, 2 * π * (⟪p, g⟫_ℝ * ⟪p', g⟫_ℝ) - ⟪p, p'⟫_ℝ ∂ν| ≤
      2 * π * e * ∫ g, ‖p‖ * (‖p'‖ + |⟪p', (linearSpan N)ᗮ.starProjection g⟫_ℝ|) ∂ν := by
  have unit := h.stein hN mom he he' (p' := ‖p'‖⁻¹ • p') (smul_mem _ ‖p‖⁻¹ hp) (norm_smul_inv_norm (𝕜 := ℝ) ne)
    (norm_smul_inv_norm (𝕜 := ℝ) ne') 0
  have left (g : V) : 2 * π * (⟪p, g⟫_ℝ * ⟪p', g⟫_ℝ) - ⟪p, p'⟫_ℝ = 2 * π * (‖p‖ * ‖p'‖) *
      (⟪‖p‖⁻¹ • p, g⟫_ℝ * ⟪‖p'‖⁻¹ • p', g + 0⟫_ℝ - ⟪‖p‖⁻¹ • p, ‖p'‖⁻¹ • p'⟫_ℝ / (2 * π)) := by
    simp only [real_inner_smul_left, real_inner_smul_right, add_zero]
    field_simp
  have right (g : V) : ‖p‖ * (‖p'‖ + |⟪p', (linearSpan N)ᗮ.starProjection g⟫_ℝ|) =
      ‖p‖ * ‖p'‖ * (1 + |⟪‖p'‖⁻¹ • p', (linearSpan N)ᗮ.starProjection g + 0⟫_ℝ|) := by
    simp only [real_inner_smul_left, add_zero, abs_mul, abs_inv, abs_norm]
    field_simp
  simp only [left, right, integral_const_mul]
  rw [abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left unit (by positivity)).trans_eq (by ring)

/-- By Lemma 5.7 the probability of every event has a derivative in `ln σ` of absolute value at most `2 E |τ|`, where
`|τ| = 2π ‖y / σ‖²` (proof of Proposition A.4). -/
theorem tv_cosetLaw_le_of_score {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : Submodule ℤ F} (hΛ : IsDiscreteLattice Λ) {σ σ' C : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (score : ∀ s > 0, ((cosetLaw Λ s 0).expectation fun x => 2 * π * ‖s⁻¹ • x‖ ^ 2) ≤ C) :
    (cosetLaw Λ σ 0).totalVariation (cosetLaw Λ σ' 0) ≤ 2 * C * |log (σ' / σ)| := by
  refine PMF.tv_le_of_hasDerivAt_scale (μ := fun σ => cosetLaw Λ σ 0) hσ hσ' fun A l _ => ?_
  have h01 := A.indicator_one_mem_Icc
  refine ⟨_, hasDerivAt_ex_cosetLaw hΛ hσ h01 l, ?_⟩
  have width_pos : 0 < σ * exp l := by positivity
  have mean_le := score _ width_pos
  rw [PMF.ex_const_mul] at mean_le
  have cov := PMF.abs_cov_le_ex_abs (μ := cosetLaw Λ (σ * exp l) 0) (f := fun x => ‖(σ * exp l)⁻¹ • x‖ ^ 2) h01
    (Mild.summable_cosetLaw hΛ width_pos (by fun_prop) 0) 0
  simp only [PMF.cov, sub_zero, abs_sq] at cov
  grw [abs_mul, abs_of_pos two_pi_pos, cov, mean_le]
  linarith [(mul_nonneg two_pi_pos.le ((abs_nonneg _).trans cov)).trans mean_le]

variable {n m : ℕ} {Z Tr T : Type}

private theorem abs_pairing_le (p p' X : Pts n m) :
    |2 * π * (⟪p, X⟫_ℝ * ⟪p', X⟫_ℝ) - ⟪p, p'⟫_ℝ| ≤ ‖p‖ * ‖p'‖ * (2 * π * ‖X‖ ^ 2 + 1) := by
  grw [abs_sub, abs_mul, abs_mul (inner ..), abs_of_pos two_pi_pos, abs_real_inner_le_norm, abs_real_inner_le_norm,
    abs_real_inner_le_norm]
  exact le_of_eq (by ring)

theorem chi_mem (o : Option Z) : chi o ∈ Set.Icc 0 1 := by cases o <;> simp [chi]

theorem integral_chi {Ω : Type} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (P : PMF Ω) (o : Ω → Option Z) :
    ∫ w, chi (o w) ∂P.toMeasure = (P.map o).prob {o | o ≠ none} := by
  rw [PMF.pr_map, ← PMF.real_toMeasure _ .of_discrete, ← integral_indicator_one .of_discrete]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  cases e : o w <;> simp [chi, e]

namespace Scheme

variable {S : Scheme n m Z} {B : List (QVec n)} {run : (Fin m → QVec n) → PMF (Option Z)} {h ε δ σ μ : ℝ}
  {b P η rs s : ℚ} {K : (Fin m → QVec n) → PMF Tr} {res : Tr → Option Z} {per : Tr → Fin m → Vec (Fin m)}

theorem succ_eq_integral : S.succ B run σ = ∫ w, chi w.o ∂S.law B run σ := by rw [integral_chi, map_o_raw, succ]

theorem integrable_chi : Integrable (fun w => chi w.o) (S.law B run σ) :=
  .of_mem_Icc 0 1 Measurable.of_discrete.aemeasurable (.of_forall fun _ => chi_mem _)

theorem succ_mem : S.succ B run σ ∈ Set.Icc 0 1 := PMF.pr_mem_Icc ..

theorem integral_y {K : (Fin m → QVec n) → PMF T} (ψ : (Fin m → QVec n) → ℝ) :
    ∫ w, ψ w.y ∂S.law B K σ = (S.draw B σ).expectation ψ := by
  rw [← map_y_raw K, PMF.ex_map_eq, PMF.integral_eq_ex]

/-- Given `y`, the bit `χ` is averaged out. -/
theorem integral_chi_mul_y {ψ : (Fin m → QVec n) → ℝ} (hψ : Integrable (fun w => chi w.o * ψ w.y) (S.law B run σ)) :
    ∫ w, chi w.o * ψ w.y ∂S.law B run σ = (S.draw B σ).expectation fun y => (run y).prob {o | o ≠ none} * ψ y := by
  rw [law, raw_eq_bind] at hψ ⊢
  rw [integral_toMeasure_bind _ _ hψ]
  refine congrArg _ (funext fun y => ?_)
  set Q := (S.draw B σ).bind fun y' => (run y).map fun o => (⟨y, y', o⟩ : Raw n m (Option Z))
  have first : ∀ᵐ w ∂Q.toMeasure, chi w.o * ψ w.y = chi w.o * ψ y := PMF.ae_of_support _ fun w hw => by
    simp only [Q, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨y', -, o, -, rfl⟩ := hw
    rfl
  have outcome : Q.map Raw.o = run y := by
    simp [Q, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_id']
  rw [integral_congr_ae first, integral_mul_const, integral_chi, outcome]

/-- `y'` is independent of `χ`. -/
theorem integral_chi_mul_y' {ψ : (Fin m → QVec n) → ℝ} (hψ : Integrable (fun w => chi w.o * ψ w.y') (S.law B run σ)) :
    ∫ w, chi w.o * ψ w.y' ∂S.law B run σ = S.succ B run σ * ∫ w, ψ w.y ∂S.law B run σ := by
  rw [integral_y, ← PMF.ex_const_mul]
  rw [law, raw_eq_bind, PMF.bind_comm] at hψ ⊢
  rw [integral_toMeasure_bind _ _ hψ]
  refine congrArg _ (funext fun y' => ?_)
  set Q := (S.draw B σ).bind fun y => (run y).map fun o => (⟨y, y', o⟩ : Raw n m (Option Z))
  have second : ∀ᵐ w ∂Q.toMeasure, chi w.o * ψ w.y' = chi w.o * ψ y' := PMF.ae_of_support _ fun w hw => by
    simp only [Q, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
    obtain ⟨y, -, o, -, rfl⟩ := hw
    rfl
  have outcome : Q.map Raw.o = (S.draw B σ).bind run := by
    simp [Q, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.map_id']
  rw [integral_congr_ae second, integral_mul_const, integral_chi, outcome, succ]

variable (S B) in
/-- The samples `y` and `y'` together. -/
@[expose] noncomputable def both (σ : ℝ) : PMF ((Fin m → QVec n) × (Fin m → QVec n)) :=
  (S.draw B σ).bind fun y => (S.draw B σ).map (y, ·)

variable (S) in
/-- `(σ X, σ X')` -/
@[expose] noncomputable def tensBoth (y : (Fin m → QVec n) × (Fin m → QVec n)) : WithLp 2 (Pts n m × Pts n m) :=
  .toLp 2 (S.tens y.1, S.tens y.2)

variable (S B) in
/-- The lattice `σ Γ × σ Γ`. -/
@[expose] noncomputable def bigBoth : Submodule ℤ (WithLp 2 (Pts n m × Pts n m)) :=
  ((S.big B).prod (S.big B)).comap (WithLp.linearEquiv 2 ℤ _).toLinearMap

/-- `1 + ‖X‖² + ‖X'‖²` -/
@[expose]
noncomputable def size (S : Scheme n m Z) (σ : ℝ) (w : Raw n m T) : ℝ := 1 + ‖S.pt σ w.y‖ ^ 2 + ‖S.pt σ w.y'‖ ^ 2

theorem norm_sq_le_size (w : Raw n m T) : ‖S.pt σ w.y‖ ^ 2 ≤ S.size σ w ∧ ‖S.pt σ w.y'‖ ^ 2 ≤ S.size σ w := by
  unfold size
  constructor <;> nlinarith [sq_nonneg ‖S.pt σ w.y‖, sq_nonneg ‖S.pt σ w.y'‖]

theorem one_le_size (w : Raw n m T) : 1 ≤ S.size σ w := by
  unfold size
  linarith [sq_nonneg ‖S.pt σ w.y‖, sq_nonneg ‖S.pt σ w.y'‖]

theorem one_add_norm_le_size (w : Raw n m T) : 1 + ‖S.pt σ w.y‖ ≤ 2 * S.size σ w := by
  unfold size
  nlinarith [sq_nonneg (‖S.pt σ w.y‖ - 1), sq_nonneg ‖S.pt σ w.y'‖]

/-- `χ (2π ⟨f, X⟩ ⟨f', X⟩ - ⟨f, f'⟩)`, for tensors `f`, `f'` that depend on the answer. -/
@[expose] noncomputable def pairing (S : Scheme n m Z) (σ : ℝ) (f f' : Z → Pts n m) (w : Raw n m (Option Z)) : ℝ :=
  w.o.elim 0 fun z => 2 * π * (⟪f z, S.pt σ w.y⟫_ℝ * ⟪f' z, S.pt σ w.y⟫_ℝ) - ⟪f z, f' z⟫_ℝ

theorem Occurs.map (hk : S.Hides B run K res per) {y τ} (hτ : S.Occurs B K y τ) : S.Occurs B run y (res τ) :=
  ⟨hτ.sample, hk.run_eq y hτ.sample ▸ (PMF.mem_support_map_iff ..).2 ⟨τ, hτ.mem, rfl⟩⟩

namespace Numbers

variable (hn : S.Numbers B h ε δ b P η rs s)
include hn

section
variable {K : (Fin m → QVec n) → PMF T} (hσ : 0 < σ)
include hσ

theorem gaussSample_y : GaussSample (S.raw B K σ) (fun w => S.pt σ w.y) (n * m) :=
  ⟨_, hn.isLat_scale_big,
    rk_tens_le hn.isLat_scale_big, by rw [← hn.map_pt_draw hσ, ← map_y_raw K, PMF.map_comp]; rfl⟩

theorem gaussSample_y' : GaussSample (S.raw B K σ) (fun w => S.pt σ w.y') (n * m) :=
  ⟨_, hn.isLat_scale_big,
    rk_tens_le hn.isLat_scale_big, by rw [← hn.map_pt_draw hσ, ← map_y'_raw K, PMF.map_comp]; rfl⟩

/-- Functions that are bounded by a multiple of `1 + ‖X‖² + ‖X'‖²` in every run are integrable. -/
theorem integrable_of_le_size {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {f : Raw n m T → E} (C : ℝ)
    (le : ∀ w, S.Occurs B K w.y w.o → S.Sample B w.y' → ‖f w‖ ≤ C * S.size σ w) : Integrable f (S.law B K σ) := by
  have size : Integrable (S.size σ) (S.law B K σ) :=
    ((integrable_const 1).add ((hn.gaussSample_y hσ).integrable_norm_pow 2)).add
      ((hn.gaussSample_y' hσ).integrable_norm_pow 2)
  exact (size.const_mul C).mono' Measurable.of_discrete.aestronglyMeasurable
    ((hn.ae_law hσ).mono fun w hw => le w hw.1 hw.2)

/-- Fact 2.3 (c): `E ‖Xᵀ v‖² ≤ m ‖v‖² / 2π`. -/
theorem integral_norm_transp_sq_le (v : Vec (Fin n)) :
    ∫ w, ‖(S.pt σ w.y).transp v‖ ^ 2 ∂S.law B K σ ≤ m * (‖v‖ ^ 2 / (2 * π)) := by
  have int (l) : Integrable (fun w => ⟪v, S.pt σ w.y l⟫_ℝ ^ 2) (S.law B K σ) :=
    hn.integrable_of_le_size hσ (‖v‖ ^ 2) fun w _ _ => by
      grw [norm_pow, norm_inner_le_norm, PiLp.norm_apply_le, mul_pow, (norm_sq_le_size w).1]
  simp only [norm_transp_sq]
  rw [integral_finsetSum _ fun l _ => int l]
  refine (Finset.sum_le_card_nsmul _ _ (‖v‖ ^ 2 / (2 * π)) fun l _ => ?_).trans_eq (by simp)
  simpa only [inner_tmul_single, norm_tmul_single] using
    (hn.gaussSample_y hσ).integral_inner_sq_le (tmul v (EuclideanSpace.single l 1))

/-- `E (1 + g(X)) ≤ 1 + γ` if `E g(X)² ≤ γ²`. -/
theorem integral_one_add_le {g : Pts n m → ℝ} (le : ∀ X, |g X| ≤ ‖X‖) {γ : ℝ} (hγ : 0 < γ)
    (hg : ∫ w, g (S.pt σ w.y) ^ 2 ∂S.law B K σ ≤ γ ^ 2) : ∫ w, 1 + g (S.pt σ w.y) ∂S.law B K σ ≤ 1 + γ := by
  have int : Integrable (fun w => g (S.pt σ w.y)) (S.law B K σ) := hn.integrable_of_le_size hσ 2 fun w _ _ =>
    (le _).trans ((le_add_of_nonneg_left zero_le_one).trans (one_add_norm_le_size w))
  have int_sq : Integrable (fun w => g (S.pt σ w.y) ^ 2) (S.law B K σ) := hn.integrable_of_le_size hσ 1 fun w _ _ => by
    rw [norm_pow, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (le _) 2).trans (norm_sq_le_size w).1
  simpa [integral_add (integrable_const _) int] using integral_le_of_sq_le hγ int int_sq hg

end

theorem integrable_pairing (hσ : 0 < σ) {f f' : Z → Pts n m} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y z, S.Occurs B run y (some z) → ‖f z‖ * ‖f' z‖ ≤ c) : Integrable (S.pairing σ f f') (S.law B run σ) := by
  refine hn.integrable_of_le_size hσ ((2 * π + 1) * c) fun w hw _ => ?_
  unfold pairing
  rcases e : w.o with _ | z
  · simpa using mul_nonneg (by positivity) (zero_le_one.trans (one_le_size w))
  · exact (abs_pairing_le ..).trans (by logs [hf _ z (e ▸ hw), size])

/-! ## Sums over the transcripts -/

variable (hk : S.Hides B run K res per)
include hk

theorem raw_eq_map (hσ : 0 < σ) : S.raw B run σ = (S.raw B K σ).map fun w => ⟨w.y, w.y', res w.o⟩ := by
  same_draws [raw_eq_bind] with y
  same_draws [hk.run_eq y ((hn.mem_support_draw hσ).1 hy)]

/-- A bound on every event «the transcript is `τ`» with `χ = 1` is summed over the transcripts. -/
theorem abs_integral_le [Countable Tr] (hσ : 0 < σ) {f g : Raw n m (Option Z) → ℝ} (hf : Integrable f (S.law B run σ))
    (hg : Integrable g (S.law B run σ)) (zero : ∀ w, w.o = none → f w = 0) (nonneg : ∀ w, 0 ≤ g w)
    (le : ∀ y τ z, S.Occurs B K y τ → res τ = some z →
      |∫ w in {w | w.o = τ}, f ⟨w.y, w.y', some z⟩ ∂S.law B K σ| ≤
        ∫ w in {w | w.o = τ}, g ⟨w.y, w.y', some z⟩ ∂S.law B K σ) :
    |∫ w, f w ∂S.law B run σ| ≤ ∫ w, g w ∂S.law B run σ := by
  rw [law, hn.raw_eq_map hk hσ, ← PMF.toMeasure_map _ _ .of_discrete] at hf hg ⊢
  rw [integrable_map_measure Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable] at hf hg
  simp only [integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine abs_integral_le_of_fibres Raw.o hf hg fun τ => ?_
  have on_fibre (f : Raw n m (Option Z) → ℝ) : ∫ w in {w | w.o = τ}, f ⟨w.y, w.y', res w.o⟩ ∂S.law B K σ =
      ∫ w in {w | w.o = τ}, f ⟨w.y, w.y', res τ⟩ ∂S.law B K σ :=
    setIntegral_congr_fun .of_discrete fun w hw => by simp only [show w.o = τ from hw]
  rw [on_fibre, on_fibre]
  by_cases occurs : ∃ y, S.Occurs B K y τ
  · obtain ⟨y, hτ⟩ := occurs
    cases hz : res τ with
    | none => simpa [zero] using integral_nonneg fun _ => nonneg _
    | some z => exact le y τ z hτ hz
  · have null : S.law B K σ {w | w.o = τ} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 ((hn.ae_law hσ).mono fun w hw e => occurs ⟨w.y, (show w.o = τ from e) ▸ hw.1⟩)
    simp [Measure.restrict_eq_zero.2 null]

/-- Lemma 5.5 on the events «the transcript is `τ`», summed over the transcripts with `χ = 1`. -/
theorem stein_sum [Countable Tr] (hμ : 1 ≤ μ) (f f' : Z → Pts n m) {g : Pts n m → ℝ} (g_nonneg : ∀ X, 0 ≤ g X)
    (g_le : ∀ X, g X ≤ ‖X‖) {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ y z, S.Occurs B run y (some z) → f z ∈ subTensor (smoothSpan ε B s P) (Fin m) ∧
      ‖f z‖ * ‖f' z‖ ∈ Set.Ioc 0 c ∧
      ∀ X, |⟪f' z, (subTensor (smoothSpan ε B s P) (Fin m))ᗮ.starProjection X⟫_ℝ| ≤ ‖f' z‖ * g X) :
    |∫ w, S.pairing (μ * s) f f' w ∂S.law B run (μ * s)| ≤
      2 * π * epsBar n m ε ^ (μ ^ 2) * c * ∫ w, 1 + g (S.pt (μ * s) w.y) ∂S.law B run (μ * s) := by
  have hσ := hn.mul_s_pos hμ
  have he : 0 ≤ epsBar n m ε ^ (μ ^ 2) := rpow_nonneg hn.epsBar_nonneg _
  have abs_g_le (X) : |g X| ≤ ‖X‖ := (abs_of_nonneg (g_nonneg X)).trans_le (g_le X)
  have int_g {T : Type} (K : (Fin m → QVec n) → PMF T) :
      Integrable (fun w => c * (1 + g (S.pt (μ * s) w.y))) (S.law B K (μ * s)) := by
    refine (hn.integrable_of_le_size hσ 2 fun w _ _ => le_trans ?_ (one_add_norm_le_size w)).const_mul c
    exact (norm_add_le ..).trans (by simpa using abs_g_le _)
  refine le_trans (hn.abs_integral_le hk hσ
    (g := fun w => 2 * π * epsBar n m ε ^ (μ ^ 2) * (c * (1 + g (S.pt (μ * s) w.y))))
    (hn.integrable_pairing hσ hc fun y z hz => (hf y z hz).2.1.2) ((int_g run).const_mul _)
    (fun w e => by simp [pairing, e]) (fun w => by positivity [g_nonneg (S.pt (μ * s) w.y)])
    fun y τ z hτ hz => ?_) ?_
  · obtain ⟨mem, ⟨norm_pos, norm_le⟩, inner_le⟩ := hf y z (hz ▸ hτ.map hk)
    obtain ⟨ne, ne'⟩ := mul_ne_zero_iff.1 norm_pos.ne'
    obtain ⟨lattice, spans, gauss, margin⟩ := hn.sub_lattice hk hτ (by simp [hz]) hμ
    have moment : Integrable (fun X => ‖X‖ ^ 2) (S.part B K (μ * s) τ) :=
      (integrable_map_measure (by fun_prop) Measurable.of_discrete.aemeasurable).2
        ((hn.gaussSample_y hσ).integrable_norm_pow 2).integrableOn
    have stein := gauss.stein_mul lattice moment margin
      ((hn.epsBar_rpow_le hμ).trans (hn.epsBar_small.trans (by norm_num))) (spans.ge mem)
      (norm_ne_zero_iff.1 ne) (norm_ne_zero_iff.1 ne')
    rw [spans, integral_part τ (by fun_prop), integral_part τ (by fun_prop)] at stein
    rw [integral_const_mul]
    refine stein.trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity)
      (int_g K).integrableOn (ae_of_all _ fun w => ?_)) (by positivity))
    dsimp only
    grw [inner_le, ← norm_le, mul_one_add, mul_add, mul_assoc]
    exact add_nonneg zero_le_one (g_nonneg _)
  · rw [integral_const_mul, integral_const_mul, ← mul_assoc]

/-- A bound for `Pr[u ∈ 𝒳]` on every event «the transcript is `τ`» is summed over the transcripts. -/
theorem hit_le_of_part [Countable Tr] {X : Set (Vec (Fin n))} {c : ℝ} (hc : 0 ≤ c) (hσ : 0 < σ)
    (le : ∀ y τ z, S.Occurs B K y τ → res τ = some z → ∃ A, MeasurableSet A ∧
      (∀ y', S.Sample B y' → toSpace (S.comb z y') ∈ X → S.pt σ y' ∈ A) ∧
        (S.part B K σ τ).real A ≤ c * (S.part B K σ τ).real Set.univ) :
    S.hit B run σ X ≤ c * S.succ B run σ := by
  rw [hit, ← PMF.real_toMeasure _ .of_discrete, ← integral_indicator_one .of_discrete, succ_eq_integral,
    ← integral_const_mul]
  refine (le_abs_self _).trans (hn.abs_integral_le hk hσ ((integrable_const _).indicator .of_discrete)
    (integrable_chi.const_mul c) (fun w e => by simp [e]) (fun w => mul_nonneg hc (chi_mem _).1) fun y τ z hτ hz => ?_)
  obtain ⟨A, hA, sub, le⟩ := le y τ z hτ hz
  simp only [part, map_measureReal_apply .of_discrete hA, map_measureReal_apply .of_discrete .univ] at le
  have event (w : Raw n m Tr) : {w : Raw n m (Option Z) | ∃ z, w.o = some z ∧ toSpace (S.comb z w.y) ∈ X}.indicator 1
      ⟨w.y, w.y', some z⟩ = {w : Raw n m Tr | toSpace (S.comb z w.y) ∈ X}.indicator (fun _ => (1 : ℝ)) w := by
    by_cases hX : toSpace (S.comb z w.y) ∈ X <;> simp [hX]
  simp only [event, integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one,
    abs_of_nonneg measureReal_nonneg]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)).trans (le.trans_eq (by simp [chi, mul_comm]))
  exact ae_restrict_of_ae ((hn.ae_law hσ).mono fun w hw => sub _ hw.1.sample)

end Numbers

/-- The conclusion of Lemma 5.6 for a linear map `U` in place of `X ↦ X ζ`. -/
@[expose] def Avoids (U : Pts n m →ₗ[ℝ] Vec (Fin n)) (W : Submodule ℝ (Vec (Fin n))) : Prop :=
  ∀ (𝒩 : Submodule ℤ (Pts n m)) (ν : Measure (Pts n m)) [IsFiniteMeasure ν], IsDiscreteLattice 𝒩 → CondGauss 𝒩 ν →
    linearSpan 𝒩 = subTensor W (Fin m) → gaussianMass √2 ((dual 𝒩 : Set (Pts n m)) \ {0}) ≤ 0.009 → ∀ W', ¬W ≤ W' →
      ν.real {X | U (X + 0) ∈ W'} ≤ 0.72 * ν.real Set.univ

namespace Numbers

variable (hn : S.Numbers B h ε δ b P η rs s)
include hn

/-- Avoidance of a subspace: the bound on each transcript, from (7.1), is summed over the transcripts. -/
theorem hit_le_of_avoids [Countable Tr] (hk : S.Hides B run K res per)
    (lin : ∀ y z, S.Occurs B run y (some z) → ∃ U, Avoids U (smoothSpan ε B s P) ∧
      ∀ y', toSpace (S.comb z y') = U (S.tens y'))
    {W : Submodule ℝ (Vec (Fin n))} (hW : ¬∀ y ∈ smoothPart ε B s P, y ∈ W) :
    S.hit B run s W ≤ 0.72 * S.succ B run s := by
  refine hn.hit_le_of_part hk (by norm_num) hn.s_pos fun y τ z hτ hz => ?_
  obtain ⟨U, avoids, hU⟩ := lin y z (hz ▸ hτ.map hk)
  obtain ⟨lattice, spans, gauss, margin⟩ := hn.sub_lattice hk hτ (by simp [hz]) le_rfl
  have bound := avoids _ _ lattice gauss spans
    (margin.trans ((hn.epsBar_rpow_le le_rfl).trans (hn.epsBar_small.trans (by norm_num)))) W
    fun le => hW fun v hv => le (subset_span hv)
  rw [one_mul] at bound
  refine ⟨_, ?_, fun y' _ mem => ?_, bound⟩
  · exact W.closed_of_finiteDimensional.measurableSet.preimage
      (U.continuous_of_finiteDimensional.comp (continuous_add_const _)).measurable
  · rw [Set.mem_ofPred_eq, add_zero, pt, map_smul, ← hU]
    exact smul_mem _ _ mem

/-! ## The dependence on the width -/

/-- Lemma 5.7 for the samples, with the parameter `ln σ`. -/
theorem hasDerivAt_ex_draw (hσ : 0 < σ) {φ : (Fin m → QVec n) → ℝ} (h01 : ∀ y, φ y ∈ Set.Icc 0 1) (l : ℝ) :
    HasDerivAt (fun l => (S.draw B (σ * exp l)).expectation φ)
      (2 * π * ((S.draw B (σ * exp l)).expectation (fun y => φ y * ‖S.pt (σ * exp l) y‖ ^ 2) -
        (S.draw B (σ * exp l)).expectation φ * (S.draw B (σ * exp l)).expectation fun y => ‖S.pt (σ * exp l) y‖ ^ 2))
        l := by
  have transfer (l) (φ : (Fin m → QVec n) → ℝ) (f : Pts n m → ℝ) :
      ((cosetLaw (S.big B) (σ * exp l) 0).expectation fun X => φ (Function.invFun S.tens X) * f X) =
        (S.draw B (σ * exp l)).expectation fun y => φ y * f (S.tens y) := by
    rw [← hn.map_tens_draw (by positivity), PMF.ex_map_eq]
    simp only [Function.leftInverse_invFun hn.tens_injective _]
  have deriv := hasDerivAt_ex_cosetLaw hn.isLat_big hσ (Φ := fun X => φ (Function.invFun S.tens X)) (fun _ => h01 _) l
  have mean (l) := transfer l φ fun _ => 1
  have moment := transfer l (fun _ => 1) fun X => ‖(σ * exp l)⁻¹ • X‖ ^ 2
  simp only [mul_one, one_mul] at mean moment
  rwa [funext mean, mean, moment, transfer l φ fun X => ‖(σ * exp l)⁻¹ • X‖ ^ 2] at deriv

/-! ## The two blocks of samples as one random variable (proof of Proposition A.4) -/

omit hn in
theorem raw_eq_both {K : (Fin m → QVec n) → PMF T} :
    S.raw B K σ = (S.both B σ).bind fun y => (K y.1).map fun o => ⟨y.1, y.2, o⟩ := by
  simp [raw_eq_bind, both, Function.comp_def]

theorem isLat_bigBoth : IsDiscreteLattice (S.bigBoth B) := by
  have := hn.isLat_big
  exact DiscreteTopology.of_continuous_injective
    (f := fun X : S.bigBoth B => ((⟨_, X.2.1⟩, ⟨_, X.2.2⟩) : S.big B × S.big B)) (by fun_prop)
    fun X Y e => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)))

theorem tensBoth_injective : S.tensBoth.Injective := fun _ _ e =>
  Prod.ext (hn.tens_injective (congrArg (·.fst) e)) (hn.tens_injective (congrArg (·.snd) e))

/-- `(σ X, σ X')` is a sample from the discrete Gaussian on `σ Γ × σ Γ`. -/
theorem map_tensBoth (hσ : 0 < σ) : (S.both B σ).map S.tensBoth = cosetLaw (S.bigBoth B) σ 0 := by
  have block {y} (hy : S.Sample B y) : (S.draw B σ).real y = gaussianWeight σ (S.tens y) / rhoCoset σ (S.big B) 0 := by
    rw [← PMF.real_map_of_injective _ hn.tens_injective, hn.map_tens_draw hσ,
      real_cosetLaw hn.isLat_big hσ ((sub_zero (S.tens y)).symm ▸ hn.sample_iff.1 hy)]
  refine eq_cosetLaw hn.isLat_bigBoth hσ (a := (rhoCoset σ (S.big B) 0)⁻¹ ^ 2) (fun x hx => ?_) fun x hx => ?_
  · simp only [both, PMF.mem_support_map_iff, PMF.mem_support_bind_iff, hn.mem_support_draw hσ] at hx
    obtain ⟨_, ⟨y, hy, y', hy', rfl⟩, rfl⟩ := hx
    exact (sub_zero (S.tensBoth (y, y'))).symm ▸ ⟨hn.sample_iff.1 hy, hn.sample_iff.1 hy'⟩
  rw [sub_zero] at hx
  obtain ⟨y, hy, first⟩ := hn.exists_sample hx.1
  obtain ⟨y', hy', second⟩ := hn.exists_sample hx.2
  obtain rfl : S.tensBoth (y, y') = x := WithLp.ofLp_injective 2 (Prod.ext first second)
  have product : (S.both B σ).real (y, y') = (S.draw B σ).real y * (S.draw B σ).real y' := by
    simp only [both, PMF.real, PMF.bind_map_prod_apply, ENNReal.toReal_mul]
  have weight : gaussianWeight σ (S.tensBoth (y, y')) = gaussianWeight σ (S.tens y) * gaussianWeight σ (S.tens y') := by
    rw [gaussianWeight, gaussianWeight, gaussianWeight, ← exp_add, WithLp.prod_norm_sq_eq_of_L2, add_div, mul_add]
    rfl
  rw [PMF.real_map_of_injective _ hn.tensBoth_injective, product, block hy, block hy', weight]
  ring

/-- `E |τ| = 2π E (‖X‖² + ‖X'‖²) ≤ 2 n m` -/
theorem ex_score_le (hσ : 0 < σ) :
    ((cosetLaw (S.bigBoth B) σ 0).expectation fun x => 2 * π * ‖σ⁻¹ • x‖ ^ 2) ≤ 2 * n * m := by
  let none : (Fin m → QVec n) → PMF Unit := fun _ => .pure ()
  have first := hn.gaussSample_y (K := none) hσ
  have second := hn.gaussSample_y' (K := none) hσ
  have samples : S.both B σ = (S.raw B none σ).map fun w => (w.y, w.y') := by
    simp [raw_eq_both, none, PMF.map_bind, PMF.pure_map]
  have blocks (w : Raw n m Unit) : ‖σ⁻¹ • S.tensBoth (w.y, w.y')‖ ^ 2 = ‖S.pt σ w.y‖ ^ 2 + ‖S.pt σ w.y'‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [← hn.map_tensBoth hσ, samples, PMF.map_comp, PMF.ex_map_eq, ← PMF.integral_eq_ex]
  simp only [Function.comp, blocks]
  grw [integral_const_mul, integral_add (first.integrable_norm_pow 2) (second.integrable_norm_pow 2),
    first.integral_norm_sq_le, second.integral_norm_sq_le]
  exact le_of_eq (by push_cast; field_simp; ring)

/-- The distributions of the samples at two widths are within statistical distance `4 n m |ln (σ'/σ)|`. -/
theorem tv_raw_le {σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ') :
    (S.raw B run σ).totalVariation (S.raw B run σ') ≤ 4 * n * m * |log (σ' / σ)| := by
  rw [raw_eq_both, raw_eq_both]
  refine (PMF.tv_bind_left ..).trans ?_
  rw [← PMF.tv_map_of_injective _ _ hn.tensBoth_injective, hn.map_tensBoth hσ, hn.map_tensBoth hσ']
  exact (tv_cosetLaw_le_of_score hn.isLat_bigBoth hσ hσ' fun _ => hn.ex_score_le).trans_eq (by ring)

end Numbers

end Scheme

end QL.P02
