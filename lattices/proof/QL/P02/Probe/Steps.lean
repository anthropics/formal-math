/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Lattice.Gauss.Tail.Width
import QL.Lattice.Smoothing.Closure
import QL.Lattice.Smoothing.Moment
import QL.P02.Haar.Hom
public import QL.P02.Probe.Algorithm
import QL.P02.Background.Basic
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds
public import QL.Gauss.Family.Sum
import QL.Lattice.Euclid.Flag.Basic

/-! # Paper 2, Lemma 14.2 (b) and (c): the steps of the query procedure; dependence on `σ` -/

public section

namespace QL.P02.Rand

open Euclid Module InnerProductSpace Real Submodule Matrix End MeasureTheory
open scoped Matrix.Norms.L2Operator Pointwise

variable {n : ℕ} {B U₁ U : QMat n} {s : ℚ} {σ : ℝ} {valid : IMat n → PMF (Option (QVec n))}

/-! ## Expectations and norms -/

/-- The Cauchy-Schwarz inequality for the part of an expectation on an event. -/
theorem abs_ex_indicator_le {α : Type} {μ : PMF α} {f g : α → ℝ} {A : Set α} (hg : μ.HasEx g)
    (h : ∀ a ∈ μ.support, f a ^ 2 ≤ g a) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (moment : μ.expectation g ≤ x ^ 2)
    (rare : μ.prob A ≤ y ^ 2) : |μ.expectation (A.indicator f)| ≤ x * y := by
  have square : μ.HasEx fun a => f a ^ 2 := hg.of_le fun a ha => (abs_sq _).trans_le (h a ha)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc μ.expectation (A.indicator f) ^ 2 ≤ (μ.expectation fun a => f a ^ 2) * μ.prob A := PMF.sq_ex_indicator_le A
    _ ≤ x ^ 2 * y ^ 2 := mul_le_mul ((PMF.ex_le_ex h).trans moment) rare (μ.pr_nonneg A) (sq_nonneg x)
    _ = (x * y) ^ 2 := (mul_pow ..).symm

/-- A linear function of the expectation of a matrix. -/
theorem map_exMat {β : Type} {μ : PMF β} {R : β → RMat n} (L : RMat n →ₗ[ℝ] ℝ) (h : ∀ i j, μ.HasEx fun b => R b i j) :
    (μ.HasEx fun b => L (R b)) ∧ L (exMat μ R) = μ.expectation fun b => L (R b) := by
  let : MeasurableSpace β := ⊤
  obtain ⟨integrable, mean⟩ := map_meanMat (integrable_ofMat fun i j => μ.integrable_iff_summable.2 (h i j)) L
  rw [μ.integral_eq_ex, show meanMat μ.toMeasure R = exMat μ R from ext fun i j => μ.integral_eq_ex _] at mean
  exact ⟨μ.integrable_iff_summable.1 integrable, mean⟩

theorem norm_lin_transpose_le (A : RMat n) {x : Vec (Fin n)} (hx : ‖x‖ = 1) : ‖lin Aᵀ x‖ ≤ ‖A‖ := by
  simpa [hx, l2_opNorm_transpose] using norm_lin_le Aᵀ x

theorem abs_inner_lin_le (A : RMat n) {x v : Vec (Fin n)} (hx : ‖x‖ = 1) (hv : ‖v‖ = 1) : |⟪lin Aᵀ x, v⟫_ℝ| ≤ ‖A‖ :=
  (abs_real_inner_le_norm ..).trans (by simpa [hv] using norm_lin_transpose_le A hx)

/-! ## Smoothness of the two lattices; part (b), the event `𝒢` -/

/-- Lemma 3.2 (c) and (e) with `2.001 e^(-π K²)` in place of `ε`. -/
theorem isSmooth_of_gsOf_le (hB : B.det ≠ 0) {w K : ℝ} (hw : 0 < w) (hK : 2 ≤ K) (le : K * gsOf B ≤ w) :
    IsSmooth (2.001 * exp (-π * K ^ 2)) w (Common.latticeOf B) := by
  have small : exp (-π * K ^ 2) ≤ 2⁻¹ ^ 5 := by logs [4 ≤ K ^ 2]
  refine (isBasis_cols hB).isSmooth (by positivity) (by linarith) hw (le_trans ?_ le)
  refine mul_le_mul_of_nonneg_right ((etaZ_mem (by positivity) (by linarith)).2.trans_eq ?_)
    (maxGramSchmidtNorm_nonneg _)
  rw [show log (2.001 / (2.001 * exp (-π * K ^ 2))) / π = K ^ 2 by logs, sqrt_sq (by linarith)]

/-- PAPER. P02 (14.5), for a basis `B'` of `M'` that satisfies (14.1). -/
theorem rhoSet_fine {B' : QMat n} (hn : 1 ≤ n) (hB : B'.det ≠ 0) (hs : 0 < s)
    (le : 4 * n * gsOf B' ≤ sZero n s * dilation n) :
    gaussianMass (sZero n s : ℝ)⁻¹ (dual (Common.latticeOf ((dilation n : ℚ)⁻¹ • B')) : Set (Vec (Fin n))) ≤
      1 + exp (-40 * n ^ 2) := by
  have n1 : (1 : ℝ) ≤ n := mod_cast hn
  have smooth := isSmooth_of_gsOf_le (det_smul_ne hB) (by positivity) (K := 4 * n) (by linarith) (gsOf_round_le le)
  have factor : 4.002 * n * exp (-π * (4 * n) ^ 2) ≤ exp (-40 * n ^ 2) := by logs
  have one : exp (-40 * n ^ 2) ≤ 1 := by logs
  have full := full_ratLat (det_smul_ne hB)
  have mass := smooth.gaussianMass_dual_le (by positivity) full.isLattice
  rw [gaussianMass_diff_zero full.dual.isLattice (by positivity), full.rk_eq_fin] at mass
  linarith [one_add_pow_sub_one_le (x := 2.001 * exp (-π * (4 * n) ^ 2)) (n := n) (by positivity) (by linarith)]

/-- The dual of `S⁻¹ M' ⊗ ℤ^n` is a sum of `n` copies of `(S⁻¹ M')^*`; (14.5) bounds its mass. -/
theorem flat_round_le {B' : QMat n} (hn : nZero ≤ n) (hB : B'.det ≠ 0) (hs : 0 < s)
    (le : 4 * n * gsOf B' ≤ sZero n s * dilation n) :
    gaussianMass (sZero n s : ℝ)⁻¹ ((dual (colLat (Common.latticeOf ((dilation n : ℚ)⁻¹ • B'))) : Set (MS n)) \ {0}) ≤
      exp (-30 * n ^ 2) := by
  have full := full_ratLat (det_smul_ne hB)
  have power : (1 + exp (-40 * n ^ 2)) ^ n ≤ 1 + exp (-30 * n ^ 2) := by
    have factor : 2 * n * exp (-40 * n ^ 2) ≤ exp (-30 * n ^ 2) := by logs
    have one : exp (-30 * n ^ 2) ≤ 1 := by logs
    linarith [one_add_pow_sub_one_le (x := exp (-40 * n ^ 2)) (n := n) (by positivity)
      (by linarith [exp_pos (-30 * n ^ 2)])]
  rw [gaussianMass_diff_zero (colLat_full full).1.isLat_dual (by positivity), dual_colLat full, ← rhoCoset_zero,
    rhoCoset_colLat full.dual.isLattice (by positivity)]
  simp only [PiLp.zero_apply, rhoCoset_zero, Finset.prod_const, Finset.card_fin]
  grw [rhoSet_fine (one_le_of_large hn) hB hs le, power, add_sub_cancel_left]

/-- The nonzero points of the dual of `h₀ ℤ^(n × n)` have small mass, as `h₀ / (r σ) ≤ 2^(-11n)`. -/
theorem ProbeInput.flat_noise (h : ProbeInput B s σ) {a : ℝ} (ha : 0 < a) (le : a ≤ 2) :
    gaussianMass (rW n * σ / a)⁻¹ ((dual (gridLat n s) : Set (MS n)) \ {0}) ≤ exp (-4 ^ n) := by
  refine flat_grid_le (by positivity) h.one_le ((le_div_iff₀' ha).2 (le_trans ?_ h.grid_le))
  logs [hZero, h.pos]

/-- Lemma 13.1 (b) for `s = r`, and Fact 2.3 (a), in step 1. -/
theorem pr_noise_far_le (h : ProbeInput B s σ) {t : ℝ} (ht : 0 < t) :
    (noiseLaw n s σ).prob {U₁ | t < ‖σ⁻¹ • matR U₁ - 1‖} ≤ 2 * opTail n (rW n) t := by
  have hσ := h.sigma_pos
  have grid : (hZero n s • (1 : QMat n)).det ≠ 0 := det_grid_ne (by positivity)
  have flat : gaussianMass (rW n * σ)⁻¹ ((dual (gridLat n s) : Set (MS n)) \ {0}) ≤ 1 / 3 := by
    linarith [div_one (rW n * σ) ▸ h.flat_noise one_pos one_le_two, exp_neg_four_pow_le h.large]
  have scale : opTail n (rW n * σ) (t * σ) = opTail n (rW n) t := by
    unfold opTail
    congr 2
    field_simp
  have far := mass_opNorm_le (s := rW n * σ) (by positivity) (mul_pos ht hσ) (colLat_full (full_ratLat grid)).1
    (-ofMat (σ • 1))
  rw [scale] at far
  refine le_trans (PMF.pr_mono _ fun U hU => ?_)
    (pr_colsLaw_le grid (by positivity) (by unfold opTail; positivity) flat _ far)
  have scaled : matR U - σ • (1 : RMat n) = σ • (σ⁻¹ • matR U - 1) := by rw [smul_sub, smul_inv_smul₀ hσ.ne']
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, toMS, ← ofMat_sub, mat_ofMat, scaled, norm_smul, norm_of_nonneg hσ.le,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (le_of_lt hU) hσ.le

theorem opTail_rW (hn : 1 ≤ n) (t : ℝ) : opTail n (rW n) t = 289 ^ n * exp (-(56.25 * t ^ 2) * π * n) := by
  rw [opTail, rW_sq]
  congr 2
  field_simp
  ring

/-- Lemma 14.2 (b), step 1, where `ϑ = 289^n e^(-9πn)`. -/
theorem pr_noise_far (h : ProbeInput B s σ) :
    (noiseLaw n s σ).prob {U₁ | 0.4 < ‖σ⁻¹ • matR U₁ - 1‖} ≤ exp (-22 * n) := by
  have theta : opTail n (rW n) 0.4 = 289 ^ n * exp (-9 * π * n) := by rw [opTail_rW h.one_le]; norm_num
  grw [pr_noise_far_le h (by norm_num), theta]
  logs [large_real h.large]

/-- PAPER. P02 Appendix A.3: the outcomes with `‖U₁/σ - Id‖ > 0.39` have probability at most `e^(-20n)`. -/
theorem pr_noise_far_coupling (h : ProbeInput B s σ) :
    (noiseLaw n s σ).prob {U₁ | 0.39 < ‖σ⁻¹ • matR U₁ - 1‖} ≤ exp (-20 * n) := by
  grw [pr_noise_far_le h (by norm_num), opTail_rW h.one_le]
  logs [large_real h.large]

/-- Lemma 14.2 (b), step 3: whenever `Ũ` is drawn. -/
theorem pr_round_far {B' : QMat n} (hn : nZero ≤ n) (hB : B'.det ≠ 0) (hs : 0 < s)
    (le : 4 * n * gsOf B' ≤ sZero n s * dilation n) (U₁ : QMat n) :
    (colsLaw ((dilation n : ℚ)⁻¹ • B') (sZero n s) (matR U₁)).prob {U | n * sZero n s < frob (matR U - matR U₁)} ≤
      2 * 0.18 ^ (n ^ 2) := by
  obtain ⟨lattice, rank, -⟩ := colLat_full (full_ratLat (det_smul_ne hB))
  have flat := (flat_round_le hn hB hs le).trans (exp_le_of_large hn (by nlinarith [large_real hn]))
  have far := gaussianWeight_tail lattice (s := sZero n s) (by positivity) rank.le (t := 1)
    (by linarith [inv_sqrt_two_pi_lt]) (-ofMat (matR U₁))
  refine le_trans (PMF.pr_mono _ fun U hU => ?_)
    ((pr_colsLaw_le (det_smul_ne hB) (by positivity) (by positivity) (by linarith) _ far).trans ?_)
  · change 1 * √(n ^ 2 : ℕ) * (sZero n s : ℝ) ≤ ‖ofMat (matR U - matR U₁)‖
    rw [norm_ofMat, one_mul, Nat.cast_pow, sqrt_sq n.cast_nonneg]
    exact le_of_lt hU
  · gcongr
    linarith [tailFn_one_lt]

/-- Lemma 14.2 (b), given `U₁`. -/
theorem pr_toRound_far (hn : nZero ≤ n) (hB : B.det ≠ 0) (hs : 0 < s) (U₁ : QMat n) : (toRound (exact n) B s U₁).prob
    {o | ∃ x ∈ o, n * sZero n s < frob (matR x.2 - matR U₁)} ≤ 2 * 0.18 ^ (n ^ 2) := by
  have fail : (pure none : PMF (Option (QMat n × QMat n))).prob
      {o | ∃ x ∈ o, n * sZero n s < frob (matR x.2 - matR U₁)} ≤ 2 * 0.18 ^ (n ^ 2) :=
    (PMF.pr_eq_zero fun o ho => by simp [(PMF.mem_support_pure_iff ..).1 ho]).trans_le (by positivity)
  rw [toRound, exact_step, pure_bind, exact_failIf]
  split_ifs with ne
  · exact fail
  refine PMF.pr_bind_le_of_forall ?_
  rintro (_ | H) hH
  · exact fail
  have hB' := det_redOf_ne (det_mul_ratM_ne hB (isHermite_of_mem_support (by positivity) hH).det_ne_zero)
  simp only [Option.elim_some, rounding, exact_step, exact_reduce, exact_draw, exact_failIf, pure_bind,
    ← apply_ite pure]
  split_ifs with test
  · exact fail
  refine (PMF.pr_map ..).trans_le (le_trans ?_ (pr_round_far hn hB' hs ((test_iff hB' hs).1 test) U₁))
  rw [exact_cols (by positivity)]
  exact PMF.pr_mono _ fun U => by simp

/-- PAPER. P02 Lemma 14.2 (b). -/
theorem le_pr_close (h : ProbeInput B s σ) :
    1 - exp (-20 * n) ≤ (roundLaw B s σ).prob {z | Close s σ z.1 (z.2.map (·.2))} := by
  rw [← compl_compl {z | Close s σ _ _}, PMF.pr_compl]
  gcongr
  refine (PMF.pr_bind_le _ _ (S := {U₁ | 0.4 < ‖σ⁻¹ • matR U₁ - 1‖}) (b := 1) (c := 2 * 0.18 ^ (n ^ 2))
    (fun a _ => (PMF.pr_le_one _ _).trans (le_add_of_nonneg_left (by positivity))) fun U₁ hU => ?_).trans ?_
  · rw [PMF.pr_map]
    refine (PMF.pr_mono _ fun o bad => ?_).trans (pr_toRound_far h.large h.det_ne h.pos U₁)
    obtain ⟨_, far⟩ := not_forall.1 (not_and.1 bad (le_of_not_gt hU))
    obtain ⟨mem, lt⟩ := Classical.not_imp.1 far
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 mem
    exact ⟨x, hx, not_le.1 lt⟩
  · grw [pr_noise_far h]
    logs [large_real h.large]

theorem pr_not_close (h : ProbeInput B s σ) :
    (roundLaw B s σ).prob {z | ¬Close s σ z.1 (z.2.map (·.2))} ≤ exp (-20 * n) :=
  (PMF.pr_compl _ {z | Close s σ _ _}).trans_le (by linarith [le_pr_close h])

/-- The event `𝒢`, with `Ũ` read from the runs that reach step 5. -/
abbrev Good (s : ℚ) (σ : ℝ) (r : Run n) : Prop := Close s σ r.1 (r.2.map (·.2.1))

/-- Steps 4 and 5 keep `Ũ`. -/
private theorem map_eq_of_mem_support {o : Option (QMat n × QMat n)} {q}
    (h : some q ∈ ((orFail (stepFour (exact n)) o).bind (orFail (answer valid))).support) :
    o.map (·.2) = some q.2.1 := by
  obtain ⟨_ | p, four, five⟩ := (PMF.mem_support_bind_iff ..).1 h
  · cases (PMF.mem_support_pure_iff ..).1 five
  obtain ⟨u, -, five⟩ := (PMF.mem_support_bind_iff ..).1 five
  cases (PMF.mem_support_pure_iff ..).1 five
  obtain _ | x := o
  · cases (PMF.mem_support_pure_iff ..).1 four
  simp only [Option.elim_some, stepFour, testEligible, exact_step, exact_draw, exact_reduce, pure_bind] at four
  obtain ⟨keep, -, four⟩ := (PMF.mem_support_bind_iff ..).1 four
  split_ifs at four <;> cases (PMF.mem_support_pure_iff ..).1 four
  rfl

/-- Lemma 14.2 (b) for whole runs. -/
theorem pr_not_good (h : ProbeInput B s σ) : (probeLaw valid B s σ).prob {r | ¬Good s σ r} ≤ exp (-20 * n) := by
  have law : probeLaw valid B s σ = (roundLaw B s σ).bind fun z =>
      ((orFail (stepFour (exact n)) z.2).bind (orFail (answer valid))).map (z.1, ·) := by
    simp only [probeLaw, course, exact_draw]
    simp only [toQuery, roundLaw, Bind.bind, Pure.pure, PMF.map, PMF.bind_bind, Function.comp_def,
      PMF.pure_bind]
  rw [law]
  refine (PMF.pr_bind_le _ _ (S := {z | ¬Close s σ z.1 (z.2.map (·.2))}) (b := 1) (c := 0)
    (fun a _ => by simpa using PMF.pr_le_one _ _) fun z hz => (PMF.pr_eq_zero ?_).le).trans
      (by simpa using pr_not_close h)
  obtain ⟨near, close⟩ := not_not.1 hz
  intro r hr bad
  obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine bad ⟨near, fun U hU => close U ?_⟩
  obtain ⟨q, rfl, rfl⟩ := Option.map_eq_some_iff.1 hU
  exact map_eq_of_mem_support ho

/-! ## Part (c): the score function -/

/-- `X = (U - Id)/r` -/
@[expose] noncomputable def toX (U : RMat n) : MS n := (rW n)⁻¹ • ofMat (U - 1)

/-- `U = Id + r X` -/
@[expose] noncomputable def toU (X : MS n) : RMat n := 1 + rW n • X.mat

/-- `c = Id / r` -/
@[expose] noncomputable def cMat (n : ℕ) : MS n := (rW n)⁻¹ • ofMat 1

theorem ofMat_toU_sub (X : MS n) : ofMat (toU X - 1) = rW n • X := by rw [toU, add_sub_cancel_left]; rfl

theorem toX_toU (hn : 1 ≤ n) (X : MS n) : toX (toU X) = X := by
  rw [toX, ofMat_toU_sub, inv_smul_smul₀ (rW_pos hn).ne']

theorem toU_toX (hn : 1 ≤ n) (U : RMat n) : toU (toX U) = U :=
  (congrArg (1 + ·) (smul_inv_smul₀ (rW_pos hn).ne' (U - 1))).trans (add_sub_cancel ..)

theorem smul_add_cMat (hn : 1 ≤ n) (X : MS n) : rW n • (X + cMat n) = ofMat (toU X) := by
  rw [cMat, smul_add, smul_inv_smul₀ (rW_pos hn).ne', add_comm]
  rfl

/-- `Ξ(U) = 2π X (X + c)ᵀ - n Id` -/
theorem score_toU (hn : 1 ≤ n) (X : MS n) :
    score (toU X) = (2 * π) • (X.mat * (X + cMat n).matᵀ) - (n : ℝ) • 1 := by
  have left : toU X - 1 = rW n • X.mat := add_sub_cancel_left _ _
  have right : toU X = rW n • (X + cMat n).mat := congrArg Tens.mat (smul_add_cMat hn X).symm
  rw [score, left, right, transpose_smul, smul_mul_smul_comm, smul_smul, ← sq, div_mul_cancel₀ _ (by positivity)]

/-- `2π ⟨X₁, X₁ + c⟩ = tr Ξ₁ + n²` -/
theorem trace_score (hn : 1 ≤ n) (U : RMat n) :
    2 * π * ⟪(rW n)⁻¹ • ofMat U - (rW n)⁻¹ • ofMat 1, (rW n)⁻¹ • ofMat U⟫_ℝ = (score U).trace + n ^ 2 := by
  rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, real_inner_comm, ← ofMat_sub, inner_ofMat, score,
    trace_sub, trace_smul, trace_smul, trace_one, trace_mul_comm (U - 1)]
  simp only [smul_eq_mul, Fintype.card_fin]
  field_simp; ring

/-- `X₁ = (U₁ - σ Id) / (r σ)` -/
@[expose] noncomputable def normed (σ : ℝ) (U₁ : QMat n) : MS n := (rW n * σ)⁻¹ • (toMS U₁ - ofMat (σ • 1))

/-- `X₁` has a discrete Gaussian distribution of width `1` on a coset of the lattice `a ℤ^(n × n)`. -/
theorem map_normed (hn : 1 ≤ n) (hs : 0 < s) (hσ : 0 < σ) : (noiseLaw n s σ).map (normed σ) =
    cosetLaw ((rW n * σ)⁻¹ • gridLat n s) 1 ((rW n * σ)⁻¹ • -ofMat (σ • 1)) := by
  have grid : (hZero n s • (1 : QMat n)).det ≠ 0 := det_grid_ne (by positivity)
  have width : 0 < rW n * σ := by positivity
  have scaled := map_smul_cosetLaw (colLat_full (full_ratLat grid)).1 width (inv_pos.2 width) (-ofMat (σ • 1))
  rw [inv_mul_cancel₀ width.ne', ← colsLaw_map grid width, PMF.map_comp] at scaled
  exact scaled

/-- PAPER. P02 Lemma 14.2, first sentence: `Ξ₁ = 2π X₁ (X₁ + Id/r)ᵀ - n Id`. -/
theorem scoreAt_eq (hn : 1 ≤ n) (hσ : 0 < σ) (U₁ : QMat n) :
    let X₁ : RMat n := (rW n * σ)⁻¹ • (matR U₁ - σ • 1)
    scoreAt σ U₁ = (2 * π) • (X₁ * (X₁ + (rW n)⁻¹ • 1)ᵀ) - (n : ℝ) • 1 := by
  have coordinates : normed σ U₁ = toX (σ⁻¹ • matR U₁) := by
    rw [normed, toX, mul_inv, mul_smul, smul_sub σ⁻¹, ofMat_smul, inv_smul_smul₀ hσ.ne']
    rfl
  refine .trans ?_ (score_toU hn (normed σ U₁))
  rw [coordinates, toU_toX hn]
  rfl

private theorem norm_cMat : ‖cMat n‖ = 10 * n := by
  rw [cMat, norm_smul, norm_ofMat_one, Fintype.card_fin, inv_rW, norm_of_nonneg (by positivity), mul_assoc,
    mul_self_sqrt n.cast_nonneg]

/-- `‖Ξ₁‖_F ≤ 2π ‖X₁‖_F (‖X₁‖_F + 10 n) + n^(3/2)` -/
private theorem frob_score_toU_le (hn : 1 ≤ n) (Z : MS n) :
    frob (score (toU Z)) ≤ 2 * π * (‖Z‖ * (‖Z‖ + 10 * n)) + n * √n := by
  have one : frob (1 : RMat n) = √n := by rw [← norm_ofMat, norm_ofMat_one, Fintype.card_fin]
  have entries (X : MS n) : frob X.mat = ‖X‖ := (norm_ofMat _).symm
  grw [score_toU hn, frob_sub_le, frob_smul, frob_smul, frob_mul_le', l2_opNorm_transpose, l2_opNorm_le_frob, entries,
    entries, norm_add_le, norm_cMat, one, abs_of_pos two_pi_pos, Nat.abs_cast]

private theorem frob_score_toU_sq_le (hn : 1 ≤ n) (Z : MS n) :
    frob (score (toU Z)) ^ 2 ≤ 8160 * ‖Z‖ ^ 4 + 8002 * n ^ 4 := by
  have numeric : frob (score (toU Z)) ≤ 6.3 * (‖Z‖ * (‖Z‖ + 10 * n)) + n * n := by
    grw [frob_score_toU_le hn, sqrt_natCast_le, show 2 * π ≤ 6.3 by linarith [pi_lt_d2]]
  refine (pow_le_pow_left₀ (norm_nonneg _) numeric 2).trans ?_
  generalize ‖Z‖ = x
  generalize (n : ℝ) = y
  nlinarith [sq_nonneg (6.3 * (x * (x + 10 * y)) - y * y), sq_nonneg (x * (x - 10 * y)), sq_nonneg (x ^ 2 - y ^ 2),
    sq_nonneg (x ^ 2), sq_nonneg (y ^ 2)]

/-- `tr Ξ₁ = 2π ‖X₁‖_F² + 2π ⟨X₁, Id/r⟩ - n²` -/
private theorem trace_score_toU (hn : 1 ≤ n) (Z : MS n) :
    (score (toU Z)).trace = 2 * π * ‖Z‖ ^ 2 + 2 * π * ⟪cMat n, Z⟫_ℝ - n ^ 2 := by
  have trace := trace_score hn (toU Z)
  rw [← smul_add_cMat hn, inv_smul_smul₀ (rW_pos hn).ne', ← cMat, add_sub_cancel_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_comm] at trace
  linarith

section
variable {Λ : Submodule ℤ (MS n)} (hn : nZero ≤ n) (hΛ : IsDiscreteLattice Λ)
  (flat : gaussianMass √2 ((dual Λ : Set (MS n)) \ {0}) ≤ exp (-4 ^ n)) {c : MS n} (hc : c ∈ linearSpan Λ)
include hn hΛ flat hc

/-- The second moment, by Lemma 13.1 (c). -/
private theorem ex_frob_score : ((cosetLaw Λ 1 c).HasEx fun Z => frob (score (toU Z)) ^ 2) ∧
    (cosetLaw Λ 1 c).expectation (fun Z => frob (score (toU Z)) ^ 2) ≤ cScore * n ^ 4 := by
  have unit : gaussianMass 1 ((dual Λ : Set (MS n)) \ {0}) ≤ 0.01 :=
    (gaussianMass_subset_mono_width hΛ.isLat_dual one_pos (one_le_sqrt.2 one_le_two) Set.sdiff_subset).trans
      (flat.trans ((exp_neg_four_pow_le hn).trans (by norm_num)))
  obtain ⟨four : (cosetLaw Λ 1 c).HasEx fun Z => ‖Z‖ ^ 4, moment⟩ := ex_norm_four_le (one_le_of_large hn) hΛ unit hc
  have bound := frob_score_toU_sq_le (one_le_of_large hn)
  have square : (cosetLaw Λ 1 c).HasEx fun Z => frob (score (toU Z)) ^ 2 :=
    PMF.HasEx.of_le (by bdd) fun Z _ => (abs_sq _).trans_le (bound Z)
  refine ⟨square, (PMF.ex_le_affine fun Z _ => bound Z).trans ?_⟩
  logs [cMom, cScore]

/-- The mean of the trace, by Lemma 5.3 (a) and (b). -/
private theorem abs_ex_trace_score_le (rank : latticeRank Λ = n ^ 2) :
    |(cosetLaw Λ 1 c).expectation fun Z => (score (toU Z)).trace| ≤ 2 * π * (0.5 + 0.7 * (10 * n)) * exp (-4 ^ n) := by
  have trace := trace_score_toU (one_le_of_large hn)
  have shift := norm_cMat (n := n)
  generalize cMat n = p at trace shift
  have second : (cosetLaw Λ 1 c).HasEx fun Z => ‖Z‖ ^ 2 := Mild.summable_cosetLaw hΛ one_pos (by fun_prop) c
  have first : (cosetLaw Λ 1 c).HasEx fun Z => ⟪p, Z⟫_ℝ := Mild.summable_cosetLaw hΛ one_pos (by fun_prop) c
  obtain ⟨mean, -, cov⟩ := moments_cosetLaw hΛ flat ((exp_neg_four_pow_le hn).trans (by norm_num)) hc p p
  have split : (cosetLaw Λ 1 c).expectation (fun Z => (score (toU Z)).trace) =
      2 * π * ((cosetLaw Λ 1 c).expectation (fun Z => ‖Z‖ ^ 2) - latticeRank Λ / (2 * π) +
        (cosetLaw Λ 1 c).expectation fun Z => ⟪p, Z⟫_ℝ) := by
    simp only [trace]
    rw [PMF.HasEx.ex_sub, PMF.HasEx.ex_add, PMF.ex_const_mul, PMF.ex_const_mul, PMF.ex_const, rank]
    push_cast
    field
  grw [split, abs_mul, abs_of_pos two_pi_pos, abs_add_le, cov, mean, shift]
  exact le_of_eq (by ring)

end

/-- PAPER. P02 Lemma 14.2 (c); both expectations exist. -/
theorem ex_score (h : ProbeInput B s σ) :
    (Summable fun U₁ => (noiseLaw n s σ).real U₁ * frob (scoreAt σ U₁) ^ 2) ∧
    (noiseLaw n s σ).expectation (fun U₁ => frob (scoreAt σ U₁) ^ 2) ≤ cScore * n ^ 4 ∧
    (Summable fun U₁ => (noiseLaw n s σ).real U₁ * (scoreAt σ U₁).trace) ∧
    |(noiseLaw n s σ).expectation fun U₁ => (scoreAt σ U₁).trace| ≤ exp (-3 ^ n) := by
  have hσ := h.sigma_pos
  have hn := h.one_le
  have hs := h.pos
  have width : 0 < rW n * σ := by positivity
  obtain ⟨grid, gridRank, gridSpan, -⟩ :=
    colLat_full (full_ratLat (det_grid_ne (n := n) (show 0 < hZero n s by positivity)))
  have lattice := grid.smul (rW n * σ)⁻¹
  have rank := grid.rk_smul (inv_pos.2 width).ne'
  have flat : gaussianMass √2 ((dual ((rW n * σ)⁻¹ • gridLat n s) : Set (MS n)) \ {0}) ≤ exp (-4 ^ n) := by
    rw [gaussianMass_dual_inv_smul width, ← inv_div]
    exact h.flat_noise (by positivity) (sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩)
  have center : (rW n * σ)⁻¹ • -ofMat (σ • (1 : RMat n)) ∈ linearSpan ((rW n * σ)⁻¹ • gridLat n s) := by
    rw [linearSpan_smul (inv_pos.2 width).ne', gridSpan]
    exact mem_top
  have numeric : 2 * π * (0.5 + 0.7 * (10 * n)) * exp (-4 ^ n) ≤ exp (-3 ^ n) := by
    logs [large_real h.large, 2 * (3 : ℝ) ^ n ≤ 4 ^ n, 100 * (n : ℝ) ≤ 3 ^ n]
  obtain ⟨summable, moment⟩ := ex_frob_score h.large lattice flat center
  have mean := (abs_ex_trace_score_le h.large lattice flat center (rank.trans gridRank)).trans numeric
  rw [← map_normed hn hs hσ, PMF.HasEx.map_iff] at summable
  rw [← map_normed hn hs hσ, PMF.ex_map_eq] at moment mean
  simp only [score_toU hn] at summable moment mean
  simp only [scoreAt_eq hn hσ]
  have frobenius := PMF.HasEx.of_sq summable
  exact ⟨summable, moment, (PMF.HasEx.bdd_mul (.const _) frobenius).of_le fun U₁ _ => abs_trace_le_frob _, mean⟩

/-! ## Discrete Gaussians of width `r σ` with center `σ e`, as functions of `σ` -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Λ : Submodule ℤ V}
  {r w : ℝ} (hΛ : IsDiscreteLattice Λ)
include hΛ

theorem hasEx_latticeGaussian (hw : 0 < w) (c : V) {f : V → ℝ} (hf : Mild f) :
    (latticeGaussian Λ w c).HasEx fun y => f y := by
  simpa only [latticeGaussian, sub_eq_add_neg] using (GaussFamily.width (n := 0) (x₀ := (0 : ℝ)) (c := fun _ => -c)
    contDiffAt_const contDiffAt_const hw.ne').grows.hasEx hΛ.gaussPoints hf

variable (hr : 0 < r) (e : V)
include hr

/-- Expectations of functions with a mild bound depend continuously on `σ`. -/
theorem continuousOn_ex_latticeGaussian {k : ℝ → V → ℝ} (hk : ∀ y, ContinuousOn (k · y) (Set.Ioi 0))
    (bd : ∀ a > 0, ∃ g, Mild g ∧ ∀ σ ≥ a, ∀ y, |k σ y| ≤ g y) :
    ContinuousOn (fun σ => (latticeGaussian Λ (r * σ) (σ • e)).expectation fun y => k σ y) (Set.Ioi 0) := by
  intro σ (hσ : 0 < σ)
  obtain ⟨g, mild, le⟩ := bd _ (half_pos hσ)
  have family := GaussFamily.width (n := 0) (s := (r * ·)) (c := fun σ : ℝ => -(σ • e)) (x₀ := σ) (by fun_prop)
    (by fun_prop) (by positivity)
  simp only [latticeGaussian, sub_eq_add_neg]
  refine (family.continuousAt_ex hΛ.gaussPoints (fun y => (hk y).continuousAt (Ioi_mem_nhds hσ))
    fun δ hδ => (mild δ hδ).imp fun C hC => ?_).continuousWithinAt
  filter_upwards [Ici_mem_nhds (half_lt_self hσ)] with x hx y using (le x hx y).trans ((le_abs_self _).trans (hC _))

end

/-! ## Step 1 as a function of `σ` -/

theorem isLat_gridLat (hs : 0 < s) : IsDiscreteLattice (gridLat n s) :=
  (colLat_full (full_ratLat (det_grid_ne (by positivity)))).1

/-- `‖Ξ(y/σ)‖_F` has a mild bound, uniformly in `σ ≥ a`. -/
theorem exists_mild_score {a : ℝ} (ha : 0 < a) :
    ∃ g, Mild g ∧ ∀ σ ≥ a, ∀ y : MS n, frob (score (σ⁻¹ • y.mat)) ≤ g y := by
  refine ⟨fun y => 2 * π / rW n ^ 2 * ((a⁻¹ * ‖y‖ + √n) * (a⁻¹ * ‖y‖)) + n * √n, by fun_prop, fun σ le y => ?_⟩
  have one : frob (1 : RMat n) = √n := by rw [← norm_ofMat, norm_ofMat_one, Fintype.card_fin]
  have scaled : frob (σ⁻¹ • y.mat) ≤ a⁻¹ * ‖y‖ := by
    grw [frob_smul, abs_of_pos (inv_pos.2 (ha.trans_le le)), ← norm_ofMat, ofMat_mat, le]
  grw [score, frob_sub_le, frob_smul, frob_smul, frob_mul_le', l2_opNorm_transpose, l2_opNorm_le_frob, frob_sub_le,
    scaled, scaled, one, abs_of_nonneg (by positivity), Nat.abs_cast]

theorem continuousOn_score (y : MS n) (i j : Fin n) :
    ContinuousOn (fun σ : ℝ => score (σ⁻¹ • y.mat) i j) (Set.Ioi 0) := by
  have polynomial : Continuous fun x : ℝ => score (x • y.mat) i j := by
    simp only [score, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply]
    fun_prop
  exact polynomial.comp_continuousOn (continuousOn_inv₀.mono fun x h => ne_of_gt h)

private theorem ex_point (μ : PMF (QMat n)) (U₁ : QMat n) (f : QMat n → ℝ) :
    μ.expectation (fun U => (if toMS U = toMS U₁ then 1 else 0) * f U) = μ.real U₁ * f U₁ := by
  rw [PMF.expectation, tsum_eq_single U₁ fun U hU => by simp [toMS_injective.eq_iff, hU]]
  simp

variable (hn : 1 ≤ n) (hs : 0 < s)
include hn hs

theorem map_toMS_noiseLaw (hσ : 0 < σ) :
    (noiseLaw n s σ).map toMS = (latticeGaussian (gridLat n s) (rW n * σ) (σ • ofMat 1)).map (↑) := by
  have centered :=
    colsLaw_map (det_grid_ne (n := n) (show 0 < hZero n s by positivity)) (mul_pos (rW_pos hn) hσ) (σ • 1)
  simpa [cosetLaw_eq, PMF.map_comp, Function.comp_def] using! congrArg (PMF.map (· + ofMat (σ • 1))) centered

open Classical in
omit hn hs in
/-- PAPER. P02 Algorithm 14.1, step 1: `U₁ ∈ h₀ ℤ^(n × n)` has probabilities proportional to `ρ_(r σ)(U₁ - σ Id)`. -/
theorem noiseLaw_proportional (hn : 1 ≤ n) (hs : 0 < s) (hσ : 0 < σ) : ∃ c > 0, ∀ U₁, (noiseLaw n s σ).real U₁ =
    if ∃ N : IMat n, U₁ = hZero n s • ratM N then c * gaussianWeight (rW n * σ) (ofMat (matR U₁ - σ • 1)) else 0 := by
  have det := det_grid_ne (n := n) (show 0 < hZero n s by positivity)
  have width := mul_pos (rW_pos hn) hσ
  refine ⟨_, inv_pos.2 (rhoCoset_pos (colLat_full (full_ratLat det)).1 width (-ofMat (σ • 1))), fun U₁ => ?_⟩
  rw [noiseLaw, colsLaw_real det width, Set.indicator_apply, SetLike.mem_coe, toMS_mem_colLat, Common.latP_le_latP_iff,
    ite_div, zero_div, div_eq_inv_mul]
  simp only [Matrix.smul_mul, Matrix.one_mul]
  rfl

theorem noise_ex (hσ : 0 < σ) (f : MS n → ℝ) : (noiseLaw n s σ).expectation (fun U => f (toMS U)) =
    (latticeGaussian (gridLat n s) (rW n * σ) (σ • ofMat 1)).expectation fun y => f y := by
  rw [← PMF.ex_map_eq, map_toMS_noiseLaw hn hs hσ, PMF.ex_map_eq]

theorem hasEx_noise (hσ : 0 < σ) {f : MS n → ℝ} (hf : Mild f) : (noiseLaw n s σ).HasEx fun U => f (toMS U) := by
  rw [← PMF.HasEx.map_iff, map_toMS_noiseLaw hn hs hσ, PMF.HasEx.map_iff]
  exact hasEx_latticeGaussian (isLat_gridLat hs) (by positivity) _ hf

theorem hasEx_score (hσ : 0 < σ) (i j : Fin n) : (noiseLaw n s σ).HasEx fun U => scoreAt σ U i j :=
  have ⟨_, mild, le⟩ := exists_mild_score (n := n) hσ
  (hasEx_noise hn hs hσ mild).of_le fun U _ => (abs_le_frob ..).trans (le σ le_rfl (toMS U))

theorem continuousOn_noise_ex {k : ℝ → MS n → ℝ} (hk : ∀ y, ContinuousOn (k · y) (Set.Ioi 0))
    (bd : ∀ a > 0, ∃ g, Mild g ∧ ∀ σ ≥ a, ∀ y, |k σ y| ≤ g y) :
    ContinuousOn (fun σ => (noiseLaw n s σ).expectation fun U => k σ (toMS U)) (Set.Ioi 0) :=
  (continuousOn_ex_latticeGaussian (isLat_gridLat hs) (rW_pos hn) _ hk bd).congr fun _ hσ => noise_ex hn hs hσ _

theorem continuousOn_noise_real (U₁ : QMat n) : ContinuousOn (fun σ => (noiseLaw n s σ).real U₁) (Set.Ioi 0) := by
  have point := continuousOn_noise_ex hn hs (k := fun _ y => (if y = toMS U₁ then 1 else 0) * 1)
    (fun _ => continuousOn_const) fun _ _ => ⟨fun _ => 1, .const _, fun _ _ y => by split <;> simp⟩
  simp only [ex_point] at point
  simpa only [mul_one] using point

/-- Lemma 5.7 for step 1: `σ F'(σ) = E[Φ tr Ξ₁] - F(σ) E[tr Ξ₁]`. -/
theorem hasDerivAt_noise_ex {Φ : MS n → ℝ} (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) :
    ∃ F' : ℝ → ℝ, ContinuousOn F' (Set.Ioi 0) ∧ ∀ σ > 0,
      HasDerivAt (fun σ => (noiseLaw n s σ).expectation fun U => Φ (toMS U)) (F' σ) σ ∧
      σ * F' σ = (noiseLaw n s σ).expectation (fun U => Φ (toMS U) * (scoreAt σ U).trace) -
        (noiseLaw n s σ).expectation (fun U => Φ (toMS U)) * (noiseLaw n s σ).expectation fun U =>
          (scoreAt σ U).trace := by
  let T (σ : ℝ) (y : MS n) : ℝ := (score (σ⁻¹ • y.mat)).trace
  obtain ⟨F', cont, h⟩ := hasDerivAt_ex_latticeGaussian (isLat_gridLat (n := n) hs) (rW_pos hn) (ofMat 1) h01 (T := T)
    fun σ _ y => trace_score hn (σ⁻¹ • y.mat)
  refine ⟨F', cont, fun σ hσ => ⟨(h σ hσ).1.congr_of_eventuallyEq ?_, ?_⟩⟩
  · filter_upwards [Ioi_mem_nhds hσ] with x hx using noise_ex hn hs hx Φ
  · rw [(h σ hσ).2, ← noise_ex hn hs hσ Φ, ← noise_ex hn hs hσ (T σ), ← noise_ex hn hs hσ fun y => Φ y * T σ y]
    rfl

omit hn hs in
/-- PAPER. P02, sentence after (14.4): up to a summand free of `U₁`, `tr Ξ(U₁/σ)` is the derivative in `t = ln σ` of the
logarithm of the probability of `U₁` in step 1; by Lemma 5.7. -/
theorem hasDerivAt_log_noise (hn : 1 ≤ n) (hs : 0 < s) (t : ℝ) :
    ∃ a : ℝ, ∀ U₁ ∈ (noiseLaw n s (exp t)).support, HasDerivAt (fun t => log ((noiseLaw n s (exp t)).real U₁))
      ((scoreAt (exp t) U₁).trace + a) t := by
  refine ⟨-(noiseLaw n s (exp t)).expectation fun U => (scoreAt (exp t) U).trace, fun U₁ hU => ?_⟩
  obtain ⟨F', -, h⟩ := hasDerivAt_noise_ex hn hs (Φ := fun y => if y = toMS U₁ then 1 else 0) fun y => by split <;> simp
  have point (μ : PMF (QMat n)) : μ.expectation (fun U => if toMS U = toMS U₁ then 1 else 0) = μ.real U₁ := by
    simpa using ex_point μ U₁ 1
  obtain ⟨deriv, value⟩ := h (exp t) (exp_pos t)
  simp only [ex_point, point] at deriv value
  have drawn : (noiseLaw n s (exp t)).real U₁ ≠ 0 := PMF.mem_support_iff_real.1 hU
  refine ((deriv.comp t (hasDerivAt_exp t)).log drawn).congr_deriv ?_
  rw [mul_comm, value, Function.comp, div_eq_iff drawn]
  ring

end QL.P02.Rand
