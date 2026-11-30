/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Peel.Induction
public import QL.P03.Peel.Rational
import QL.P03.Peel.Rare
import QL.P02.Cut.Alg
import QL.Lattice.Gauss.Law.Basic
import QL.P03.Peel.Chain
import QL.P03.Peel.Profile
public import QL.Lattice.Haar.Short
import QL.Num.Logs.Basic
import QL.Lattice.Reduce.Reduced
public import QL.Text.Alg.Course.Meets

/-! # Paper 3, Section 18.1: an algorithm for `HSVP^±` from an algorithm as in Definition 15.2

Convention 18.1: the number `a` of a round is `a_* + i`; Descent is run with `a₀ = a_* + lg nd(X)`. -/

public section

namespace QL

open InnerProductSpace (gramSchmidt)
open MeasureTheory P02 Euclid Real Haar
open scoped ENNReal

variable {n : ℕ} {S : Interface} {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω}
  {Y : Ω → Submodule ℤ (Vec (Fin n))} {U : Ω → Matrix (Fin n) (Fin n) ℝ} {Θ : Ω → QMat n}

theorem Haar.Perturbed.measurable_comp (hΘ : Perturbed Q Y U Θ) {β : Type} [MeasurableSpace β] (F : QMat n → β) :
    Measurable fun ω => F (Θ ω) := fun s _ => by
  have : Countable (QMat n) := inferInstanceAs (Countable (Fin n → Fin n → ℚ))
  change MeasurableSet (Θ ⁻¹' (F ⁻¹' s))
  rw [← Set.biUnion_preimage_singleton]
  exact .biUnion (Set.to_countable _) fun M _ => hΘ.fiber M

/-- The mean over the law `ν` of the random matrix `Θ`. -/
theorem Haar.Perturbed.lintegral_eq_tsum {ν : PMF (QMat n)} (hΘ : Perturbed Q Y U Θ) (law : ∀ M, Q (Θ ⁻¹' {M}) = ν M)
    (F : QMat n → ℝ≥0∞) : ∫⁻ ω, F (Θ ω) ∂Q = ∑' M, ν M * F M := by
  let _ : MeasurableSpace (QMat n) := ⊤
  have : Countable (QMat n) := inferInstanceAs (Countable (Fin n → Fin n → ℚ))
  have measurable : Measurable Θ := hΘ.measurable_comp id
  rw [← lintegral_map measurable_from_top measurable, lintegral_countable']
  exact tsum_congr fun M => by rw [Measure.map_apply measurable trivial, law, mul_comm]

namespace P03

/-! ## Algorithm 18.2 -/

/-- What is used of the numbers `T i = 2^t ν`, `ν = nd(X)`, and of the norm bounds. It holds for the
idealized algorithm (`levels_ideal`) and under the rules of Appendix B.3 (`levels_levelT`). -/
structure Levels (g g' ĝ ĝ' : ℚ) (ν : ℝ) (T : ℕ → ℚ) : Prop where
  low : ∀ i : ℕ, 1 ≤ i → 2 ^ (astar g g' + i - logb 2 g - 1.01) * ν ≤ T i
  high : ∀ i : ℕ, 1 ≤ i → (ĝ * T i : ℝ) ≤ 2 ^ (astar g g' + i - 1) * ν
  dual : ∀ i : ℕ, 1 ≤ i → (ĝ' / T i : ℝ) ≤ 2 ^ (astar g g' - i + 0.011) / ν

variable {R : List (QVec n) → ℚ → Alg S (Option (TransOut n))} {g g' ĝ ĝ' : ℚ} {j : ℕ} {ans : AllowedAnswers S}
  {L : Laws S} {A H : EReal}

theorem two_rpow_add_logb {ν : ℝ} (hν : 0 < ν) (a x : ℝ) :
    (2 : ℝ) ^ (a + logb 2 ν + x) = 2 ^ (a + x) * ν := by logs

section
variable {ν : ℝ} {T : ℕ → ℚ} {i : ℕ}

/-- «`lg(‖y‖ nd(X)) ≤ 2 a_* - a + 0.01`» for `a = a_* + i`, because `2 a_* = h + h' + 1`; stated with the
`0.011` of Appendix B.3. -/
private theorem div_le_of_low {t : ℝ} (hg' : 1 ≤ g') (hν : 0 < ν)
    (low : 2 ^ (astar g g' + i - logb 2 g - 1.01) * ν ≤ t) : g' / t ≤ 2 ^ (astar g g' - i + 0.011) / ν :=
  have sum : logb 2 g + logb 2 g' + 1 = 2 * astar g g' := by rw [astar]; ring
  calc g' / t ≤ 2 ^ (-(astar g g' + i) + logb 2 g + logb 2 g' + 1.01) / ν := by logs
    _ = 2 ^ (2 * astar g g' - (astar g g' + i) + 0.01) / ν := by rw [← sum]; ring_nf
    _ ≤ _ := by gcongr 2 ^ ?_ / ν; exacts [one_le_two, by linarith]

theorem levels_ideal {X : Submodule ℤ (Vec (Fin n))} (hg : 1 ≤ g) (hg' : 1 ≤ g') (hX : IsDiscreteLattice X)
    (h : IdealLevels g g' X T) : Levels g g' g g' (normalizedDet X) T := by
  have hν := hX.nd_pos
  refine ⟨fun i hi => (h i hi).1, fun i hi => ?_, fun i hi => div_le_of_low hg' hν (h i hi).1⟩
  logs [(h i hi).1, (h i hi).2]

variable (hT : Levels g g' ĝ ĝ' ν T) (hν : 0 < ν) (hi : 1 ≤ i)
include hT hν hi

omit hν in
private theorem Levels.mul_le : (ĝ * T i : ℝ) ≤ 2 ^ (astar g g' + logb 2 ν + i - 1) := by logs [hT.high i hi]

private theorem Levels.cast_pos : (0 : ℝ) < T i := lt_of_lt_of_le (by positivity) (hT.low i hi)

private theorem Levels.le_logb : astar g g' + logb 2 ν + i - logb 2 g - 1.01 ≤ logb 2 (T i) := by logs [hT.low i hi]

end

/-! ## Lemma 18.3 -/

section
variable {B C : List (QVec n)}

private theorem head_ne_zero (hB : Indep B) (h : 0 < B.length) : B[0] ≠ 0 := fun e =>
  hB.ne_zero ⟨0, h⟩ (by simp [fam, e])

private theorem norm_head_le (h : 0 < B.length) : ‖toSpace B[0]‖ ≤ maxGramSchmidtNorm (fam B) := by
  have first : Finset.Iio (⟨0, h⟩ : Fin B.length) = ∅ := by ext; simp [Fin.lt_def]
  refine le_of_eq_of_le ?_ (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ ⟨0, h⟩)
  rw [InnerProductSpace.gramSchmidt_def, first]
  simp [fam]

private theorem fits_lll {a : ℝ} {K : ℕ} (hB : Indep B)
    (h : ¬2 ^ (a + K) * normalizedDet (latL B) < maxGramSchmidtNorm (fam (lll B))) :
    Fits B (lll B) (a + logb 2 (normalizedDet (latL B)) + K) :=
  have ⟨indep, lat, _⟩ := hB.lll
  ⟨⟨indep, lat⟩, (not_lt.1 h).trans_eq (two_rpow_add_logb hB.isLat.nd_pos ..).symm⟩

/-- The first vector of a list is a solution, if it is short. -/
private theorem isHsvpPm_head {c : ℝ} (hC : IsFull (latL B) (fam C)) (h : 0 < C.length)
    (short : ‖toSpace C[0]‖ ≤ c * normalizedDet (latL B)) : IsHsvpPm c (latL B) (true, C[0]) :=
  ⟨hC.mem ⟨0, h⟩, head_ne_zero hC.indep h, short⟩

/-- «One of the numbers `‖b₁‖/nd(X)` and `‖y‖ nd(X)` is at most `1.01 · 2^(a_*)`.» -/
private theorem le_or_le_of_mul {a i ν x y : ℝ} (hν : 0 < ν) (hx : x ≤ 2 ^ (a + i) * ν)
    (hy : y ≤ 2 ^ (a - i + 0.011) / ν) : x ≤ 1.01 * 2 ^ a * ν ∨ y ≤ 1.01 * 2 ^ a / ν := by
  by_contra! ⟨x_long, y_long⟩
  have product : x * y ≤ 2 ^ (0.011 : ℝ) * (2 ^ a) ^ 2 := by logs
  have square : 2 ^ (0.011 : ℝ) * (2 ^ a) ^ 2 ≤ (1.01 * 2 ^ a : ℝ) ^ 2 := by logs
  exact (product.trans square).not_gt (by logs)

/-- Both kinds of outputs of Descent contain a solution. -/
private theorem exists_isHsvpPm {T : ℕ → ℚ} {K : ℕ} {a : DescOut n} (hB : Indep B) (pos : 0 < B.length)
    (hT : Levels g g' ĝ ĝ' (normalizedDet (latL B)) T)
    (h : Descended B (astar g g' + logb 2 (normalizedDet (latL B))) K (fun i => ĝ' / T i) a) :
    ∃ p ∈ a.vectors, IsHsvpPm (1.01 * 2 ^ astar g g') (latL B) p := by
  have hν := hB.isLat.nd_pos
  obtain v | ⟨i, C, y⟩ := a
  · obtain ⟨full, short⟩ := h
    have v_pos : 0 < v.length := pos.trans_eq (full.card.trans hB.rk_latL).symm
    refine ⟨(true, v[0]), List.mem_map_of_mem (List.getElem_mem v_pos), isHsvpPm_head full v_pos ?_⟩
    calc ‖toSpace v[0]‖ ≤ 2 ^ (astar g g' + logb 2 (normalizedDet (latL B))) := short _ (List.getElem_mem v_pos)
      _ = 1 * 2 ^ astar g g' * normalizedDet (latL B) := by rw [rpow_add two_pos, two_rpow_logb hν, one_mul]
      _ ≤ _ := by gcongr; norm_num
  obtain ⟨one_le, -, fits, mem, ne, short⟩ := h
  have C_pos : 0 < C.length := pos.trans_eq (fits.basis.latticeRank_eq.symm.trans hB.rk_latL).symm
  have head_le : ‖toSpace C[0]‖ ≤ 2 ^ (astar g g' + i) * normalizedDet (latL B) :=
    (norm_head_le C_pos).trans (fits.gs.trans_eq (two_rpow_add_logb hν ..))
  rcases le_or_le_of_mul hν head_le (short.trans (hT.dual i one_le)) with primal | dual
  · exact ⟨(true, C[0]), List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem C_pos)),
      fits.basis.mem ⟨0, C_pos⟩, head_ne_zero fits.basis.indep C_pos, primal⟩
  · exact ⟨(false, y), List.mem_append_right _ (List.mem_singleton_self _), mem, ne, dual⟩

end

/-- P03 Lemma 18.3, first claim. -/
theorem hermite_sure {P T} {Θ : List (QVec n)} (hΘ : Indep Θ) (len : Θ.length = n) (hn : 1 ≤ n)
    (hT : Levels g g' ĝ ĝ' (normalizedDet (latL Θ)) T) : (hermite R g g' ĝ ĝ' j P T Θ).Sure ans fun o => ∀ a ∈ o,
      ∃ p ∈ a.vectors, IsHsvpPm (1.01 * 2 ^ astar g g') (latL Θ) p := by
  have hν := hΘ.isLat.nd_pos
  refine .step_bind (.compute_bind sure_lllList (.step_bind (.step_bind ?_)))
  simp only [decide_eq_true_eq]
  split_ifs with long done
  · exact .pure nofun
  · refine .pure ?_
    rintro _ ⟨⟩
    obtain ⟨indep, lat, length, -⟩ := hΘ.lll
    have pos : 0 < (lll Θ).length := by omega
    rw [done, Nat.cast_zero, add_zero, not_lt] at long
    refine ⟨(true, (lll Θ)[0]), List.mem_map_of_mem (List.mem_take_iff_getElem.2 ⟨0, by omega, rfl⟩),
      lat.le (Submodule.subset_span ⟨⟨0, pos⟩, rfl⟩), head_ne_zero indep pos, ?_⟩
    calc ‖toSpace (lll Θ)[0]‖ ≤ 1 * 2 ^ astar g g' * normalizedDet (latL Θ) := by
          simpa using (norm_head_le pos).trans long
      _ ≤ 1.01 * 2 ^ astar g g' * normalizedDet (latL Θ) := by gcongr; norm_num
  · exact (descent_sure hΘ (fits_lll hΘ long) (by omega) fun i hi _ => hT.mul_le hi).mono
      fun o h a ha => exists_isHsvpPm hΘ (by omega) hT (h a ha)

/-- Lemma 18.3, second claim: `a - a_* ≤ n`, as `a_* > 0`, and `a ≥ n`. -/
theorem rounds_le {g g' : ℝ} (hg : 1 ≤ g) (hg' : 1 ≤ g') : rounds n g g' ≤ n ∧ n ≤ astar g g' + rounds n g g' := by
  have astar_nonneg : 0 ≤ astar g g' := by logs [astar]
  exact ⟨Nat.ceil_le.2 (max_le (sub_le_self _ astar_nonneg) n.cast_nonneg),
    sub_le_iff_le_add'.1 ((le_max_left ..).trans (Nat.le_ceil _))⟩

/-- «`‖B̃‖ ≤ 2^((n-1)/2) λ_n(X)`» -/
theorem gsMax_lll_le_succMin {B : List (QVec n)} (hB : Indep B) (len : B.length = n) :
    maxGramSchmidtNorm (fam (lll B)) ≤ √2 ^ (n - 1) * successiveMinimum (latL B) n := by
  obtain ⟨indep, lat, length, reduced, -⟩ := hB.lll
  have nonneg : 0 ≤ successiveMinimum (latL B) n := lam_nonneg ..
  refine maxGramSchmidtNorm_le (by positivity) fun i => ?_
  have le_lam : (√2 ^ ((lll B).length - (i + 1)))⁻¹ * ‖gramSchmidt ℝ (fam (lll B)) i‖ ≤
      successiveMinimum (latL B) n :=
    (reduced.lam_mem ⟨indep, lat⟩ i).1.trans (lam_mono hB.isLat (by omega) (hB.rk_latL.trans len).ge)
  rw [inv_mul_le_iff₀ (by positivity)] at le_lam
  refine le_lam.trans (mul_le_mul_of_nonneg_right ?_ nonneg)
  exact pow_le_pow_right₀ (one_le_sqrt.2 one_le_two) (by omega)

/-- «`‖B̃‖ ≤ 2^((n-1)/2) λ_n(X) ≤ 2^((n-1)/2) 8.3 √n nd(X) ≤ 2^n nd(X)`» -/
private theorem gsMax_lll_le {B : List (QVec n)} (hB : Indep B) (len : B.length = n) (hn : 16 ≤ n)
    (bal : Balanced 8.28 (latL B)) : maxGramSchmidtNorm (fam (lll B)) ≤ 2 ^ n * normalizedDet (latL B) := by
  rw [Balanced, hB.rk_latL.trans len] at bal
  have nd_pos := hB.isLat.nd_pos
  calc maxGramSchmidtNorm (fam (lll B)) ≤ √2 ^ (n - 1) * successiveMinimum (latL B) n := gsMax_lll_le_succMin hB len
    _ ≤ √2 ^ (n - 1) * (8.3 * √n * normalizedDet (latL B)) := by gcongr; exact bal.trans (by gcongr; norm_num)
    _ ≤ 2 ^ n * normalizedDet (latL B) := by logs

private theorem indep_at (hΘ : Perturbed Q Y U Θ) (ω) : Indep (cols (Θ ω)) := (hΘ.basis ω).indep

/-- The test of Algorithm 18.2: the reduced basis is too long. -/
private abbrev TooLong (g g' : ℚ) (Θ : List (QVec n)) : Prop :=
  2 ^ (astar g g' + rounds n g g') * normalizedDet (latL Θ) < maxGramSchmidtNorm (fam (lll Θ))

/-- If `λ_n(Y) ≤ 8.27 √n nd(Y)`, then the reduced basis of `X = T Y` passes the test. -/
private theorem lt_lam_of_tooLong (hΘ : Perturbed Q Y U Θ) (hn : 16 ≤ n) (hg : 1 ≤ g) (hg' : 1 ≤ g') {ω}
    (long : TooLong g g' (cols (Θ ω))) : 8.27 * √n * normalizedDet (Y ω) < successiveMinimum (Y ω) n := by
  obtain ⟨_, ι, v, x, -, -, -, hY, -⟩ := hΘ.haar
  obtain ⟨v_pos, Y_eq⟩ := hY ω
  have isLat : IsDiscreteLattice (Y ω) := Y_eq ▸ isLat_place ι v_pos _
  have rank : latticeRank (Y ω) = n := (Y_eq ▸ rk_place ι v_pos _ :).trans finrank_euclideanSpace_fin
  obtain ⟨f, biLip, -⟩ := exists_biLip_act (Y := Y ω) (by omega) (hΘ.near ω)
  by_contra! short
  have bal : Balanced 8.28 (latL (cols (Θ ω))) := by
    rw [show latL _ = _ from (hΘ.basis ω).spannedLattice_eq]
    exact Balanced.biLip hn isLat (hΘ.basis ω).isLat biLip (by rwa [Balanced, rank])
  refine long.not_ge ((gsMax_lll_le (indep_at hΘ ω) (length_cols _) hn bal).trans ?_)
  rw [← rpow_natCast]
  gcongr
  exacts [one_le_two, (rounds_le (mod_cast hg) (mod_cast hg')).2]

/-- Lemma 18.3, third claim, with `C = 16`. -/
theorem measure_gsMax_lll_le (hΘ : Perturbed Q Y U Θ) (hn : 16 ≤ n) (hg : 1 ≤ g) (hg' : 1 ≤ g') :
    Q {ω | 2 ^ (astar g g' + rounds n g g') * normalizedDet (latL (cols (Θ ω))) <
      maxGramSchmidtNorm (fam (lll (cols (Θ ω))))} ≤ 2⁻¹ ^ n := by
  have dim : Module.finrank ℝ (Vec (Fin n)) = n := finrank_euclideanSpace_fin
  have ends_at_once : Peeling Q Y (.dirac ()) fun _ => ⟨fun _ => False, fun _ => true, 0⟩ :=
    ⟨hΘ.prob, inferInstance, hΘ.haar, by omega,
      ⟨fun _ => .empty, fun _ => measurable_const, fun _ => measurable_const⟩,
      fun _ _ _ => ⟨fun _ => False.elim, fun _ => False.elim⟩⟩
  refine le_trans ?_ (ends_at_once.bal_last (i := 0) (r := n) dim.symm)
  rw [← lintegral_indicator_one (hΘ.measurable_comp fun M => TooLong g g' (cols M)).setOf]
  refine lintegral_mono (Set.indicator_le fun ω long => ?_)
  simp [traj, markov, Ended, Defined, Hist.All, block, lt_lam_of_tooLong hΘ hn hg hg' long]

/-! ## Proposition 18.4 -/

/-- «`n 2^(-j) ≤ 2^(-n)`» -/
private theorem cast_mul_half_pow_le {K : ℕ} (hK : K ≤ n) (hj : 2 * n ≤ j) : (K * 2⁻¹ ^ j : ℝ≥0∞) ≤ 2⁻¹ ^ n := by
  rw [← ofReal_inv_two_pow, ← ofReal_inv_two_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul K.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal (by logs [K ≤ 2 ^ n])

private theorem hermite_prob {P T} {Θ : List (QVec n)} {e : ℕ → ℝ≥0∞} (hΘ : Indep Θ) (len : Θ.length = n)
    (hj : 2 * n ≤ j) (hg : 1 ≤ g) (hg' : 1 ≤ g') (hR : Transfers L R ĝ ĝ' A H (· = n))
    (hT : Levels g g' ĝ ĝ' (normalizedDet (latL Θ)) T)
    (hP : ∀ i : ℕ, 1 ≤ i → i ≤ n → ∀ B, Fits Θ B (astar g g' + logb 2 (normalizedDet (latL Θ)) + i) →
      (P B i).prob L (fun o =>
      ¬∃ B' ∈ o, IsBasis (fam B') (latL Θ) ∧ area (fam B') (logb 2 (T i)) ≤ A ∧ height (fam B') (logb 2 (T i)) ≤ H) ≤
        e i) :
    (hermite R g g' ĝ ĝ' j P T Θ).prob L (· = none) ≤
      (if TooLong g g' Θ then 1 else 0) + (2⁻¹ ^ n + ∑ i ∈ Finset.Icc 1 n, e i) := by
  have hν := hΘ.isLat.nd_pos
  have rounds_le : rounds n g g' ≤ n := (rounds_le (mod_cast hg) (mod_cast hg')).1
  simp only [hermite, Alg.bind_eq, Alg.prob_step_bind, hΘ.out_lllList.computed.prob_bind, decide_eq_true_eq]
  split_ifs with long done
  · exact Alg.prob_le_one.trans le_self_add
  · simp
  calc _ ≤ rounds n g g' * 2⁻¹ ^ j + ∑ i ∈ Finset.Icc 1 (rounds n g g'), e i :=
        descent_prob hΘ (fits_lll hΘ long) (by rwa [len])
          (fun i hi _ => ⟨mod_cast hT.cast_pos hν hi, hT.mul_le hi⟩) fun i hi hi' => hP i hi (hi'.trans rounds_le)
    _ ≤ 2⁻¹ ^ n + ∑ i ∈ Finset.Icc 1 n, e i := add_le_add (cast_mul_half_pow_le rounds_le hj)
        (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right rounds_le))
    _ ≤ _ := le_add_self

/-- The mean of the bound of `hermite_prob`. -/
private theorem lintegral_le (hΘ : Perturbed Q Y U Θ) (hn : 16 ≤ n) (hg : 1 ≤ g) (hg' : 1 ≤ g')
    {F : QMat n → ℝ≥0∞} {e : ℕ → QMat n → ℝ≥0∞} {c : ℝ} (hc : 0 ≤ c) (total : n * c + 2 * 2⁻¹ ^ n ≤ 0.01)
    (he : ∀ i, 1 ≤ i → i ≤ n → ∫⁻ ω, e i (Θ ω) ∂Q ≤ .ofReal c) (hF : ∀ M, Indep (cols M) →
      F M ≤ (if TooLong g g' (cols M) then 1 else 0) + (2⁻¹ ^ n + ∑ i ∈ Finset.Icc 1 n, e i M)) :
    ∫⁻ ω, F (Θ ω) ∂Q ≤ .ofReal 0.01 := by
  have := hΘ.prob
  have test : ∫⁻ ω, (if TooLong g g' (cols (Θ ω)) then 1 else 0) ∂Q ≤ 2⁻¹ ^ n :=
    le_trans (le_of_eq (by simp [Set.indicator_apply]))
      ((lintegral_indicator_one_le _).trans (measure_gsMax_lll_le hΘ hn hg hg'))
  have rounds : ∑ i ∈ Finset.Icc 1 n, ∫⁻ ω, e i (Θ ω) ∂Q ≤ .ofReal (n * c) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun i hi => he i (Finset.mem_Icc.1 hi).1 (Finset.mem_Icc.1 hi).2).trans_eq ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast]
  calc ∫⁻ ω, F (Θ ω) ∂Q
      ≤ ∫⁻ ω, (if TooLong g g' (cols (Θ ω)) then 1 else 0) + (2⁻¹ ^ n + ∑ i ∈ Finset.Icc 1 n, e i (Θ ω)) ∂Q :=
        lintegral_mono fun ω => hF _ (indep_at hΘ ω)
    _ = ∫⁻ ω, (if TooLong g g' (cols (Θ ω)) then 1 else 0) ∂Q +
        (2⁻¹ ^ n + ∑ i ∈ Finset.Icc 1 n, ∫⁻ ω, e i (Θ ω) ∂Q) := by
      rw [lintegral_add_right _ (hΘ.measurable_comp fun M => 2⁻¹ ^ n + ∑ i ∈ Finset.Icc 1 n, e i M),
        lintegral_add_left measurable_const, lintegral_finsetSum _ fun i _ => hΘ.measurable_comp (e i)]
      simp
    _ ≤ 2⁻¹ ^ n + (2⁻¹ ^ n + .ofReal (n * c)) := by gcongr
    _ = .ofReal (n * c + 2 * 2⁻¹ ^ n) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), two_mul,
        ENNReal.ofReal_add (by positivity) (by positivity), ofReal_inv_two_pow]
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal total

variable {T : QMat n → ℕ → ℚ}

/-- P03 Proposition 18.4 (a), also under the rules of Appendix B.3. -/
theorem level_base (hΘ : Perturbed Q Y U Θ) (hn : 16 ≤ n) (hj : 2 * n ≤ j) (hg : 1 ≤ g)
    (hg' : 1 ≤ g') (hR : Transfers L R ĝ ĝ' A H (· = n))
    (hT : ∀ M, Indep (cols M) → Levels g g' ĝ ĝ' (normalizedDet (latL (cols M))) (T M))
    (hH : (logb 2 g + 2 : ℝ) ≤ H) (hA : (n * (logb 2 g + 1.01) : ℝ) ≤ A) :
    ∫⁻ ω, (hermite R g g' ĝ ĝ' j trivialP (T (Θ ω)) (cols (Θ ω))).prob L (· = none) ∂Q ≤ .ofReal 0.01 := by
  have total : n * 0 + 2 * (2⁻¹ : ℝ) ^ n ≤ 0.01 := by linarith [half_pow_le (K := ℝ) hn]
  refine lintegral_le hΘ hn hg hg' (e := 0) (c := 0) le_rfl total (fun _ _ _ => by simp)
    (F := fun M => (hermite R g g' ĝ ĝ' j trivialP (T M) (cols M)).prob L (· = none)) fun M hM => ?_
  refine hermite_prob hM (length_cols M) hj hg hg' hR (hT M hM) fun i hi _ B hB => ?_
  have len : B.length = n := hB.basis.latticeRank_eq.symm.trans (hM.rk_latL.trans (length_cols M))
  obtain ⟨height_le, area_le⟩ := trivial_bounds hB.basis.indep (List.ne_nil_of_length_pos (by omega)) hB.gs
    (logb_nonneg one_lt_two (mod_cast hg)) ((hT M hM).le_logb hM.isLat.nd_pos hi)
  refine (Alg.prob_eq_zero (.pure fun bad => bad ⟨B, rfl, hB.basis, ?_, ?_⟩)).le
  · exact (EReal.coe_le_coe (area_le.trans_eq (by rw [len]))).trans hA
  · exact (EReal.coe_le_coe (height_le.trans (by linarith))).trans hH

/-- «`0.74^(r_*) ≤ 2^(-0.43 r_*) ≤ 2^(-8) nb^(-2)`» -/
private theorem pow_rstar_le {nb : ℕ} (h : 16 ≤ nb) : (0.74 : ℝ) ^ rstar nb ≤ 2⁻¹ ^ 8 * (nb ^ 2 : ℝ)⁻¹ := by
  have base : (0.74 : ℝ) ≤ 2 ^ (-0.43 : ℝ) := by interval
  have large : 4 + 5 * logb 2 nb + 16 ≤ rstar nb := by logs [rstar, 4 ≤ √nb]
  calc (0.74 : ℝ) ^ rstar nb ≤ (2 ^ (-0.43 : ℝ)) ^ rstar nb := by gcongr
    _ = 2 ^ (-0.43 * rstar nb : ℝ) := (rpow_mul_natCast two_pos.le ..).symm
    _ ≤ _ := by logs

/-- «`6 n 0.74^(r_*) + 2^(1-n) ≤ 0.01`» -/
private theorem total_le {nb : ℕ} (hn : 16 ≤ n) (le : n ≤ nb) :
    n * (6 * 0.74 ^ rstar nb : ℝ) + 2 * 2⁻¹ ^ n ≤ 0.01 := by
  have rounds : n * (6 * 0.74 ^ rstar nb : ℝ) ≤ 0.009 :=
    calc n * (6 * 0.74 ^ rstar nb : ℝ) ≤ nb * (6 * (2⁻¹ ^ 8 * (nb ^ 2 : ℝ)⁻¹)) := by
          gcongr
          exact pow_rstar_le (hn.trans le)
      _ ≤ 0.009 := by logs [hn.trans le]
  linarith [half_pow_le (K := ℝ) hn]

/-- «`G ≥ c₀`» -/
private theorem cZero_le {nb : ℕ} (h : 40 ≤ nb) : cZero ≤ logb 2 (2 * omega nb * √nb) := by
  logs [cZero, omega_sq nb, 1 ≤ log (2 * nb + 4 : ℕ)]

/-- As `t₊ ≥ w`, the exponent in the bound of Lemma 17.10 is at most `-j₁/r₁ + 1/(r_* - 1)`. -/
private theorem bound_le_fit {P : PeelPar n} (hP : P.Valid) {t : ℝ} (ht : P.w ≤ t) : P.bound t ≤ P.fit := by
  have w_pos : 0 < P.w := by linarith [hP.seven]
  have r₁_pos : (0 : ℝ) < P.r₁ := by exact_mod_cast (by have := hP.ranks; omega)
  unfold PeelPar.bound PeelPar.fit
  gcongr
  rw [neg_le, le_div_iff₀ w_pos, PeelPar.j₁, Nat.cast_sub hP.lt.le, sub_div, div_self r₁_pos.ne', PeelPar.w']
  linarith [mul_le_mul_of_nonneg_left ht (div_nonneg n.cast_nonneg r₁_pos.le)]

/-- «`A_(B')(t + lg nd(X)) = Ā(t) ≤ Ā(t₊ - H₀)`» -/
private theorem area_le_areaBar {B : List (QVec n)} {t s : ℝ} (hB : Indep B)
    (hs : t + logb 2 (normalizedDet (latL B)) ≤ s) :
    area (fam B) s ≤ areaBar (normProfile (fam B)) t :=
  (Finset.sum_le_sum fun _ _ => max_le_max_right _ (sub_le_sub_left hs _)).trans_eq (areaBar_normProfile hB _).symm

/-- All entries are at most `t₊`, so that `H_(B')(t + lg nd(X)) ≤ H₀`. -/
private theorem height_le_of_profile {B : List (QVec n)} {t s H₀ : ℝ} (hB : Indep B) (pos : 0 < B.length)
    (entries : ∀ i, normProfile (fam B) i ≤ t) (hs : t - H₀ + logb 2 (normalizedDet (latL B)) ≤ s) :
    height (fam B) s ≤ H₀ := by
  have hν := hB.isLat.nd_pos
  have gs_pos (i) : 0 < ‖gramSchmidt ℝ (fam B) i‖ := norm_gs_pos hB i
  have gsMax_le_rpow : maxGramSchmidtNorm (fam B) ≤ 2 ^ t * normalizedDet (latL B) := maxGramSchmidtNorm_le
    (by positivity) fun i =>
    (div_le_iff₀ hν).1 ((logb_le_iff_le_rpow one_lt_two (div_pos (gs_pos i) hν)).1 (entries i))
  change logb 2 (maxGramSchmidtNorm (fam B)) - s ≤ _
  logs [(gs_pos ⟨0, pos⟩).trans_le (norm_gramSchmidtVector_le_maxGramSchmidtNorm _ _)]

/-- PAPER. P03 Appendix B.3: the bound `2^(t₊ - G) nd(X)` for the bases that Descent passes to Peel, with
`t₊ - G = a_* + i`, satisfies the assumption of Lemma 17.12, also under the rules. -/
theorem le_input {P : PeelPar n} {ε : ℝ} {X : Submodule ℤ (Vec (Fin n))}
    (hG : logb 2 (2 * omega P.nb * √P.nb) ≤ P.w - astar g g') (hP : P.Valid) (hε : ε ≤ epsB n)
    (hX : IsDiscreteLattice X) (i : ℕ) :
    2 ^ (astar g g' + logb 2 (normalizedDet X) + i) ≤ P.input (P.w + i) ε X := by
  have ranks := hP.ranks
  have half_le : 2⁻¹ ≤ exp (-ε) := by
    have small : (2⁻¹ : ℝ) ^ (5 * n) ≤ 2⁻¹ ^ 5 := half_pow_le (by omega)
    unfold epsB at hε
    linarith [add_one_le_exp (-ε)]
  have nd_pos := hX.nd_pos
  have G_large : 2 * omega P.nb * √P.nb ≤ 2 ^ (P.w - astar g g') := by logs
  calc 2 ^ (astar g g' + logb 2 (normalizedDet X) + i) = 2 ^ (P.w + i) * normalizedDet X / 2 ^ (P.w - astar g g') := by
        logs
    _ ≤ 2 ^ (P.w + i) * normalizedDet X / (2 * omega P.nb * √P.nb) := by gcongr; positivity [show 0 < P.nb by omega]
    _ ≤ P.input (P.w + i) ε X := by logs [PeelPar.input]

section
variable {K : Type} [Enc K] {u : Subs S (QVec n) K} {P : PeelPar n} {ε η γ : ℝ} [∀ h k, (smithTask h k).Method]

/-- If Peel does not return `⊥` and (Norm concentration) holds, the input of `ℛ` satisfies the bounds `A` and `H`. -/
private theorem prob_bounds_le {ρ : Rules (QVec n) K} {Θ B : List (QVec n)} {t s x : ℝ}
    (ready : (Desk.rat ρ Θ B).Ready u P L t ε η γ (latL Θ) x) (hg : 1 ≤ g) (fit : Fit P g g' A H) (ht : P.w ≤ t)
    (hs : t - (logb 2 g + (P.w - astar g g') + 1.01) + logb 2 (normalizedDet (latL Θ)) ≤ s) :
    ((Desk.rat ρ Θ B).peel u P).prob L (fun o => ¬∃ B' ∈ o, IsBasis (fam B') (latL Θ) ∧ area (fam B') s ≤ A ∧
      height (fam B') s ≤ H) ≤ ((Desk.rat ρ Θ B).runFrom u P []).prob L ((Desk.rat ρ Θ B).Fails P) := by
  have ranks := ready.valid.ranks
  have cZero_le_H₀ : cZero ≤ logb 2 g + (P.w - astar g g') + 1.01 := by
    have h_nonneg : 0 ≤ logb 2 g := logb_nonneg one_lt_two (mod_cast hg)
    linarith [(cZero_le (nb := P.nb) (by omega)).trans fit.G]
  have flips (h ς) (o : (u.flip ((Desk.rat ρ Θ B).probAt h)).Out L.ans ς) :
      sign (ρ.val ((Desk.rat ρ Θ B).probAt h)) ς ≠ 0 := by
    obtain ⟨_, rfl, ne⟩ := (Alg.Among.of_dist (ready.good.flip h) (Set.mem_singleton _)).sure ς o
    exact ne
  refine (ready.sound.prob_peel _).trans_le (Alg.prob_mono fun o out bad ⟨p, hp, flat⟩ => bad ?_)
  obtain ⟨entries, area_le⟩ := ready.sound.profile ready.valid ready.near ready.tol ht ⟨cZero_le_H₀, fit.w⟩ flips
    o out p hp flat
  have ends := (ready.sound.run_sure (R := ⊤) ready.valid (fun _ _ _ _ _ _ => trivial) o out p hp).1
  have basis := (ready.sound.lifts ends.inv.held ends.basis).1
  rw [← show latL _ = _ from basis.spannedLattice_eq] at hs
  refine ⟨_, Option.mem_map_of_mem _ hp, basis, le_trans (EReal.coe_le_coe ?_) fit.fit,
    le_trans (EReal.coe_le_coe ?_) fit.H⟩
  · refine (area_le_areaBar basis.indep hs).trans (area_le.trans ?_)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (bound_le_fit ready.valid ht) (by linarith [one_le_cZero])
  · have len := basis.latticeRank_eq.symm.trans ready.sound.rk
    exact height_le_of_profile basis.indep (lt_of_lt_of_eq (by omega) len.symm) entries hs

/-- P03 Proposition 18.4 (b), also under the rules of Appendix B.3; in round `i` we have `t₊ = a + G = w + i`. -/
theorem level_step {ρ : QMat n → ℕ → Rules (QVec n) K} (hΘ : Perturbed Q Y U Θ) (hP : P.Valid)
    (hj : 2 * n ≤ j) (hg : 1 ≤ g) (hg' : 1 ≤ g') (hR : Transfers L R ĝ ĝ' A H (· = n))
    (hT : ∀ M, Indep (cols M) → Levels g g' ĝ ĝ' (normalizedDet (latL (cols M))) (T M)) (fit : Fit P g g' A H)
    (tol : Tol P ε η γ) (hρ : ∀ M B (i : ℕ), Indep (cols M) → 1 ≤ i → i ≤ n →
      (Desk.rat (ρ M i) (cols M) B).Near P (P.w + i) ε η (latL (cols M)) ∧ u.Good (.rat (ρ M i) (cols M) B) P L γ η) :
    ∫⁻ ω, (hermite R g g' ĝ ĝ' j (fun B i => (Desk.rat (ρ (Θ ω) i) (cols (Θ ω)) B).peel u P) (T (Θ ω))
      (cols (Θ ω))).prob L (· = none) ∂Q ≤ .ofReal 0.01 := by
  have ranks := hP.ranks
  have w_le (i : ℕ) : P.w ≤ P.w + i := le_add_of_nonneg_right i.cast_nonneg
  have ready M B (i : ℕ) (hM : Indep (cols M)) (one_le : 1 ≤ i) (le : i ≤ n)
      (hB : Fits (cols M) B (astar g g' + logb 2 (normalizedDet (latL (cols M))) + i)) :
      (Desk.rat (ρ M i) (cols M) B).Ready u P L (P.w + i) ε η γ (latL (cols M))
        (P.input (P.w + i) ε (latL (cols M))) := by
    obtain ⟨near, good⟩ := hρ M B i hM one_le le
    have gs_le := hB.gs.trans (le_input fit.G hP tol.eps.2 hM.isLat i)
    exact ⟨⟨hP, (sound_rat hM (length_cols M) hB.basis).mono gs_le, near⟩, tol, good⟩
  refine lintegral_le hΘ (by omega) hg hg' (by positivity) (total_le (by omega) hP.le)
    (fun i one_le le => lintegral_run_le hP (w_le i) hΘ fun ω B hB => ready _ B i (indep_at hΘ ω) one_le le hB)
    (e := fun i M => ⨆ (B) (_ : Fits (cols M) B (astar g g' + logb 2 (normalizedDet (latL (cols M))) + i)),
      ((Desk.rat (ρ M i) (cols M) B).runFrom u P []).prob L ((Desk.rat (ρ M i) (cols M) B).Fails P))
    (F := fun M => (hermite R g g' ĝ ĝ' j (fun B i => (Desk.rat (ρ M i) (cols M) B).peel u P) (T M) (cols M)).prob L
      (· = none)) fun M hM => ?_
  refine hermite_prob hM (length_cols M) hj hg hg' hR (hT M hM) fun i hi le B hB => le_iSup₂_of_le B hB ?_
  exact prob_bounds_le (ready M B i hM hi le hB) hg fit (w_le i) (by linarith [(hT M hM).le_logb hM.isLat.nd_pos hi])

omit [Enc K] [∀ h k, (smithTask h k).Method] in
/-- At most `n` rounds, each with one run of `P` and at most `j` runs of `R`. -/
theorem hermite_wp {P T} {Θ : List (QVec n)} {p : S.Query → ℝ≥0∞} {x y : ℝ≥0∞} (hΘ : Indep Θ) (hg : 1 ≤ g)
    (hg' : 1 ≤ g') (hT : Levels g g' ĝ ĝ' (normalizedDet (latL Θ)) T)
    (hP : ∀ B i, IsBasis (fam B) (latL Θ) → (P B i).wp (L.fn p) 0 0 ≤ x)
    (hR : ∀ B T, (R B T).wp (L.fn p) 0 0 ≤ y) : (hermite R g g' ĝ ĝ' j P T Θ).wp (L.fn p) 0 0 ≤ n * (x + j * y) := by
  simp only [hermite, Alg.bind_eq, Alg.wp_bind, Alg.wp_step, hΘ.out_lllList.computed.wp_laws, decide_eq_true_eq]
  split_ifs with long done
  · exact zero_le
  · exact zero_le
  refine (descent_wp hΘ (fits_lll hΘ long) (fun i hi _ => hT.mul_le hi)
    (fun i _ _ B hB => hP B i hB.basis) fun _ _ _ _ _ => hR ..).trans ?_
  simp only [zero_add, add_zero]
  gcongr
  exact (rounds_le (mod_cast hg) (mod_cast hg')).1

omit [Enc K] [∀ h k, (smithTask h k).Method] in
theorem hermite_asks {P T ans ok} {Θ : List (QVec n)} {Q : List (QVec n) → Prop} (hΘ : Indep Θ) (hg : 1 ≤ g)
    (hg' : 1 ≤ g') (hT : Levels g g' ĝ ĝ' (normalizedDet (latL Θ)) T)
    (hP : ∀ i ≤ n, ∀ C, Fits Θ C (astar g g' + logb 2 (normalizedDet (latL Θ)) + i) →
      Arises Θ (lll Θ) (2 ^ (astar g g' + n) * normalizedDet (latL Θ)) C →
        (P C i).Abides ans ok fun o => ∀ B ∈ o, Q B)
    (hR : ∀ i ≤ n, ∀ B, Q B → (R B (T i)).Asks ans ok) : (hermite R g g' ĝ ĝ' j P T Θ).Asks ans ok := by
  have le : rounds n g g' ≤ n := (rounds_le (mod_cast hg) (mod_cast hg')).1
  have hν := hΘ.isLat.nd_pos
  refine .step_bind (.compute_bind sure_lllList (.step_bind (.step_bind ?_)))
  simp only [decide_eq_true_eq]
  split_ifs with long done
  exacts [.pure, .pure, descent_asks (Q := fun _ => Q) hΘ (fits_lll hΘ long) (fun i hi _ => hT.mul_le hi)
    (fun i _ hi C fits arises => hP i (hi.trans le) C fits (arises.imp_right fun ⟨v, full, short, e⟩ =>
      ⟨v, full, fun x hx => (short x hx).trans (by rw [two_rpow_add_logb hν]; gcongr; exact one_le_two), e⟩))
    fun i _ hi => hR i (hi.trans le)]

/-- P03 Proposition 18.4 (b), last claim: at most `n²` runs of `𝒜`, each of the price `y`. -/
theorem level_step_wp {T} {Θ : List (QVec n)} {ρ : ℕ → Rules (QVec n) K} {p : S.Query → ℝ≥0∞} {y z : ℝ≥0∞}
    (hP : P.Valid) (hΘ : Indep Θ) (len : Θ.length = n) (hg : 1 ≤ g) (hg' : 1 ≤ g')
    (hT : Levels g g' ĝ ĝ' (normalizedDet (latL Θ)) T) (hR : ∀ B T, (R B T).wp (L.fn p) 0 0 ≤ z)
    (hd : ∀ C s, (u.draw C s).wp (L.fn p) 0 0 ≤ 0) (hf : ∀ s, (u.flip s).wp (L.fn p) 0 0 ≤ 0)
    (hA : ∀ C, Indep C → C ≠ [] → C.length ≤ P.r₁ → (u.sivp C).wp (L.fn p) 0 0 ≤ y) :
    (hermite R g g' ĝ ĝ' j (fun B i => (Desk.rat (ρ i) Θ B).peel u P) T Θ).wp (L.fn p) 0 0 ≤ n * (n * y + j * z) := by
  refine hermite_wp hΘ hg hg' hT (fun B i hB => ((sound_rat hΘ len hB).peel_wp hP hd hf hA).trans ?_) hR
  have ranks := hP.ranks
  gcongr
  omega

end

/-! ## The idealized algorithms of Sections 17.2 and 18.1

Samples and signs are exact; they and the outputs of `𝒜` come from oracles. -/

section
variable {r₁ : ℕ} {γ : ℝ} {𝒜 : List (QVec n) → PMF (Option (List (QVec n)))}

private theorem exists_isSivp {C : List (QVec n)} (hγ : 1 ≤ γ) (hC : Indep C) : ∃ o, IsSivp toSpace γ C o :=
  have ⟨v, full, short⟩ := exists_isFull_le_lam hC
  ⟨some v, v, rfl, full, fun x hx => (short x hx).trans (le_mul_of_one_le_left (lam_nonneg ..) hγ)⟩

/-- Witness: the hypothesis on `𝒜` of Convention 17.7 can be met. -/
theorem exists_solvesSivp (hγ : 1 ≤ γ) : ∃ 𝒜 : List (QVec n) → _, SolvesSivp 𝒜 γ r₁ := by
  choose! o ho using fun (C : List (QVec n)) (hC : Indep C) => exists_isSivp hγ hC
  exact ⟨fun C => .pure (o C), fun C hC _ _ => by simp [PMF.toOuterMeasure_pure_apply, ho C hC]⟩

/-- The samples of the oracle are exact. -/
private theorem map_vecR_map_invFun (C : List (QVec n)) (s : ℝ) :
    ((cosetLaw (latL C) s 0).map (Function.invFun toSpace)).map toSpace = cosetLaw (latL C) s 0 := by
  rw [PMF.map_comp, cosetLaw_zero, PMF.map_comp]
  congr 1
  exact funext fun y : latL C => Function.invFun_eq ((exists_of_mem_latL y.2).imp fun _ => And.right)

theorem good_idealSubs [∀ h k, (smithTask h k).Method]
    {P : PeelPar n} (h : SolvesSivp 𝒜 γ P.r₁) (t : ℝ) (X) (Θ B : List (QVec n)) (L : Laws S) :
    (idealSubs S n).Good (.rat (.ideal P t X toSpace) Θ B) P (L.add (.one (idealAnswers 𝒜))) γ 0 := by
  refine ⟨fun C s _ _ _ _ => ⟨_, .ask rfl, ?_⟩, fun _ => .ask rfl, fun C indep ne le => ⟨⟨_, .ask rfl⟩, ?_⟩⟩
  · exact ((congrArg (PMF.totalVariation · _) (map_vecR_map_invFun C √s)).trans (PMF.tv_self _)).le
  · refine le_of_eq_of_le ?_ (h C indep ne le)
    exact ((Alg.Law.ask (μ := 𝒜 C) rfl).prob _).trans (PMF.ofReal_pr ..)

/-- Witness: the numbers of Convention 18.1 exist. -/
theorem exists_idealLevels {X : Submodule ℤ (Vec (Fin n))} (hX : IsDiscreteLattice X) : ∃ T, IdealLevels g g' X T := by
  have between (i : ℕ) : ∃ q : ℚ, 2 ^ (astar g g' + i - logb 2 g - 1.01) * normalizedDet X < q ∧
      q < 2 ^ (astar g g' + i - logb 2 g - 1) * normalizedDet X :=
    exists_rat_btwn (mul_lt_mul_of_pos_right (rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)) hX.nd_pos)
  choose T lower upper using between
  exact ⟨T, fun i _ => ⟨(lower i).le, (upper i).le⟩⟩

end

/-! ## The numbers of Algorithm 18.2 under the rules of Appendix B.3 -/

theorem two_rpow_astar {g g' : ℚ} (hg : 1 ≤ g) (hg' : 1 ≤ g') : (2 : ℝ) ^ astar g g' = √(2 * g * g' : ℚ) := by
  logs [astar]

/-- The factor in the norm bound for vectors of `X` lies in `[2^0.0005, 2^0.001]`. -/
theorem slack_mem : (slack : ℝ) ∈ Set.Icc (2 ^ (0.0005 : ℝ)) (2 ^ (0.001 : ℝ)) := by
  rw [slack, Rat.cast_ofScientific]
  constructor <;> interval

/-- Under the rules `a - h - 1.01 ≤ t ≤ a - h - 1.001`, so that `t + h + 0.001 ≤ a - 1`. -/
theorem levels_levelT {g g' : ℚ} {Θ : List (QVec n)} (hg : 1 ≤ g) (hg' : 1 ≤ g') (hΘ : Indep Θ) :
    Levels g g' (slack * g) g' (normalizedDet (latL Θ)) (levelT g g' Θ) := by
  have hν := hΘ.isLat.nd_pos
  have mem (i : ℕ) :=
    leading_mem (x := 2 ^ (astar g g' + i - logb 2 g - 1.001) * normalizedDet (latL Θ)) (by positivity) 8
  have low (i : ℕ) : 2 ^ (astar g g' + i - logb 2 g - 1.01) * normalizedDet (latL Θ) ≤ levelT g g' Θ i :=
    le_trans (by logs) (mem i).1
  refine ⟨fun i _ => low i, fun i _ => ?_, fun i _ => div_le_of_low hg' hν (low i)⟩
  calc ((slack * g : ℚ) * levelT g g' Θ i : ℝ)
      ≤ 2 ^ (0.001 : ℝ) * g * (2 ^ (astar g g' + i - logb 2 g - 1.001) * normalizedDet (latL Θ)) := by
        rw [Rat.cast_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right slack_mem.2 (by positivity)) (mem i).2
          ((low i).trans' (by positivity)) (by positivity)
    _ = 2 ^ (astar g g' + i - logb 2 g - 1.001 + logb 2 g + 0.001) * normalizedDet (latL Θ) := by logs
    _ = 2 ^ (astar g g' + i - 1) * normalizedDet (latL Θ) := by ring_nf

/-- The passage through the matrix of Lemma B.1 is paid by the factor with which `g` is multiplied. -/
theorem transfers_slack {L : Laws TransAsk} {𝒪} {K : ℕ → Prop} (hL : AnswersBy L 𝒪)
    (h𝒪 : 𝒪.Solves (.all K (Transfer g g' A H)) (1 / 2)) (hg : 1 ≤ g) (hn : 16 ≤ n) (hK : K n) :
    Transfers L (transVia (n := n) (5 * n)) (slack * g : ℚ) g' A H (· = n) := by
  refine (transfers_via hL h𝒪 (by omega)).mono ?_ le_rfl le_rfl le_rfl fun _ e => e ▸ hK
  have small : (2⁻¹ : ℝ) ^ (5 * n) ≤ 0.0001 := by logs
  have root : 0.9999 ≤ √(1 - 2⁻¹ ^ (5 * n)) := le_sqrt_of_sq_le (by linarith)
  logs [slack]

section
variable [PeelReals] [Draw.Reals] [∀ h k, (smithTask h k).Method] [Common.HasCoins S]
  {P : PeelPar n} {W : ℚ} {𝒜 : ∀ r, QMat r → Alg S (Option (Fin r → QVec r))} (hP : P.Valid)
  (hW : 0 < W) (hw : P.w = logb 2 W / 2) (fair : Common.Fair L)
  (hA : ∀ r M, 1 ≤ r → r ≤ P.r₁ → Common.HasIndependentColumns M →
    (∃ μ, (𝒜 r M).Dist L μ) ∧ (𝒜 r M).prob L (fun o => ¬∃ v ∈ o, (Common.SIVP r P.γ).IsSolution M v) ≤ 2⁻¹ ^ r)
include hP hW hw fair hA

/-- The subroutines of Appendix B.3 are good, «as `2^w ≥ γ`». -/
theorem good_rules (T : ℚ) (Θ B : List (QVec n)) :
    (ratSubs 𝒜 W).Good (.rat (ratRules P.nb W T Θ) Θ B) P L (exp (epsB n) * P.γ) (2⁻¹ ^ (5 * n)) := by
  have ranks := hP.ranks
  have γ_le : P.γ ≤ 2 ^ P.w := le_trans (by logs [hP.one_le, hP.one_le_omega]) hP.pow
  exact good_ratSubs (by omega) (zero_le_one.trans hP.one_le) (by logs [hP.one_le]) fair hA

/-- P03 Proposition 18.4 (b) for the numbers and subroutines of Appendix B.3. -/
theorem level_step_rules (hΘ : Perturbed Q Y U Θ) (hj : 2 * n ≤ j) (hg : 1 ≤ g) (hg' : 1 ≤ g')
    (hR : Transfers L R (slack * g : ℚ) g' A H (· = n)) (fit : Fit P g g' A H) :
    ∫⁻ ω, (hermite R g g' (slack * g) g' j (fun B i => (roundDesk P W (cols (Θ ω)) B i).peel (ratSubs 𝒜 W) P)
      (levelT g g' (cols (Θ ω))) (cols (Θ ω))).prob L (· = none) ∂Q ≤ .ofReal 0.01 :=
  level_step (ρ := fun M i => ratRules P.nb W (W * 4 ^ i) (cols M)) hΘ hP hj hg hg' hR
    (T := fun M => levelT g g' (cols M)) (fun _ => levels_levelT hg hg') fit (.rules P) fun _ _ i hM _ _ =>
      ⟨near_roundDesk hP hW hM List.length_ofFn hw i, good_rules hP hW hw fair hA ..⟩

end

/-- A rational `g₀ ∈ [1.01, 1.02] 2^(a_*)`. -/
theorem gZero_mem (g g' : ℚ) :
    (gZero g g' : ℝ) ∈ Set.Icc (1.01 * 2 ^ astar g g') (1.02 * 2 ^ astar g g') := by
  have pos : (0 : ℝ) < 2 ^ astar g g' := by positivity
  obtain ⟨lower, upper⟩ := leading_mem pos 8
  rw [gZero, Rat.cast_mul, Rat.cast_ofScientific]
  constructor <;> linarith

end P03

end QL
