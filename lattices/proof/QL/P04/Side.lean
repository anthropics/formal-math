/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Prelim.Lattice
import QL.Close.Words.Untold
import QL.Analysis.Asymp.Tactic.Rules
import QL.Lattice.Smoothing.Smooth
import QL.P04.End.Moduli
import QL.P04.End.Main
public import QLStatement.P04.Side.Claims
public import QL.P04.State.State
public import QL.P04.Machine.Candidate
import QL.P04.Machine.Subgradient
import QL.P04.Reals
import QL.Text.Alg.Law.Chance
public import QLStatement.P04.Reals
import QL.Analysis.Matrix.Functions
import QL.Lattice.Euclid.Flag.DualBasis
import QL.Lattice.Filtration.NdMax

/-! # Paper 4: claims in the running text -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid Filter Asymptotics
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ## Statistical distance -/

/-- PAPER. P04 Section 2.1: the statistical distance is half the `L¹` distance (of the densities for any measure
`ρ`). -/
theorem close_iff_integral {α : Type} [MeasurableSpace α] {μ ν ρ : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [SigmaFinite ρ] (hμ : μ ≪ ρ) (hν : ν ≪ ρ) {ε : ℝ} :
    μ.totalVariation ν ≤ ε ↔ 1 / 2 * ∫ x, |(μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal| ∂ρ ≤ ε := by
  set g : α → ℝ := fun x => (μ.rnDeriv ρ x).toReal - (ν.rnDeriv ρ x).toReal
  have integrable : Integrable g ρ := Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
  have on_set (A) : ∫ x in A, g x ∂ρ = μ.real A - ν.real A := by
    rw [integral_sub Measure.integrable_toReal_rnDeriv.integrableOn Measure.integrable_toReal_rnDeriv.integrableOn,
      Measure.setIntegral_toReal_rnDeriv hμ, Measure.setIntegral_toReal_rnDeriv hν]
  have on_compl (A) (hA : MeasurableSet A) : ∫ x in Aᶜ, g x ∂ρ = -∫ x in A, g x ∂ρ := by
    rw [on_set, on_set, probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA]
    ring
  have split (A) (hA : MeasurableSet A) : ∫ x, |g x| ∂ρ = ∫ x in A, |g x| ∂ρ + ∫ x in Aᶜ, |g x| ∂ρ :=
    (integral_add_compl hA integrable.abs).symm
  refine ⟨fun close => ?_, fun le => μ.tv_le_of_real_le ν fun A hA => ?_⟩
  · have measurable : MeasurableSet {x | 0 ≤ g x} := measurableSet_le measurable_const (by fun_prop)
    have inside : ∫ x in {x | 0 ≤ g x}, |g x| ∂ρ = ∫ x in {x | 0 ≤ g x}, g x ∂ρ :=
      setIntegral_congr_fun measurable fun x hx => abs_of_nonneg hx
    have outside : ∫ x in {x | 0 ≤ g x}ᶜ, |g x| ∂ρ = ∫ x in {x | 0 ≤ g x}ᶜ, -g x ∂ρ :=
      setIntegral_congr_fun measurable.compl fun x hx => abs_of_neg (not_le.1 hx)
    rw [split _ measurable, inside, outside, integral_neg, on_compl _ measurable, on_set]
    linarith [μ.real_le_add_tv ν measurable]
  · have inside : |∫ x in A, g x ∂ρ| ≤ ∫ x in A, |g x| ∂ρ := abs_integral_le_integral_abs
    have outside : |∫ x in Aᶜ, g x ∂ρ| ≤ ∫ x in Aᶜ, |g x| ∂ρ := abs_integral_le_integral_abs
    rw [on_compl A hA, abs_neg] at outside
    linarith [split A hA, on_set A, le_abs_self (∫ x in A, g x ∂ρ)]

/-! ## Normalized determinants -/

/-- PAPER. P04 Section 2.2: `ln nd_min(L)` is the minimal slope of the canonical polygon. -/
theorem isLeast_log_dmin {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ F} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) :
    IsLeast ((fun j : ℕ => polygon L j - polygon L (j - 1)) '' Set.Icc 1 (latticeRank L))
    (log (minNormalizedDet L)) := by
  rw [h.minNormalizedDet_eq_ndj h0, successiveNormalizedDet, log_exp]
  refine ⟨⟨1, ⟨le_rfl, h.one_le_rk h0⟩, rfl⟩, ?_⟩
  rintro _ ⟨j, ⟨one_le, le⟩, rfl⟩
  exact exp_le_exp.1 (ndj_mono h le_rfl one_le le)

/-- PAPER. P04 Section 1.1: `nd_min(L)` is the reciprocal of the smoothing parameter of the dual lattice, up to these
factors. -/
theorem eta_mul_dmin_mem {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ F} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {n : ℕ} (hn : latticeRank L ≤ n) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    2 / 3 < smoothingParameter ε (dual L) * minNormalizedDet L ∧ smoothingParameter ε (dual L) * minNormalizedDet L ≤
      10 * (log n + 2) + √(log (1 / ε)) := by
  have ne := h.dual_ne_bot h0
  have eta_pos := eta_pos h.isLat_dual ne hε
  have lower := div_eta_lt_dmin h.isLat_dual ne hε hε'
  have upper := eta_mul_dmin_dual_le h.isLat_dual ne hε hε' (h.rk_dual ▸ hn)
  rw [h.dual_dual] at lower upper
  rw [← div_div, div_lt_iff₀' eta_pos] at lower
  exact ⟨lower, upper⟩

/-- PAPER. P04 Section 1.1: the factor is `(log n)^O(1)` if `ln(1/ε) ≤ (log n)^O(1)`. -/
theorem eta_mul_dmin_le {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {L : Submodule ℤ F} (h : IsDiscreteLattice L) (h0 : L ≠ ⊥) {n a : ℕ} (hn : latticeRank L ≤ n)
    (three : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (polylog : log (1 / ε) ≤ log n ^ a) :
    smoothingParameter ε (dual L) * minNormalizedDet L ≤ 31 * log n ^ (a + 1) := by
  have one_le : 1 ≤ log n := one_le_log (mod_cast three)
  have root : √(log (1 / ε)) ≤ log n ^ (a + 1) := by logs
  linarith [(eta_mul_dmin_mem h h0 hn hε hε').2, le_self_pow₀ one_le a.add_one_ne_zero]

/-- PAPER. P04 Section 1.2, for a densest sublattice `Γ₀` of `Λ` and `K = Λ^*`. -/
theorem nd_tens_dual {n : ℕ} {Λ Γ₀ : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : IsDiscreteLattice Λ) (le : Γ₀ ≤ Λ)
    (ne : Γ₀ ≠ ⊥) (densest : normalizedDet Γ₀ = minNormalizedDet Λ) :
    normalizedDet (tensorProduct Γ₀ (dual Λ)) = normalizedDet Γ₀ * normalizedDet (dual Λ) ∧
      normalizedDet Γ₀ * normalizedDet (dual Λ) = minNormalizedDet Λ / normalizedDet Λ :=
  ⟨nd_tensor (h.mono le) ne h.isLat_dual (h.dual_ne_bot (ne_bot_of_le_ne_bot ne le)), by
    rw [h.nd_dual, densest, mul_one_div]⟩

/-- PAPER. P04 Definition 3.1, part (a): `K_i = Λ_i^* = pr_(V_i)(K)` for a primitive sublattice `Λ_i` of `Λ`, with
`K = Λ^*`. -/
theorem dual_eq_img_dual {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ Λ' : Submodule ℤ F} (h : IsDiscreteLattice Λ) (primitive : IsSaturated Λ' Λ) :
    dual Λ' = linearImage ((linearSpan Λ').starProjection : F →ₗ[ℝ] F) (dual Λ) :=
  have ⟨_, projection, _⟩ := duality h primitive (isSaturated_self _)
  projection.symm

/-- PAPER. P04, in the proof of Lemma 3.4: `K'' = K ∩ V''` has full rank in `V''`, the span of `pr_(V'')(Λ)`, and its
dual is `pr_(V'')(Λ)`. -/
theorem dual_inf_orthogonal {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ Λ' : Submodule ℤ F} (h : IsDiscreteLattice Λ) (primitive : IsSaturated Λ' Λ) :
    linearSpan (dual Λ ⊓ (linearSpan Λ')ᗮ.restrictScalars ℤ) = linearSpan (quotientLattice Λ' Λ) ∧
      dual (dual Λ ⊓ (linearSpan Λ')ᗮ.restrictScalars ℤ) = quotientLattice Λ' Λ := by
  obtain ⟨vanishing, -⟩ := duality h primitive (isSaturated_self _)
  rw [← vanishing]
  exact ⟨(primitive.isLat_along h).linearSpan_dual, (primitive.isLat_along h).dual_dual⟩

/-! ## Exponents -/

section
variable {u v : ℕ → ℝ} {a b : ℝ} {c₀ : ℕ}

private theorem isPower_of_log (hu : ∀ᶠ n in atTop, 0 < u n) (hv : ∀ᶠ n in atTop, 1 < v n)
    (lim : Tendsto (fun n => log (u n) / log (v n)) atTop (nhds a)) : IsPower u v a := by
  refine ⟨fun n => log (u n) / log (v n) - a, by simpa using lim.sub_const a, ?_⟩
  filter_upwards [hu, hv] with n pos one_lt
  rw [add_sub_cancel]
  exact (rpow_logb (by linarith) one_lt.ne' pos).symm

private theorem one_lt_dim : ∀ᶠ n in atTop, (1 : ℝ) < End.dim c₀ n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact_mod_cast (by unfold End.dim; nlinarith [Nat.zero_le (End.growing c₀ n * n)] : 1 < End.dim c₀ n)

private theorem tendsto_dim (h₀ : 1 ≤ c₀) : Tendsto (fun n => log (End.dim c₀ n) / log n) atTop (nhds 2) := by
  have lower : Tendsto (fun n : ℕ => log (n ^ 2) / log n) atTop (nhds 2) := by asymp
  have upper : Tendsto (fun n : ℕ => log (n ^ 2 * log n ^ 2) / log n) atTop (nhds 2) := by asymp
  have between : ∀ᶠ n : ℕ in atTop,
      (0 : ℝ) < n ^ 2 ∧ (n ^ 2 : ℝ) ≤ End.dim c₀ n ∧ End.dim c₀ n ≤ n ^ 2 * log n ^ 2 := by
    asymp [End.dim, fun n => End.growing_le_log (c₀ := c₀) (n := n), fun n hn => End.one_le_growing (n := n) hn h₀]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper (between.mono ?_) (between.mono ?_)
  · exact fun n ⟨pos, above, _⟩ => div_le_div_of_nonneg_right (log_le_log pos above) (log_natCast_nonneg n)
  · exact fun n ⟨pos, above, below⟩ =>
      div_le_div_of_nonneg_right (log_le_log (pos.trans_le above) below) (log_natCast_nonneg n)

/-- PAPER. P04 Section 1.1: `n' = n^(2 + o(1))`. -/
theorem dim_isPower {c₀ : ℕ} (h₀ : 1 ≤ c₀) : IsPower (fun n => End.dim c₀ n) (↑) 2 :=
  isPower_of_log (one_lt_dim.mono fun _ => zero_lt_one.trans) ((eventually_gt_atTop 1).mono fun _ => Nat.one_lt_cast.2)
    (tendsto_dim h₀)

/-- PAPER. P04 Section 1.1: the lower bound `2 √(n n')` for the width of the errors (`Admissible.le_q`) is
`(n')^(3/4 + o(1))`. -/
theorem width_isPower {c₀ : ℕ} (h₀ : 1 ≤ c₀) :
    IsPower (fun n => 2 * √(n * End.dim c₀ n)) (fun n => End.dim c₀ n) (3 / 4) :=
  isPower_of_log (by asymp [one_lt_dim]) one_lt_dim (by asymp [tendsto_dim h₀, one_lt_dim])

/-- PAPER. P04 Section 8.2: `n (log n)^(3/2 + δ) = (n')^(1/2 + o(1))`. -/
theorem factor_isPower {c₀ : ℕ} (h₀ : 1 ≤ c₀) (δ : ℝ) :
    IsPower (fun n => n * log n ^ (3 / 2 + δ)) (fun n => End.dim c₀ n) (1 / 2) :=
  isPower_of_log (by asymp) one_lt_dim (by asymp [tendsto_dim h₀])

end

/-- PAPER. P04 Section 1.1: for `k ≥ 3`, the factor of Corollary 1.4 (a) is below `n^1.5`. -/
theorem factor_isLittleO {k : ℕ} (hk : 3 ≤ k) (C : ℝ) :
    (fun n : ℕ => C * n ^ (1 + 1 / k : ℝ) * log n ^ (1 + 2 / k : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ (1.5 : ℝ) := by
  have room : (1 / k : ℝ) < 1 / 2 := one_div_lt_one_div_of_lt two_pos (by num)
  asymp

/-! ## The proof of Corollary 8.3 -/

/-- PAPER. P04, proof of Corollary 8.3: for `α = β/√(20 n')`, `B = √n'` and `r = β/(2√n')`, the inequality in the
hypothesis of [BLPRS13, Corollary 3.2] is equivalent to the lower bound for `r` in [BLPRS13, Lemma 3.5], and the bound
for the square of the noise rate is `β²`. -/
theorem switch_iff {n' q q' : ℕ} (hn : 1 ≤ n') (hq : 1 ≤ q') (le : q' ≤ q) {β ε : ℝ} (hβ : 0 < β) (hε : 0 < ε) :
    let α := β / √(20 * n')
    let r := β / (2 * √n')
    ((√(10 * n') * α) ^ 2 + 4 / π * log (2 * n' * (1 + 1 / ε)) * (√n' / q') ^ 2 ≤ β ^ 2 ↔
      max (1 / q : ℝ) (1 / q') * √(2 * log (2 * n' * (1 + 1 / ε)) / π) ≤ r) ∧
      10 * n' * α ^ 2 + 2 * r ^ 2 * n' = β ^ 2 := by
  intro α r
  have dimension : (1 : ℝ) ≤ n' := mod_cast hn
  have modulus : (0 : ℝ) < q' := mod_cast hq
  have log_nonneg : 0 ≤ log (2 * n' * (1 + 1 / ε)) := log_nonneg (by nlinarith [one_div_pos.2 hε])
  have α_sq : 10 * n' * α ^ 2 = β ^ 2 / 2 := by rw [div_pow, sq_sqrt (by positivity)]; field
  have r_sq : r ^ 2 = β ^ 2 / (4 * n') := by rw [div_pow, mul_pow, sq_sqrt (by positivity)]; norm_num
  refine ⟨?_, by rw [α_sq, r_sq]; field⟩
  rw [max_eq_right (one_div_le_one_div_of_le modulus (mod_cast le)),
    ← sq_le_sq₀ (b := r) (by positivity) (by positivity), r_sq, mul_pow, mul_pow, div_pow √_, sq_sqrt (by positivity),
    sq_sqrt (by positivity), sq_sqrt (by positivity), α_sq, le_div_iff₀ (by positivity)]
  have same : (1 / q') ^ 2 * (2 * log (2 * n' * (1 + 1 / ε)) / π) * (4 * n') =
      2 * (4 / π * log (2 * n' * (1 + 1 / ε)) * (n' / q' ^ 2)) := by field
  rw [same]
  exact ⟨fun hypothesis => by linarith, fun lower_bound => by linarith⟩

/-! ## The group `𝒦_(≥j)` -/

namespace Printed

variable {k n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {L : ℕ → Submodule ℤ (Amb k n)}

/-- A vector of `𝒱_(≥j)` is the sum of its components. -/
private theorem IsFam.sum_components (h : IsFam B L) (y : Space L) :
    ∑ i ∈ Finset.range (k + 1), (linearSpan (L i)).starProjection y.1 = y.1 := by
  let total : Amb k n →ₗ[ℝ] Amb k n := ∑ i ∈ Finset.range (k + 1), (linearSpan (L i)).starProjection.toLinearMap
  have fixed : Space L ≤ LinearMap.eqLocus total .id := by
    refine Submodule.span_le.2 (iSup_le (a := (LinearMap.eqLocus total .id).restrictScalars ℤ) fun j x hx => ?_)
    have other (i) (ne : i ≠ j) : (linearSpan (L i)).starProjection x = 0 :=
      Submodule.starProjection_apply_eq_zero_iff _ |>.2 (h.isOrtho ne.symm (Submodule.subset_span hx))
    have own : (linearSpan (L j)).starProjection x = x :=
      Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span hx)
    have beyond (hj : j ∉ Finset.range (k + 1)) : x = 0 := (h.eq_bot_of_lt (by simpa using hj)).le hx
    simpa [total, own] using Finset.sum_eq_single (f := fun i => (linearSpan (L i)).starProjection x) j
      (fun i _ => other i) fun hj => own.trans (beyond hj)
  simpa [total] using fixed y.2

/-- PAPER. P04 Definition 3.1, part (a): `𝒦_(≥j)` is the sum of the duals `K_i = Λ_i^*`, `i < k`, and of `V_k = ℝ`; the
sum is direct by `IsFam.isOrtho`. -/
theorem IsFam.dualGroup_eq (h : IsFam B L) : (dualGroup L).map ((Space L).subtype.restrictScalars ℤ) =
    (⨆ i < k, dual (L i)) ⊔ (linearSpan (L k)).restrictScalars ℤ := by
  have summand {i} {χ : Amb k n} (hχ : χ ∈ linearSpan (L i)) (own : i < k → χ ∈ dual (L i)) :
      χ ∈ (dualGroup L).map ((Space L).subtype.restrictScalars ℤ) := by
    refine ⟨⟨χ, le_space i hχ⟩, fun j hj w hw => ?_, rfl⟩
    obtain rfl | ne := eq_or_ne j i
    · simpa only [real_inner_comm] using (mem_dual.1 (own hj)).2 w hw
    · exact ⟨0, ((h.isOrtho ne).inner_eq (Submodule.subset_span hw) hχ).trans Int.cast_zero.symm⟩
  refine le_antisymm ?_ (sup_le (iSup₂_le fun i _ χ hχ => summand hχ.1 fun _ => hχ)
    fun χ hχ => summand hχ fun lt => absurd lt (lt_irrefl k))
  rintro _ ⟨y, hy, rfl⟩
  change y.1 ∈ _
  rw [← h.sum_components y, Finset.sum_range_succ]
  refine Submodule.add_mem_sup (Submodule.sum_mem _ fun i hi => ?_) (Submodule.starProjection_apply_mem ..)
  have hi := Finset.mem_range.1 hi
  refine le_iSup₂_of_le (f := fun i (_ : i < k) => dual (L i)) i hi le_rfl
    (mem_dual.2 ⟨Submodule.starProjection_apply_mem .., fun w hw => ?_⟩)
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span hw), real_inner_comm]
  exact hy i hi w hw

end Printed

/-! ## Appendix A.1 -/

private theorem Diagonalizes.eigenvalues {ι : Type} [Fintype ι] [DecidableEq ι] {ν : ℕ} {A : Matrix ι ι ℚ} {E : Eigen ι}
    (h : Diagonalizes ν A E) (hA : (re A).IsHermitian) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι, ∀ i, |E.values (σ i) - hA.eigenvalues₀ i| ≤ 1 / 2 ^ ν := by
  obtain ⟨O, hO, -, err⟩ := h.near
  obtain ⟨O', exact⟩ := hA.exists_spectral₀
  let e := (Fintype.equivFin ι).symm
  let σ := (Tuple.sort fun i => -(E.values (e i) : ℝ)).trans e
  have sorted : Antitone ((fun i => (E.values i : ℝ)) ∘ σ) := fun i j le =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -(E.values (e i) : ℝ)) le)
  have approx := ((IsFrame.of_left hO).spectral (d := fun i => (E.values i : ℝ)) rfl).comp σ
  obtain ⟨lower, upper⟩ := ((exact.isSymm.sub approx.isSymm).norm_le_iff (by positivity)).1
    ((l2_opNorm_le_frob _).trans err)
  refine ⟨σ, fun i => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ?_, sub_le_iff_le_add'.2 ?_⟩⟩
  · exact Spectral.interlace (O := 1) (by simp) (exact.add (exact.const _)) approx
      (by simpa using sub_le_iff_le_add'.1 ((neg_sub ..).ge.trans (neg_le.1 lower)))
      (hA.eigenvalues₀_antitone.add_const _) sorted i i le_rfl
  · exact Spectral.interlace (O := 1) (by simp) (approx.add (approx.const _)) exact
      (by simpa using sub_le_iff_le_add'.1 upper) (sorted.add_const _) hA.eigenvalues₀_antitone i i le_rfl

/-- PAPER. P04 Appendix A.1: Jacobi's method provides approximations of the eigenvalues, of the positive semidefinite
square root and of the positive part, if the size and the norm of `A` are small against `2^ν`. -/
theorem diagonalize_approximates {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] {S : Interface}
    {ans : AllowedAnswers S} {ν : ℕ} {A : Matrix ι ι ℚ} (hA : (re A).IsHermitian)
    (small : 64 * (Fintype.card ι + 1) ^ 3 * (frob (re A) + 1) ≤ 2 ^ (ν / 4)) :
    (diagonalize ν A).Sure ans fun E =>
      (∃ σ : Fin (Fintype.card ι) ≃ ι, ∀ i, |E.values (σ i) - hA.eigenvalues₀ i| ≤ 1 / 2 ^ ν) ∧
      ((re A).PosSemidef → frob (re (E.sqrt ν) - CFC.sqrt (re A)) ≤ 1 / 2 ^ (ν / 4)) ∧
      frob (re E.pos - (re A)⁺) ≤ 1 / 2 ^ (ν / 4) :=
  (diagonalize_sure (isSymm_re.1 hA) ⟨small⟩).mono fun _ h => ⟨h.eigenvalues hA, h.sqrt, h.pos.2⟩

/-- PAPER. P04 Appendix A.1: the positive part is the closest positive semidefinite matrix in the Frobenius norm. -/
theorem posPart_closest {f : ℕ} {X Z : Matrix (Fin f) (Fin f) ℝ} (hX : X.IsSymm) (hZ : Z.PosSemidef) (ne : Z ≠ X⁺) :
    X⁺.PosSemidef ∧ frob (X - X⁺) < frob (X - Z) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (max 1 (max (frob X⁺) (frob Z)))
  simp only [max_le_iff, Nat.one_le_cast] at hn
  have inside : projZ n X = X⁺ := by
    rw [projZ, max_eq_left (div_le_one_of_le₀ (by linarith [norm_nonneg (matVec X⁺)]) (by positivity)), inv_one,
      one_smul]
  exact ⟨posSemidef_posPart X, inside ▸ projZ_closest hn.1 hX hZ (by linarith [norm_nonneg (matVec Z)]) (inside ▸ ne)⟩

/-! ## Appendix A.2 -/

private theorem MDen.multiple {ι κ : Type} {D : ℕ} {A : Matrix ι κ ℚ} (h : MDen D A) (i j) : ∃ z : ℤ, D * A i j = z :=
  (h i j).imp fun _ multiple => by simpa using multiple

/-- PAPER. P04 Appendix A.2: the entries of `𝖲`, of the vectors `z` and, in Section 7, of the matrices `x = c v` are
multiples of `2^(-ν)`; in Section 6, those of `x` are multiples of `1/(2J)`. -/
theorem onGrid [Draw.Reals] {n f ν : ℕ} :
    (∀ N : Matrix (Fin f) (Fin f) ℚ, (chooseRoot (S := coinSig) ν N).Sure ⊤ fun S =>
      ∀ i j, ∃ m : ℤ, (2 ^ ν : ℕ) * S i j = m) ∧
    (∀ (Θ : Matrix (Fin f) (Fin f) ℚ) τ, (chooseFlat (S := coinSig) ν Θ τ).Sure ⊤ fun z =>
      ∀ i, ∃ m : ℤ, z i = m / 2 ^ ν) ∧
    (∀ (S : Op n f ℚ) w s R v c, (rootHat ν S).Out ⊤ R → (drawV ν w R).Out ⊤ v →
      (chooseScale (S := coinSig) s ν v).Out ⊤ c → ∀ i j, ∃ m : ℤ, (2 ^ ν : ℕ) * (c • v) i j = m) ∧
    ∀ J, ∀ x ∈ points ℚ n f J, ∀ i j, ∃ m : ℤ, (2 * J : ℕ) * x i j = m := by
  refine ⟨fun N => .step_bind (.step (onGrid_roundMat _ _).multiple),
    fun Θ τ => .bind' fun E _ => .step_bind (.step fun i => ⟨_, rfl⟩),
    fun S w s R v c root drawn chosen => MDen.multiple ?_, fun J x hx => (den_of_mem_points hx).multiple⟩
  exact (drawV_onGrid (rootHat_onGrid R root) v drawn).scaled (chooseScale_onGrid c chosen)

/-- PAPER. P04 Appendices A.2, A.3: the vector `z` is as in step 4 of Algorithm 5.5, with `1/2 ≤ ‖z‖ ≤ 2`, if the size,
the entries of `Θ̂` and `1/τ` are at most powers of a number `K` that is small against `2^ν`. -/
theorem chooseFlat_spec {f ν : ℕ} {K : ℝ} {Θ : Matrix (Fin f) (Fin f) ℚ} {τ : ℚ} (big : 10 ^ 6 ≤ K) (size : f ≤ K)
    (entries : ∀ i j, |(Θ i j : ℝ)| ≤ K ^ 2) (large : 1 ≤ τ * K) (small : K ^ 25 ≤ 2 ^ (ν / 4)) (symm : Θ.IsSymm)
    (goes_on : ¬((τ : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -(τ : ℝ) • 1)) :
    (chooseFlat (S := coinSig) ν Θ τ).Sure ⊤ fun z =>
      |quad (re Θ) (algebraMap ℚ ℝ ∘ z)| ≤ 1.1 * τ * norm₂ (algebraMap ℚ ℝ ∘ z) ^ 2 ∧
        1 / 2 ≤ norm₂ (algebraMap ℚ ℝ ∘ z) ∧ norm₂ (algebraMap ℚ ℝ ∘ z) ≤ 2 :=
  have fit : Indefinite f 0 ν K Θ τ :=
    ⟨⟨big, size, by simpa using le_trans (by norm_num) big, small⟩, le_rfl, symm, entries, large, goes_on⟩
  (chooseFlat_sure fit).mono fun _ flat => ⟨flat.flat, flat.lo, flat.hi⟩

/-! ## Appendix A.3 -/

variable {n f h : ℕ}

/-- PAPER. P04 Appendix A.3, dichotomy: for `l = f j'²` and `c = 2/(f j')`, in exact arithmetic, the mean of the numbers
`tr((Z_i - Z) Δ_i)` is at most `Ψ/8`. -/
theorem mean_regret_dichJ (hd : Dims n f h) {Z : ℕ → Matrix (Fin f) (Fin f) ℝ} {Pi : ℕ → Op n f ℝ} (h₀ : Z 0 = 0)
    (step : ∀ i, let X := Z i - (2 / (f * dichJ n f h) : ℝ) • ((f : ℝ) • 1 - tr₁ (Pi i))
      Z (i + 1) = (max 1 (frob X⁺ / (2 * n)))⁻¹ • X⁺)
    (hP : ∀ i, (Pi i).PosSemidef ∧ Pi i ≤ 1) {Y : Matrix (Fin f) (Fin f) ℝ} (hY : Y.PosSemidef) (hY' : frob Y ≤ 2 * n) :
    1 / (f * dichJ n f h ^ 2 : ℕ) *
      ∑ i : Fin (f * dichJ n f h ^ 2), ((Z i - Y) * ((f : ℝ) • 1 - tr₁ (Pi i))).trace ≤ 1 / 8 * Ψ f h := by
  have step_size : √(f * (f * dichJ n f h ^ 2 : ℕ)) = f * dichJ n f h := by
    rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    push_cast
    ring
  have rounds : 1 ≤ f * dichJ n f h ^ 2 := Nat.mul_pos hd.one_le (pow_pos (isLeast_dichJ hd).1.1 2)
  obtain ⟨same, small⟩ := regret_dichJ hd
  exact (mean_regret_le hd h₀ (step_size ▸ step) hP rounds hY hY').trans (same.trans_le small)

/-! ## Appendix A.4 -/

open Draw in
/-- PAPER. P04 Appendix A.4, for `ν ≥ 16`: `s ≤ s' ≤ 2s`, each trial of the sampler of `D_(ℤ,s,c)` succeeds with
probability at least `1/(6ν)`, and a program executes the sampler in time polynomial in `ν` and the lengths of `s²` and
`c`; its output is within the distance `2^(-ν)` of `D_(ℤ,s,c)`. -/
theorem sampleZ_spec : WithReals (∃ P : Common.PolyOracleProgram, P.Untold ∧ ∀ (sq c : ℚ) (ν : ℕ), 1 ≤ sq → 16 ≤ ν →
    (√sq ≤ sqrtUp sq ∧ sqrtUp sq ≤ 2 * √sq) ∧
    (∃ μ, (intTry sq c (low sq c ν) (width sq c ν) (2 * ν)).Distributed (.fresh fairBits) μ ∧
      1 / (6 * ν) ≤ μ.prob {none}ᶜ) ∧
    P.Executes (I := Empty) (O := fun _ => Unit) ν (sq, c, ν) (fun _ => 0)
      ((sampleZ sq c ν).bind fun v => .pure (some v)).inl ∧
    P.Returns ν (sq, c, ν) fun μ : PMF (Option ℤ) => μ.totalVariation ((integerGaussianAt √sq c).map some) ≤
      2⁻¹ ^ ν) := by
  let Γ := Common.told (ι := ℚ × ℚ × ℕ) (·.2.2) id
  have given : Poly Γ fun p => (UnaryNumber.mk p.2.2, p) := .given
  have timed : Brisk Γ (fun _ => ⊤) fun p => (sampleZ p.1 p.2.1 p.2.2).bind fun v => .pure (some v) :=
    .bind (sampleZ.brisk given.snd.fst given.snd.snd.fst given.fst) (.pure Poly.var.some)
  obtain ⟨s, runs⟩ := Common.exists_drawsUntold timed (Common.of_input (·.snd.snd))
  refine ⟨_, inferInstance, quickReals, s.oalg, s.untold, fun sq c ν hs hν => ⟨sqrtUp_bounds_two_mul hs,
    ⟨_, dist_intTry.distributed, trial_succeeds hs hν⟩, (runs (sq, c, ν)).1, (runs (sq, c, ν)).2 _ fun μ below => ?_⟩⟩
  obtain rfl : μ = (sampleLaw sq c ν).map some := below.eq fun f => (((dist_sampleZ sq c ν).map some) f).le
  exact (PMF.tv_map_le ..).trans (tv_sampleLaw hs hν)

open Draw in
/-- PAPER. P04 Appendix A.4: the residue of a uniform integer of `⌈log₂ q⌉ + ν` bits is within the distance `2^(-ν)` of
a uniform element of `ℤ_q`. -/
theorem unifMod_spec (q ν : ℕ) [NeZero q] : ∃ μ, (unifMod q ν).Distributed (.fresh fairBits) μ ∧
    μ.totalVariation (PMF.uniformOfFintype (ZMod q)) ≤ 2⁻¹ ^ ν :=
  ⟨_, (dist_unifMod q ν).distributed, tv_unifMod q ν⟩

end QL.P04
