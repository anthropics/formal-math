/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Sivp
public import QL.Data.Real.Fun
public import QL.Algo.Num.Bisect
import QL.Num.Logs.Basic
public import QL.Num.Rat.Denominator

/-! # Paper 3, Section 18.2: the numbers `ξ_i`, the function `φ`, rational approximations of `ξ_i` -/

public section

namespace QL.P03

open Real Filter Topology

/-! ## The numbers `ξ_i` -/

/-- The function `x + e^(-x)/2`. -/
private noncomputable abbrev slope (x : ℝ) : ℝ := x + 1 / 2 * exp (-x)

section
variable {x y ξ : ℝ}

/-- On `[0, ∞)` the function `x + e^(-x)/2` grows at least like `x/2`. -/
private theorem half_sub_le_slope_sub (hx : 0 ≤ x) (le : x ≤ y) : (y - x) / 2 ≤ slope y - slope x := by
  have drop_le : exp (-x) - exp (-y) ≤ y - x :=
    calc exp (-x) - exp (-y) = exp (-x) * (1 - exp (x - y)) := by rw [mul_sub, ← exp_add]; ring_nf
      _ ≤ exp (-x) * (y - x) := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (x - y)]) (exp_pos _).le
      _ ≤ y - x := by logs
  unfold slope
  linarith

/-- The function `x + e^(-x)/2` is increasing on `[0, ∞)`. -/
private theorem strictMonoOn_slope : StrictMonoOn slope (Set.Ici 0) := fun x hx y _ lt => by
  linarith [half_sub_le_slope_sub hx lt.le]

private theorem le_add_of_mul_slope_le {e : ℝ} (hξ : 1 ≤ ξ) (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : ξ * slope y ≤ ξ * slope x + e) : y ≤ x + 2 * e := by
  by_contra! far
  have grows := half_sub_le_slope_sub (y := y) hx (by linarith)
  have diff_le : slope y - slope x ≤ ξ * (slope y - slope x) := le_mul_of_one_le_left (by linarith) hξ
  linarith

/-- The function `x + e^(-x)/2` is unbounded on `[0, ∞)`. -/
private theorem tendsto_slope : Tendsto slope atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (by positivity)) tendsto_id

/-- Proof of Lemma 18.5: `xSol ξ` is the only solution. -/
theorem existsUnique_xSol (h : ξ ∈ Set.Ico (1 : ℝ) 2) : (∃! x, 0 < x ∧ ξ * (x + 1 / 2 * exp (-x)) = 1) ∧
    0 < xSol ξ ∧ ξ * (xSol ξ + 1 / 2 * exp (-xSol ξ)) = 1 := by
  have ξ_pos : 0 < ξ := one_pos.trans_le h.1
  have at_zero : slope 0 < ξ⁻¹ := by simpa using (inv_lt_inv₀ two_pos ξ_pos).2 h.2
  obtain ⟨x, nonneg, value⟩ : ξ⁻¹ ∈ slope '' Set.Ici 0 :=
    isPreconnected_Ici.intermediate_value_Ici Set.self_mem_Ici (le_principal_iff.2 (Ici_mem_atTop 0)) (by fun_prop)
      tendsto_slope at_zero.le
  have pos : 0 < x := lt_of_le_of_ne nonneg fun zero => at_zero.ne (zero ▸ value)
  have solves : 0 < x ∧ ξ * slope x = 1 := ⟨pos, by rw [value, mul_inv_cancel₀ ξ_pos.ne']⟩
  have unique (y) (hy : 0 < y ∧ ξ * slope y = 1) : y = x :=
    strictMonoOn_slope.injOn hy.1.le nonneg (mul_left_cancel₀ ξ_pos.ne' (hy.2.trans solves.2.symm))
  have least : xSol ξ = x := IsLeast.csInf_eq ⟨solves, fun y hy => (unique y hy).ge⟩
  exact ⟨⟨x, solves, unique⟩, least ▸ solves⟩

private theorem xSol_pos (h : ξ ∈ Set.Ico (1 : ℝ) 2) : 0 < xSol ξ := (existsUnique_xSol h).2.1

private theorem mul_slope_xSol (h : ξ ∈ Set.Ico (1 : ℝ) 2) : ξ * slope (xSol ξ) = 1 := (existsUnique_xSol h).2.2

private theorem slope_xSol (h : ξ ∈ Set.Ico (1 : ℝ) 2) : slope (xSol ξ) = ξ⁻¹ :=
  eq_inv_of_mul_eq_one_right (mul_slope_xSol h)

private theorem lt_mul_one_add_xSol (h : ξ ∈ Set.Ico (1 : ℝ) 2) : ξ < ξ * (1 + xSol ξ) :=
  lt_mul_of_one_lt_right (one_pos.trans_le h.1) (lt_add_of_pos_right _ (xSol_pos h))

/-- As `e^(-x) > 1 - x`, we have `ξ (1 + x) < 2`. -/
private theorem mul_one_add_xSol_lt (h : ξ ∈ Set.Ico (1 : ℝ) 2) : ξ * (1 + xSol ξ) < 2 := by
  have ξ_pos : 0 < ξ := one_pos.trans_le h.1
  have lt_exp : -xSol ξ + 1 < exp (-xSol ξ) := add_one_lt_exp (neg_ne_zero.2 (xSol_pos h).ne')
  calc ξ * (1 + xSol ξ) < ξ * (2 * slope (xSol ξ)) := by gcongr; unfold slope; linarith
    _ = 2 := by rw [mul_left_comm, mul_slope_xSol h, mul_one]

private theorem xi_mem : ∀ i, xi i ∈ Set.Ico (1 : ℝ) 2
  | 0 => ⟨le_rfl, one_lt_two⟩
  | i + 1 => ⟨(xi_mem i).1.trans (lt_mul_one_add_xSol (xi_mem i)).le, mul_one_add_xSol_lt (xi_mem i)⟩

/-- The solution depends continuously on `ξ`. -/
private theorem tendsto_xSol {u : ℕ → ℝ} (h : ξ ∈ Set.Ico (1 : ℝ) 2) (hu : ∀ i, u i ∈ Set.Ico (1 : ℝ) 2)
    (lim : Tendsto u atTop (𝓝 ξ)) : Tendsto (fun i => xSol (u i)) atTop (𝓝 (xSol ξ)) := by
  have lim_slope : Tendsto (fun i => slope (xSol (u i))) atTop (𝓝 (slope (xSol ξ))) := by
    simp only [slope_xSol h, slope_xSol (hu _)]
    exact lim.inv₀ (one_pos.trans_le h.1).ne'
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · rcases le_total a 0 with nonpos | nonneg
    · exact .of_forall fun i => nonpos.trans_lt (xSol_pos (hu i))
    · filter_upwards [lim_slope.eventually_const_lt (strictMonoOn_slope nonneg (xSol_pos h).le lt)] with i hi
      exact (strictMonoOn_slope.lt_iff_lt nonneg (xSol_pos (hu i)).le).1 hi
  · have nonneg : 0 ≤ a := ((xSol_pos h).trans lt).le
    filter_upwards [lim_slope.eventually_lt_const (strictMonoOn_slope (xSol_pos h).le nonneg lt)] with i hi
    exact (strictMonoOn_slope.lt_iff_lt (xSol_pos (hu i)).le nonneg).1 hi

end

/-- PAPER. P03 Lemma 18.5; the last two clauses say that the numbers `ξ_i` are well defined. -/
theorem xi_spec : (∀ i, xi i ∈ Set.Ico (1 : ℝ) 2) ∧ StrictMono xi ∧ Tendsto xi atTop (𝓝 2) ∧ xi 0 = 1 ∧
    ∀ i, ∃ x, (∀ y, 0 < y ∧ xi i * (y + 1 / 2 * exp (-y)) = 1 ↔ y = x) ∧ xi (i + 1) = xi i * (1 + x) := by
  have mono : StrictMono xi := strictMono_nat_of_lt_succ fun i => lt_mul_one_add_xSol (xi_mem i)
  have bdd : BddAbove (Set.range xi) := ⟨2, Set.forall_mem_range.2 fun i => (xi_mem i).2.le⟩
  have lim : Tendsto xi atTop (𝓝 (⨆ i, xi i)) := tendsto_atTop_ciSup mono.monotone bdd
  have lim_eq : ⨆ i, xi i = 2 := by
    refine (ciSup_le fun i => (xi_mem i).2.le).eq_of_not_lt fun lt => ?_
    have mem : ⨆ i, xi i ∈ Set.Ico (1 : ℝ) 2 := ⟨le_ciSup bdd 0, lt⟩
    have lim_succ : Tendsto (fun i => xi (i + 1)) atTop (𝓝 ((⨆ i, xi i) * (1 + xSol (⨆ i, xi i)))) :=
      lim.mul ((tendsto_xSol mem xi_mem lim).const_add 1)
    exact (lt_mul_one_add_xSol mem).ne (tendsto_nhds_unique (lim.comp (tendsto_add_atTop_nat 1)) lim_succ)
  refine ⟨xi_mem, mono, lim_eq ▸ lim, rfl, fun i => ⟨xSol (xi i), fun y => ?_, rfl⟩⟩
  obtain ⟨unique, solves⟩ := existsUnique_xSol (xi_mem i)
  exact ⟨fun hy => unique.unique hy solves, fun same => same ▸ solves⟩

theorem IsLevel.le {ξ : ℝ} {i : ℕ} (h : IsLevel ξ i) : ξ ≤ xi i := h.1

/-- The least `i` with `ξ_i ≥ ξ` exists. -/
theorem exists_isLevel {ξ : ℝ} (h : ξ < 2) : ∃ i, IsLevel ξ i := by
  exact ⟨_, Nat.isLeast_find (xi_spec.2.2.1.eventually_const_le h).exists⟩

/-- Witness: the number `ξ_i` has the level `i`. -/
theorem isLevel_xi (i : ℕ) : IsLevel (xi i) i := ⟨le_refl (xi i), fun _ le => xi_spec.2.1.le_iff_le.1 le⟩

/-! ## The function `φ` -/

/-- The function `φ(n, r₁)` of the proof of Theorem 18.6. -/
@[expose] noncomputable def phi (n r : ℝ) : ℝ := (n - r) + 1 / 2 * r * exp (-(n - r) / r)

variable {n n' r r' : ℝ}

/-- «`φ(ξ_(i+1) y, ξ_i y) = y` for all `y > 0`, by the definition of `ξ_(i+1)`.» -/
theorem phi_xi (i : ℕ) {y : ℝ} (hy : 0 < y) : phi (xi (i + 1) * y) (xi i * y) = y := by
  have ne : xi i ≠ 0 := (one_pos.trans_le (xi_mem i).1).ne'
  have exponent : -(xi i * (1 + xSol (xi i)) * y - xi i * y) / (xi i * y) = -xSol (xi i) := by field_simp; ring
  rw [phi, xi, exponent]
  linear_combination y * mul_slope_xSol (xi_mem i)

/-- Its derivative with respect to `r₁` is `-1 + e^(-x) (2 + x)/2`, where `x = (n - r₁)/r₁`. -/
private theorem hasDerivAt_phi (n : ℝ) (hr : r ≠ 0) :
    HasDerivAt (phi n) (-1 + 1 / 2 * exp (-((n - r) / r)) * (2 + (n - r) / r)) r := by
  have linear := (hasDerivAt_id r).const_sub n
  have product := ((hasDerivAt_id r).const_mul (1 / 2)).mul (linear.neg.div (hasDerivAt_id r) hr).exp
  refine HasDerivAt.congr_deriv (linear.add product) ?_
  simp only [id, Pi.div_apply, Pi.neg_apply, neg_div]
  field

/-- The derivative of `φ` with respect to `r₁` lies in `[-1, 0]`. -/
theorem deriv_phi_mem (hr : 0 < r) (le : r ≤ n) : deriv (phi n) r ∈ Set.Icc (-1) 0 := by
  have nonneg : 0 ≤ (n - r) / r := div_nonneg (sub_nonneg.2 le) hr.le
  rw [(hasDerivAt_phi n hr.ne').deriv]
  generalize (n - r) / r = x at nonneg
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have mul_le : exp (-x) * (2 + x) ≤ 2 := by logs [show 2 + x ≤ 2 * exp x by linarith [add_one_le_exp x]]
  linarith

/-- `φ` is increasing in `n`. -/
private theorem phi_mono (hr : 0 < r) (le : r ≤ n) (le' : n ≤ n') : phi n r ≤ phi n' r := by
  have eq_slope (m) : phi m r = r * slope ((m - r) / r) := by rw [phi, slope, neg_div]; field_simp
  have nonneg : 0 ≤ (n - r) / r := div_nonneg (sub_nonneg.2 le) hr.le
  have ratio_le : (n - r) / r ≤ (n' - r) / r := by gcongr
  rw [eq_slope, eq_slope]
  exact mul_le_mul_of_nonneg_left (strictMonoOn_slope.monotoneOn nonneg (nonneg.trans ratio_le) ratio_le) hr.le

/-- `φ` grows by at most `1` if `r₁` decreases by `1`. -/
private theorem monotoneOn_phi_add_id (hr : 0 < r) (le : r' ≤ n) : MonotoneOn (phi n + id) (Set.Icc r r') := by
  have has (x) (hx : x ∈ Set.Icc r r') : HasDerivAt (phi n + id) (deriv (phi n) x + 1) x :=
    (hasDerivAt_phi n (hr.trans_le hx.1).ne').differentiableAt.hasDerivAt.add (hasDerivAt_id x)
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (has x hx).continuousAt.continuousWithinAt)
    (fun x hx => (has x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
  replace hx : x ∈ Set.Icc r r' := interior_subset hx
  rw [(has x hx).deriv]
  linarith [(deriv_phi_mem (hr.trans_le hx.1) (hx.2.trans le)).1]

/-- `φ` increases in `n`, and by at most `1` if `r₁` decreases by `1`. -/
theorem phi_le (hr : 0 < r) (le : r ≤ r') (lt : r < n) (le' : n ≤ n') (lt' : r' ≤ n') :
    phi n r ≤ phi n' r' + (r' - r) := by
  have in_r : phi n' r + r ≤ phi n' r' + r' := monotoneOn_phi_add_id hr lt' ⟨le_rfl, le⟩ ⟨le, le_rfl⟩ le
  linarith [phi_mono hr lt.le le']

/-! ## Rational approximations of the numbers `ξ_i` (proof of Theorem 18.6, the running time) -/

/-- `k` steps of bisection for the solution `x ∈ (0, 1]` of `ξ (x + e^(-x)/2) = 1`, with `k + 2` places of the
exponential. -/
@[expose] noncomputable def xSolApp (ξ : ℚ) (k : ℕ) : ℚ :=
  bisectUnit (fun y => ξ * (y + 2⁻¹ * app (exp (-(y : ℝ))) (k + 2)) ≤ 1) k

/-- An approximation of `ξ_i`, with `k` steps of bisection in each of the `i` steps and rounding to `k` places. -/
@[expose] noncomputable def xiIter (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | i + 1 => max 1 (toPlaces k (xiIter k i * (1 + xSolApp (xiIter k i) k)))

/-- A rational number within `2^(-k)` of `ξ_i`. -/
@[expose] noncomputable def xiApp (i k : ℕ) : ℚ := xiIter (k + 3 * i) i

private theorem xSolApp_mem (q : ℚ) (k : ℕ) : (0 : ℝ) ≤ xSolApp q k ∧ (xSolApp q k : ℝ) + 2⁻¹ ^ k ≤ 1 :=
  ⟨mod_cast (bisectUnit_spec ..).1, by simpa [xSolApp] using (Rat.cast_le (K := ℝ)).2 (bisectUnit_spec _ k).2.1⟩

section
variable {ξ δ : ℝ} {q : ℚ} (hξ : ξ ∈ Set.Ico (1 : ℝ) 2) (hq : |q - ξ| ≤ δ) (hδ : δ ≤ 1)
include hξ hq hδ

/-- The error in the number that the bisection compares with `1`. -/
private theorem abs_test_sub_le {y a ε : ℝ} (hy : y ∈ Set.Icc 0 1) (ha : |a - exp (-y)| ≤ ε) :
    |q * (y + 2⁻¹ * a) - ξ * slope y| ≤ 3 / 2 * δ + 3 / 2 * ε := by
  have exp_le_one : exp (-y) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 hy.1)
  have slope_le : |y + 1 / 2 * exp (-y)| ≤ 3 / 2 := abs_le.2 ⟨by linarith [exp_pos (-y), hy.1], by linarith [hy.2]⟩
  have q_le : |(q : ℝ)| ≤ 3 := abs_le.2 ⟨by linarith [(abs_le.1 hq).1, hξ.1], by linarith [(abs_le.1 hq).2, hξ.2]⟩
  have δ_nonneg : 0 ≤ δ := (abs_nonneg _).trans hq
  calc _ = |(q - ξ) * slope y + q * (2⁻¹ * (a - exp (-y)))| := by unfold slope; ring_nf
    _ ≤ |q - ξ| * |slope y| + |(q : ℝ)| * (2⁻¹ * |a - exp (-y)|) := by
      grw [abs_add_le, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    _ ≤ δ * (3 / 2) + 3 * (2⁻¹ * ε) := by gcongr
    _ = _ := by ring

/-- The last interval of the bisection contains the solution, up to the errors. -/
private theorem abs_xSolApp_sub_le (k : ℕ) : |xSolApp q k - xSol ξ| ≤ 3 * δ + 7 / 4 * 2⁻¹ ^ k := by
  have δ_nonneg : 0 ≤ δ := (abs_nonneg _).trans hq
  have pos : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have places : (2⁻¹ : ℝ) ^ (k + 2) = 2⁻¹ ^ k / 4 := by ring
  have sol := mul_slope_xSol hξ
  have sol_le : xSol ξ ≤ 1 :=
    calc xSol ξ ≤ slope (xSol ξ) := le_add_of_nonneg_right (by positivity)
      _ ≤ 1 := (slope_xSol hξ).trans_le (inv_le_one_of_one_le₀ hξ.1)
  have test {y : ℚ} (hy : (y : ℝ) ∈ Set.Icc 0 1) :=
    abs_le.1 (abs_test_sub_le hξ hq hδ hy (places ▸ app_spec (exp (-(y : ℝ))) (k + 2)))
  obtain ⟨nonneg, le_one⟩ := xSolApp_mem q k
  obtain ⟨-, -, left, right⟩ := bisectUnit_spec (fun y => q * (y + 2⁻¹ * app (exp (-(y : ℝ))) (k + 2)) ≤ 1) k
  rw [← xSolApp] at left right
  generalize xSolApp q k = x at *
  have upper : x ≤ xSol ξ + 2 * (3 / 2 * δ + 3 / 2 * (2⁻¹ ^ k / 4)) := by
    obtain rfl | low := left
    · push_cast
      positivity [xSol_pos hξ]
    · refine le_add_of_mul_slope_le hξ.1 (xSol_pos hξ).le (by positivity) ?_
      rw [decide_eq_true_iff, ← Rat.cast_le (K := ℝ)] at low
      push_cast at low
      linarith [(test (y := x) ⟨nonneg, by linarith⟩).1]
  have lower : xSol ξ ≤ (x + 2⁻¹ ^ k : ℚ) + 2 * (3 / 2 * δ + 3 / 2 * (2⁻¹ ^ k / 4)) := by
    obtain last | high := right
    · rw [last, Rat.cast_one]
      exact sol_le.trans (le_add_of_nonneg_right (by positivity))
    · have next_mem : ((x + 2⁻¹ ^ k : ℚ) : ℝ) ∈ Set.Icc 0 1 := by push_cast; exact ⟨by positivity, le_one⟩
      refine le_add_of_mul_slope_le hξ.1 next_mem.1 (by positivity) ?_
      generalize x + 2⁻¹ ^ k = y at *
      rw [decide_eq_true_iff, ← Rat.cast_le (K := ℝ)] at high
      push_cast at high
      linarith [(test next_mem).2]
  push_cast at lower
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The error of the next number, before it is rounded. -/
private theorem abs_next_sub_le (k : ℕ) :
    |q * (1 + xSolApp q k) - ξ * (1 + xSol ξ)| ≤ 8 * δ + 7 / 2 * 2⁻¹ ^ k := by
  obtain ⟨nonneg, le_one⟩ := xSolApp_mem q k
  have pos : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have factor_le : |(1 + xSolApp q k : ℝ)| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have ξ_le : |ξ| ≤ 2 := abs_le.2 ⟨by linarith [hξ.1], hξ.2.le⟩
  have sol_near : |1 + xSolApp q k - (1 + xSol ξ)| ≤ 3 * δ + 7 / 4 * 2⁻¹ ^ k := by
    rw [add_sub_add_left_eq_sub]
    exact abs_xSolApp_sub_le hξ hq hδ k
  exact ((norm_mul_sub_mul_le (R := ℝ)) hq sol_near ξ_le factor_le).trans_eq (by ring)

end

private theorem error_le_one {k i : ℕ} (h : 3 * i ≤ k) : (8 ^ i - 1 : ℝ) * 2⁻¹ ^ k ≤ 1 := by logs

private theorem abs_xiIter_sub_le {k i : ℕ} (h : 3 * i ≤ k) : |xiIter k i - xi i| ≤ (8 ^ i - 1) * 2⁻¹ ^ k := by
  induction i with
  | zero => simp [xiIter, xi]
  | succ i ih =>
    have next := abs_next_sub_le (xi_mem i) (ih (by omega)) (error_le_one (by omega)) k
    set x : ℚ := xiIter k i * (1 + xSolApp (xiIter k i) k) with hx
    have pos : (0 : ℝ) < 2⁻¹ ^ k := by positivity
    have rounding : |toPlaces k (x : ℝ) - x| ≤ 2⁻¹ ^ k := abs_toPlaces_sub_le k _
    have rounded : |toPlaces k (x : ℝ) - xi (i + 1)| ≤ (8 ^ (i + 1) - 1) * 2⁻¹ ^ k :=
      calc _ ≤ |toPlaces k (x : ℝ) - x| + |x - xi (i + 1)| := abs_sub_le ..
        _ ≤ 2⁻¹ ^ k + (8 * ((8 ^ i - 1) * 2⁻¹ ^ k) + 7 / 2 * 2⁻¹ ^ k) := by
          gcongr
          simpa [hx, xi] using next
        _ ≤ _ := by rw [pow_succ]; linarith
    rw [xiIter, ← hx, Rat.cast_max, Rat.cast_one, cast_toPlaces, ← max_eq_right (xi_mem (i + 1)).1]
    refine (abs_max_sub_max_le_max ..).trans (max_le ?_ rounded)
    rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans rounded

theorem abs_xiApp_sub_le (i k : ℕ) : |xiApp i k - xi i| ≤ 2⁻¹ ^ k :=
  (abs_xiIter_sub_le (Nat.le_add_left ..)).trans
    (mul_half_pow_le (a := 3 * i) (by rw [pow_mul]; norm_num) (add_comm ..).le)

noncomputable instance : SivpReals := ⟨fun _ _ => inferInstance, fun i => ⟨xiApp i, abs_xiApp_sub_le i⟩⟩

private theorem den_div_two_pow_le (z : ℤ) (k : ℕ) : (z / 2 ^ k : ℚ).den ≤ 2 ^ k :=
  Rat.den_le_of_mul_eq (z := z) (by positivity) (by push_cast; field_simp)

variable {Γ : Ctx} {i k : Γ.ι → ℕ}

private theorem poly_xSolApp {q : Γ.ι → ℚ} (hq : Poly Γ q) (hk : PolyU Γ k) :
    Poly Γ fun x => xSolApp (q x) (k x) := by
  refine .bisectUnit ?_ hk
  have exp_app := Poly.approx ((PolyA.ratCast (.var (Γ := Γ) (P := fun _ (y : ℚ) => 0 ≤ y))).neg.exp_of_nonpos
    fun p => neg_nonpos.2 (mod_cast p.2.2)) (hk.weaken.un_add (.const (UnaryNumber.mk 2)))
  poly

private theorem den_xiIter_le (k : ℕ) : ∀ j, (xiIter k j).den ≤ 2 ^ k
  | 0 => Nat.one_le_two_pow
  | j + 1 => by
    rw [xiIter, max_def]
    split
    exacts [den_div_two_pow_le .., Nat.one_le_two_pow]

private theorem abs_xiIter_le {k j : ℕ} (h : 3 * j ≤ k) : |xiIter k j| ≤ 2 ^ 2 := by
  obtain ⟨lower, upper⟩ := abs_le.1 ((abs_xiIter_sub_le h).trans (error_le_one h))
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact abs_le.2 ⟨by linarith [(xi_mem j).1], by linarith [(xi_mem j).2]⟩

noncomputable instance (i : ℕ) : HasApp (xi i) := SivpReals.xi i

@[poly] theorem poly_xiApp (hi : PolyU Γ i) (hk : PolyU Γ k) : Poly Γ fun x => xiApp (i x) (k x) := by
  have places : PolyU Γ fun x => k x + 3 * i x := by poly
  refine Poly.seq (fun x => xiIter (k x + 3 * i x))
    (fun x _ y => max 1 (⌊y * (1 + xSolApp y (k x + 3 * i x)) * 2 ^ (k x + 3 * i x)⌋ / 2 ^ (k x + 3 * i x))) hi
    (.const 1) (fun _ _ _ => rfl) ?_ ((Small.rat places.bd (.const 2)).mono ?_)
  · have sol := poly_xSolApp (Poly.var (Γ := Γ) (α := fun _ => UnaryNumber × ℚ)
      (P := fun x p => p.1.n < i x ∧ p.2 = xiIter (k x + 3 * i x) p.1.n)).snd places.weaken
    poly
  · rintro x _ ⟨j, hj, rfl⟩
    exact ⟨den_xiIter_le .., abs_xiIter_le (by omega)⟩

end QL.P03
