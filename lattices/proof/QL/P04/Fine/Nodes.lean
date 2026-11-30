/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.State.Smooth
import QL.Num.Special.Choose
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Complex.RemovableSingularity
import QL.Num.Logs.Basic
import QL.Num.Special.Stirling

/-! # Paper 4, Section 6.1: numerical differentiation

Lemma 6.1, and the functions `ψ_(a,u)` to which the proof of Theorem 6.3 applies it. -/

public section

namespace QL.P04

open Matrix Real Filter Metric
open scoped Topology

/-! ## Lagrange interpolation at the nodes -/

section
open Polynomial Finset Lagrange

variable {J i : ℕ}

private theorem node_zero : node J 0 = 0 := by simp [node]

private theorem node_strictMono (hJ : 1 ≤ J) : StrictMono (node J) := fun i j h => by
  unfold node
  gcongr

theorem node_mem (hJ : 1 ≤ J) (h : i ≤ J) : node J i ∈ Set.Icc (0 : ℝ) (1 / 4) :=
  ⟨node_zero.ge.trans ((node_strictMono hJ).monotone i.zero_le),
    ((node_strictMono hJ).monotone h).trans_eq (by rw [node]; field_simp)⟩

theorem sqrt_node (J i : ℕ) : √(node J i) = i / (2 * J) := by
  rw [show node J i = (i / (2 * J)) ^ 2 by rw [node]; ring, sqrt_sq (by positivity)]

private theorem sum_weight_le : ∑ i ∈ Icc 1 J, |weight J i| ≤ 14 * J ^ 2 := by
  have weight_le (i : ℕ) (hi : i ∈ Icc 1 J) : |weight J i| ≤ 8 * J ^ 2 * (1 / (i : ℝ) ^ 2) := by
    rw [weight, mul_assoc, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity), mul_one_div]
    refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
    exact_mod_cast Nat.add_sub_cancel' (mem_Icc.1 hi).2 ▸ Nat.factorial_sq_le i (J - i)
  calc ∑ i ∈ Icc 1 J, |weight J i| ≤ 8 * J ^ 2 * ∑ i ∈ Icc 1 J, 1 / (i : ℝ) ^ 2 := by
        grw [sum_le_sum weight_le, mul_sum]
    _ ≤ 8 * J ^ 2 * (π ^ 2 / 6) := by
      gcongr
      exact sum_le_hasSum _ (fun i _ => by positivity) hasSum_zeta_two
    _ = 4 / 3 * π ^ 2 * J ^ 2 := by ring
    _ ≤ 14 * J ^ 2 := by
      gcongr
      nlinarith [pi_lt_d2, pi_pos]

private theorem prod_sq_sub_sq (hi : 1 ≤ i) (d : ℕ) : ∏ j ∈ (range (i + d + 1)).erase i, ((i : ℝ) ^ 2 - j ^ 2) =
    1 / 2 * (-1) ^ d * (d.factorial * (i + d + i).factorial) := by
  induction d with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have differences : ∏ j ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) - j) = (t + 1).factorial := by
      rw [prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have sums : t.factorial * ∏ j ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) + j) = (t + (t + 1)).factorial := by
      rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
      push_cast
      rfl
    rw [add_zero, range_add_one, erase_insert notMem_range_self, show t + 1 + (t + 1) = t + (t + 1) + 1 by omega,
      Nat.factorial_succ, Nat.cast_mul, ← sums]
    simp only [sq_sub_sq, prod_mul_distrib, differences, Nat.factorial_succ t]
    simp
    ring
  | succ d ih =>
    rw [← add_assoc, range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih,
      show i + d + 1 + i = i + d + i + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

/-- The polynomial `w(ξ) = ∏ (ξ - δ_i)`. -/
private noncomputable abbrev nodePoly (J : ℕ) : ℝ[X] := nodal (range (J + 1)) (node J)

/-- The polynomial `P` of degree at most `J` with `P(δ_i) = g(δ_i)`. -/
private noncomputable abbrev interpolant (J : ℕ) (g : ℝ → ℝ) : ℝ[X] :=
  interpolate (range (J + 1)) (node J) fun i => g (node J i)

/-- `w'(0) = (-1)^J (4J²)^(-J) (J!)²` -/
private theorem derivative_nodePoly_zero (J : ℕ) :
    (derivative (nodePoly J)).eval 0 = (-1) ^ J * J.factorial ^ 2 / (4 * J ^ 2) ^ J := by
  have shift : (range (J + 1)).erase 0 = (range J).map ⟨(· + 1), add_left_injective 1⟩ := by
    rw [range_add_one', erase_insert (by simp)]
  rw [← node_zero (J := J), eval_nodal_derivative_eval_node_eq (by simp), shift, eval_nodal, prod_map]
  simp [node, ← neg_div, prod_div_distrib, prod_neg, prod_pow, ← prod_range_add_one_eq_factorial]

/-- `(4J²)^J w'(δ_i) = (-1)^(J-i) (J-i)! (J+i)! / 2` -/
private theorem derivative_nodePoly_node (hi : 1 ≤ i) (h : i ≤ J) : (derivative (nodePoly J)).eval (node J i) =
    1 / 2 * (-1) ^ (J - i) * ((J - i).factorial * (J + i).factorial) / (4 * J ^ 2) ^ J := by
  have mem : i ∈ range (J + 1) := mem_range_succ_iff.2 h
  have product := prod_sq_sub_sq hi (J - i)
  rw [Nat.add_sub_cancel' h] at product
  rw [← product, eval_nodal_derivative_eval_node_eq mem, eval_nodal]
  simp only [node, ← sub_div, prod_div_distrib, prod_const, card_erase_of_mem mem, card_range, Nat.add_sub_cancel]

/-- The coefficient of `ψ(δ_i)` in `P'(0)` is `-w'(0)/(δ_i w'(δ_i)) = ν_i`. -/
private theorem derivative_basis_zero (hi : 1 ≤ i) (h : i ≤ J) :
    (derivative (Lagrange.basis (range (J + 1)) (node J) i)).eval 0 = weight J i := by
  have mem : i ∈ range (J + 1) := mem_range_succ_iff.2 h
  have node_pos : 0 < node J i := node_zero.ge.trans_lt (node_strictMono (hi.trans h) hi)
  have root : (nodal ((range (J + 1)).erase i) (node J)).eval 0 = 0 := by
    nth_rw 1 [← node_zero (J := J)]
    exact eval_nodal_at_node (mem_erase.2 ⟨by omega, by simp⟩)
  have quotient : (derivative (nodal ((range (J + 1)).erase i) (node J))).eval 0 =
      -(derivative (nodePoly J)).eval 0 / node J i := by
    rw [nodePoly, nodal_eq_mul_nodal_erase mem, eq_div_iff node_pos.ne']
    simp [root, mul_comm]
  have sign : (-1 : ℝ) ^ J = (-1) ^ (J - i) * (-1) ^ i := by rw [← pow_add, Nat.sub_add_cancel h]
  rw [basis_eq_prod_sub_inv_mul_nodal_div mem, ← nodal_erase_eq_nodal_div mem, derivative_C_mul, eval_C_mul, quotient,
    nodalWeight_eq_eval_derivative_nodal mem, derivative_nodePoly_node hi h, derivative_nodePoly_zero, weight, node,
    sign]
  field

/-- The sum in Lemma 6.1 is `P'(0)`. -/
private theorem derivative_interpolant_zero (hJ : 1 ≤ J) (g : ℝ → ℝ) :
    (derivative (interpolant J g)).eval 0 = ∑ i ∈ Icc 1 J, weight J i * (g (node J i) - g 0) := by
  have indices : range (J + 1) = insert 0 (Icc 1 J) := by
    ext
    simp
    omega
  have expand (g : ℝ → ℝ) : (derivative (interpolant J g)).eval 0 =
      g 0 * (derivative (Lagrange.basis (range (J + 1)) (node J) 0)).eval 0 +
        ∑ i ∈ Icc 1 J, g (node J i) * weight J i := by
    simp only [interpolate_apply, derivative_sum, eval_finsetSum, derivative_C_mul, eval_C_mul]
    rw [sum_congr indices fun _ _ => rfl, sum_insert (by simp), node_zero]
    exact congrArg _ (sum_congr rfl fun i hi => by rw [derivative_basis_zero (mem_Icc.1 hi).1 (mem_Icc.1 hi).2])
  have constant := expand 1
  rw [show interpolant J 1 = 1 from interpolate_one (node_strictMono hJ).injective.injOn nonempty_range_add_one,
    derivative_one, eval_zero] at constant
  simp only [Pi.one_apply, one_mul] at constant
  rw [expand, eq_neg_of_add_eq_zero_left constant.symm, mul_neg, mul_sum, neg_add_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem abs_derivative_nodePoly_zero_le (hJ : 1 ≤ J) :
    |(derivative (nodePoly J)).eval 0| ≤ exp 2 * J * exp (-2 * J) / 4 ^ J := by
  calc _ = (J.factorial : ℝ) ^ 2 / (4 * J ^ 2) ^ J := by
        rw [derivative_nodePoly_zero, mul_div_assoc, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (by positivity)]
    _ ≤ (exp 1 * √J * (J / exp 1) ^ J) ^ 2 / (4 * J ^ 2) ^ J := by
      gcongr
      exact factorial_le_stirling hJ
    _ = _ := by logs

end

/-! ## The error of interpolation -/

section
variable {a b : ℝ} {n : ℕ} {f : ℝ → ℝ}

/-- Rolle's theorem between consecutive zeros. -/
private theorem exists_zeros_deriv (hf : ContinuousOn f (Set.Icc a b)) {z : Fin (n + 1) → ℝ} (hz : StrictMono z)
    (zero : ∀ i, z i ∈ Set.Icc a b ∧ f (z i) = 0) :
    ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ i, y i ∈ Set.Ioo a b ∧ deriv f (y i) = 0 := by
  have between (i : Fin n) : ∃ y ∈ Set.Ioo (z i.castSucc) (z i.succ), deriv f y = 0 :=
    exists_deriv_eq_zero (hz i.castSucc_lt_succ) (hf.mono (Set.Icc_subset_Icc (zero _).1.1 (zero _).1.2))
      ((zero _).2.trans (zero _).2.symm)
  choose y mem root using between
  refine ⟨y, fun i j lt => ?_, fun i => ⟨Set.Ioo_subset_Ioo (zero _).1.1 (zero _).1.2 (mem i), root i⟩⟩
  calc y i < z i.succ := (mem i).2
    _ ≤ z j.castSucc := hz.monotone lt
    _ < y j := (mem j).1

private theorem exists_iteratedDeriv_eq_zero (hf : AnalyticOnNhd ℝ f (Set.Icc a b)) {z : Fin (n + 1) → ℝ}
    (hz : StrictMono z) (zero : ∀ i, z i ∈ Set.Icc a b ∧ f (z i) = 0) :
    ∃ ξ ∈ Set.Icc a b, iteratedDeriv n f ξ = 0 := by
  induction n generalizing f with
  | zero => exact ⟨z 0, zero 0⟩
  | succ n ih =>
    obtain ⟨y, hy, next⟩ := exists_zeros_deriv hf.continuousOn hz zero
    rw [iteratedDeriv_succ']
    exact ih hf.deriv hy fun i => ⟨Set.Ioo_subset_Icc_self (next i).1, (next i).2⟩

open Polynomial

private theorem iteratedDeriv_eval (n : ℕ) (p : ℝ[X]) :
    iteratedDeriv n (fun x => p.eval x) = fun x => (derivative^[n] p).eval x := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iteratedDeriv_succ', show deriv _ = _ from funext fun _ => p.deriv, ih, Function.iterate_succ_apply]

/-- If `g'(0) = P'(0) + c' w'(0)`, then `g^(J+1) - (J+1)! c'` has a zero in `[0, 1/4]`. -/
private theorem exists_iteratedDeriv_eq {J : ℕ} (hJ : 1 ≤ J) {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g (Set.Icc 0 (1 / 4)))
    {c : ℝ} (hc : deriv g 0 = (derivative (interpolant J g)).eval 0 + c * (derivative (nodePoly J)).eval 0) :
    ∃ ξ ∈ Set.Icc (0 : ℝ) (1 / 4), iteratedDeriv (J + 1) g ξ = (J + 1).factorial * c := by
  have inj : Set.InjOn (node J) (Finset.range (J + 1) : Finset ℕ) := (node_strictMono hJ).injective.injOn
  set Q := interpolant J g + C c * nodePoly J with hQ
  have analytic : AnalyticOnNhd ℝ (fun x => Q.eval x) (Set.Icc 0 (1 / 4)) :=
    fun x _ => (Q.contDiff_aeval (𝕜 := ℝ) ⊤).contDiffAt.analyticAt
  have at_nodes (i : Fin (J + 1)) : g (node J i) - Q.eval (node J i) = 0 := by
    have mem := Finset.mem_range.2 i.2
    rw [hQ, eval_add, eval_C_mul, Lagrange.eval_interpolate_at_node _ inj mem, Lagrange.eval_nodal_at_node mem]
    ring
  have at_zero : deriv (g - fun x => Q.eval x) 0 = 0 := by
    rw [deriv_sub (hg 0 (by simp)).differentiableAt Q.differentiableAt, Q.deriv, hc]
    simp [hQ]
  obtain ⟨y, hy, between⟩ := exists_zeros_deriv (hg.sub analytic).continuousOn (z := fun i : Fin (J + 1) => node J i)
    ((node_strictMono hJ).comp Fin.val_strictMono) fun i => ⟨node_mem hJ i.is_le, at_nodes i⟩
  obtain ⟨ξ, mem, zero⟩ := exists_iteratedDeriv_eq_zero (hg.sub analytic).deriv
    (Fin.strictMono_cons.2 ⟨fun i => (between i).1.1, hy⟩)
    (Fin.cases ⟨by simp, at_zero⟩ fun i => ⟨Set.Ioo_subset_Icc_self (between i).1, (between i).2⟩)
  have low : derivative^[J + 1] (interpolant J g) = 0 :=
    iterate_derivative_eq_zero_of_degree_lt (by simpa using Lagrange.degree_interpolate_lt _ inj)
  have top : derivative^[J + 1] (nodePoly J) = C ((J + 1).factorial : ℝ) := by
    have degree : (nodePoly J).natDegree = J + 1 := by simp
    rw [eq_C_of_natDegree_le_zero ((natDegree_iterate_derivative _ (J + 1)).trans (by omega)), coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, ← degree, Lagrange.nodal_monic.coeff_natDegree]
    simp
  rw [← iteratedDeriv_succ', iteratedDeriv_sub (hg ξ mem).contDiffAt (analytic ξ mem).contDiffAt, iteratedDeriv_eval,
    hQ, iterate_map_add, iterate_derivative_C_mul, low, top] at zero
  exact ⟨ξ, mem, by simpa [sub_eq_zero, mul_comm] using zero⟩

end

namespace OnDisk

variable {c : ℝ} {ψ : ℂ → ℂ} (h : OnDisk c ψ)
include h

private theorem differentiableAt : DifferentiableAt ℂ ψ 0 := h.holo.differentiableAt (ball_mem_nhds 0 one_half_pos)

private theorem coe_re {x : ℝ} (hx : |x| < 1 / 2) : ψ x = (ψ x).re := Complex.ext rfl (h.real x hx)

private theorem hasDerivAt_re : HasDerivAt (fun x : ℝ => (ψ x).re) (deriv ψ 0).re 0 :=
  h.differentiableAt.hasDerivAt.real_of_complex

private theorem deriv_eq_re : deriv ψ 0 = (deriv ψ 0).re := by
  refine (HasDerivAt.comp_ofReal (z := 0) h.differentiableAt.hasDerivAt).unique
    (h.hasDerivAt_re.ofReal_comp.congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds (0 : ℝ) one_half_pos] with x hx using h.coe_re (by simpa using hx)

/-- Cauchy's estimate on the disks around `ξ` with radii less than `1/4`. -/
private theorem abs_iteratedDeriv_re_le {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 4)) (j : ℕ) :
    |iteratedDeriv j (fun x : ℝ => (ψ x).re) ξ| ≤ j.factorial * (4 ^ j * c) := by
  have limit : Tendsto (fun r : ℝ => j.factorial * c / r ^ j) (𝓝[<] (1 / 4)) (𝓝 (j.factorial * c / (1 / 4) ^ j)) :=
    (ContinuousAt.tendsto (by fun_prop (disch := positivity))).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto limit ?_).trans_eq (by simp [mul_assoc, mul_comm c])
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 4 by norm_num)] with r hr
  have inside : closedBall (ξ : ℂ) r ⊆ ball 0 (1 / 2) := by
    refine closedBall_subset_ball' ?_
    rw [dist_zero_right, Complex.norm_of_nonneg hξ.1]
    linarith [hξ.2, hr.2]
  exact abs_iteratedDeriv_le isOpen_ball h.holo hr.1 inside (fun z hz => h.bound z (inside hz)) j

end OnDisk

open Polynomial Finset in
/-- PAPER. P04 Lemma 6.1. -/
theorem lem_nodes {J : ℕ} (hJ : 1 ≤ J) : ∑ i ∈ Icc 1 J, |weight J i| ≤ 14 * J ^ 2 ∧
    ∀ (c : ℝ) (ψ : ℂ → ℂ), 0 < c → OnDisk c ψ →
      ‖deriv ψ 0 - ∑ i ∈ Icc 1 J, weight J i * (ψ (node J i) - ψ 0)‖ ≤ 4 * exp 2 * J * exp (-2 * J) * c := by
  refine ⟨sum_weight_le, fun c ψ hc hψ => ?_⟩
  let g (x : ℝ) : ℝ := (ψ x).re
  have inside {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 4)) : |x| < 1 / 2 := by num [hx.1, hx.2]
  have analytic : AnalyticOnNhd ℝ g (Set.Icc 0 (1 / 4)) := fun x hx =>
    ((hψ.holo.analyticOnNhd isOpen_ball x (by simpa using inside hx)).contDiffAt (n := ⊤)).real_of_complex.analyticAt
  have w_ne : (derivative (nodePoly J)).eval 0 ≠ 0 := by
    rw [derivative_nodePoly_zero]
    positivity
  obtain ⟨c', hc'⟩ : ∃ c', deriv g 0 = (derivative (interpolant J g)).eval 0 + c' * (derivative (nodePoly J)).eval 0 :=
    ⟨_, by rw [div_mul_cancel₀ _ w_ne, add_sub_cancel]⟩
  obtain ⟨ξ, hξ, value⟩ := exists_iteratedDeriv_eq hJ analytic hc'
  have cauchy : |c'| ≤ 4 ^ (J + 1) * c := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (J + 1).factorial by positivity)
    rw [← Nat.abs_cast (J + 1).factorial, ← abs_mul, ← value, Nat.abs_cast]
    exact hψ.abs_iteratedDeriv_re_le hξ (J + 1)
  have error : deriv ψ 0 - ∑ i ∈ Icc 1 J, weight J i * (ψ (node J i) - ψ 0) =
      (c' * (derivative (nodePoly J)).eval 0 : ℝ) := by
    rw [sum_congr rfl fun i hi => by rw [hψ.coe_re (inside (node_mem hJ (mem_Icc.1 hi).2))],
      show ψ 0 = g 0 from hψ.coe_re (x := 0) (by simp), hψ.deriv_eq_re, ← hψ.hasDerivAt_re.deriv, hc',
      derivative_interpolant_zero hJ]
    simp [g]
  calc _ = |c'| * |(derivative (nodePoly J)).eval 0| := by rw [error, Complex.norm_real, norm_eq_abs, abs_mul]
    _ ≤ 4 ^ (J + 1) * c * (exp 2 * J * exp (-2 * J) / 4 ^ J) := by
      gcongr
      exact abs_derivative_nodePoly_zero_le hJ
    _ = _ := by field_simp; ring

/-- If the values at the nodes differ from `ψ(0)` by at most `b`, then `ψ'(0)` is of the order `J² b`, up to the error
of Lemma 6.1. -/
theorem OnDisk.norm_deriv_le {J : ℕ} (hJ : 1 ≤ J) {c b : ℝ} {ψ : ℂ → ℂ} (h : OnDisk c ψ) (hc : 0 < c) (hb : 0 ≤ b)
    (values : ∀ i ∈ Finset.Icc 1 J, ‖ψ (node J i) - ψ 0‖ ≤ b) :
    ‖deriv ψ 0‖ ≤ 14 * J ^ 2 * b + 4 * exp 2 * J * exp (-2 * J) * c := by
  obtain ⟨weights, error⟩ := lem_nodes hJ
  have term (i) (hi : i ∈ Finset.Icc 1 J) : ‖weight J i * (ψ (node J i) - ψ 0)‖ ≤ |weight J i| * b := by
    grw [norm_mul, Complex.norm_real, norm_eq_abs, values i hi]
  calc _ ≤ ‖deriv ψ 0 - ∑ i ∈ .Icc 1 J, weight J i * (ψ (node J i) - ψ 0)‖ +
        ‖∑ i ∈ .Icc 1 J, weight J i * (ψ (node J i) - ψ 0)‖ := norm_le_norm_sub_add ..
    _ ≤ 4 * exp 2 * J * exp (-2 * J) * c + ∑ i ∈ .Icc 1 J, |weight J i| * b :=
      add_le_add (error c ψ hc h) (norm_sum_le_of_le _ term)
    _ ≤ _ := by grw [← Finset.sum_mul, weights, add_comm]

/-- PAPER. P04, before Lemma 6.1: a bound `ε'` for the values at the `J + 1` nodes gives a bound of the order `J² ε'`
for `ψ'(0)`, up to the error of Lemma 6.1. -/
theorem OnDisk.norm_deriv_le_of_values {J : ℕ} (hJ : 1 ≤ J) {c ε' : ℝ} {ψ : ℂ → ℂ} (h : OnDisk c ψ) (hc : 0 < c)
    (values : ∀ i ≤ J, ‖ψ (node J i)‖ ≤ ε') :
    ‖deriv ψ 0‖ ≤ 28 * J ^ 2 * ε' + 4 * exp 2 * J * exp (-2 * J) * c := by
  have at_zero : ‖ψ 0‖ ≤ ε' := by simpa [node] using values 0 J.zero_le
  have nonneg := (norm_nonneg _).trans at_zero
  refine (h.norm_deriv_le hJ hc (add_nonneg nonneg nonneg) fun i hi =>
    norm_sub_le_of_le (values i (Finset.mem_Icc.1 hi).2) at_zero).trans_eq (by ring)

/-! ## The functions `ψ_(a,u)` -/

/-- On `[0, 1/2)`, `g` is the restriction of a function `ψ` as in Lemma 6.1, and `ψ'(0) = D`. -/
structure Extends (c : ℝ) (ψ : ℂ → ℂ) (g : ℝ → ℝ) (D : ℝ) : Prop extends OnDisk c ψ where
  eq : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → ψ x = g x
  deriv_eq : deriv ψ 0 = D

theorem Extends.sub {c c' ψ ψ' g g' D D'} (h : Extends c ψ g D) (h' : Extends c' ψ' g' D') :
    Extends (c + c') (ψ - ψ') (g - g') (D - D') where
  holo := h.holo.sub h'.holo
  real x hx := by simp [h.real x hx, h'.real x hx]
  bound ξ hξ := norm_sub_le_of_le (h.bound ξ hξ) (h'.bound ξ hξ)
  eq x h₀ h₁ := by simp [h.eq x h₀ h₁, h'.eq x h₀ h₁]
  deriv_eq := by simp [deriv_sub h.differentiableAt h'.differentiableAt, h.deriv_eq, h'.deriv_eq]

section
open Complex ComplexConjugate

/-- An even holomorphic function is a holomorphic function of the square. -/
private theorem exists_comp_sq {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {η | ‖η‖ ^ 2 < 1 / 2})
    (even : ∀ η, G (-η) = G η) : ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 (1 / 2)) ∧ ∀ η, ψ (η ^ 2) = G η := by
  have root_sq (ξ : ℂ) : ξ.sqrt ^ 2 = ξ := cpow_ofNat_inv_pow ξ 2
  have norm_root (ξ : ℂ) : ‖ξ.sqrt‖ ^ 2 = ‖ξ‖ := by rw [← norm_pow, root_sq]
  have of_sq (η : ℂ) : G (η ^ 2).sqrt = G η := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (root_sq (η ^ 2)) with e | e <;> simp [e, even]
  have holo (η : ℂ) (hη : ‖η‖ ^ 2 < 1 / 2) : DifferentiableAt ℂ G η :=
    hG.differentiableAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hη)
  have other_branch : (fun ξ : ℂ => G ξ.sqrt) = fun ξ => G (I * (-ξ).sqrt) :=
    funext fun ξ => by rw [← of_sq (I * _), mul_pow, root_sq, I_sq, neg_mul, one_mul, neg_neg]
  have off_zero (ξ : ℂ) (hξ : ‖ξ‖ < 1 / 2) (ne : ξ ≠ 0) : DifferentiableAt ℂ (fun ξ => G ξ.sqrt) ξ := by
    rcases mem_slitPlane_or_neg_mem_slitPlane ne with slit | slit
    · exact (holo _ (by rwa [norm_root])).comp ξ (differentiableAt_sqrt slit)
    · rw [other_branch]
      refine (holo _ ?_).comp ξ (((differentiableAt_sqrt slit).comp ξ differentiableAt_id.neg).const_mul I)
      rwa [norm_mul, norm_I, one_mul, norm_root, norm_neg]
  have at_zero : ContinuousAt (fun ξ : ℂ => G ξ.sqrt) 0 :=
    (holo _ (by simp)).continuousAt.comp (Complex.continuousAt_sqrt (by simp))
  refine ⟨fun ξ => G ξ.sqrt, ?_, of_sq⟩
  rw [← differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 one_half_pos)]
  exact ⟨fun ξ hξ => (off_zero ξ (mem_ball_zero_iff.1 hξ.1) hξ.2).differentiableWithinAt, at_zero⟩

/-- PAPER. P04, before Lemma 6.1: for a holomorphic function `a`, the function `ψ(ξ) = (a(√ξ) + a(-√ξ))/2` is
holomorphic, and `ψ'(0) = a''(0)/2`. -/
theorem exists_evenPart {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a {η | ‖η‖ ^ 2 < 1 / 2}) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 (1 / 2)) ∧ (∀ η, ψ (η ^ 2) = 1 / 2 * (a η + a (-η))) ∧
      deriv ψ 0 = 1 / 2 * iteratedDeriv 2 a 0 := by
  have mirrored : DifferentiableOn ℂ (fun η => a (-η)) {η | ‖η‖ ^ 2 < 1 / 2} :=
    ha.comp (by fun_prop) fun η hη => by simpa using hη
  obtain ⟨ψ, hψ, of_sq⟩ := exists_comp_sq (G := fun η => 1 / 2 * (a η + a (-η))) ((ha.add mirrored).const_mul _)
    fun η => by rw [neg_neg, add_comm]
  refine ⟨ψ, hψ, of_sq, ?_⟩
  have disk : {η : ℂ | ‖η‖ ^ 2 < 1 / 2} ∈ 𝓝 0 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  have even : iteratedDeriv 2 (fun η => ψ (η ^ 2)) 0 = iteratedDeriv 2 a 0 := by
    rw [funext of_sq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_add (ha.analyticAt disk).contDiffAt
      (mirrored.analyticAt disk).contDiffAt, iteratedDeriv_comp_neg]
    simp
    ring
  have analytic : AnalyticAt ℂ ψ 0 := hψ.analyticAt (ball_mem_nhds 0 one_half_pos)
  have square : ContinuousAt (fun η : ℂ => η ^ 2) 0 := by fun_prop
  have first : deriv (fun η => ψ (η ^ 2)) =ᶠ[𝓝 0] fun η => deriv ψ (η ^ 2) * (2 * η) := by
    filter_upwards [(square.tendsto.mono_right (by simp)).eventually analytic.eventually_analyticAt] with η hη
    simpa using! (HasDerivAt.comp (h := (· ^ 2)) η hη.differentiableAt.hasDerivAt (hasDerivAt_pow 2 η)).deriv
  have outer : DifferentiableAt ℂ (fun η : ℂ => deriv ψ (η ^ 2)) 0 :=
    .comp (g := deriv ψ) 0 (by simpa using analytic.deriv.differentiableAt) (by fun_prop)
  rw [← even, iteratedDeriv_succ, iteratedDeriv_one, first.deriv_eq, deriv_fun_mul outer (by fun_prop)]
  simp
  ring

/-- A holomorphic function that is real on `[0, 1/2)` is real on `(-1/2, 1/2)`. -/
private theorem im_eq_zero {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 (1 / 2)))
    (h : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → (ψ x).im = 0) (x : ℝ) (hx : |x| < 1 / 2) : (ψ x).im = 0 := by
  have mirror : DifferentiableOn ℂ (conj ∘ ψ ∘ conj) (ball 0 (1 / 2)) := fun z hz =>
    (differentiableAt_conj_conj_iff.2
      (hψ.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz)))).differentiableWithinAt
  have approach : Tendsto ofReal (𝓝[>] 0) (𝓝[≠] 0) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => ofReal_ne_zero.2 (ne_of_gt ht)
  have agree : ∀ᶠ t : ℝ in 𝓝[>] 0, (conj ∘ ψ ∘ conj) t = ψ t := by
    filter_upwards [Ioo_mem_nhdsGT one_half_pos] with t ht
    simpa [conj_eq_iff_im] using h t ht.1.le ht.2
  have identity := (mirror.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hψ.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self one_half_pos)
    (approach.frequently agree.frequently)
  simpa [conj_eq_iff_im] using identity (x := x) (by simpa using hx)

end

variable {ι κ : Type} [Fintype ι] [Fintype κ] {a : Matrix ι κ ℝ → ℝ} {u : Matrix ι κ ℝ}

/-- `ψ_(a,u)(ξ) = (a(√ξ u) + a(-√ξ u))/2` -/
@[expose] noncomputable def evenPart (a : Matrix ι κ ℝ → ℝ) (u : Matrix ι κ ℝ) (ξ : ℝ) : ℝ :=
  1 / 2 * (a (√ξ • u) + a (-√ξ • u))

/-- The function `ξ ↦ a(ξ u)` extends to the disk `|ξ| < 1/√2`. -/
private theorem Analytic.exists_line (h : Analytic a) (hu : frob u ^ 2 ≤ 2) : ∃ U : ℂ → ℂ,
    DifferentiableOn ℂ U {η | ‖η‖ ^ 2 < 1 / 2} ∧ (∀ t : ℝ, U t = a (t • u)) ∧ ∀ η, ‖η‖ ^ 2 < 1 / 2 → ‖U η‖ ≤ 2 := by
  rcases (norm_nonneg (matVec u)).eq_or_lt with zero | pos
  · obtain rfl := frob_eq_zero.1 zero.symm
    exact ⟨fun _ => a 0, differentiableOn_const _, by simp, fun _ _ => by simpa using h.abs_le 0⟩
  have unit : frob ((frob u)⁻¹ • u) = 1 := by rw [frob_smul, abs_of_pos (inv_pos.2 pos), inv_mul_cancel₀ pos.ne']
  obtain ⟨U, w, hw, holo, eq, bound⟩ := h.strip 0 _ unit
  have in_strip (η : ℂ) (hη : ‖η‖ ^ 2 < 1 / 2) : |((frob u : ℂ) * η).im| ≤ 1 := by
    refine (Complex.abs_im_le_norm _).trans ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
    calc ‖(frob u : ℂ) * η‖ ^ 2 = frob u ^ 2 * ‖η‖ ^ 2 := by rw [norm_mul, Complex.norm_of_nonneg pos.le, mul_pow]
      _ ≤ 2 * (1 / 2) := by gcongr
      _ = 1 := by norm_num
  refine ⟨fun η => U (frob u * η), holo.comp (by fun_prop) fun η hη => (in_strip η hη).trans_lt hw, fun t => ?_,
    fun η hη => bound _ (in_strip η hη)⟩
  beta_reduce
  rw [← Complex.ofReal_mul, eq, zero_add, smul_smul, mul_right_comm, mul_inv_cancel₀ pos.ne', one_mul]

/-- The function `ψ_(a,u)` of the proof of Theorem 6.3. -/
theorem exists_extends_evenPart (h : Analytic a) (hu : frob u ^ 2 ≤ 2) :
    ∃ ψ, Extends 2 ψ (evenPart a u) (1 / 2 * dirD 2 a 0 u) := by
  obtain ⟨U, holo, eq, bound⟩ := h.exists_line hu
  obtain ⟨ψ, hψ, of_sq, second⟩ := exists_evenPart holo
  have restricts (x : ℝ) (hx : 0 ≤ x) : ψ x = evenPart a u x := by
    rw [← congrArg (fun y : ℝ => ψ y) (sq_sqrt hx), Complex.ofReal_pow, of_sq, ← Complex.ofReal_neg, eq, eq, evenPart]
    push_cast
    rfl
  have disk : OnDisk 2 ψ := by
    refine ⟨hψ, im_eq_zero hψ fun x hx _ => by rw [restricts x hx, Complex.ofReal_im], fun ξ hξ => ?_⟩
    have root_sq : ξ.sqrt ^ 2 = ξ := Complex.cpow_ofNat_inv_pow ξ 2
    have small : ‖ξ.sqrt‖ ^ 2 < 1 / 2 := by rwa [← norm_pow, root_sq, ← mem_ball_zero_iff]
    rw [← root_sq, of_sq, norm_mul, norm_div, norm_one, Complex.norm_two]
    linarith [norm_add_le_of_le (bound _ small) (bound (-ξ.sqrt) (by rwa [norm_neg]))]
  refine ⟨ψ, disk, fun x hx _ => restricts x hx, ?_⟩
  have line := iteratedDeriv_re (isOpen_lt (by fun_prop) continuous_const) holo 2 (x := 0) (by simp)
  rw [disk.deriv_eq_re, second]
  simpa [dirD, eq] using line.symm

end QL.P04
