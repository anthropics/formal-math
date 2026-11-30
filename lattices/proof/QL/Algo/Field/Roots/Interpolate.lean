/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.GaussRat
import QL.Num.Real.Error
import Mathlib.LinearAlgebra.Vandermonde

/-! # Values of polynomials and Lagrange interpolation polynomials from approximations of the roots -/

public section

namespace QL.Roots

open Polynomial Finset

variable {n : ℕ}

/-- The polynomial `∑_{z ∈ s} f / (f'(z) (X - z))`. -/
@[expose] noncomputable def lagrange (f : ℂ[X]) (s : Multiset ℂ) : ℂ[X] :=
  (s.map fun z => C (f.derivative.eval z)⁻¹ * (f /ₘ (X - C z))).sum

/-! For `|z| ≤ 2^B` and `|w - z| ≤ 1`, `lip n B A` bounds `|g(z)|` and `|g(w) - g(z)| / |w - z|`, where `g` is `f'`, a
coefficient of the quotient or `∑ p_j X^j`, and `A` bounds the sum of the absolute values of the `a_i` or the `p_j`. -/

private theorem norm_pow_sub_le {w z : ℂ} {M : ℝ} (hM : 1 ≤ M) (hw : ‖w‖ ≤ M) (hz : ‖z‖ ≤ M) (e : ℕ) :
    ‖w ^ e - z ^ e‖ ≤ e * M ^ e * ‖w - z‖ := by
  simpa [mul_assoc, mul_left_comm] using
    Finset.norm_prod_sub_prod_le (s := .range e) (f := fun _ => w) (g := fun _ => z) hM (fun _ _ => hw) fun _ _ => hz

theorem one_le_lip {A : ℚ} (hA : 1 ≤ A) (n B : ℕ) : (1 : ℝ) ≤ lip n B A := by
  have : (1 : ℚ) ≤ lip n B A := by unfold lip; bound
  exact_mod_cast this

/-- The two bounds that `lip` stands for. -/
private theorem sum_bounds {ι : Type} [Fintype ι] {c : ι → ℂ} {e : ι → ℕ} {A : ℚ} (hc : ∑ i, ‖c i‖ ≤ A * (n + 1))
    (he : ∀ i, e i ≤ n) {B : ℕ} {w z : ℂ} (hz : ‖z‖ ≤ 2 ^ B) (hw : ‖w - z‖ ≤ 1) :
    ‖∑ i, c i * z ^ e i‖ ≤ lip n B A ∧ ‖∑ i, c i * w ^ e i - ∑ i, c i * z ^ e i‖ ≤ lip n B A * ‖w - z‖ := by
  have h1 : (1 : ℝ) ≤ 2 ^ B := one_le_pow₀ one_le_two
  have hM : (1 : ℝ) ≤ 2 ^ (B + 1) := one_le_pow₀ one_le_two
  have hz' : ‖z‖ ≤ 2 ^ (B + 1) := by rw [pow_succ]; linarith
  have hw' : ‖w‖ ≤ 2 ^ (B + 1) := by
    have := norm_sub_norm_le w z
    rw [pow_succ]
    linarith
  have hL : (∑ i, ‖c i‖) * ((n + 1) * (2 ^ (B + 1)) ^ n) ≤ lip n B A :=
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by push_cast [lip]; ring)
  constructor
  · refine (norm_sum_le _ _).trans (.trans ?_ hL)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul, norm_pow, ← one_mul (‖z‖ ^ _)]
    gcongr
    · simp
    · exact (pow_le_pow_left₀ (norm_nonneg _) hz' _).trans (pow_le_pow_right₀ hM (he i))
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (.trans ?_ (mul_le_mul_of_nonneg_right hL (norm_nonneg _)))
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sub, norm_mul, mul_assoc]
    gcongr
    refine (norm_pow_sub_le hM hw' hz' _).trans ?_
    gcongr
    · exact_mod_cast (he i).trans n.le_succ
    · exact he i

private theorem le_mul_succ {x : ℝ} {A : ℚ} (h0 : 0 ≤ x) (h : x ≤ A) : x ≤ A * (n + 1) :=
  h.trans (le_mul_of_one_le_right (h0.trans h) (by simp))

theorem norm_value_sub_le {p : Fin n → ℚ} {A : ℚ} (hA : ∑ j, |p j| ≤ A) {B : ℕ} {w : QI} {z : ℂ} (hz : ‖z‖ ≤ 2 ^ B)
    (hw : ‖w.toC - z‖ ≤ 1) : ‖(value p w).toC - ∑ j, (p j : ℂ) * z ^ (j : ℕ)‖ ≤ lip n B A * ‖w.toC - z‖ := by
  have hc : ∑ j, ‖(p j : ℂ)‖ ≤ A := by simp only [Complex.norm_ratCast]; exact_mod_cast hA
  simpa [value] using
    (sum_bounds (le_mul_succ (sum_nonneg fun _ _ => norm_nonneg _) hc) (fun j : Fin n => j.2.le) hz hw).2

section
variable {f : ℂ[X]} {s : Multiset ℂ}

theorem degree_lagrange_lt (hf : f ≠ 0) : (lagrange f s).degree < f.degree := by
  unfold lagrange
  induction s using Multiset.induction_on with
  | empty => simpa [bot_lt_iff_ne_bot] using hf
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ← smul_eq_C_mul]
    exact (degree_add_le _ _).trans_lt
      (max_lt ((degree_smul_le _ _).trans_lt (degree_divByMonic_lt _ _ hf (by simp))) ih)

/-- The value at a root is `1` or `0`. -/
theorem eval_lagrange (hf : f.roots.Nodup) (hs : s ≤ f.roots) {z : ℂ} (hz : z ∈ f.roots) :
    (lagrange f s).eval z = if z ∈ s then 1 else 0 := by
  obtain ⟨f0, hz⟩ := mem_roots'.1 hz
  have key : ∀ y ∈ s, (C (f.derivative.eval y)⁻¹ * (f /ₘ (X - C y))).eval z = if y = z then 1 else 0 := by
    intro y hy
    have hy := (mem_roots f0).1 (Multiset.mem_of_le hs hy)
    rw [eval_mul, eval_C]
    split_ifs with h
    · subst h
      have h1 := congrArg (eval y) (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f y)
      have h2 : f.derivative.eval y ≠ 0 := fun h => by
        have := (one_lt_rootMultiplicity_iff_isRoot f0).2 ⟨hy, h⟩
        have := Multiset.nodup_iff_count_le_one.1 hf y
        rw [count_roots] at this; omega
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h1
      rw [h1, inv_mul_cancel₀ h2]
    · have h1 := congrArg (eval z) (mul_divByMonic_eq_iff_isRoot.2 hy)
      rw [hz.eq_zero, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at h1
      rw [h1.resolve_left (Ne.symm h), mul_zero]
  lift s to Finset ℂ using Multiset.nodup_of_le hs hf
  exact (eval_finsetSum ..).trans ((sum_congr rfl key).trans (by simp))

/-- The coefficients are real. -/
theorem im_coeff_lagrange (hf : f.map (starRingEnd ℂ) = f) (hs : s.map (starRingEnd ℂ) = s) (j : ℕ) :
    ((lagrange f s).coeff j).im = 0 := by
  have : (lagrange f s).map (starRingEnd ℂ) = lagrange f s := by
    conv_rhs => rw [← hs, ← hf]
    simp only [lagrange, ← coe_mapRingHom, map_multiset_sum, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    simp [map_divByMonic _ (monic_X_sub_C z), derivative_map]
  rw [← Complex.conj_eq_iff_im, ← coeff_map, this]

end

private theorem node_le {q q' s s' : ℂ} {L m ε : ℝ} (hL : 1 ≤ L) (hm : 0 < m) (hm1 : m ≤ 1) (h0 : 0 ≤ ε)
    (hε : 2 * L * ε ≤ m) (hq : ‖q‖ ≤ L) (hq' : ‖q' - q‖ ≤ L * ε) (hs : m ≤ ‖s‖) (hs' : ‖s' - s‖ ≤ L * ε) :
    ‖q' * s'⁻¹ - s⁻¹ * q‖ ≤ 4 * L ^ 2 * ε / m ^ 2 := by
  have h2 : m / 2 ≤ ‖s'‖ := by
    have := norm_sub_norm_le s s'
    rw [norm_sub_rev] at this
    linarith
  have s0 : s ≠ 0 := norm_pos_iff.1 (by linarith)
  have s0' : s' ≠ 0 := norm_pos_iff.1 (by linarith)
  calc ‖q' * s'⁻¹ - s⁻¹ * q‖ = ‖(q' - q) / s' - q * (s' - s) / (s' * s)‖ := by congr 1; field_simp; ring
    _ ≤ ‖q' - q‖ * 1 / (‖s'‖ * 1) + ‖q‖ * ‖s' - s‖ / (‖s'‖ * ‖s‖) := (norm_sub_le _ _).trans (by simp)
    _ ≤ L * ε * L / (m / 2 * m) + L * (L * ε) / (m / 2 * m) := by gcongr
    _ = _ := by field_simp; ring

private theorem coeff_divByMonic (a : Fin (n + 1) → ℤ) (z : ℂ) (j : ℕ) :
    ((ofFn (n + 1) a).map (Int.castRingHom ℂ) /ₘ (X - C z)).coeff j =
      ∑ i : Fin (n + 1), (if j < i then (a i : ℂ) else 0) * z ^ ((i : ℕ) - j - 1) := by
  set p := (ofFn (n + 1) a).map (Int.castRingHom ℂ)
  have ha (i : Fin (n + 1)) : (a i : ℂ) = p.coeff i := by simp [p, ofFn_coeff_eq_val_of_lt a i.2]
  have hp : p.natDegree < n + 1 := natDegree_map_le.trans_lt (ofFn_natDegree_lt (by omega) a)
  simp only [ha]
  rw [coeff_divByMonic_X_sub_C, Fin.sum_univ_eq_sum_range fun i => (if j < i then p.coeff i else 0) * z ^ (i - j - 1)]
  refine (sum_congr rfl fun i hi => ?_).trans (sum_subset (fun i hi => ?_) fun i _ hi => ?_)
  · rw [ite_eq_left (show j < i from (mem_Icc.1 hi).1), mul_comm, Nat.sub_sub]
  · exact mem_range.2 ((mem_Icc.1 hi).2.trans_lt hp)
  · split_ifs with h
    · rw [coeff_eq_zero_of_natDegree_lt (by grind), zero_mul]
    · exact zero_mul _

private theorem eval_derivative (a : Fin (n + 1) → ℤ) (z : ℂ) :
    ((ofFn (n + 1) a).map (Int.castRingHom ℂ)).derivative.eval z =
      ∑ i : Fin (n + 1), ((i : ℕ) * (a i : ℂ)) * z ^ ((i : ℕ) - 1) := by
  simp [ofFn_eq_sum_monomial, Polynomial.map_sum, eval_finsetSum, derivative_monomial, mul_comm]

/-- The error of the coefficients, if `|f'(z)| ≥ m` at the nodes. -/
theorem norm_lagrangeApprox_sub_le {a : Fin (n + 1) → ℤ} {A : ℚ} (hA : ∑ i, |(a i : ℚ)| ≤ A) (hA1 : 1 ≤ A) {B : ℕ}
    {m ε : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (h0 : 0 ≤ ε) (hε : 2 * lip n B A * ε ≤ m) {l : List QI} {z : List ℂ}
    (hl : l.length ≤ n) (near : l.Forall₂ (fun w z => ‖w.toC - z‖ ≤ ε) z) (hz : ∀ y ∈ z, ‖y‖ ≤ 2 ^ B)
    (hd : ∀ y ∈ z, m ≤ ‖(((ofFn (n + 1) a).map (Int.castRingHom ℂ)).derivative).eval y‖)
    (j : Fin n) (real : ((lagrange ((ofFn (n + 1) a).map (Int.castRingHom ℂ)) z).coeff j).im = 0) :
    ‖(lagrangeApprox a l j : ℂ) - (lagrange ((ofFn (n + 1) a).map (Int.castRingHom ℂ)) z).coeff j‖ ≤
      4 * n * lip n B A ^ 2 * ε / m ^ 2 := by
  set f := (ofFn (n + 1) a).map (Int.castRingHom ℂ)
  have hL := one_le_lip hA1 n B
  have hε1 : ε ≤ 1 := by nlinarith
  have hc : ∑ i, ‖(a i : ℂ)‖ ≤ A := by simp only [Complex.norm_intCast]; exact_mod_cast hA
  have hq : ∑ i : Fin (n + 1), ‖if (j : ℕ) < i then (a i : ℂ) else 0‖ ≤ A * (n + 1) :=
    le_mul_succ (sum_nonneg fun _ _ => norm_nonneg _) ((sum_le_sum fun i _ => by split_ifs <;> simp).trans hc)
  have hs : ∑ i : Fin (n + 1), ‖((i : ℕ) : ℂ) * (a i : ℂ)‖ ≤ A * (n + 1) := by
    refine .trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [norm_mul, mul_comm, Complex.norm_natCast]
    gcongr
    exact_mod_cast i.2.le
  have key : ‖(l.map fun w => quotient a w j * (slope a w)⁻¹).sum.toC - (lagrange f z).coeff j‖ ≤
      l.length * (4 * lip n B A ^ 2 * ε / m ^ 2) := by
    clear real hl
    induction near with
    | nil => simp [lagrange]
    | @cons w y l z h _ ih =>
      have hy := hz y (by simp)
      have h1 := sum_bounds hq (e := fun i : Fin (n + 1) => (i : ℕ) - j - 1) (fun i => by omega) hy (h.trans hε1)
      have h2 := sum_bounds hs (e := fun i : Fin (n + 1) => (i : ℕ) - 1) (fun i => by omega) hy (h.trans hε1)
      have h3 := node_le hL hm hm1 h0 hε h1.1 (h1.2.trans (by gcongr)) (eval_derivative a y ▸ hd y (by simp))
        (h2.2.trans (by gcongr))
      have h4 := add_le_add h3 (ih (fun y hy => hz y (by simp [hy])) fun y hy => hd y (by simp [hy]))
      refine .trans (le_of_eq ?_) (((norm_add_le _ _).trans h4).trans_eq (by push_cast [List.length_cons]; ring))
      congr 1
      simp [lagrange, quotient, slope, apply_ite QI.toC, f, eval_derivative, coeff_divByMonic, -derivative_map]
      ring
  rw [← Complex.conj_eq_iff_im, Complex.conj_eq_iff_re] at real
  rw [← real, ← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, lagrangeApprox, ← QI.toC_re,
    ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (key.trans ?_)
  calc _ ≤ n * (4 * lip n B A ^ 2 * ε / m ^ 2) := by gcongr
    _ = _ := by ring

/-! ## The characteristic polynomial by interpolation -/

open Matrix

/-- The coefficients of the characteristic polynomial, from its values at `0, …, n`. -/
@[expose] noncomputable def charCoeff (A : Matrix (Fin n) (Fin n) ℚ) : Fin (n + 1) → ℚ :=
  (of fun t j : Fin (n + 1) => ((t : ℕ) : ℚ) ^ (j : ℕ))⁻¹ *ᵥ fun t =>
    (((t : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - A).det

theorem charCoeff_eq (A : Matrix (Fin n) (Fin n) ℚ) (i) : charCoeff A i = A.charpoly.coeff i := by
  have u : IsUnit (vandermonde fun t : Fin (n + 1) => ((t : ℕ) : ℚ)).det :=
    (det_vandermonde_ne_zero_iff.2 fun a b h => Fin.ext (by exact_mod_cast h)).isUnit
  have : (fun t : Fin (n + 1) => (((t : ℕ) : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) - A).det) =
      (vandermonde fun t : Fin (n + 1) => ((t : ℕ) : ℚ)) *ᵥ fun j => A.charpoly.coeff j := by
    ext t
    rw [smul_one_eq_diagonal, ← scalar_apply, ← eval_charpoly, eval_eq_sum_range' (n := n + 1) (by simp), sum_range]
    simp [mulVec, dotProduct, mul_comm]
  rw [charCoeff, this, mulVec_mulVec]
  erw [nonsing_inv_mul _ u]
  simp

end QL.Roots
