/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Operator
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import QL.Ket.State.Basic
public import QL.Tactic.Small
import Crypto.Util.Sqrt

/-! # Rotations of one qubit, and two words in H and T that rotate about orthogonal axes

Every element of `SU(2)` is a product of three rotations about two orthogonal axes (Euler angles). The word
`T H T³ H T` and its conjugate by `H T⁴` are, up to a phase, rotations by one angle about such axes. -/

public section

namespace QL.OneQubit

open Matrix Real Complex
open scoped Matrix.Norms.L2Operator

/-- Operators on one qubit. -/
abbrev Op : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- `-i (x X + z Z)`, the generator of the rotations about the axis `(x, 0, z)`. -/
@[expose] def axis (x z : ℝ) : Op := !![-I * z, -I * x; -I * x, I * z]

/-- `exp (t N)` for `N² = -1`. -/
@[expose] noncomputable def turn (N : Op) (t : ℝ) : Op := (Real.cos t : ℂ) • 1 + (Real.sin t : ℂ) • N

variable {N : Op} {x z : ℝ}

/-- Operators on one qubit are compared entry by entry. -/
private theorem ext_entries {A B : Op} (h₀₀ : A 0 0 = B 0 0) (h₀₁ : A 0 1 = B 0 1) (h₁₀ : A 1 0 = B 1 0)
    (h₁₁ : A 1 1 = B 1 1) : A = B := by
  rw [eta_fin_two A, eta_fin_two B, h₀₀, h₀₁, h₁₀, h₁₁]

theorem axis_mul_self (h : x ^ 2 + z ^ 2 = 1) : axis x z * axis x z = -1 := by
  have unit : (x : ℂ) ^ 2 + z ^ 2 = 1 := mod_cast h
  apply ext_entries <;> simp [axis, mul_apply, Fin.sum_univ_two] <;> grind [I_mul_I]

theorem conjTranspose_axis (x z : ℝ) : (axis x z)ᴴ = -axis x z := by
  apply ext_entries <;> simp [axis]

@[simp] theorem turn_zero (N : Op) : turn N 0 = 1 := by simp [turn]

theorem turn_add (hN : N * N = -1) (s t : ℝ) : turn N (s + t) = turn N s * turn N t := by
  simp only [turn, Real.cos_add, Real.sin_add, add_mul, mul_add, smul_mul_smul_comm, hN, one_mul, mul_one]
  push_cast
  module

theorem turn_pow (hN : N * N = -1) (t : ℝ) (k : ℕ) : turn N t ^ k = turn N (k * t) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, ← turn_add hN, Nat.cast_succ, add_one_mul]

theorem turn_add_int_mul_pi (N : Op) (t : ℝ) (n : ℤ) : turn N (t + n * π) = ((-1 : ℂ) ^ n) • turn N t := by
  simp [turn, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi, smul_smul]

theorem turn_mem_unitary (hN : N * N = -1) (skew : Nᴴ = -N) (t : ℝ) : turn N t ∈ unitary Op := by
  have adj : star (turn N t) = turn N (-t) := by
    simp [turn, star_eq_conjTranspose, skew, -ofReal_cos, -ofReal_sin]
  rw [Unitary.mem_iff, adj, ← turn_add hN, ← turn_add hN]
  simp

/-- The distance of two rotations about one axis is at most the difference of their angles. -/
theorem norm_turn_sub_le (hN : N * N = -1) (skew : Nᴴ = -N) (s t : ℝ) : ‖turn N s - turn N t‖ ≤ |s - t| := by
  set u := (s - t) / 2
  have factor : turn N s - turn N t = (2 * Real.sin u : ℝ) • turn N (t + u + π / 2) := by
    have cos_sub : Real.cos s - Real.cos t = 2 * Real.sin u * Real.cos (t + u + π / 2) := by
      rw [Real.cos_sub_cos, Real.cos_add_pi_div_two, show t + u = (s + t) / 2 by ring]
      ring
    have sin_sub : Real.sin s - Real.sin t = 2 * Real.sin u * Real.sin (t + u + π / 2) := by
      rw [Real.sin_sub_sin, Real.sin_add_pi_div_two, show t + u = (s + t) / 2 by ring]
    rw [turn, turn, add_sub_add_comm, ← sub_smul, ← sub_smul, ← ofReal_sub, ← ofReal_sub, cos_sub, sin_sub, turn]
    simp only [smul_add, ← coe_smul, smul_smul, ofReal_mul]
  calc ‖turn N s - turn N t‖ = 2 * |Real.sin u| := by
        rw [factor, norm_smul, CStarRing.norm_of_mem_unitary (turn_mem_unitary hN skew _), mul_one, norm_eq_abs,
          abs_mul, abs_two]
    _ ≤ 2 * |u| := mul_le_mul_of_nonneg_left abs_sin_le_abs zero_le_two
    _ = |s - t| := by rw [abs_div, abs_two]; ring

theorem conj_turn {G G' : Op} (h : G * G' = 1) (N : Op) (t : ℝ) : G * turn N t * G' = turn (G * N * G') t := by
  simp [turn, mul_add, add_mul, h]

/-! ## Euler angles -/

/-- The entries of an element of `SU(2)`. -/
theorem exists_entries {U : Op} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ u v : ℂ, ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 ∧ U = !![u, v; -star v, star u] := by
  obtain ⟨unitary, det⟩ := mem_specialUnitaryGroup_iff.1 hU
  have adj : Uᴴ = adjugate U := by
    rw [← mul_one Uᴴ, ← one_smul ℂ (1 : Op), ← det, ← mul_adjugate, ← mul_assoc, ← star_eq_conjTranspose, unitary.1,
      one_mul]
  have lower_left : U 1 0 = -star (U 0 1) := by
    simpa [adjugate_fin_two, neg_eq_iff_eq_neg] using (congrFun₂ adj 1 0).symm
  have lower_right : U 1 1 = star (U 0 0) := by simpa [adjugate_fin_two] using (congrFun₂ adj 0 0).symm
  refine ⟨U 0 0, U 0 1, ?_, by rw [← lower_left, ← lower_right, ← eta_fin_two]⟩
  rw [det_fin_two, lower_left, lower_right, mul_neg, sub_neg_eq_add, star_def, mul_conj', mul_conj'] at det
  exact_mod_cast det

/-- A unit vector of `ℝ⁴` in polar coordinates of the first two and of the last two coordinates. -/
private theorem exists_polar {a b c d : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    ∃ β u v, a = Real.cos β * Real.cos u ∧ b = Real.cos β * Real.sin u ∧
      c = Real.sin β * Real.cos v ∧ d = Real.sin β * Real.sin v := by
  let p : ℂ := ⟨a, b⟩
  let q : ℂ := ⟨c, d⟩
  let r : ℂ := ⟨‖p‖, ‖q‖⟩
  have unit : ‖r‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_mk, ← sq, ← sq, Complex.sq_norm,
      Complex.sq_norm, normSq_mk, normSq_mk]
    linarith
  have cos : Real.cos r.arg = ‖p‖ := by simpa [unit] using norm_mul_cos_arg r
  have sin : Real.sin r.arg = ‖q‖ := by simpa [unit] using norm_mul_sin_arg r
  refine ⟨r.arg, p.arg, q.arg, ?_⟩
  simp [cos, sin, norm_mul_cos_arg, norm_mul_sin_arg, p, q]

/-- The product of three rotations about two axes that anticommute. -/
private theorem turn_mul_turn_mul_turn {M : Op} (hN : N * N = -1) (anti : M * N = -(N * M)) (α β γ : ℝ) :
    turn N α * turn M β * turn N γ =
      (Real.cos β : ℂ) • turn N (α + γ) + (Real.sin β : ℂ) • (turn N (α - γ) * M) := by
  have pass : M * turn N γ = turn N (-γ) * M := by simp [turn, mul_add, add_mul, anti]
  rw [turn_add hN, sub_eq_add_neg, turn_add hN, mul_assoc _ _ M, ← pass, turn.eq_1 M]
  simp [mul_add, add_mul, mul_assoc]

/-- Every element of `SU(2)` is a product of three rotations about two orthogonal axes. -/
theorem exists_euler (h : x ^ 2 + z ^ 2 = 1) {U : Op} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) :
    ∃ α β γ, U = turn (axis x z) α * turn (axis z (-x)) β * turn (axis x z) γ := by
  obtain ⟨u, v, unit, rfl⟩ := exists_entries hU
  have anti : axis z (-x) * axis x z = -(axis x z * axis z (-x)) := by
    apply ext_entries <;> simp [axis, mul_apply, Fin.sum_univ_two, mul_comm, mul_left_comm]
  have coordinates : !![u, v; -star v, star u] = (u.re : ℂ) • 1 + ((-u.im * z - v.im * x : ℝ) : ℂ) • axis x z +
      (((u.im * x - v.im * z : ℝ) : ℂ) • 1 + ((-v.re : ℝ) : ℂ) • axis x z) * axis z (-x) := by
    apply ext_entries <;> apply Complex.ext <;> simp [axis, mul_apply, Fin.sum_univ_two] <;> grind
  have sphere : u.re ^ 2 + (-u.im * z - v.im * x) ^ 2 + (u.im * x - v.im * z) ^ 2 + (-v.re) ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at unit
    linear_combination unit + (u.im ^ 2 + v.im ^ 2) * h
  obtain ⟨β, s, t, ha, hb, hc, hd⟩ := exists_polar sphere
  refine ⟨(s + t) / 2, β, (s - t) / 2, ?_⟩
  rw [turn_mul_turn_mul_turn (axis_mul_self h) anti, show (s + t) / 2 + (s - t) / 2 = s by ring,
    show (s + t) / 2 - (s - t) / 2 = t by ring, coordinates, ha, hb, hc, hd]
  simp only [turn, smul_add, smul_smul, add_mul, smul_mul_assoc, ofReal_mul]

/-! ## The words -/

/-- The Hadamard gate. -/
@[expose] noncomputable def had : Op := (√2 : ℂ)⁻¹ • !![1, 1; 1, -1]

/-- The T gate. -/
@[expose] noncomputable def tee : Op := !![1, 0; 0, Crypto.Lang.ω₈]

/-- Half the angle of the rotation `T H T³ H T`. -/
@[expose] noncomputable def angle : ℝ := arccos (Real.sin (π / 8) / √2)

/-- The first coordinate of the axis of the rotation `T H T³ H T`. -/
@[expose] noncomputable def axisX : ℝ := Real.cos (π / 8) / Real.sin angle

/-- The third coordinate of the axis of the rotation `T H T³ H T`. -/
@[expose] noncomputable def axisZ : ℝ := Real.sin (π / 8) / √2 / Real.sin angle

theorem had_mul_had : had * had = 1 := by
  apply ext_entries <;> simp [had, mul_apply, Fin.sum_univ_two, Crypto.inv_sqrt_two_mul_self] <;> norm_num

theorem tee_pow_four : tee ^ 4 = !![1, 0; 0, -1] := by
  have diag : tee = diagonal ![1, Crypto.Lang.ω₈] := by
    apply ext_entries <;> simp [tee]
  rw [diag, diagonal_pow]
  apply ext_entries <;> simp

theorem cos_angle : Real.cos angle = Real.sin (π / 8) / √2 := by
  have le : |Real.sin (π / 8) / √2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2)]
    exact div_le_one_of_le₀ ((abs_sin_le_one _).trans one_lt_sqrt_two.le) (by positivity)
  exact cos_arccos (abs_le.1 le).1 (abs_le.1 le).2

theorem cos_two_mul_angle : Real.cos (2 * angle) = -(2 + √2) / 4 := by
  rw [Real.cos_two_mul, cos_angle, div_pow, Real.sq_sqrt zero_le_two, Real.sin_sq, Real.cos_sq,
    show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
  ring

theorem sin_angle_ne_zero : Real.sin angle ≠ 0 := fun h => by
  have := cos_two_mul_angle
  rw [Real.cos_two_mul, Real.cos_sq', h] at this
  linarith [Real.sqrt_nonneg 2]

theorem axisX_sq_add_axisZ_sq : axisX ^ 2 + axisZ ^ 2 = 1 := by
  rw [axisX, axisZ, ← cos_angle, div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ sin_angle_ne_zero),
    Real.sin_sq angle, cos_angle, div_pow, Real.sq_sqrt zero_le_two, Real.cos_sq']
  ring

/-- The word `T H T³ H T` is a rotation up to a phase. -/
theorem word_eq_turn : tee * had * tee ^ 3 * had * tee = exp (5 * π / 8 * I) • turn (axis axisX axisZ) angle := by
  set c := Real.cos (π / 8)
  set s := Real.sin (π / 8)
  have unit : (c : ℂ) ^ 2 + s ^ 2 = 1 := mod_cast Real.cos_sq_add_sin_sq _
  have root : exp ((π / 8 : ℝ) * I) = c + s * I := by rw [exp_mul_I, ofReal_cos, ofReal_sin]
  have phase : exp (5 * π / 8 * I) = (c + s * I) ^ 5 := by
    rw [← root, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have inv_root : (√2 : ℝ)⁻¹ = √2 / 2 := by rw [inv_eq_one_div, div_eq_div_iff (by positivity) two_ne_zero]; simp
  have cos_quarter : (√2 : ℂ)⁻¹ = c ^ 2 - s ^ 2 := by
    norm_cast
    rw [inv_root, ← Real.cos_pi_div_four, ← Real.cos_two_mul', show 2 * (π / 8) = π / 4 by ring]
  have sin_quarter : (√2 : ℂ)⁻¹ = 2 * s * c := by
    norm_cast
    rw [inv_root, ← Real.sin_pi_div_four, ← Real.sin_two_mul, show 2 * (π / 8) = π / 4 by ring]
  have omega : Crypto.Lang.ω₈ = (√2 : ℂ)⁻¹ * (1 + I) := by
    rw [← ofReal_inv, inv_root]
    apply Complex.ext <;> simp [Crypto.Lang.ω₈]
  have sine : (Real.sin angle : ℂ) ≠ 0 := mod_cast sin_angle_ne_zero
  have scaled : (Real.sin angle : ℂ) • axis axisX axisZ = axis c (s / √2) := by
    apply ext_entries <;> simp [axis, axisX, axisZ, c, s, -ofReal_sin, -ofReal_cos] <;> field_simp
  rw [turn, scaled, cos_angle, phase]
  apply ext_entries <;>
    simp [tee, had, axis, pow_succ, mul_apply, Fin.sum_univ_two, omega, div_eq_mul_inv, -ofReal_sin, -ofReal_cos] <;>
    grind [I_mul_I]

/-- Conjugation by `H T⁴` turns the axis by a right angle. -/
theorem conj_axis (x z : ℝ) : had * tee ^ 4 * axis x z * (tee ^ 4 * had) = axis z (-x) := by
  apply ext_entries <;> simp [tee_pow_four, had, axis, mul_apply, Fin.sum_univ_two] <;>
    grind [Crypto.inv_sqrt_two_mul_self]

theorem conj_mul_inv : had * tee ^ 4 * (tee ^ 4 * had) = 1 := by
  have square : tee ^ 4 * tee ^ 4 = 1 := by
    rw [tee_pow_four]
    apply ext_entries <;> simp [mul_apply, Fin.sum_univ_two]
  rw [mul_assoc, ← mul_assoc _ _ had, square, one_mul, had_mul_had]

end QL.OneQubit
