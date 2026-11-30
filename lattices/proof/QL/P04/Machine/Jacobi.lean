/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.CoarseDichotomy
import QL.Algo.Lattice.Rat.Chol
public import QL.Data.Matrix.Definite
public import QL.P04.Prelim.Basic

/-! # Paper 4, Appendix A.1: Jacobi's method -/

public section

namespace QL.P04

open Matrix Real
open scoped Matrix.Norms.L2Operator

/-! ## Appendix A.1: Jacobi rotations -/

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The inequality `‖S - S'‖² ≤ ‖S² - S'²‖` of Appendix A.1 (`norm_sub_sq_le`), for errors that are measured in the
Frobenius norm. -/
theorem frob_sub_sq_le {S T : Matrix ι ι ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) :
    frob (S - T) ^ 2 ≤ Fintype.card ι * frob (S * S - T * T) :=
  (frob_sq_le _).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_sq_le hS hT).trans (l2_opNorm_le_frob _)) (Nat.cast_nonneg _))

/-! ### Jacobi rotations -/

/-- The off-diagonal part. -/
@[expose] def off {R : Type} [AddGroup R] (M : Matrix ι ι R) : Matrix ι ι R := M - diagonal M.diag

theorem frob_off_sq (M : Matrix ι ι ℝ) : frob (off M) ^ 2 = frob M ^ 2 - ∑ i, M i i ^ 2 := by
  rw [frob_sq, frob_sq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    add_sub_cancel_right]
  rw [show off M i i = 0 by simp [off], zero_pow two_ne_zero, add_zero]
  exact Finset.sum_congr rfl fun j hj => by simp [off, diagonal_apply_ne' _ (Finset.ne_of_mem_erase hj)]

theorem frob_off_le (M : Matrix ι ι ℝ) : frob (off M) ≤ frob M :=
  le_of_sq_le_sq (by rw [frob_off_sq]; exact sub_le_self _ (by positivity)) (norm_nonneg _)

theorem frob_off_le_add (M M' : Matrix ι ι ℝ) : frob (off M) ≤ frob (off M') + frob (M - M') := by
  rw [show off M = off M' + off (M - M') by simp only [off, diag_sub]; ext i j; simp [diagonal_apply]; grind]
  exact (frob_add_le ..).trans (add_le_add_right (frob_off_le _) _)

section Rot
variable {p q : ι} {c s : ℝ}

private theorem rot_entry (M : Matrix ι ι ℝ) (i j : ι) : ((rot p q c s)ᵀ * M * rot p q c s) i j =
    (if i = q then Pi.single p s + Pi.single q c else if i = p then Pi.single p c - Pi.single q s
      else Pi.single i 1) ⬝ᵥ M *ᵥ
    (if j = q then Pi.single p s + Pi.single q c else if j = p then Pi.single p c - Pi.single q s
      else Pi.single j 1) := by
  have col (j) : (rot p q c s).col j =
      if j = q then Pi.single p s + Pi.single q c else if j = p then Pi.single p c - Pi.single q s
        else Pi.single j 1 := by
    ext i
    simp only [rot, col_apply, updateCol_apply, one_apply, ite_apply, Pi.single_apply]
  rw [← col, ← col, Matrix.mul_assoc]
  rfl

theorem rot_orth (hpq : p ≠ q) (h : c ^ 2 + s ^ 2 = 1) : (rot p q c s)ᵀ * rot p q c s = 1 := by
  ext i j
  rw [← Matrix.mul_one (rot p q c s)ᵀ, rot_entry]
  by_cases a : i = q <;> by_cases b : i = p <;> by_cases a' : j = q <;> by_cases b' : j = p <;>
    simp_all [one_apply, eq_comm] <;> linarith

/-- The rotation that annihilates the entry `(p, q)`. -/
private theorem frob_off_rot (hpq : p ≠ q) {M : Matrix ι ι ℝ} (hM : M.IsSymm) (h : c ^ 2 + s ^ 2 = 1)
    (h0 : c * s * (M p p - M q q) + (c ^ 2 - s ^ 2) * M p q = 0) :
    frob (off ((rot p q c s)ᵀ * M * rot p q c s)) ^ 2 = frob (off M) ^ 2 - 2 * M p q ^ 2 := by
  have hO : (rot p q c s)ᵀᵀ * (rot p q c s)ᵀ = 1 := mul_eq_one_comm.1 (rot_orth hpq h)
  rw [frob_off_sq, frob_off_sq, ← frob_conj hO M, transpose_transpose, sub_sub, sub_right_inj, ← sub_eq_iff_eq_add',
    ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ {p, q}) fun i _ hi => by
      rw [rot_entry]; simp_all, Finset.sum_pair hpq, rot_entry, rot_entry]
  simp only [hpq, ite_true, ite_false, mulVec_add, mulVec_sub, mulVec_single, add_dotProduct, sub_dotProduct,
    single_dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, col_apply, op_smul_eq_mul, hM.apply p q]
  linear_combination (c ^ 2 + s ^ 2 + 1) * (M p p ^ 2 + M q q ^ 2 + 2 * M p q ^ 2) * h -
    2 * (c * s * (M p p - M q q) + (c ^ 2 - s ^ 2) * M p q) * h0

/-- P04, Appendix A.1: the Jacobi rotation that annihilates an off-diagonal entry of largest absolute value multiplies
the sum of the squares of the off-diagonal entries by at most `1 - 2 / (r (r - 1))`. -/
theorem frob_off_rot_le (hpq : p ≠ q) {M : Matrix ι ι ℝ} (hM : M.IsSymm) (largest : ∀ i j, i ≠ j → |M i j| ≤ |M p q|)
    (orth : c ^ 2 + s ^ 2 = 1) (annihilates : c * s * (M p p - M q q) + (c ^ 2 - s ^ 2) * M p q = 0) :
    frob (off ((rot p q c s)ᵀ * M * rot p q c s)) ^ 2 ≤
      (1 - 2 / (Fintype.card ι * (Fintype.card ι - 1))) * frob (off M) ^ 2 := by
  have hr : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.one_lt_card_iff.2 ⟨p, q, hpq⟩
  have sum_le : frob (off M) ^ 2 ≤ Fintype.card ι * (Fintype.card ι - 1) * M p q ^ 2 := by
    rw [frob_sq, mul_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_
    rw [← Finset.sum_erase _ (a := i) (by simp [off])]
    refine (Finset.sum_le_card_nsmul _ _ (M p q ^ 2) fun j hj => ?_).trans_eq ?_
    · simpa [off, diagonal_apply_ne' _ (Finset.ne_of_mem_erase hj), sq_le_sq] using
        largest i j (Finset.ne_of_mem_erase hj).symm
    · rw [Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul, Finset.card_univ,
        Nat.cast_pred (Fintype.card_pos_iff.2 ⟨i⟩)]
  rw [frob_off_rot hpq hM orth annihilates, sub_mul, one_mul, sub_le_sub_iff_left, div_mul_eq_mul_div,
    div_le_iff₀ (by nlinarith)]
  linarith

end Rot

end

/-! ## Common denominators -/

/-- `D` is a common denominator of the entries. -/
@[expose] def MDen {ι κ : Type} (D : ℕ) (A : Matrix ι κ ℚ) : Prop := ∀ i j, Den D (A i j)

namespace MDen

variable {ι κ ρ σ : Type} {D D' : ℕ} {A A' : Matrix ι κ ℚ} {x : ℚ}

theorem zero : MDen D (0 : Matrix ι κ ℚ) := fun _ _ => .zero
theorem int (T : Matrix ι κ ℤ) : MDen 1 (T.map (↑)) := fun _ _ => .intCast _
theorem add (h : MDen D A) (h' : MDen D A') : MDen D (A + A') := fun i j => (h i j).add (h' i j)
theorem mul [Fintype κ] {A' : Matrix κ ρ ℚ} (h : MDen D A) (h' : MDen D' A') : MDen (D * D') (A * A') :=
  fun i j => .sum fun l _ => (h i l).mul (h' l j)
theorem smul (h : Den D x) (h' : MDen D' A) : MDen (D * D') (x • A) := fun i j => h.mul (h' i j)
theorem transpose (h : MDen D A) : MDen D Aᵀ := fun i j => h j i
theorem of_dvd (h : MDen D A) (e : D ∣ D') : MDen D' A := fun i j => (h i j).of_dvd e
theorem congr (h : MDen D A) (e : D = D') : MDen D' A := e ▸ h
theorem den_le {ν : ℕ} (h : MDen (2 ^ ν) A) (i j) : (A i j).den ≤ 2 ^ ν := (h i j).den_le (by positivity)
theorem diagonal [DecidableEq ι] {d : ι → ℚ} (h : ∀ i, Den D (d i)) : MDen D (diagonal d) := fun i j => by
  rw [diagonal_apply]
  split
  exacts [h i, .zero]
theorem one [DecidableEq ι] : MDen D (1 : Matrix ι ι ℚ) := diagonal fun _ => .one
theorem blocks {C : Matrix ι σ ℚ} {C' : Matrix ρ κ ℚ} {E : Matrix ρ σ ℚ} (h : MDen D A) (h₁ : MDen D C) (h₂ : MDen D C')
    (h₃ : MDen D E) : MDen D (fromBlocks A C C' E)
  | .inl a, .inl b => h a b
  | .inl a, .inr b => h₁ a b
  | .inr a, .inl b => h₂ a b
  | .inr a, .inr b => h₃ a b
theorem cols {C : Matrix ι σ ℚ} (h : MDen D A) (h₁ : MDen D C) : MDen D (fromCols A C)
  | a, .inl b => h a b
  | a, .inr b => h₁ a b
theorem vecMulVec {u : ι → ℚ} {v : κ → ℚ} (h : ∀ i, Den D (u i)) (h' : ∀ j, Den D' (v j)) :
    MDen (D * D') (vecMulVec u v) :=
  fun i j => (h i).mul (h' j)

end MDen

/-! ## Appendix A.1: Jacobi's method with rounding -/

variable {ι κ : Type}

theorem onGrid_roundMat (ν : ℕ) (A : Matrix ι κ ℚ) : MDen (2 ^ ν) (roundMat ν A) := fun _ _ => .grid ⟨_, rfl⟩

variable [DecidableEq ι]

private theorem sign_spec {x σ : ℚ} (h : σ = if x < 0 then -1 else 1) : |(σ : ℝ)| = 1 ∧ σ * |(x : ℝ)| = x := by
  norm_cast
  split_ifs at h with c
  exacts [by simp [h, abs_of_neg c], by simp [h, not_lt.1 c]]

/-- The exact rotation, with `u = cos 2φ`; `σ` and `τ` are the signs of `d` and `a`. -/
private theorem exact_angle {d a σ τ u : ℝ} (hσ : σ * |d| = d) (hτ : τ * |a| = a)
    (hu : u = σ * √(d ^ 2 / (d ^ 2 + (2 * a) ^ 2))) (le : |u| ≤ 1) :
    √((1 + u) / 2) * (τ * √((1 - u) / 2)) * -d + u * a = 0 := by
  rcases eq_or_lt_of_le (show 0 ≤ d ^ 2 + (2 * a) ^ 2 by positivity) with h | h
  · obtain rfl : d = 0 := by nlinarith
    obtain rfl : a = 0 := by nlinarith
    simp
  rw [sqrt_div (sq_nonneg d), sqrt_sq_eq_abs, ← mul_div_assoc, hσ] at hu
  have product : √((1 + u) / 2) * √((1 - u) / 2) = |a| / √(d ^ 2 + (2 * a) ^ 2) := by
    rw [← sqrt_mul (by linarith [(abs_le.1 le).1]),
      sqrt_eq_iff_mul_self_eq (by nlinarith [abs_le.1 le]) (by positivity), hu]
    have := sq_sqrt h.le
    generalize √(d ^ 2 + (2 * a) ^ 2) = r, sqrt_pos.2 h = r_pos at *
    field_simp
    nlinarith [sq_abs a]
  rw [mul_left_comm, product, ← mul_div_assoc, hτ, hu]
  ring

private theorem re_rot (p q : ι) (c s : ℚ) : re (rot p q c s) = rot p q (c : ℝ) s := by
  ext i j
  simp only [rot, re_apply, updateCol_apply, one_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp

private theorem abs_rot_sub {p q : ι} (hpq : p ≠ q) {c s c' s' e : ℝ} (hc : |c - c'| ≤ e) (hs : |s - s'| ≤ e)
    (i j : ι) :
    |(rot p q c s - rot p q c' s') i j| ≤ e := by
  have nonneg := (abs_nonneg _).trans hc
  have negated : |-s + s'| ≤ e := by rwa [← abs_neg, neg_add, neg_neg, ← sub_eq_add_neg]
  simp only [rot, Matrix.sub_apply, updateCol_apply, one_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- The rational rotation is close to the Jacobi rotation `R`. -/
theorem rotApx_spec [Fintype ι] (μ : ℕ) {M : Matrix ι ι ℚ} (hM : M.IsSymm) {p q : ι} (hpq : p ≠ q)
    (largest : ∀ i j, i ≠ j → |re M i j| ≤ |re M p q|) : ∃ R : Matrix ι ι ℝ, Rᵀ * R = 1 ∧
      frob (off (Rᵀ * re M * R)) ^ 2 ≤ (1 - 2 / (Fintype.card ι * (Fintype.card ι - 1))) * frob (off (re M)) ^ 2 ∧
      frob (re (rotApx μ M p q) - R) ≤ Fintype.card ι * (2 / 2 ^ μ) := by
  have below (ν) {x : ℚ} (x0 : (0 : ℝ) ≤ x) (x1 : (x : ℝ) ≤ 1) : |(sqrtBelow ν x : ℝ) - √x| ≤ 1 / 2 ^ ν := by
    grw [(abs_sqrtBelow_sub ν (mod_cast x0)).1, sqrt_le_one.2 x1]
  have near {x : ℚ} {y : ℝ} (x0 : (0 : ℝ) ≤ x) (x1 : (x : ℝ) ≤ 1) (h : |x - y| ≤ (1 / 2 ^ μ) ^ 2) :
      |(sqrtBelow μ x : ℝ) - √y| ≤ 2 / 2 ^ μ := by
    grw [abs_sub_le _ √x, below μ x0 x1, abs_sqrt_sub_le h (by positivity), ← add_div, one_add_one_eq_two]
  rw [rotApx, re_rot, cosTwo, Rat.cast_mul]
  obtain ⟨σ₁, σ₂⟩ := sign_spec (x := M q q - M p p) rfl
  obtain ⟨τ₁, τ₂⟩ := sign_spec (x := M p q) rfl
  set d := M q q - M p p with hd
  set σ : ℚ := if d < 0 then -1 else 1
  set τ : ℚ := if M p q < 0 then -1 else 1
  set w := d ^ 2 / (d ^ 2 + (2 * M p q) ^ 2) with hw
  have w0 : 0 ≤ w := by positivity
  have w1 : (w : ℝ) ≤ 1 := mod_cast div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  set u : ℝ := σ * √w with hu
  set c := σ * sqrtBelow (2 * μ) w with hc
  have u1 : |u| ≤ 1 := by grw [abs_mul, σ₁, one_mul, abs_of_nonneg (sqrt_nonneg _), sqrt_le_one.2 w1]
  have c1 : |(c : ℝ)| ≤ 1 := by
    grw [hc, Rat.cast_mul, abs_mul, σ₁, one_mul, abs_of_nonneg (Rat.cast_nonneg.2 (sqrtBelow_spec _ w0).1),
      (abs_sqrtBelow_sub _ w0).2, sqrt_le_one.2 w1]
  have close : |c - u| ≤ (1 / 2 ^ μ) ^ 2 := by
    grw [hc, Rat.cast_mul, ← mul_sub, abs_mul, σ₁, one_mul, below _ (mod_cast w0) w1, div_pow, one_pow, pow_mul']
  have angle := exact_angle σ₂ τ₂ (by rw [hu, hw]; push_cast; rfl) u1
  rw [abs_le] at u1 c1 close
  have cos := near (x := (1 + c) / 2) (y := (1 + u) / 2) (by num) (by num) (by rw [abs_le]; constructor <;> num)
  have sin := near (x := (1 - c) / 2) (y := (1 - u) / 2) (by num) (by num) (by rw [abs_le]; constructor <;> num)
  have s₁ := sq_sqrt (show 0 ≤ (1 + u) / 2 by linarith)
  have s₂ : (τ * √((1 - u) / 2)) ^ 2 = (1 - u) / 2 := by rw [mul_pow, sq_sqrt (by linarith), ← sq_abs, τ₁]; ring
  refine ⟨rot p q √((1 + u) / 2) (τ * √((1 - u) / 2)), rot_orth hpq (by linarith),
    frob_off_rot_le hpq (isSymm_re.2 hM) largest (by linarith) ?_,
    frob_le_card_mul (by positivity) (abs_rot_sub hpq cos ?_)⟩
  · rw [s₁, s₂, re_apply, re_apply, re_apply]
    rw [hd, Rat.cast_sub] at angle
    linear_combination angle
  · rwa [← mul_sub, abs_mul, τ₁, one_mul]

variable {Γ : Ctx} {ι κ : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [∀ i, Enumeration (κ i)]
  [∀ i, Enc (κ i)] [∀ i, Enc.Injective (κ i)]

derive_poly roundMat
derive_poly unary normExp
private derive_poly cosTwo
private derive_poly rot given (R := ℚ), (enum : PolyEnum Γ ι)

omit [∀ i, Fintype (ι i)] in
@[poly] theorem poly_rotApx {μ : Γ.ι → ℕ} {M : ∀ i, Matrix (ι i) (ι i) ℚ} {p q : ∀ i, ι i} (hμ : PolyU Γ μ)
    (hM : Poly Γ M) (hp : Poly Γ p) (hq : Poly Γ q) : Poly Γ fun i => rotApx (μ i) (M i) (p i) (q i) := by
  let u i := cosTwo (μ i) (M i (q i) (q i) - M i (p i) (p i)) (2 * M i (p i) (q i))
  have enum := hM.enum_of_matrix
  have double : Poly Γ u := by poly [u]
  have cos : Poly Γ fun i => sqrtBelow (μ i) ((1 + u i) / 2) := by poly
  have sin : Poly Γ fun i => (if M i (p i) (q i) < 0 then -1 else 1) * sqrtBelow (μ i) ((1 - u i) / 2) := by poly
  exact rot.poly hp hq cos sin enum

derive_poly pivot

end QL.P04
