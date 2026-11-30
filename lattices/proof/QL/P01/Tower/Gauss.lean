/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Plane
public import QL.Tactic.Small

/-! # Gauss reduction: inequalities for binary forms

The form a z₁² + 2 b z₁ z₂ + c z₂² has the Gram matrix of a basis of a lattice of rank two. These are the inequalities
behind the case N = 1 of Construction 23.4, of Proposition 23.5 and of Step 1 of the proof of Lemma 23.6. -/

namespace QL.Tower

open scoped Matrix

variable {K : Type*} [Field K] {G : Matrix (Fin 2) (Fin 2) K} {p : Pair}

/-- The two vectors form a basis of ℤ². -/
@[expose] public def Pair.IsBasis (b : Pair) : Prop := IsUnit (b.1 0 * b.2 1 - b.1 1 * b.2 0)

public theorem Pair.IsBasis.fst_ne_zero (h : p.IsBasis) : p.1 ≠ 0 := fun e => by simp [Pair.IsBasis, e] at h

public theorem val_comm (hs : G.IsSymm) (x y : Fin 2 → ℤ) : val G x y = val G y x := by
  simp only [val, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs.apply 0 1]; ring

theorem val_sub_right (x y : Fin 2 → ℤ) (n : ℤ) : val G x (y - n • x) = val G x y - n * val G x x := by
  simp only [val, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  push_cast; ring

public theorem val_sub_sub (hs : G.IsSymm) (x y : Fin 2 → ℤ) (n : ℤ) :
    val G (y - n • x) (y - n • x) = val G y y - 2 * n * val G x y + n ^ 2 * val G x x := by
  simp only [val, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs.apply 0 1]
  push_cast; ring

/-- The form in the coordinates of a basis of ℤ². -/
public theorem Pair.IsBasis.form_eq [CharZero K] (h : p.IsBasis) (hs : G.IsSymm) (z : Fin 2 → K) : z ⬝ᵥ G *ᵥ z =
    val G p.1 p.1 * (p.2 1 * z 0 - p.2 0 * z 1) ^ 2 +
      2 * val G p.1 p.2 * (p.2 1 * z 0 - p.2 0 * z 1) * (p.1 0 * z 1 - p.1 1 * z 0) +
      val G p.2 p.2 * (p.1 0 * z 1 - p.1 1 * z 0) ^ 2 := by
  have hd : ((p.1 0 : K) * p.2 1 - p.1 1 * p.2 0) ^ 2 = 1 := mod_cast Int.isUnit_sq h
  simp only [val, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hs.apply 0 1]
  linear_combination (-(z 0 * (G 0 0 * z 0 + G 0 1 * z 1) + z 1 * (G 0 1 * z 0 + G 1 1 * z 1))) * hd

variable [LinearOrder K]

/-- The Gram matrix with the entries a, b, b, c is reduced in the sense of Gauss: 2|b| ≤ a ≤ c. -/
@[expose] public def GaussReduced (a b c : K) : Prop := 2 * |b| ≤ a ∧ a ≤ c

variable [IsStrictOrderedRing K] {a b c : K}

/-- A reduced form is at least a/2 times the sum of the squares of the coordinates. -/
public theorem GaussReduced.half_mul_le (h : GaussReduced a b c) (x y : K) :
    a / 2 * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have ha : 0 ≤ a := by linarith [h.1, abs_nonneg b]
  calc a / 2 * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 - a * |x * y| + a * y ^ 2 := by
        rw [abs_mul, ← sq_abs x, ← sq_abs y]; linarith [mul_nonneg ha (sq_nonneg (|x| - |y|))]
    _ ≤ _ := by
        have h₁ := neg_abs_le (b * (x * y))
        rw [abs_mul b] at h₁
        linarith [mul_le_mul_of_nonneg_right h.1 (abs_nonneg (x * y)), mul_le_mul_of_nonneg_right h.2 (sq_nonneg y)]

/-- A reduced form is at least c at the integer points with y ≠ 0. -/
theorem GaussReduced.le_form (h : GaussReduced a b c) (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    c ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have h₁ : 1 + |x| * |y| ≤ |x| ^ 2 + |y| ^ 2 := by nlinarith [abs_pos.2 hy, abs_nonneg x, sq_nonneg (|x| - |y|)]
  have h₂ : (1 : K) ≤ y ^ 2 := mod_cast (one_le_sq_iff_one_le_abs y).2 (Int.one_le_abs hy)
  have h₃ : (1 : K) + |(x : K) * y| ≤ x ^ 2 + y ^ 2 := by rw [sq_abs, sq_abs, ← abs_mul] at h₁; exact_mod_cast h₁
  have h₄ := neg_abs_le (b * (x * y))
  rw [abs_mul b] at h₄
  nlinarith [h.1, h.2, abs_nonneg b, abs_nonneg (x * y : K)]

/-- If the entries of 4 s times a reduced form with s a ≥ 1 are changed by at most 1/2, the result lies between 2 s and
6 s times the form. -/
public theorem GaussReduced.rounded (h : GaussReduced a b c) {s a' b' c' : K} (hs : 0 < s) (hsa : 1 ≤ s * a)
    (ha : |a' - 4 * s * a| ≤ 1 / 2) (hb : |b' - 4 * s * b| ≤ 1 / 2) (hc : |c' - 4 * s * c| ≤ 1 / 2) (x y : K) :
    2 * s * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) ≤ a' * x ^ 2 + 2 * b' * x * y + c' * y ^ 2 ∧
      a' * x ^ 2 + 2 * b' * x * y + c' * y ^ 2 ≤ 6 * s * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
  have sq_le_form : x ^ 2 + y ^ 2 ≤ 2 * s * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left (h.half_mul_le x y) hs.le,
      mul_le_mul_of_nonneg_right hsa (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  have change_le : |(a' - 4 * s * a) * x ^ 2 + 2 * ((b' - 4 * s * b) * (x * y)) + (c' - 4 * s * c) * y ^ 2| ≤
      1 / 2 * (|x| + |y|) ^ 2 := by
    refine (abs_add_three ..).trans ?_
    simp only [abs_mul, abs_pow, abs_two]
    linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg |x|), mul_le_mul_of_nonneg_right hc (sq_nonneg |y|),
      mul_le_mul_of_nonneg_right hb (mul_nonneg (abs_nonneg x) (abs_nonneg y))]
  have half_sq_le : 1 / 2 * (|x| + |y|) ^ 2 ≤ x ^ 2 + y ^ 2 := by
    rw [← sq_abs x, ← sq_abs y]; linarith [sq_nonneg (|x| - |y|)]
  obtain ⟨lower, upper⟩ := abs_le.1 (change_le.trans (half_sq_le.trans sq_le_form))
  constructor <;> linarith

/-- Proof of Lemma 23.6, Step 1. An exchange replaces x by x' with x/3 < x' < x, and y = |b| ≤ x/2 is the absolute value
of the form at the two vectors. As y < 3x'/2, the next multiple is 0 or ± b₁, and after its subtraction the value at
b₂ is x or x - 2y + x'. -/
theorem next_multiple {x x' : K} (hb : 2 * |b| ≤ x) (h3 : x < 3 * x') {n : ℤ} (hn : 2 * |b - n * x'| ≤ x') :
    (n = 0 ∧ x - 2 * n * b + n ^ 2 * x' = x) ∨ ((n = 1 ∨ n = -1) ∧ x - 2 * n * b + n ^ 2 * x' = x - 2 * |b| + x') := by
  have hy : |b| < 3 / 2 * x' := by linarith
  have h0 : 0 < x' := by linarith [abs_nonneg b]
  obtain ⟨l, u⟩ := abs_le.1 (show |b - n * x'| ≤ x' / 2 by linarith)
  obtain ⟨l', u'⟩ := abs_lt.1 hy
  have h₁ : n < 2 := Int.cast_lt (R := K).1 (lt_of_mul_lt_mul_right (by push_cast; linarith) h0.le)
  have h₂ : -2 < n := Int.cast_lt (R := K).1 (lt_of_mul_lt_mul_right (by push_cast; linarith) h0.le)
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = -1 := by omega
  · simp
  · push_cast at *
    exact .inr ⟨by simp, by rw [abs_of_nonneg (by linarith)]; ring⟩
  · push_cast at *
    exact .inr ⟨by simp, by rw [abs_of_nonpos (by linarith)]; ring⟩

/-- Proof of Lemma 23.6, Step 1: in this case the value at b₂ is x > x' or x - 2y + x' ≥ x', so that no exchange
follows. -/
theorem le_of_exchange {x x' : K} (hb : 2 * |b| ≤ x) (hx : x' < x) (h3 : x < 3 * x') {n : ℤ}
    (hn : 2 * |b - n * x'| ≤ x') : x' ≤ x - 2 * n * b + n ^ 2 * x' := by
  rcases next_multiple hb h3 hn with h | h <;> rw [h.2] <;> linarith

/-! ## Gauss's algorithm -/

/-- The pair is reduced in the sense of Gauss with respect to G. -/
@[expose] public def Pair.Reduced (G : Matrix (Fin 2) (Fin 2) K) (b : Pair) : Prop :=
  GaussReduced (val G b.1 b.1) (val G b.1 b.2) (val G b.2 b.2)

/-- A vector is at least as long as the second vector of a reduced basis, or a multiple of the first one. -/
public theorem Pair.Reduced.le_or_eq (hr : p.Reduced G) (hs : G.IsSymm) (h : p.IsBasis) (z : Fin 2 → ℤ) :
    val G p.2 p.2 ≤ val G z z ∨ ∃ n : ℤ, z = n • p.1 ∧ val G z z = n ^ 2 * val G p.1 p.1 := by
  have e := h.form_eq hs fun i => z i
  have hd := Int.isUnit_sq h
  obtain h0 | h0 := eq_or_ne (p.1 0 * z 1 - p.1 1 * z 0) 0
  · refine .inr ⟨(p.2 1 * z 0 - p.2 0 * z 1) * (p.1 0 * p.2 1 - p.1 1 * p.2 0),
      funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), ?_⟩
    · linear_combination (norm := (simp; ring)) (-z 0) * hd + p.2 0 * (p.1 0 * p.2 1 - p.1 1 * p.2 0) * h0
    · linear_combination (norm := (simp; ring)) (-z 1) * hd + p.2 1 * (p.1 0 * p.2 1 - p.1 1 * p.2 0) * h0
    · rw [← Int.cast_pow, mul_pow, hd]
      rw [show (p.1 0 * z 1 - p.1 1 * z 0 : K) = 0 from mod_cast h0] at e
      exact e.trans (by push_cast; ring)
  · exact .inl ((GaussReduced.le_form hr (p.2 1 * z 0 - p.2 0 * z 1) h0).trans_eq (by push_cast; exact e.symm))

/-- The first vector of a reduced basis is a shortest nonzero vector. -/
public theorem Pair.Reduced.fst_le (hr : p.Reduced G) (hs : G.IsSymm) (h : p.IsBasis) {z : Fin 2 → ℤ} (hz : z ≠ 0) :
    val G p.1 p.1 ≤ val G z z := by
  obtain h | ⟨n, rfl, e⟩ := hr.le_or_eq hs h z
  · exact hr.2.trans h
  · exact e ▸ le_mul_of_one_le_left (le_trans (by positivity) hr.1)
      (mod_cast (one_le_sq_iff_one_le_abs n).2 (Int.one_le_abs (left_ne_zero_of_smul hz)))

variable [FloorRing K]

/-- One pass of Gauss's algorithm: subtract from the second vector the nearest multiple of the first one, and exchange
the vectors if the second one has become the shorter one. -/
@[expose] public def gaussPass (G : Matrix (Fin 2) (Fin 2) K) (p : Pair) : Pair :=
  let y := p.2 - round (val G p.1 p.2 / val G p.1 p.1) • p.1
  if val G y y < val G p.1 p.1 then (y, p.1) else (p.1, y)

/-- The pass that starts from `p` ends with an exchange. -/
@[expose] public def Pair.Exchanges (G : Matrix (Fin 2) (Fin 2) K) (p : Pair) : Prop :=
  let y := p.2 - round (val G p.1 p.2 / val G p.1 p.1) • p.1
  val G y y < val G p.1 p.1

omit [IsStrictOrderedRing K] in
public theorem Pair.IsBasis.gaussPass (h : p.IsBasis) : (gaussPass G p).IsBasis := by
  unfold Tower.gaussPass Pair.IsBasis
  dsimp only
  split_ifs
  · convert h.neg using 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  · convert (show IsUnit _ from h) using 1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem two_mul_abs_sub_round (ha : 0 < a) (b : K) : 2 * |b - round (b / a) * a| ≤ a := by
  have h := abs_sub_round (b / a)
  rw [show b - round (b / a) * a = (b / a - round (b / a)) * a by field_simp, abs_mul, abs_of_pos ha]
  nlinarith

/-- A pass does not make the vectors longer. -/
public theorem val_gaussPass_le (hs : G.IsSymm) (h0 : 0 < val G p.1 p.1) {Y : K} (h₁ : val G p.1 p.1 ≤ Y)
    (h₂ : val G p.2 p.2 ≤ Y) :
    val G (gaussPass G p).1 (gaussPass G p).1 ≤ Y ∧ val G (gaussPass G p).2 (gaussPass G p).2 ≤ Y := by
  have h := two_mul_abs_sub_round h0 (val G p.1 p.2)
  unfold gaussPass
  generalize round (val G p.1 p.2 / val G p.1 p.1) = n at h
  have : val G (p.2 - n • p.1) (p.2 - n • p.1) ≤ Y := by
    rw [val_sub_sub hs]
    rcases eq_or_ne n 0 with rfl | hn
    · simpa using h₂
    · have h1 : (1 : K) ≤ |(n : K)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith [neg_abs_le ((n : K) * (val G p.1 p.2 - n * val G p.1 p.1)), sq_abs (n : K),
        abs_mul (n : K) (val G p.1 p.2 - n * val G p.1 p.1), mul_le_mul_of_nonneg_left h (abs_nonneg (n : K)),
        mul_nonneg (mul_nonneg h0.le (abs_nonneg (n : K))) (sub_nonneg.2 h1)]
  dsimp only
  split_ifs
  exacts [⟨this, h₁⟩, ⟨h₁, this⟩]

/-- A pass without exchange ends with a reduced pair. -/
public theorem reduced_of_not_exchanges (h0 : 0 < val G p.1 p.1) (h : ¬p.Exchanges G) : (gaussPass G p).Reduced G := by
  rw [show gaussPass G p = (p.1, _) from ite_eq_right h]
  exact ⟨val_sub_right (G := G) p.1 p.2 _ ▸ two_mul_abs_sub_round h0 _, not_lt.1 h⟩

/-- Proof of Lemma 23.6, Step 1: every exchange but the last divides the value at b₁ by at least 3. -/
public theorem three_mul_le_of_exchanges (hs : G.IsSymm) (h0 : 0 < val G p.1 p.1)
    (h0' : 0 < val G (gaussPass G p).1 (gaussPass G p).1) (h : p.Exchanges G) (h' : (gaussPass G p).Exchanges G) :
    3 * val G (gaussPass G p).1 (gaussPass G p).1 ≤ val G p.1 p.1 := by
  have hr := two_mul_abs_sub_round h0 (val G p.1 p.2)
  rw [← val_sub_right, val_comm hs] at hr
  rw [show gaussPass G p = (_, p.1) from ite_eq_left h] at h0' h' ⊢
  refine not_lt.1 fun h3 => h'.not_ge ?_
  rw [val_sub_sub hs _ p.1]
  exact le_of_exchange hr h h3 (two_mul_abs_sub_round h0' _)

/-- If the first j + 1 passes end with an exchange, then the first j of them divide the value at b₁ by at least 3^j. -/
public theorem pow_mul_le_of_exchanges (hs : G.IsSymm) (hG : ∀ x ≠ 0, 0 < val G x x) (hp : p.IsBasis) {j : ℕ}
    (h : ∀ i ≤ j, ((gaussPass G)^[i] p).Exchanges G) :
    3 ^ j * val G ((gaussPass G)^[j] p).1 ((gaussPass G)^[j] p).1 ≤ val G p.1 p.1 := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have := ih hp.gaussPass fun i hi => h (i + 1) (by omega)
    have := three_mul_le_of_exchanges hs (hG _ hp.fst_ne_zero) (hG _ hp.gaussPass.fst_ne_zero) (h 0 (by omega))
      (h 1 (by omega))
    rw [pow_succ, Function.iterate_succ_apply]
    linarith

/-- Gauss's algorithm makes at most n + 1 exchanges if the first vector is at most 3^n times a positive lower bound for
the values of the form at nonzero integer vectors. -/
public theorem le_of_exchanges (hs : G.IsSymm) {m : K} (hm : 0 < m) (hG : ∀ x ≠ 0, m ≤ val G x x) {n j : ℕ}
    (hp : p.IsBasis) (hn : val G p.1 p.1 ≤ 3 ^ n * m) (h : ∀ i < j, ((gaussPass G)^[i] p).Exchanges G) : j ≤ n + 1 := by
  by_contra hj
  have h₁ := pow_mul_le_of_exchanges (j := n + 1) hs (fun x hx => hm.trans_le (hG x hx)) hp fun i hi => h i (by omega)
  have h₂ := hG _ (Function.Iterate.rec Pair.IsBasis hp (fun _ => .gaussPass (G := G)) (n + 1)).fst_ne_zero
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (h₁.trans hn)
  have : 0 < 3 ^ n * m := by positivity
  rw [pow_succ] at h₃
  linarith

end QL.Tower
