/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Reuse.Keep
public import QL.Data.Sizes.Rules
import QL.Data.Matrix.Definite
import Mathlib.Algebra.Order.Chebyshev
import QL.P03.Quotient.Run
import QL.P03.Quotient.Frame
public import QLStatement.P03.Lemmas.Runs
import QL.Algo.Lattice.Rat.Plane
import QL.P03.Quotient.Params
import QL.P03.Extrapolate.Decode
import QL.Algo.Lattice.Basis.ListsPoly
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational
public import QL.LinAlg.Gram.Definite
import QL.Lattice.Reduce.Reduced

/-! # Paper 3, Section 11.1: representations by rational matrices -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)

/-! ## Coordinates in a reduced basis and in its Gram-Schmidt basis -/

section
open Finset Matrix

variable {k : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ}

/-- `y_j = x_j + ∑_(i > j) a_ij x_i` -/
private noncomputable def gsCo (Γ : Matrix (Fin k) (Fin k) ℝ) (x : Fin k → ℝ) (j : Fin k) : ℝ := x j - gsCenter Γ x j

/-- `|a_ij| ≤ 1/2`, because the basis is LLL-reduced. -/
private theorem abs_sub_le (red : IsSizeReduced Γ) (x : Fin k → ℝ) (j : Fin k) :
    |gsCo Γ x j - x j| ≤ 1 / 2 * ∑ i ∈ Ioi j, |x i| := by
  have tail : gsCo Γ x j - x j = ∑ i ∈ Ioi j, gsMu Γ i j * x i := by
    rw [gsCo, gsCenter, sub_neg_eq_add, add_sub_cancel_left]
    exact (sum_subset (subset_univ _) fun i _ hi => by simp [gsMu_eq_zero Γ (by simpa using hi)]).symm
  rw [tail, mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i hi => ?_)
  grw [abs_mul, red i j]

private theorem sq_sum_abs_le (x : Fin k → ℝ) : (∑ i, |x i|) ^ 2 ≤ k * ∑ i, x i ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => |x i|)

private theorem sum_Ici (f : Fin k → ℝ) (j : Fin k) : ∑ i ∈ Ici j, f i = f j + ∑ i ∈ Ioi j, f i := by
  rw [← Ioi_insert, sum_insert (by simp)]

/-- `∑ y_j² ≤ k² ∑ x_j²` -/
private theorem sum_gsCo_le (red : IsSizeReduced Γ) (x : Fin k → ℝ) : ∑ j, gsCo Γ x j ^ 2 ≤ k ^ 2 * ∑ j, x j ^ 2 := by
  have coord (j) : |gsCo Γ x j| ≤ ∑ i, |x i| := by
    have tail : 0 ≤ ∑ i ∈ Ioi j, |x i| := by positivity
    calc _ ≤ |x j| + ∑ i ∈ Ioi j, |x i| := by linarith [abs_sub_le red x j, abs_sub_abs_le_abs_sub (gsCo Γ x j) (x j)]
      _ = ∑ i ∈ Ici j, |x i| := (sum_Ici (|x ·|) j).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have coord_sq (j) : gsCo Γ x j ^ 2 ≤ k * ∑ i, x i ^ 2 :=
    (sq_le_sq.2 ((coord j).trans (le_abs_self _))).trans (sq_sum_abs_le x)
  simpa [sq (k : ℝ), mul_assoc] using sum_le_card_nsmul univ _ _ fun j _ => coord_sq j

/-- The inequalities `∑_(i ≥ j) |x_i| ≤ |y_j| + 3/2 ∑_(i > j) |x_i|` are applied from the last coordinate on. -/
private theorem sum_tail_le (red : IsSizeReduced Γ) (x : Fin k → ℝ) (m : ℕ) :
    ∑ i with k ≤ i.1 + m, |x i| ≤ (3 / 2) ^ m * ∑ i with k ≤ i.1 + m, |gsCo Γ x i| := by
  induction m with
  | zero => simp [filter_false_of_mem]
  | succ m ih =>
    have growth : (1 : ℝ) ≤ (3 / 2) ^ m := one_le_pow₀ (by norm_num)
    have nonneg : 0 ≤ ∑ i with k ≤ i.1 + m, |gsCo Γ x i| := by positivity
    by_cases hm : m < k
    · let j : Fin k := ⟨k - (m + 1), by omega⟩
      have old : (univ.filter fun i : Fin k => k ≤ i.1 + m) = Ioi j := by
        ext i
        simp [Fin.lt_def, j]
        omega
      have new : (univ.filter fun i : Fin k => k ≤ i.1 + (m + 1)) = Ici j := by ext i; simp [Fin.le_def, j]
      have step : |x j| ≤ |gsCo Γ x j| + 1 / 2 * ∑ i ∈ Ioi j, |x i| := by
        linarith [abs_sub_le red x j, abs_sub_abs_le_abs_sub (x j) (gsCo Γ x j), abs_sub_comm (x j) (gsCo Γ x j)]
      have tail : ∑ i ∈ Ici j, |x i| ≤ |gsCo Γ x j| + 3 / 2 * ∑ i ∈ Ioi j, |x i| := by linarith [sum_Ici (|x ·|) j]
      rw [old] at ih nonneg
      grw [new, tail, sum_Ici, pow_succ]
      nlinarith [abs_nonneg (gsCo Γ x j)]
    · rw [filter_true_of_mem fun _ _ => by omega] at *
      rw [pow_succ]
      nlinarith

/-- `∑ x_j² ≤ k² (9/4)^k ∑ y_j²` -/
private theorem sum_le_gsCo (red : IsSizeReduced Γ) (x : Fin k → ℝ) :
    ∑ j, x j ^ 2 ≤ k ^ 2 * (9 / 4) ^ k * ∑ j, gsCo Γ x j ^ 2 := by
  have all := sum_tail_le red x k
  rw [filter_true_of_mem fun _ _ => by omega] at all
  calc ∑ j, x j ^ 2 ≤ (∑ j, |x j|) ^ 2 := by
        simpa using sum_sq_le_sq_sum_of_nonneg (s := univ) fun j _ => abs_nonneg (x j)
    _ ≤ ((3 / 2) ^ k * ∑ i, |gsCo Γ x i|) ^ 2 := by gcongr
    _ = (9 / 4) ^ k * (∑ i, |gsCo Γ x i|) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]; norm_num
    _ ≤ (9 / 4) ^ k * (k ^ 2 * ∑ j, gsCo Γ x j ^ 2) := by
        grw [sq_sum_abs_le (gsCo Γ x)]
        gcongr
        exact_mod_cast Nat.le_self_pow two_ne_zero k
    _ = _ := by ring

/-- The first paragraph of the proof of Lemma 11.1, for squared Gram-Schmidt norms between `lo` and `hi`. -/
private theorem quad_mem (pd : Γ.PosDef) (red : IsSizeReduced Γ) {lo hi : ℝ} (h0 : 0 ≤ lo)
    (h : ∀ j, lo ≤ gsSq Γ j ∧ gsSq Γ j ≤ hi) (x : Fin k → ℝ) :
    lo * ∑ j, x j ^ 2 ≤ k ^ 2 * (9 / 4) ^ k * quad Γ x ∧ quad Γ x ≤ k ^ 2 * |hi| * ∑ j, x j ^ 2 := by
  rw [quad_eq_sum_gsSq pd]
  constructor
  · grw [sum_le_gsCo red x, mul_left_comm, mul_sum]
    gcongr ?_ * ∑ _, ?_ with j
    exact mul_le_mul_of_nonneg_right (h j).1 (sq_nonneg _)
  · grw [mul_right_comm, ← sum_gsCo_le red x, mul_comm, mul_sum]
    gcongr ∑ _, ?_ with j
    exact mul_le_mul_of_nonneg_right ((h j).2.trans (le_abs_self _)) (sq_nonneg _)

end

/-! ## Lemma 11.1 -/

section

open P02 Euclid Matrix Alg

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ H2 : ℚ)

/-- The runs in which the vectors `𝐰` consist of multiples of `2^(-h₀)`. -/
@[expose] def dyadicAns (h₀ : ℕ) : AllowedAnswers (redSig ℚ n) := ((lllAns B τ2).add fun q o =>
  chooseAns B τ2 δ q o ∧ ∀ w ∈ o, Dyadic h₀ w).add ⊤

variable {B τ2 δ H2} {hn : 0 < n} {h₀ : ℕ} {ψ : Rep ℚ n}

theorem dyadicAns_le (q x) (h : dyadicAns B τ2 δ h₀ q x) : anyAns B τ2 δ q x := by
  rcases q with (q | q) | q
  exacts [h, h.1, h]

theorem Dyadic.den_le {k : ℕ} {w : Fin k → ℚ} (h : Dyadic h₀ w) (j) : (w j).den ≤ 2 ^ h₀ := by
  obtain ⟨z, hz⟩ := h j
  exact Rat.den_le_of_mul_eq (z := z) (by positivity) (by simp [hz, field])

theorem eigenIn_iff {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (h : ℕ) :
    EigenIn (G.map re) (2 ^ h)⁻¹ (2 ^ h) ↔ EigenIn G (2 ^ h)⁻¹ (2 ^ h) := by
  rw [EigenIn, EigenIn, ← Matrix.posSemidef_map_ratCast_iff (G := G - _),
    ← Matrix.posSemidef_map_ratCast_iff (G := _ - G)]
  congr! <;> ext i j <;> by_cases e : i = j <;> simp [e, re]

theorem Bounded.eigen {h} (hb : Bounded B τ2 ψ h) : EigenIn (ψ.G B τ2) (2 ^ h)⁻¹ (2 ^ h) := (eigenIn_iff ..).2 hb.eigenQ

namespace EigenIn

open scoped MatrixOrder

variable {k : ℕ} {Γ : Matrix (Fin k) (Fin k) ℝ} {x x' y y' : ℝ}

private theorem of_quad (symm : Γ.IsSymm) (h : ∀ v, x * ∑ j, v j ^ 2 ≤ quad Γ v ∧ quad Γ v ≤ y * ∑ j, v j ^ 2) :
    EigenIn Γ x y := by
  have scalar (c : ℝ) (v : Fin k → ℝ) : quad (c • 1) v = c * ∑ j, v j ^ 2 := by
    simp [map_smul, quad_one, dotProduct, sq]
  exact ⟨le_of_quad (isSymm_one.smul x) symm fun v => scalar x v ▸ (h v).1,
    le_of_quad symm (isSymm_one.smul y) fun v => scalar y v ▸ (h v).2⟩

private theorem mono (h : EigenIn Γ x y) (hx : x' ≤ x) (hy : y ≤ y') : EigenIn Γ x' y' :=
  ⟨(smul_le_smul_of_nonneg_right hx zero_le_one).trans (show _ ≤ Γ from h.1),
    (show Γ ≤ _ from h.2).trans (smul_le_smul_of_nonneg_right hy zero_le_one)⟩

theorem diag_le (h : EigenIn Γ x y) (j) : Γ j j ≤ y := by simpa using h.2.diag_nonneg (i := j)

theorem quad_inv_le (h : EigenIn Γ x⁻¹ y) (pd : Γ.PosDef) (hx : 0 < x) (v) : quad Γ⁻¹ v ≤ x * ∑ j, v j ^ 2 := by
  have scaled : (x • Γ - 1).PosSemidef := by simpa [smul_sub, smul_smul, hx.ne'] using h.1.smul hx.le
  simpa [quad_apply, dotProduct, sq] using quad_inv_mulVec_le pd .one scaled v

end EigenIn

theorem Bounded.normSq_c_le {h} (hb : Bounded B τ2 ψ h) (hd : Data B τ2) (j) : ‖Sp.c (ψ.G B τ2) j‖ ^ 2 ≤ 2 ^ h := by
  rw [← real_inner_self_eq_norm_sq, Sp.inner_c (Rep.posDef_G hd hb.valid)]
  simpa [Sp.c] using hb.eigen.diag_le j

/-- The `i`-th coordinate of `x` is `⟪c_i, x⟫`, at most `2^(h_ψ/2) ‖x‖` in absolute value. -/
theorem Bounded.abs_co_le {h} (hd : Data B τ2) (hb : Bounded B τ2 ψ h) (x : ψ.V B τ2) (i) :
    |Sp.co x i| ≤ √(2 ^ h) * ‖x‖ := by
  grw [← Sp.inner_c (Rep.posDef_G hd hb.valid), abs_real_inner_le_norm, Real.le_sqrt_of_sq_le (hb.normSq_c_le hd i)]

section
variable {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Emb K] {B : Matrix (Fin n) (Fin n) K} {τ2 δ H2 : K}
  {ψ : Rep K n}

omit [FloorRing K] in
/-- By (8.3), `2^(-(k-1)) H² ≤ ‖c̃_j‖² ≤ 2^(k-1) H²`. -/
private theorem normSq_gs_mem (hH : 0 < re H2) (pro : ψ.Profile B τ2 H2) (j) :
    (2 ^ (ψ.k - 1))⁻¹ * re H2 ≤ ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ ^ 2 ∧
      ‖gramSchmidt ℝ (Sp.c (ψ.G B τ2)) j‖ ^ 2 ≤ 2 ^ (ψ.k - 1) * re H2 := by
  have square (x : ℝ) : (2 ^ (x / 2) * √(re H2)) ^ 2 = 2 ^ x * re H2 := by
    rw [mul_pow, Real.sq_sqrt hH.le, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    norm_num
  have rank : ((ψ.k - 1 : ℕ) : ℝ) = ψ.k - 1 := by simp [Nat.cast_sub ψ.pos]
  have index : (j : ℝ) ≤ ψ.k - 1 := rank ▸ Nat.cast_le.2 (Nat.le_sub_one_of_lt j.2)
  rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two, rank]
  constructor
  · grw [← (pro j).1, square]
    gcongr
    exact one_le_two
  · grw [(pro j).2, square]
    gcongr 2 ^ ?_ * _
    · exact one_le_two
    · linarith [j.1.cast_nonneg (α := ℝ)]

omit [FloorRing K] in
/-- The eigenvalues of `Γ` lie between `k⁻² (9/4)^(-k) 2^(-(k-1)) H²` and `k² 2^(k-1) H²`. -/
private theorem eigenIn_rank (hd : Data B τ2) (hH : 0 < re H2) (h : ψ.Valid) (red : IsSiegelReduced (Sp.c (ψ.G B τ2)))
    (pro : ψ.Profile B τ2 H2) : EigenIn (ψ.G B τ2) (((ψ.k : ℝ) ^ 2 * (9 / 4) ^ ψ.k)⁻¹ * ((2 ^ (ψ.k - 1))⁻¹ * re H2))
      (ψ.k ^ 2 * (2 ^ (ψ.k - 1) * re H2)) := by
  have pd := Rep.posDef_G hd h
  have gs_mem := normSq_gs_mem hH pro
  have size := ((RatLat.isRed_iff_gram (Sp.linearIndependent_c pd)).1 red).1
  simp only [Sp.gram_c pd, Sp.normSq_gs pd] at size gs_mem
  refine .of_quad pd.isSymm fun v => ?_
  obtain ⟨lower, upper⟩ := quad_mem pd size (by positivity) gs_mem v
  rw [abs_of_nonneg (by positivity)] at upper
  exact ⟨by rwa [mul_assoc, inv_mul_le_iff₀ (by positivity)], upper⟩

omit [FloorRing K] in
/-- P03 Lemma 11.1, the eigenvalues; they are bounded for every LLL-reduced basis with (8.3). -/
theorem eigenIn_of_profile (hd : Data B τ2) (hp : Params n δ H2) (h : ψ.Valid) (red : IsSiegelReduced (Sp.c (ψ.G B τ2)))
    (pro : ψ.Profile B τ2 H2) : EigenIn (ψ.G B τ2) (2 ^ (4 * n))⁻¹ (2 ^ (4 * n) / re δ) := by
  obtain ⟨half_le, le_div⟩ : 1 / 2 ≤ re H2 ∧ re H2 ≤ n / re δ := hp.sq_mem
  have δ_pos := hp.real.pos
  have lower : (ψ.k : ℝ) ^ 2 * (9 / 4) ^ ψ.k * 2 ^ (ψ.k - 1) * 2 ≤ 2 ^ (4 * n) := by logs [ψ.le, ψ.pos]
  have upper : (ψ.k : ℝ) ^ 2 * 2 ^ (ψ.k - 1) * n ≤ 2 ^ (4 * n) := by logs [ψ.le, ψ.pos, n ≤ 2 ^ n]
  refine (eigenIn_rank hd (by linarith) h red pro).mono ?_ ?_
  · grw [← lower, ← half_le]
    exact le_of_eq (by field)
  · grw [← upper, le_div]
    exact le_of_eq (by ring)

end

private theorem gram_diag (j) : ψ.gram B τ2 j j = τ2 * (∑ i, ψ.D B i j ^ 2 + ∑ i, ψ.Wm i j ^ 2) := by
  simp [Rep.gram, mul_apply, sq]

private theorem normSq_c (hd : Data B τ2) (h : ψ.Valid) (j) : ‖Sp.c (ψ.G B τ2) j‖ ^ 2 = ψ.gram B τ2 j j := by
  rw [← real_inner_self_eq_norm_sq]
  exact congrFun₂ (Sp.gram_c (Rep.posDef_G hd h)) j j

/-- The entries of `d_j` and of the `j`-th column of `W` are at most `‖c_j‖ / τ`, as `‖c_j‖² = Γ_jj`; here
`‖c_j‖ / τ ≤ 2^e`. -/
private theorem abs_le_of_gram (hd : Data B τ2) {j} {e : ℕ} (h : ψ.gram B τ2 j j ≤ τ2 * (2 ^ e) ^ 2) :
    (∀ i, |ψ.D B i j| ≤ 2 ^ e) ∧ ∀ w ∈ ψ.W, |w j| ≤ 2 ^ e := by
  have sum_le := le_of_mul_le_mul_left (gram_diag j ▸ h) hd.pos
  have entry {m} {f : Fin m → ℚ} {c : ℚ} (hc : 0 ≤ c) (le : ∑ i, f i ^ 2 + c ≤ (2 ^ e) ^ 2) (i) : |f i| ≤ 2 ^ e := by
    have single := Finset.single_le_sum (f := (f · ^ 2)) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (by linarith) (by positivity)
  refine ⟨entry (by positivity) sum_le, fun w hw => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hw
  exact entry (f := (ψ.Wm · j)) (by positivity) ((add_comm ..).trans_le sum_le) i

/-- What follows from the size `s` of `(B, τ², δ)`. -/
private structure SizeFacts (B : Matrix (Fin n) (Fin n) ℚ) (τ2 δ : ℚ) (s : ℕ) : Prop where
  sizeB : leafCount B ≤ s
  sizeτ : leafCount τ2 ≤ s
  one_le : 1 ≤ (τ2 : ℝ) * 2 ^ s
  inv_δ : (δ : ℝ)⁻¹ ≤ 2 ^ s

/-- The entries of the vectors `d_j` are at most `2^(dualBits n s)`. -/
private def dualBits (n s : ℕ) : ℕ := n * (2 * s + n) + s + 2 * n

private theorem size_facts (hd : Data B τ2) (hp : Params n δ H2) {s : ℕ} (hs : leafCount (B, τ2, δ) = s) :
    SizeFacts B τ2 δ s := by
  change leafCount B + (leafCount τ2 + leafCount δ) = s at hs
  exact ⟨by omega, by omega, (inv_le_iff_one_le_mul₀' hd.re_pos).1 (inv_le_two_pow_of_leafCount hd.pos (by omega)),
    inv_le_two_pow_of_leafCount hp.pos (by omega)⟩

/-- At the start the vectors `d_j` are the columns of `B^(-T)`. -/
private theorem gsMax_start_le (hd : Data B τ2) {s : ℕ} (sB : leafCount B ≤ s) :
    maxGramSchmidtNorm (Sp.c ((Rep.start ℚ hn).G B τ2)) ^ 2 ≤ τ2 * 2 ^ (2 * n) * (2 ^ (n * (2 * s + n) + s)) ^ 2 := by
  refine (Real.le_sqrt (maxGramSchmidtNorm_nonneg _) (by positivity)).1
    (maxGramSchmidtNorm_le (by positivity) fun j => (norm_gramSchmidtVector_le _ j).trans (Real.le_sqrt_of_sq_le ?_))
  have inv := (((Ht.of_leafCount B).mono sB).inv.mono (Nat.le_add_right _ s)).abs_le
  have entry (i) : (Rep.start ℚ hn).D B i j ^ 2 ≤ (2 ^ (n * (2 * s + n) + s)) ^ 2 := by
    rw [sq_le_sq]
    simp [Rep.D, Rep.dAll, Rep.start]
    exact (inv j i).trans_eq (by simp)
  have empty : ∑ i, (Rep.start ℚ hn).Wm i j ^ 2 = 0 := Finset.sum_eq_zero fun i => i.elim0
  rw [normSq_c hd (Rep.valid_start hn), gram_diag, empty, add_zero, mul_assoc]
  grw [Finset.sum_le_card_nsmul _ _ _ fun i _ => entry i]
  rw [Finset.card_fin, nsmul_eq_mul]
  logs [hd.pos]

/-- The vectors `d_j` at the time of a removal: the basis is LLL-reduced, and its Gram-Schmidt norms are below
`2^(n/2) H` after a rank-one update, and at most those at the start before. -/
private theorem removal (hd : Data B τ2) (hp : Params n δ H2) {s : ℕ} (hs : leafCount (B, τ2, δ) = s)
    (h : AtRemoval B τ2 δ H2 hn (anyAns B τ2 δ) ψ) (i j) : |ψ.D B i j| ≤ 2 ^ dualBits n s := by
  obtain ⟨ψ₀, U', h₀, hU, -, r⟩ := h.inStep3
  obtain ⟨valid, red, max_le, length, -⟩ := project_red hd h₀ hU r
  obtain ⟨sB, -, sτ, sδ⟩ := size_facts hd hp hs
  have dim : (n : ℝ) ≤ 2 ^ n := n.cast_le_two_pow
  have rank : (ψ.k : ℝ) ≤ 2 ^ n := le_trans (mod_cast ψ.le) dim
  have max_nonneg := maxGramSchmidtNorm_nonneg (Sp.c (ψ.G B τ2))
  have max_sq_le : maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) ^ 2 ≤ τ2 * 2 ^ (2 * n) * (2 ^ (n * (2 * s + n) + s)) ^ 2 := by
    by_cases hW : ψ.W = []
    · obtain rfl | ⟨ψ₁, w, -, rfl⟩ := h₀.cases
      · exact (pow_le_pow_left₀ max_nonneg max_le 2).trans (gsMax_start_le hd sB)
      · simp [hW, Rep.widen] at length
    · obtain ⟨lo, hi⟩ := hp.sq_mem
      have after_update : maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) ≤ 2 ^ (n / 2 : ℝ) * √(re H2) :=
        maxGramSchmidtNorm_le (by positivity) fun j => (h.gs_lt hd hp hW j).le
      grw [after_update]
      logs [re_rat δ, hp.pos, hd.pos, 0 < re H2]
  refine (abs_le_of_gram hd ?_).1 i
  rw [← Rat.cast_le (K := ℝ), ← normSq_c hd valid]
  grw [red.size.norm_le j, mul_pow, Real.sq_sqrt (by positivity), max_sq_le, rank]
  logs [dualBits, hd.pos]

/-- For `j > k` the vector `d_j` does not change. -/
private theorem dAll_change (U' : Matrix (Fin ψ.k) (Fin ψ.k) ℤ) (i) {j : Fin n} (h : ψ.k ≤ j) :
    (ψ.change U').dAll B i j = ψ.dAll B i j := by
  have e (l) : (ψ.U * extend n U') l j = ψ.U l j := by simp [mul_apply, extend, h.not_gt]
  simp [Rep.dAll, Rep.change, mul_apply (M := B⁻¹ᵀ), e]

/-- The vectors `d_j` with `j > k` are bounded. -/
private theorem invariant (hd : Data B τ2) (hp : Params n δ H2) {s : ℕ} (hs : leafCount (B, τ2, δ) = s)
    (h : AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ) :
    ∀ i (j : Fin n), ψ.k ≤ j → |ψ.dAll B i j| ≤ 2 ^ dualBits n s := by
  refine (run_induction (I := fun ψ : Rep ℚ n =>
    ∀ i (j : Fin n), ψ.k ≤ j → |ψ.dAll B i j| ≤ 2 ^ dualBits n s) ?_ ?_ ?_ ?_).2 ψ h.inStep3
  · exact fun _ j h => absurd j.2 h.not_gt
  · exact fun ψ U' _ _ h i j l => dAll_change U' i l ▸ h i j l
  · intro ψ r h i j l
    by_cases l' : ψ.k ≤ j
    exacts [h i j l', removal hd hp hs r i ⟨j, not_le.1 l'⟩]
  · exact fun _ _ _ h => h

/-- The entries of `W` remain multiples of `2^(-h₀)` in steps 2 and 3. -/
private theorem shape_dyadic {ans ψ'} (o : (shape B τ2 H2 ψ).Out ans (.inr ψ')) (h : ∀ w ∈ ψ.W, Dyadic h₀ w) :
    ∀ w ∈ ψ'.W, Dyadic h₀ w := by
  replace o := shape_out.1 o
  obtain ⟨U', -, o⟩ := o
  split at o
  · cases o
  obtain ⟨ψ₁, r, ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := o
  induction r with
  | refl =>
    refine List.forall_mem_map.2 fun w hw j => ?_
    choose z hz using h w hw
    exact ⟨∑ i, z i * U' i j, by simp [vecMul, dotProduct, hz, Finset.sum_div, mul_div_right_comm]; rfl⟩
  | tail _ o' ih =>
    obtain ⟨-, -, rfl⟩ := projectStep_inl.1 o'
    exact List.forall_mem_map.2 fun w hw j => ih w hw _

private theorem DyadicRun.spec (h : DyadicRun B τ2 δ H2 hn h₀ ψ) :
    AtStep2 B τ2 δ H2 hn (anyAns B τ2 δ) ψ ∧ ∀ w ∈ ψ.W, Dyadic h₀ w := by
  induction h with
  | refl => exact ⟨.refl, nofun⟩
  | tail _ o ih =>
    obtain ⟨ψ₁, w, s, -, rfl⟩ := reduceRound_inl ih.1 o.1
    exact ⟨ih.1.tail o.1, List.forall_mem_append.2 ⟨shape_dyadic s ih.2,
      List.forall_mem_singleton.2 (o.2 w List.getLast?_concat)⟩⟩

section
variable (hd : Data B τ2) (hp : Params n δ H2) {s : ℕ} (hs : leafCount (B, τ2, δ) = s)
  (h : AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ)
include hd hp hs h

private theorem eigenIn_step4 : EigenIn (ψ.G B τ2) (2 ^ (4 * n))⁻¹ (2 ^ (4 * n + s)) := by
  obtain ⟨v, red, pro⟩ := h.profile hd
  refine (eigenIn_of_profile hd hp v red pro).mono le_rfl ?_
  grw [re_rat, div_eq_mul_inv, (size_facts hd hp hs).inv_δ, pow_add]

/-- The vectors `d_j` with `j ≤ k` and the entries of `W` are bounded through the diagonal of `Γ`. -/
private theorem abs_le_step4 (j : Fin ψ.k) :
    (∀ i, |ψ.D B i j| ≤ 2 ^ (2 * n + s)) ∧ ∀ w ∈ ψ.W, |w j| ≤ 2 ^ (2 * n + s) := by
  have diagonal : (ψ.gram B τ2 j j : ℝ) ≤ 2 ^ (4 * n + s) := (eigenIn_step4 hd hp hs h).diag_le j
  have width : 1 ≤ (τ2 : ℝ) * 2 ^ s := (size_facts hd hp hs).one_le
  refine abs_le_of_gram hd ((Rat.cast_le (K := ℝ)).1 ?_)
  push_cast
  calc _ ≤ 1 * 2 ^ (4 * n + s) := by rwa [one_mul]
    _ ≤ (τ2 : ℝ) * 2 ^ s * 2 ^ (4 * n + s) := by gcongr
    _ = _ := by ring

/-- The entries of `U = Bᵀ (d_1, …, d_n)`. -/
private theorem abs_U_le (i j) : |ψ.U i j| ≤ 2 ^ (n + s + dualBits n s) := by
  have e : ψ.U.map (↑) = Bᵀ * ψ.dAll B := by
    rw [Rep.dAll, ← Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hd.unit, transpose_one, Matrix.one_mul]
  have d (l) : |ψ.dAll B l j| ≤ 2 ^ dualBits n s := by
    by_cases c : ψ.k ≤ j
    · exact invariant hd hp hs h l j c
    · exact ((abs_le_step4 hd hp hs h ⟨j, not_le.1 c⟩).1 l).trans
        (pow_le_pow_right₀ one_le_two (by unfold dualBits; omega))
  have b (l) : |B l i| ≤ 2 ^ s := rat_abs_le_of_leafCount ((leafCount_entry_le B l i).trans (size_facts hd hp hs).sizeB)
  have rational : |(ψ.U i j : ℚ)| ≤ 2 ^ (n + s + dualBits n s) := by
    rw [show (ψ.U i j : ℚ) = _ from congrFun₂ e i j, mul_apply]
    grw [Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (2 ^ s * 2 ^ dualBits n s)
      fun l _ => by grw [abs_mul, d, transpose_apply, b]]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    grw [n.cast_le_two_pow]
    exact le_of_eq (by ring)
  exact_mod_cast rational

end

private theorem leafCount_vec_le {α : Type} [Enc α] {k b t : ℕ} (hk : k ≤ t) (f : Fin k → α)
    (h : ∀ j, leafCount (f j) ≤ b) :
    leafCount f ≤ 3 * t ^ 2 + 1 + t * b := by
  grw [leafCount_vector_le h, hk, sq]

/-- P03 Lemma 11.1: the eigenvalues and (Bounded size), whenever step 4 is reached. -/
theorem DyadicRun.bounded (hd : Data B τ2) (hp : Params n δ H2) {ψ₀} (r : DyadicRun B τ2 δ H2 hn h₀ ψ₀)
    (o : (shape B τ2 H2 ψ₀).Out (anyAns B τ2 δ) (.inr ψ)) : EigenIn (ψ.G B τ2) (2 ^ (4 * n))⁻¹ (2 ^ (4 * n) / δ) ∧
      Bounded B τ2 ψ (hPsi n h₀ (leafCount (B, τ2, δ))) := by
  have h : AtStep4 B τ2 δ H2 hn (anyAns B τ2 δ) ψ := ⟨ψ₀, r.spec.1, o⟩
  obtain ⟨v, red, pro⟩ := h.profile hd
  refine ⟨eigenIn_of_profile hd hp v red pro, ?_⟩
  have len : ψ.W.length ≤ bigN n := (Nat.lt_of_succ_lt (h.length_lt hd hp)).le
  generalize hs : leafCount (B, τ2, δ) = s
  obtain ⟨sB, sτ, -, -⟩ := size_facts hd hp hs
  have hU := abs_U_le hd hp hs h
  have hW (w) (hw : w ∈ ψ.W) (j) : leafCount (w j) ≤ 4 * h₀ + 2 * (2 * n + s) + 8 :=
    leafCount_rat_le_of_le ((shape_dyadic o r.spec.2 w hw).den_le j) ((abs_le_step4 hd hp hs h j).2 w hw)
  obtain ⟨t, ht⟩ : ∃ t, t = n + h₀ + s + 1 := ⟨_, rfl⟩
  have e : hPsi n h₀ s = 1024 * t ^ 5 := by rw [hPsi, ht]; norm_num
  obtain ⟨tn, ts, th, t1⟩ : n ≤ t ∧ s ≤ t ∧ h₀ ≤ t ∧ 1 ≤ t := by omega
  have bits : n + s + dualBits n s ≤ 8 * t ^ 2 := by
    grw [dualBits, tn, ts]
    clear * - t1
    logs
  have le_fifth : t ≤ t ^ 5 := Nat.le_self_pow (by norm_num) t
  rw [e]
  refine ⟨v, len, (eigenIn_iff ..).1 ((eigenIn_step4 hd hp hs h).mono (by gcongr <;> num) (by gcongr <;> num)),
    by omega, ?_, ?_, by omega, fun i => ?_⟩
  · refine (leafCount_vec_le tn ψ.U fun i => leafCount_vec_le tn _ fun j => leafCount_int_le_of_le (hU i j)).trans ?_
    grw [bits]
    clear * - t1
    logs
  · grw [leafCount_le_mul fun w hw => leafCount_vec_le (ψ.le.trans tn) w (hW w hw), len, bigN, tn, ts, th]
    clear * - t1
    logs
  · have minors := (Ht.intCast hU).inv.abs_le
    simp only [transpose_apply]
    grw [Finset.sum_le_card_nsmul _ _ _ fun j _ => minors j i]
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    grw [n.cast_le_two_pow, ← pow_add]
    refine pow_le_pow_right₀ one_le_two ?_
    grw [bits, tn]
    clear * - t1
    logs

/-- (Bounded size) for the runs in which all vectors `𝐰` are dyadic. -/
theorem AtStep4.bounded (hd : Data B τ2) (hp : Params n δ H2)
    (h : AtStep4 B τ2 δ H2 hn (dyadicAns B τ2 δ h₀) ψ) : Bounded B τ2 ψ (hPsi n h₀ (leafCount (B, τ2, δ))) := by
  obtain ⟨ψ₀, r, o⟩ := h
  refine (DyadicRun.bounded (hn := hn) hd hp ?_ (o.mono dyadicAns_le)).2
  clear o
  induction r with
  | refl => exact .refl
  | tail r o ih =>
    obtain ⟨ψ₁, w, -, ⟨-, R, g, -, u, -⟩, rfl⟩ := reduceRound_inl r o
    refine ih.tail ⟨o.mono dyadicAns_le, fun w' hw => ?_⟩
    obtain rfl : w = w' := Option.mem_some_iff.1 (List.getLast?_concat ▸ hw)
    exact u.2 w rfl

end

/-! ## Exact computations -/

open Matrix

attribute [fields] encRep

/-- The vector `c̃_i` has the coefficients `gsCoef Γ i` in the basis `(c_j)`. -/
theorem row_gsCoef {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef) (i : Fin k) :
    Sp.row G (gsCoef G i) = gramSchmidt ℝ (Sp.c G) i := by
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  have e : gsCoef G i = Pi.single i 1 - ∑ l ∈ Finset.Iio i, gsMu G i l • gsCoef G l := by
    rw [gsCoef_eq, ← Finset.sum_subset (Finset.Iio i).subset_univ fun l _ h => by
      rw [gsMu_eq_zero G (by simpa using h), zero_smul]]
  rw [InnerProductSpace.gramSchmidt_def, e, Sp.row, mulVec_sub, mulVec_single_one, mulVec_sum,
    map_sub, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun l hl => ?_)
  have coef := gsMu_gram (v := Sp.c G) (Finset.mem_Iio.1 hl)
  rw [Sp.gram_c hG] at coef
  rw [mulVec_smul, map_smul, coef, Submodule.starProjection_singleton, real_inner_comm]
  exact congrArg _ (ih l (Finset.mem_Iio.1 hl))

theorem cast_gsCoef {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ) (i j : Fin k) :
    ((gsCoef G i j : ℚ) : ℝ) = gsCoef (G.map P02.re) i j := by
  rw [gsCoef, gsCoef, ldlU_map, Matrix.inv_map_ringHom]
  rfl

theorem Rep.posDef_gram {n : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2} {ψ : Rep ℚ n} (hd : Data B τ2) (h : ψ.Valid) :
    (ψ.gram B τ2).PosDef := Matrix.posDef_map_ratCast_iff.1 (Rep.posDef_G hd h)

section
variable {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} {ψ : Rep ℚ n} (hd : Data B τ2) (h : ψ.Valid)
  (g : Fin m → Fin ψ.k → ℚ) {θ : ℚ}

theorem cast_checkS {k : ℕ} (g : Fin m → Fin k → ℚ) :
    (checkS (List.ofFn g)).map (Rat.castHom ℝ) = checkS (List.ofFn fun i j => P02.re (g i j)) := by
  ext a b
  simp [checkS, List.map_ofFn, List.sum_ofFn, Matrix.sum_apply, vecMulVec_apply]

include hd h

/-- By (Coordinates), the quadratic form of `Š - θ'² Γ⁻¹` is `‖Ĝ x‖² - θ'² ‖x‖²`. -/
theorem Rep.quad_checkS_sub (θ : ℚ) (x : ψ.V B τ2) :
    quad ((checkS (List.ofFn g) - θ ^ 2 • (ψ.gram B τ2)⁻¹).map (Rat.castHom ℝ)) (Sp.co x) =
      ‖rowMap (fun i => ψ.row B τ2 (g i)) x‖ ^ 2 - (θ * ‖x‖) ^ 2 := by
  have pd := Rep.posDef_G hd h
  have cast : (checkS (List.ofFn g) - θ ^ 2 • (ψ.gram B τ2)⁻¹).map (Rat.castHom ℝ) =
      checkS (List.ofFn fun i j => P02.re (g i j)) - (θ : ℝ) ^ 2 • (ψ.G B τ2)⁻¹ := by
    rw [← cast_checkS, Rep.G, Matrix.inv_map_ringHom]
    ext a b
    simp
  rw [cast, mul_pow _ ‖x‖, Sp.normSq_eq pd, map_sub, map_smul]
  exact congrArg (· - _) (Sp.normSq_rowMap pd _ x).symm

theorem Rep.isSymm_checkS_sub (θ : ℚ) : (checkS (List.ofFn g) - θ ^ 2 • (ψ.gram B τ2)⁻¹).IsSymm := by
  refine .sub ?_ (.smul (Rep.posDef_gram hd h).inv.isHermitian _)
  simp [IsSymm, checkS, List.map_ofFn, List.sum_ofFn, transpose_sum]

omit hd h in
/-- PAPER. P03 Section 11.1: `‖Ĝ x‖ ≥ θ' ‖x‖` for all `x` if and only if the rational matrix `Š - θ'² Γ⁻¹` is positive
semidefinite. -/
theorem Rep.posSemidef_checkS_sub_iff (hd : Data B τ2) (h : ψ.Valid) (g : Fin m → Fin ψ.k → ℚ) (hθ : 0 < θ) :
    (checkS (List.ofFn g) - θ ^ 2 • (ψ.gram B τ2)⁻¹).PosSemidef ↔
      ∀ x, θ * ‖x‖ ≤ ‖rowMap (fun i => ψ.row B τ2 (g i)) x‖ := by
  rw [← Matrix.posSemidef_map_ratCast_iff, posSemidef_iff_quad, and_iff_right ((Rep.isSymm_checkS_sub hd h g θ).map _),
    (Sp.co (Γ := ψ.G B τ2)).surjective.forall]
  refine forall_congr' fun x => ?_
  rw [Rep.quad_checkS_sub hd h, sub_nonneg, sq_le_sq₀ (by positivity) (norm_nonneg _)]

omit hd h in
/-- PAPER. P03 Section 11.1: for a rational vector `Y`, the least-squares solution `Ĝ⁺ Y` has the rational coordinates
`Š⁻¹ ∑ Y_i ǧ_i`. -/
theorem Rep.pinv_eq_pt (hd : Data B τ2) (h : ψ.Valid) (g : Fin m → Fin ψ.k → ℚ)
    (inj : Function.Injective (rowMap fun i => ψ.row B τ2 (g i))) (Y : Fin m → ℚ) :
    pinv (fun i => ψ.row B τ2 (g i)) (toSpace Y) =
      ψ.pt B τ2 ((checkS (List.ofFn g))⁻¹ *ᵥ ∑ i, Y i • g i) := by
  refine Sp.co.injective ((co_pinv (Rep.posDef_G hd h) _ inj _).trans ?_)
  rw [← cast_checkS, Matrix.inv_map_ringHom]
  ext j
  simp [Rep.pt, mulVec, dotProduct]

end

@[poly_side] theorem Rep.gsSq_gram_ne {n : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2} {ψ : Rep ℚ n} (hd : Data B τ2)
    (h : ψ.Valid) (j) : gsSq (ψ.gram B τ2) j ≠ 0 := (gsSq_pos (Rep.posDef_gram hd h) j).ne'

variable {Γ : Ctx} {n : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {τ2 : Γ.ι → ℚ} {ψ : ∀ i, Rep ℚ (n i)}

derive_poly checkS given (K := ℚ)

@[poly] theorem poly_glue {k : Γ.ι → ℕ} {x : ∀ i, Fin (k i) → ℚ} {z : ∀ i, Fin (n i - k i) → ℚ} (hn : PolyU Γ n)
    (hx : Poly Γ x) (hz : Poly Γ z) : Poly Γ fun i => glue (n := n i) (k i) (x i) (z i) := by poly [glue]

derive_poly roundP given (K := ℚ)
derive_poly extend

namespace Rep

private theorem ht_D {n : ℕ} (ψ : Rep ℚ n) (B : Matrix (Fin n) (Fin n) ℚ) :
    Ht (4 * leafCount B + leafCount ψ.U + n) (ψ.D B) :=
  ((Ht.inv_of_leafCount B).transpose.mul' (.intCast (abs_entry_le_leafCount ψ.U))).sub fun j k =>
    ⟨j, k.castLE ψ.le, rfl⟩

private theorem ht_gram {n : ℕ} (ψ : Rep ℚ n) (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) :
    Ht (leafCount τ2 + (2 * (4 * leafCount B + leafCount ψ.U + n) + n + 3 * leafCount ψ.W + 1)) (ψ.gram B τ2) :=
  have rows : Ht (leafCount ψ.W) ψ.Wm := P02.ht_rowsOf ψ.W
  have length := length_lt_leafCount ψ.W
  ((((ψ.ht_D B).transpose.mul' (ψ.ht_D B)).add (rows.transpose.mul' rows)).mono (by omega)).smul τ2

derive_poly start

@[poly] theorem poly_first : Poly Γ fun i => (ψ i).first := by poly [first]

variable (h : Poly Γ ψ)
include h

/-- The dimension in unary, from a representation. -/
@[poly_fwd] theorem poly_n : PolyU Γ n := Poly.un_dim (poly_U h).rows

@[poly] theorem poly_Wm : Poly Γ fun i => (ψ i).Wm := (poly_W h).list_get

derive_poly invT

/-- The indices below the rank, which is at most the dimension. -/
theorem polyEnum_k (hn : PolyU Γ n) : PolyEnum Γ fun i => Fin (ψ i).k :=
  .fin (.of_le (polyU_k h).toPoly hn fun i => (ψ i).le)

/-- `D` from `B^(-T)`. -/
theorem poly_D_of (hB : Poly Γ B) (inverse : Poly Γ fun i => (B i)⁻¹ᵀ) : Poly Γ fun i => (ψ i).D (B i) :=
  have hn := hB.enum_of_matrix
  have all : Poly Γ fun i => (ψ i).dAll (B i) := .matrix_mul (.const 1) hn inverse (poly_U h).matrix_intCast
  (Poly.submatrix hn (polyEnum_k h hn.un) all .var (by poly)).resize_ratHt hn.un.bd (hn.un.bd.of_le fun i => (ψ i).le)
    ((((PBd.const 4).mul hB.leafCount).add (poly_U h).leafCount).add hn.un.bd) fun i => (ψ i).ht_D (B i)

@[poly] theorem poly_D (hB : Poly Γ B) : Poly Γ fun i => (ψ i).D (B i) :=
  poly_D_of h hB (Poly.matrix_inv hB).transpose_sq

/-- `Γ` from `D`. -/
theorem poly_gram_of (hB : Poly Γ B) (hτ : Poly Γ τ2) (hD : Poly Γ fun i => (ψ i).D (B i)) :
    Poly Γ fun i => (ψ i).gram (B i) (τ2 i) :=
  have hn := hB.enum_of_matrix.un
  have hk := polyEnum_k h hn
  have rank : PBd Γ fun i => (ψ i).k := hn.bd.of_le fun i => (ψ i).le
  have basis := hB.leafCount
  have dual := Poly.matrix_mul (.const 1) hk (.transpose hk hD) hD
  have added := Poly.matrix_mul (.const 1) hk (.transpose hk (poly_Wm h)) (poly_Wm h)
  (Poly.smul_matrix hτ (dual.matrix_add added)).resize_ratHt rank rank (hτ.leafCount.add (by poly))
    fun i => (ψ i).ht_gram (B i) (τ2 i)

/-- `Γ` from `B^(-T)`. -/
theorem poly_gram_of_inv (hB : Poly Γ B) (hτ : Poly Γ τ2) (inverse : Poly Γ fun i => (B i)⁻¹ᵀ) :
    Poly Γ fun i => (ψ i).gram (B i) (τ2 i) :=
  (poly_D_of h hB inverse).share (poly_gram_of h.weaken hB.weaken hτ.weaken)

@[poly] theorem poly_gram (hB : Poly Γ B) (hτ : Poly Γ τ2) : Poly Γ fun i => (ψ i).gram (B i) (τ2 i) :=
  (poly_D h hB).share (poly_gram_of h.weaken hB.weaken hτ.weaken)

theorem poly_change' {U : ∀ i, Matrix (Fin (ψ i).k) (Fin (ψ i).k) ℤ} (hn : PolyU Γ n) (hU : Poly Γ U) :
    Poly Γ fun i => (ψ i).change (U i) := by
  have hk := polyEnum_k h hn
  have first := Poly.matrix_mul (.const 1) (.fin hn) (poly_U h) (extend.poly hn hU)
  poly [change]

derive_poly widen drop

end Rep

/-- (Bounded size) is decided with rational numbers, given `Γ`. -/
theorem poly_bounded {h : Γ.ι → ℕ} (hB : Poly Γ B) (hτ : Poly Γ τ2) (hψ : Poly Γ ψ) (hh : PolyU Γ h)
    (gram : Poly Γ fun i => (ψ i).gram (B i) (τ2 i)) : Poly Γ fun i => Bounded (B i) (τ2 i) (ψ i) (h i) := by
  have inverse := Rep.invT.poly hψ
  refine Poly.congr_iff (R := fun i => IsUnit (ψ i).U.det ∧ (ψ i).W.length ≤ 3 * n i ^ 2 ∧
    (((ψ i).gram (B i) (τ2 i) - ((2 : ℚ) ^ h i)⁻¹ • (1 : Matrix _ _ ℚ)).PosSemidef ∧
      ((2 : ℚ) ^ h i • (1 : Matrix _ _ ℚ) - (ψ i).gram (B i) (τ2 i)).PosSemidef) ∧
    leafCount (B i) ≤ h i ∧ leafCount (ψ i).U ≤ h i ∧ leafCount (ψ i).W ≤ h i ∧ leafCount (τ2 i) ≤ h i ∧
    ∀ j, ∑ l, |(ψ i).invT j l| ≤ 2 ^ h i) (by poly) fun i => ?_
  exact ⟨fun ⟨valid, rows, eigen, sizeB, sizeU, sizeW, sizeτ, inv⟩ =>
      ⟨valid, rows, eigen, sizeB, sizeU, sizeW, sizeτ, inv⟩,
    fun b => ⟨b.valid, b.rows, b.eigenQ, b.sizeB, b.sizeU, b.sizeW, b.sizeτ, b.inv⟩⟩

theorem Bounded.dim_le {n h : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 ψ} (hb : Bounded B τ2 ψ h) : n ≤ h :=
  ((Enumeration.card_fin _).ge.trans (card_lt_leafCount B.row).le).trans hb.sizeB

theorem Bounded.ht_gram {n h : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 ψ} (hb : Bounded B τ2 ψ h) :
    Ht (17 * h + 1) (ψ.gram B τ2) :=
  (ψ.ht_gram B τ2).mono (by grw [hb.sizeτ, hb.sizeB, hb.sizeU, hb.sizeW, hb.dim_le]; omega)

theorem Bounded.leafCount_le {n h : ℕ} {B : Matrix (Fin n) (Fin n) ℚ} {τ2 ψ} (hb : Bounded B τ2 ψ h) :
    leafCount ψ ≤ 3 * h + 1 := by
  have rank : leafCount (UnaryNumber.mk ψ.k) ≤ h + 1 :=
    (BinaryTree.size_ofUnary _).le.trans (Nat.succ_le_succ (ψ.le.trans hb.dim_le))
  grw [Rep.leafCount_eq, rank, hb.sizeU, hb.sizeW]
  omega

end QL.P03
