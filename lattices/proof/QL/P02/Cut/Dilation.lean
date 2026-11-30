/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Basis.Lists
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Num.Logs.Basic
import QL.Comb.Sums
import QL.Analysis.Matrix.OpNorm
public import QL.Lattice.Euclid.Stretch
import QL.P02.Cut.Filtration
public import QLStatement.P02.Lemmas.Notions
import QL.Comb.List.Basic
import QL.Comb.List.Fold
import QL.LinAlg.Positive.Relative
import QL.Lattice.Euclid.Section
import QL.Lattice.Slope.Hull
public import QL.LinAlg.Euclid.Norm

/-! # Paper 2: dilations (Definition 4.1, Lemmas 4.2 and 10.4) -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real Submodule Matrix

variable {n : ℕ}

theorem act_vecMulVec (a b y : Vec (Fin n)) : lin (vecMulVec a.ofLp b.ofLp) y = ⟪b, y⟫_ℝ • a := by
  ext i
  simp [lin, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, vecMulVec_apply, PiLp.inner_apply, Finset.mul_sum,
    mul_comm, mul_assoc]

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {M : Submodule ℤ F}

private theorem one_add_trace_le_det {ι : Type} [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosSemidef) :
    1 + Q.trace ≤ (1 + Q).det := by
  obtain ⟨P, a, d⟩ := exists_simDiag (A := 1) PosDef.one hQ.1
  have det := d.det_smul_sub 1 (-1)
  have trace := d.trace_inv_mul
  simp only [neg_smul, one_smul, sub_neg_eq_add, det_one, one_mul, neg_mul, inv_one, smul_eq_mul, mul_one] at det trace
  rw [det, trace]
  exact Finset.one_add_sum_le_prod_one_add fun i _ => d.nonneg hQ i

/-- Proof of Lemma 10.4: `det (D M) ≥ det (π_V D on V) det M`. -/
private theorem det_mul_covol_le (h : IsDiscreteLattice M) {f : F →ₗ[ℝ] F}
    (hf : Disjoint (linearSpan M) (LinearMap.ker f)) :
    (of fun i j => ⟪(stdOrthonormalBasis ℝ (linearSpan M) i : F), f (stdOrthonormalBasis ℝ (linearSpan M) j)⟫_ℝ).det *
      covolume M ≤
      covolume (linearImage f M) := by
  set u := stdOrthonormalBasis ℝ (linearSpan M)
  set E : Matrix _ _ ℝ := of fun i j => ⟪(u i : F), f (u j)⟫_ℝ
  have li : LinearIndependent ℝ fun i => f (u i) :=
    (u.orthonormal.linearIndependent.map' (linearSpan M).subtype (ker_subtype _)).map
      (hf.mono_left (span_le.2 (by rintro _ ⟨i, rfl⟩; exact (u i).2)))
  have le : (Eᵀ * E).det ≤ (gram ℝ fun i => f (u i)).det := by
    refine (posSemidef_transpose_mul E).det_mono (PosSemidef.of_dotProduct_mulVec_nonneg
      ((isHermitian_gram ..).sub (posSemidef_transpose_mul E).1) fun c => ?_)
    have e : E *ᵥ c = fun i => ⟪∑ j, c j • f (u j), (u i : F)⟫_ℝ := by
      ext i; simp [E, mulVec, dotProduct, sum_inner, inner_smul_left, real_inner_comm, mul_comm]
    rw [star_trivial, sub_mulVec, dotProduct_sub, ← quad_apply, quad_gram, ← mulVec_mulVec, dotProduct_mulVec,
      vecMul_transpose, e, sub_nonneg]
    simp only [dotProduct, ← sq]
    rw [OrthonormalBasis.sum_sq_inner_coe]
    gcongr
    exact norm_starProjection_apply_le _ _
  refine le_of_sq_le_sq (h := ?_) (h.isLat_linearImage hf).covol_pos.le
  rw [h.covol_linearImage_sq_gram hf u, mul_pow]
  gcongr
  simpa [sq] using le

end

/-- PAPER. P02 Definition 4.1: the number `p`. -/
theorem roundBits_eq (hn : 1 ≤ n) : (roundBits n : ℤ) = ⌈logb 2 (40 * n ^ (3 / 2 : ℝ))⌉ := by
  have key (k : ℕ) : logb 2 (40 * n ^ (3 / 2 : ℝ)) ≤ k ↔ 1600 * n ^ 3 ≤ 4 ^ k := ⟨fun _ => by logs, fun _ => by logs⟩
  have pos : 0 ≤ logb 2 (40 * n ^ (3 / 2 : ℝ)) := by logs
  rw [← Int.natCast_ceil_eq_ceil pos, Nat.cast_inj]
  exact eq_of_forall_ge_iff fun k => by rw [roundBits, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le, key]

theorem matR_dil (a : QVec n) : matR (dil a) = dil (toSpace a).ofLp := by
  ext i j
  simp [dil, vecMulVec_apply, dotProduct, one_apply, apply_ite (Rat.cast : ℚ → ℝ)]

theorem supNorm_cast (a : QVec n) : supNorm (toSpace a).ofLp = (supNorm a : ℚ) := by
  have (l : List ℚ) : (l.map (↑)).foldr max (0 : ℝ) = (l.foldr max 0 : ℚ) := by induction l <;> simp [*]
  rw [supNorm, supNorm, ← this, List.map_ofFn]
  congr 2
  ext
  simp

private theorem supNorm_spec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a : Fin n → K} (ha : a ≠ 0) :
    (∀ i, |a i| ≤ supNorm a) ∧ ∃ i, supNorm a = |a i| ∧ a i ≠ 0 := by
  have le (i) : |a i| ≤ supNorm a := Crypto.le_foldr_max (List.mem_ofFn.2 ⟨i, rfl⟩)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 ha
  have pos : 0 < supNorm a := (abs_pos.2 hj).trans_le (le j)
  refine ⟨le, (List.foldr_max_eq_or_mem _ 0).elim (fun e => (pos.ne' e).elim) fun h => ?_⟩
  obtain ⟨i, e⟩ := List.mem_ofFn.1 h
  exact ⟨i, e.symm, abs_pos.1 (e ▸ pos)⟩

theorem abs_div_supNorm_le {a : QVec n} (ha : a ≠ 0) (i) : |a i / supNorm a| ≤ 1 := by
  obtain ⟨le, j, e, ne⟩ := supNorm_spec ha
  have : 0 < supNorm a := e ▸ abs_pos.2 ne
  rw [abs_div, abs_of_pos this, div_le_one this]
  exact le i

variable {a : Vec (Fin n)} {M : Submodule ℤ (Vec (Fin n))}

theorem lin_dil (a : Vec (Fin n)) : lin (dil a.ofLp) = stretch a 2 := by
  refine LinearMap.ext fun y => ?_
  rw [dil, lin, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lin_one, act_vecMulVec,
    ← EuclideanSpace.norm_sq_eq_dot,
    smul_smul, stretch_apply, div_eq_inv_mul]
  norm_num

/-- PAPER. P02 Definition 4.1: `Dil_a` multiplies `a` by `2` and fixes every vector orthogonal to `a`. -/
theorem dil_self_and_fixed {a : Vec (Fin n)} (ha : a ≠ 0) :
    lin (dil a.ofLp) a = (2 : ℝ) • a ∧ ∀ y, ⟪a, y⟫_ℝ = 0 → lin (dil a.ofLp) y = y :=
  ⟨lin_dil a ▸ stretch_self ha 2, fun y orth => by simp [lin_dil, stretch_apply, orth]⟩

theorem injective_of_le {f : Vec (Fin n) →ₗ[ℝ] Vec (Fin n)} (h : ∀ y, ‖y‖ ≤ ‖f y‖) : Function.Injective f :=
  (injective_iff_map_eq_zero f).2 fun y e => by simpa [e] using h y

theorem disjoint_ker_of_le {f : Vec (Fin n) →ₗ[ℝ] Vec (Fin n)} (h : ∀ y, ‖y‖ ≤ ‖f y‖) (W : Submodule ℝ (Vec (Fin n))) :
    Disjoint W (LinearMap.ker f) :=
  LinearMap.ker_eq_bot.2 (injective_of_le h) ▸ disjoint_bot_right

/-- PAPER. P02 Lemma 4.2, norms. -/
theorem norm_dil (ha : a ≠ 0) (y : Vec (Fin n)) : ‖lin (dil a.ofLp) y‖ ^ 2 = ‖y‖ ^ 2 + 3 * ⟪a, y⟫_ℝ ^ 2 / ‖a‖ ^ 2 ∧
    ‖y‖ ≤ ‖lin (dil a.ofLp) y‖ ∧ ‖lin (dil a.ofLp) y‖ ≤ 2 * ‖y‖ :=
  lin_dil a ▸ ⟨norm_stretch_sq ha (by norm_num) y, norm_stretch_mem ha one_le_two y⟩

/-- PAPER. P02 Lemma 4.2, determinants. -/
theorem covol_dil (ha : a ≠ 0) (h : IsDiscreteLattice M) :
    covolume (linearImage (lin (dil a.ofLp)) M) = √(1 + 3 * ‖(linearSpan M).starProjection a‖ ^ 2 / ‖a‖ ^ 2) *
      covolume M := by
  rw [lin_dil, covol_stretch ha h two_ne_zero (μ := 3) (by norm_num), mul_div_assoc]

/-- The vector that Algorithm 4.4 computes is a rounded vector. -/
theorem isRounded_rounded [Ties] (a : QVec n) : IsRounded (toSpace a) (rounded a) := fun i => ⟨_, rfl, fun z => by
  have nearest := (Rat.cast_le (K := ℝ)).2 (Ties.nearest a i (a i / supNorm a * 2 ^ roundBits n) z)
  rw [supNorm_cast]
  push_cast at nearest
  exact nearest⟩

variable {a' : QVec n}

/-- Proof of Lemma 4.2: `‖a' - a₁‖ ≤ √n 2^(-p-1) ≤ 1 / (80 n)` for `a₁ = a / ‖a‖_∞`. -/
private theorem norm_rounded_sub_le (hn : 2 ≤ n) (ha' : IsRounded a a') :
    ‖toSpace a' - (supNorm a.ofLp)⁻¹ • a‖ ≤ 1 / (80 * n) := by
  have bits : (1600 * n ^ 3 : ℝ) ≤ 4 ^ roundBits n := mod_cast Nat.le_pow_clog (by norm_num : 1 < 4) (1600 * n ^ 3)
  have entry (i) : |(toSpace a' - (supNorm a.ofLp)⁻¹ • a) i| ≤ 1 / 2 / 2 ^ roundBits n := by
    obtain ⟨z, hz, nearest⟩ := ha' i
    set x := a i / supNorm a.ofLp * 2 ^ roundBits n with hx
    have error : (toSpace a' - (supNorm a.ofLp)⁻¹ • a) i = -(x - z) / 2 ^ roundBits n := by
      simp [hz, hx]; field_simp
    grw [error, abs_div, abs_neg, abs_pow, abs_two, nearest, abs_sub_round]
  calc _ ≤ √n * (1 / 2 / 2 ^ roundBits n) :=
        (PiLp.norm_le_sqrt_card_mul (by positivity) entry).trans_eq (by rw [Fintype.card_fin])
    _ ≤ 1 / (80 * n) := by logs

/-- The unit vectors in the directions of `x` and `y` differ by at most `2 ‖x - y‖` if `‖y‖ ≥ 1`. -/
private theorem norm_unit_sub_le {x y : Vec (Fin n)} (hx : 0 < ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 2 * ‖x - y‖ := by
  have e : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y = ‖y‖⁻¹ • ((x - y) + ((‖y‖ - ‖x‖) / ‖x‖) • x) := by
    have : ‖y‖ ≠ 0 := by positivity
    match_scalars <;> field_simp
    ring
  have t := norm_add_le (x - y) (((‖y‖ - ‖x‖) / ‖x‖) • x)
  rw [norm_smul _ x, norm_div, norm_norm, div_mul_cancel₀ _ hx.ne', norm_eq_abs] at t
  rw [e, norm_smul, norm_of_nonneg (by positivity), ← one_mul (2 * _)]
  gcongr
  exacts [inv_le_one_of_one_le₀ hy, by linarith [abs_norm_sub_norm_le y x, norm_sub_rev y x]]

/-- Rounding changes the direction by at most `1 / (40 n)`. -/
private theorem norm_unit_rounded_sub_le (hn : 2 ≤ n) (ha : a ≠ 0) (ha' : IsRounded a a') :
    0 < ‖toSpace a'‖ ∧ ‖‖toSpace a'‖⁻¹ • toSpace a' - ‖a‖⁻¹ • a‖ ≤ 1 / (40 * n) := by
  obtain ⟨-, i₀, sup, ne⟩ := supNorm_spec (a := a.ofLp) (by simpa using ha)
  have sup_pos : 0 < supNorm a.ofLp := sup ▸ abs_pos.2 ne
  have near := norm_rounded_sub_le hn ha'
  generalize toSpace a' = a' at near ⊢
  set a₁ := (supNorm a.ofLp)⁻¹ • a with ha₁
  have one_le : 1 ≤ ‖a₁‖ := by
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le a₁ i₀)
    simp [ha₁, sup, ne]
  have small : 1 / (80 * n : ℝ) ≤ 1 / 160 := by logs
  have pos : 0 < ‖a'‖ := by linarith [norm_sub_norm_le a₁ a', norm_sub_rev a₁ a']
  have same : ‖a‖⁻¹ • a = ‖a₁‖⁻¹ • a₁ := by
    rw [ha₁, norm_smul, smul_smul, norm_of_nonneg (inv_pos.2 sup_pos).le]
    congr 1
    field_simp
  refine ⟨pos, ?_⟩
  grw [same, norm_unit_sub_le pos one_le, near]
  exact le_of_eq (by ring)

/-- The proof of Lemma 4.2: the rounded vector of a vector of `V` that is nearly orthogonal to `W`. -/
theorem rounded_spec (hn : 2 ≤ n) (ha : a ≠ 0) (ha' : IsRounded a a') {V W : Submodule ℝ (Vec (Fin n))} (mem : a ∈ V)
    (near : NearOrth a W) : a' ≠ 0 ∧ 79 / 80 * ‖toSpace a'‖ ≤ ‖V.starProjection (toSpace a')‖ ∧
      ∀ y ∈ W, |⟪toSpace a', y⟫_ℝ| ≤ 0.15 / n * ‖toSpace a'‖ * ‖y‖ := by
  obtain ⟨pos, close⟩ := norm_unit_rounded_sub_le hn ha ha'
  have an : 0 < ‖a‖ := norm_pos_iff.2 ha
  refine ⟨fun e => by simp [e] at pos, ?_⟩
  generalize toSpace a' = a' at pos close ⊢
  set δ := ‖a'‖⁻¹ • a' - ‖a‖⁻¹ • a with hδ
  have ea : a' = ‖a'‖ • (‖a‖⁻¹ • a + δ) := by rw [hδ, add_sub_cancel, smul_smul, mul_inv_cancel₀ pos.ne', one_smul]
  have un : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ an.ne']
  refine ⟨?_, fun y hy => ?_⟩
  · conv_rhs => rw [ea, map_smul, map_add, starProjection_eq_self_iff.2 (V.smul_mem _ mem), norm_smul, norm_norm]
    rw [mul_comm]
    gcongr
    have triangle : 1 - ‖V.starProjection δ‖ ≤ ‖‖a‖⁻¹ • a + V.starProjection δ‖ := by
      simpa [un] using norm_sub_norm_le (‖a‖⁻¹ • a) (-V.starProjection δ)
    have small : 1 / (40 * n : ℝ) ≤ 1 / 80 := by logs
    linarith [V.norm_starProjection_apply_le δ]
  · conv_lhs => rw [ea, real_inner_smul_left, inner_add_left, real_inner_smul_left, abs_mul, abs_norm]
    have exact : |‖a‖⁻¹ * ⟪a, y⟫_ℝ| ≤ 1 / (8 * n) * ‖y‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.2 an), inv_mul_le_iff₀ an]
      exact (near y hy).trans_eq (by ring)
    have error : |⟪δ, y⟫_ℝ| ≤ 1 / (40 * n) * ‖y‖ := (abs_real_inner_le_norm δ y).trans (by gcongr)
    grw [abs_add_le, exact, error]
    exact le_of_eq (by ring)

section
variable [Ties] {a : QVec n} {i : Fin n} {x : ℚ} {z : ℤ}

private theorem near_le (h : x ≤ z) : Ties.near a i x ≤ z := (Int.cast_le (R := ℚ)).1 <| by
  linarith [neg_le_abs (x - Ties.near a i x), Ties.nearest a i x z, abs_of_nonpos (sub_nonpos.2 h)]

private theorem le_near (h : z ≤ x) : z ≤ Ties.near a i x := (Int.cast_le (R := ℚ)).1 <| by
  linarith [le_abs_self (x - Ties.near a i x), Ties.nearest a i x z, abs_of_nonneg (sub_nonneg.2 h)]

theorem near_intCast : Ties.near a i z = z := le_antisymm (near_le le_rfl) (le_near le_rfl)

theorem rounded_ne_zero (ha : a ≠ 0) : rounded a ≠ 0 := by
  obtain ⟨-, i, e, ne⟩ := supNorm_spec ha
  refine Function.ne_iff.2 ⟨i, div_ne_zero ?_ (by positivity)⟩
  rw [e]
  rcases ne.lt_or_gt with h | h
  · rw [abs_of_neg h, div_neg, div_self ne,
      show (-1 * 2 ^ roundBits n : ℚ) = (-2 ^ roundBits n : ℤ) by simp, near_intCast]
    simp
  · rw [abs_of_pos h, div_self ne, show (1 * 2 ^ roundBits n : ℚ) = (2 ^ roundBits n : ℤ) by simp, near_intCast]
    simp

/-- Proof of Theorem 4.5 (a): the rounded vectors lie in `2^(-p) ℤ^n ∩ [-1, 1]^n`. -/
theorem rounded_mem (ha : a ≠ 0) (j) : (∃ z : ℤ, rounded a j = z / 2 ^ roundBits n) ∧ |rounded a j| ≤ 1 := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  obtain ⟨above, below⟩ := abs_le.1 (abs_div_supNorm_le ha j)
  have p : (0 : ℚ) < 2 ^ roundBits n := by positivity
  have upper : Ties.near a j (a j / supNorm a * 2 ^ roundBits n) ≤ 2 ^ roundBits n :=
    near_le (by push_cast; exact mul_le_of_le_one_left p.le below)
  have lower : -2 ^ roundBits n ≤ Ties.near a j (a j / supNorm a * 2 ^ roundBits n) :=
    le_near (mod_cast (neg_one_mul _).ge.trans (mul_le_mul_of_nonneg_right above p.le))
  rw [rounded, abs_div, abs_of_pos p, div_le_one p]
  exact_mod_cast abs_le.2 ⟨lower, upper⟩

end

/-- Proof of Theorem 4.5 (a): `Dil_a⁻¹ = Id - a aᵀ / 2 ‖a‖²`. -/
theorem dil_inv {a : QVec n} (ha : a ≠ 0) : (dil a)⁻¹ = 1 - (2 * normSq a)⁻¹ • vecMulVec a a := by
  have : a ⬝ᵥ a ≠ 0 := dotProduct_self_eq_zero.not.2 ha
  refine inv_eq_right_inv ?_
  simp only [dil, normSq, add_mul, mul_sub, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]
  match_scalars
  · rfl
  · field_simp; ring

/-- PAPER. P02 Lemma 4.2, last claim. -/
theorem dil_rounded (hn : 2 ≤ n) (ha : a ≠ 0) (ha' : IsRounded a a') (h : IsDiscreteLattice M) {ε s : ℝ}
    (mem : a ∈ linearSpan M) (near : NearOrth a (linearSpan (smoothTerm ε M s))) :
    1.98 * covolume M ≤ covolume (linearImage (lin (matR (dil a'))) M) ∧
      ∀ y ∈ linearSpan (smoothTerm ε M s), ‖lin (matR (dil a')) y‖ ^ 2 ≤ (1 + 0.07 / n ^ 2) * ‖y‖ ^ 2 := by
  obtain ⟨ne, projected, inner⟩ := rounded_spec hn ha ha' mem near
  have ne' := vecR_ne_zero ne
  have pos : 0 < ‖toSpace a'‖ := norm_pos_iff.2 ne'
  rw [matR_dil]
  clear ha' ne
  generalize toSpace a' = a' at *
  refine ⟨?_, fun y hy => ?_⟩
  · rw [covol_dil ne' h, mul_div_assoc, ← div_pow]
    gcongr
    calc 1.98 ≤ √(1 + 3 * (79 / 80) ^ 2) := le_sqrt_of_sq_le (by norm_num)
      _ ≤ √(1 + 3 * (‖(linearSpan M).starProjection a'‖ / ‖a'‖) ^ 2) := by grw [(le_div_iff₀ pos).2 projected]
  · have along : ⟪a', y⟫_ℝ ^ 2 / ‖a'‖ ^ 2 ≤ 0.15 ^ 2 * (‖y‖ ^ 2 / n ^ 2) := by logs [inner y hy]
    calc _ = ‖y‖ ^ 2 + 3 * (⟪a', y⟫_ℝ ^ 2 / ‖a'‖ ^ 2) := by rw [(norm_dil ne' y).1, mul_div_assoc]
      _ ≤ ‖y‖ ^ 2 + 3 * 0.15 ^ 2 * (‖y‖ ^ 2 / n ^ 2) := by linarith
      _ ≤ ‖y‖ ^ 2 + 0.07 * (‖y‖ ^ 2 / n ^ 2) := by gcongr; norm_num
      _ = _ := by ring

/-- After Definition 4.1: no nonzero vector of a subspace is nearly orthogonal to it. -/
theorem NearOrth.eq_zero (hn : 1 ≤ n) {W : Submodule ℝ (Vec (Fin n))} (h : NearOrth a W) (mem : a ∈ W) : a = 0 := by
  have small : ‖a‖ ^ 2 ≤ 1 / 8 * ‖a‖ ^ 2 :=
    calc ‖a‖ ^ 2 = |⟪a, a⟫_ℝ| := by rw [real_inner_self_eq_norm_sq, abs_sq]
      _ ≤ 1 / (8 * n) * ‖a‖ * ‖a‖ := h a mem
      _ ≤ 1 / 8 * ‖a‖ ^ 2 := by logs
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg ‖a‖]))

theorem NearOrth.mono {W W' : Submodule ℝ (Vec (Fin n))} (h : NearOrth a W) (le : W' ≤ W) : NearOrth a W' :=
  fun y hy => h y (le hy)

attribute [sign] IsRoot

variable {N : ℕ} {X : QMat n}

theorem IsMod.isInv (h : IsMod X M) : IsInv X (linearSpan M) := by
  exact (linearSpan_linearImage ..).symm.trans (congrArg (linearSpan ·) h)

theorem IsRoot.matR_pow (hX : IsRoot N X) : matR X ^ N = -1 := map_pow_eq_neg_one _ hX.pow

theorem IsRoot.inner_lin (hX : IsRoot N X) (y z : Vec (Fin n)) : ⟪lin (matR X) y, lin (matR X) z⟫_ℝ = ⟪y, z⟫_ℝ := by
  rw [Matrix.inner_lin, ← lin_mul, ← transpose_map, ← Matrix.map_mul, hX.orth,
    Matrix.map_one _ (map_zero _) (map_one _), lin_one]

theorem IsRoot.norm_act (hX : IsRoot N X) (y : Vec (Fin n)) : ‖lin (matR X) y‖ = ‖y‖ := by
  rw [norm_eq_sqrt_real_inner, hX.inner_lin, ← norm_eq_sqrt_real_inner]

theorem IsRoot.inner_act_pow (hX : IsRoot N X) (j : ℕ) (y z : Vec (Fin n)) :
    ⟪lin (matR X ^ j) y, lin (matR X ^ j) z⟫_ℝ = ⟪y, z⟫_ℝ := by
  induction j with
  | zero => simp only [pow_zero, lin_one]
  | succ j ih => rw [pow_succ', lin_mul, lin_mul, hX.inner_lin, ih]

theorem IsRoot.norm_act_pow (hX : IsRoot N X) (j : ℕ) (y : Vec (Fin n)) : ‖lin (matR X ^ j) y‖ = ‖y‖ := by
  rw [norm_eq_sqrt_real_inner, hX.inner_act_pow, ← norm_eq_sqrt_real_inner]

theorem IsInv.exists_pow {W : Submodule ℝ (Vec (Fin n))} (h : IsInv X W) (j : ℕ) {w} (hw : w ∈ W) :
    ∃ w' ∈ W, lin (matR X ^ j) w' = w := by
  induction j generalizing w with
  | zero => exact ⟨w, hw, by rw [pow_zero, lin_one]⟩
  | succ j ih =>
    obtain ⟨v, hv, rfl⟩ := h.ge hw
    obtain ⟨w', hw', rfl⟩ := ih hv
    exact ⟨w', hw', by rw [pow_succ', lin_mul]⟩

private theorem act_pow_mem {σ : Type} [SetLike σ (Vec (Fin n))] {W : σ} (h : ∀ w ∈ W, lin (matR X) w ∈ W) (j : ℕ) {w}
    (hw : w ∈ W) : lin (matR X ^ j) w ∈ W := by
  induction j with
  | zero => rwa [pow_zero, lin_one]
  | succ j ih => rw [pow_succ', lin_mul]; exact h _ ih

theorem IsInv.pow_mem {W : Submodule ℝ (Vec (Fin n))} (h : IsInv X W) (j : ℕ) {w} (hw : w ∈ W) :
    lin (matR X ^ j) w ∈ W := act_pow_mem (fun w hw => h.le ⟨w, hw, rfl⟩) j hw

theorem IsMod.pow_mem (h : IsMod X M) (j : ℕ) {w} (hw : w ∈ M) : lin (matR X ^ j) w ∈ M :=
  act_pow_mem (fun w hw => h.le ⟨w, hw, rfl⟩) j hw

theorem IsRoot.isMod_of_le (hX : IsRoot N X) (h : IsDiscreteLattice M) (le : linearImage (lin (matR X)) M ≤ M) :
    IsMod X M :=
  h.eq_of_covol_le le (h.rk_linearImage (disjoint_ker_of_le (fun y => (hX.norm_act y).ge) _))
    (h.isometric_linearImage fun y _ => hX.norm_act y).covol_eq.le

/-- `π_V` commutes with `x` if `V` is invariant. -/
theorem IsInv.starProjection_pow {W : Submodule ℝ (Vec (Fin n))} (hX : IsRoot N X) (h : IsInv X W) (j : ℕ) (y) :
    W.starProjection (lin (matR X ^ j) y) = lin (matR X ^ j) (W.starProjection y) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero (h.pow_mem j (starProjection_apply_mem ..)) fun w hw => ?_
  obtain ⟨w, hw', rfl⟩ := h.exists_pow j hw
  rw [← map_sub, hX.inner_act_pow]
  exact starProjection_inner_eq_zero y w hw'

/-- P02 (10.1), for every root `X`; printed form: `isMod_smoothTerm`. -/
theorem IsMod.smoothTerm (hX : IsRoot N X) (hM : IsDiscreteLattice M) (h : IsMod X M) {ε s : ℝ} (hε : 0 < ε)
    (hε' : ε < 1) (hs : 0 < s) : IsMod X (smoothTerm ε M s) := by
  have le := img_smoothTerm_le hε hε' hM hs one_pos (disjoint_ker_of_le (fun y => (hX.norm_act y).ge) _)
    fun y _ => by rw [hX.norm_act, one_mul]
  exact hX.isMod_of_le (hM.mono (smoothTerm_le ..)) (le.trans_eq (congrArg₂ _ h (one_mul s)))

theorem matR_dilO (a : QVec n) : matR (dilO N X a) = dilO N (matR X) (toSpace a).ofLp := by
  ext i j
  simp [dilO, ← Matrix.map_pow, Matrix.sum_apply, vecMulVec_apply, mulVec, dotProduct, one_apply,
    apply_ite (Rat.cast : ℚ → ℝ)]

/-- `H_a` -/
private noncomputable def hMat (N : ℕ) (X : QMat n) (a : Vec (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (N * ‖a‖ ^ 2)⁻¹ • ∑ j ∈ Finset.range N, vecMulVec (lin (matR X ^ j) a).ofLp (lin (matR X ^ j) a).ofLp

private theorem dilO_eq : dilO N (matR X) a.ofLp = 1 + hMat N X a := by
  rw [dilO, ← EuclideanSpace.norm_sq_eq_dot]
  rfl

private theorem posSemidef_hMat : (hMat N X a).PosSemidef := (posSemidef_sum_vecMulVec ..).smul (by positivity)

private theorem quad_hMat (y : Vec (Fin n)) :
    quad (hMat N X a) y = (N * ‖a‖ ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ⟪lin (matR X ^ j) a, y⟫_ℝ ^ 2 := by
  simp only [hMat, map_smul, Pi.smul_apply, smul_eq_mul, quad_sum_vecMulVec, EuclideanSpace.inner_eq_dot]

private theorem quad_hMat_le (hX : IsRoot N X) (ha : a ≠ 0) {θ : ℝ} {y : Vec (Fin n)}
    (h : ∀ j, |⟪lin (matR X ^ j) a, y⟫_ℝ| ≤ θ * ‖a‖ * ‖y‖) : quad (hMat N X a) y ≤ θ ^ 2 * ‖y‖ ^ 2 := by
  rw [quad_hMat, inv_mul_le_iff₀ (by positivity)]
  refine (Finset.sum_le_card_nsmul _ _ ((θ * ‖a‖ * ‖y‖) ^ 2) fun j _ => ?_).trans_eq (by simp; ring)
  exact sq_le_sq.2 ((h j).trans (le_abs_self _))

private theorem quad_hMat_le_norm_sq (hX : IsRoot N X) (ha : a ≠ 0) (y : Vec (Fin n)) :
    quad (hMat N X a) y ≤ ‖y‖ ^ 2 := by
  simpa using quad_hMat_le hX ha (θ := 1) (y := y) fun j => by
    rw [one_mul, ← hX.norm_act_pow j a]; exact abs_real_inner_le_norm ..

open scoped MatrixOrder in
/-- `0 ≤ H_a ≤ Id` gives `H_a² ≤ H_a`. -/
private theorem norm_hMat_sq_le (hX : IsRoot N X) (ha : a ≠ 0) (w : Vec (Fin n)) :
    ‖lin (hMat N X a) w‖ ^ 2 ≤ quad (hMat N X a) w := by
  have le_one : hMat N X a ≤ 1 := le_of_quad posSemidef_hMat.isSymm isSymm_one fun y => by
    simpa only [EuclideanSpace.norm_sq_eq_dot, quad_one] using quad_hMat_le_norm_sq hX ha (.toLp 2 y)
  exact (EuclideanSpace.norm_sq_eq_dot _).trans_le (posSemidef_hMat.mulVec_sq_le le_one w)

private theorem norm_dilO_sq (y : Vec (Fin n)) :
    ‖lin (dilO N (matR X) a.ofLp) y‖ ^ 2 = ‖y‖ ^ 2 + 2 * quad (hMat N X a) y + ‖lin (hMat N X a) y‖ ^ 2 := by
  rw [dilO_eq, lin, map_add, LinearMap.add_apply, lin_one, norm_add_sq_real, quad_eq_inner]

private theorem norm_dilO (hX : IsRoot N X) (ha : a ≠ 0) (y) :
    ‖y‖ ≤ ‖lin (dilO N (matR X) a.ofLp) y‖ ∧ ‖lin (dilO N (matR X) a.ofLp) y‖ ≤ 2 * ‖y‖ := by
  refine ⟨le_of_sq_le_sq (h := ?_) (norm_nonneg _), le_of_sq_le_sq (h := ?_) (by positivity)⟩ <;> rw [norm_dilO_sq]
  · linarith [sq_nonneg ‖lin (hMat N X a) y‖,
      Matrix.PosSemidef.quad_nonneg (posSemidef_hMat (N := N) (X := X) (a := a)) y]
  · linarith [norm_hMat_sq_le hX ha y, quad_hMat_le_norm_sq hX ha y]

/-- Conjugation by `x` permutes the summands of `H_a`. -/
private theorem commute_dilO (hX : IsRoot N X) : Commute (dilO N (matR X) a.ofLp) (matR X) := by
  let g (j : ℕ) := vecMulVec (lin (matR X ^ j) a).ofLp (lin (matR X ^ j) a).ofLp
  have shift (j) : matR X * g j = g (j + 1) * matR X := by
    simp only [g, pow_succ', lin_mul, lin_apply (A := matR X), mul_vecMulVec, vecMulVec_mul, vecMul_mulVec,
      ← transpose_map, ← Matrix.map_mul, hX.orth, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one]
  have period : g N = g 0 := by
    simp only [g, hX.matR_pow]
    simp [lin]
  have permute : ∑ j ∈ Finset.range N, g (j + 1) = ∑ j ∈ Finset.range N, g j := by
    rw [← add_left_inj (g 0), ← Finset.sum_range_succ', Finset.sum_range_succ, period]
  refine dilO_eq ▸ (Commute.one_left _).add_left (.smul_left (Eq.symm ?_) _)
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => shift j, ← Finset.sum_mul, permute]

/-- On an invariant space, `H_a` is positive semidefinite with trace `‖π_V a‖² / ‖a‖²`. -/
private theorem le_covol_dilO (hX : IsRoot N X) (ha : a ≠ 0) (h : IsDiscreteLattice M) (hm : IsMod X M) :
    (1 + ‖(linearSpan M).starProjection a‖ ^ 2 / ‖a‖ ^ 2) * covolume M ≤
      covolume (linearImage (lin (dilO N (matR X) a.ofLp)) M) := by
  refine le_trans ?_ (det_mul_covol_le h (disjoint_ker_of_le (fun y => (norm_dilO hX ha y).1) _))
  set u := stdOrthonormalBasis ℝ (linearSpan M)
  let Q := of (fun i => (u i : Vec _).ofLp) * hMat N X a * (of fun i => (u i : Vec _).ofLp)ᵀ
  have entry (i j) : Q i j = ⟪(u i : Vec _), lin (hMat N X a) (u j)⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_dot, lin_apply, dotProduct_mulVec]
    rfl
  have e : (of fun i j => ⟪(u i : Vec _), lin (dilO N (matR X) a.ofLp) (u j)⟫_ℝ) = 1 + Q := by
    ext i j
    rw [of_apply, dilO_eq, lin, map_add, LinearMap.add_apply, lin_one, inner_add_right, ← coe_inner,
      orthonormal_iff_ite.1 u.orthonormal i j, Matrix.add_apply, entry, one_apply]
  have tr : Q.trace = ‖(linearSpan M).starProjection a‖ ^ 2 / ‖a‖ ^ 2 := by
    simp only [trace, diag, entry, ← quad_eq_inner, quad_hMat, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [OrthonormalBasis.sum_sq_inner_coe, hm.isInv.starProjection_pow hX, hX.norm_act_pow]
    simp; field_simp
  rw [e, ← tr]
  gcongr
  exact one_add_trace_le_det (posSemidef_hMat.conj _)

/-- PAPER. P02 Lemma 10.4, for every orthogonal `X` with `X^N = -1`; printed form: `dilO_xMatrix`. -/
theorem dilO_spec (hX : IsRoot N X) (ha : a ≠ 0) : Commute (dilO N (matR X) a.ofLp) (matR X) ∧
    (∀ y, ‖y‖ ≤ ‖lin (dilO N (matR X) a.ofLp) y‖ ∧ ‖lin (dilO N (matR X) a.ofLp) y‖ ≤ 2 * ‖y‖) ∧
    (∀ M, IsDiscreteLattice M → IsMod X M →
      (1 + ‖(linearSpan M).starProjection a‖ ^ 2 / ‖a‖ ^ 2) * covolume M ≤
        covolume (linearImage (lin (dilO N (matR X) a.ofLp)) M)) ∧
    ∀ W θ, IsInv X W → (∀ w ∈ W, |⟪a, w⟫_ℝ| ≤ θ * ‖a‖ * ‖w‖) →
      ∀ w ∈ W, ‖lin (dilO N (matR X) a.ofLp) w‖ ^ 2 ≤ (1 + 3 * θ ^ 2) * ‖w‖ ^ 2 := by
  refine ⟨commute_dilO hX, norm_dilO hX ha, fun M => le_covol_dilO hX ha, fun W θ hW h w hw => ?_⟩
  have form : quad (hMat N X a) w ≤ θ ^ 2 * ‖w‖ ^ 2 := quad_hMat_le hX ha fun j => by
    obtain ⟨w, hw', rfl⟩ := hW.exists_pow j hw
    rw [hX.inner_act_pow, hX.norm_act_pow]
    exact h w hw'
  rw [norm_dilO_sq]
  linarith [norm_hMat_sq_le hX ha w]

end QL.P02
