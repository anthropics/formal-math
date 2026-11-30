/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.MV13.FastTime
import QL.Close.Memory.Stored
import QL.Run.Long.Rules.Trees
import QL.Run.Texts.Course
public import QL.Cited.GN08.Poly
import QL.Algo.Lattice.Rat.Covering
import QL.LinAlg.Matrix.Denominator
import QL.Data.ZModule.Vectors
import QL.Cited.GN08.Reduce
public import QL.Cited.MV13.Fast
public import QL.Run.Memory.Stored.Basic
public import QL.Cited.MV13.Time
import QL.Data.Matrix.Definite
import QL.LinAlg.Matrix.Inverse
public import QL.LinAlg.Gram.Reversed

/-! # The optimized algorithm [MV13, Lemmas 2.1, 5.1, Theorem 5.4, Corollary 5.5]

With two blocks the first vector of every projection is short; this gives Lemma 2.1. -/

public section

namespace QL.MV13

open Voronoi Slide Matrix Pointwise
open Finset

variable {n k j : ℕ} {P H : Matrix (Fin n) (Fin n) ℚ}

/-! ## Slide reduction with two blocks -/

private theorem quadZ_resizeVec {m : ℕ} (h : m ≤ n) (z : Fin m → ℤ) : quadZ P (resizeVec n z) = quadZ (lead P h) z := by
  simpa [far, quadZ, ← Pi.zero_def, quad_neg] using far_resizeVec (Q := P) h (s := 0) (fun _ _ => rfl) z

private theorem resizeVec_ne_zero {m : ℕ} (h : m ≤ n) {z : Fin m → ℤ} (hz : z ≠ 0) : resizeVec n z ≠ 0 := fun e =>
  hz (funext fun i => by simpa [resizeVec, extendByZero] using congrFun e (i.castLE h))

private theorem rev_mulVec (u : Fin n → ℚ) : (P.submatrix Fin.rev Fin.rev *ᵥ u) ∘ Fin.rev = P *ᵥ u ∘ Fin.rev := by
  ext i
  simpa [mulVec, dotProduct] using (Equiv.sum_comp Fin.revPerm fun l => P i l.rev * u l).symm

/-- If the last vector of the dual basis is almost shortest, it is so in the dual of every projection. -/
private theorem prod_le_of_dual (hP : P.PosDef) {c : ℚ} (hc : 0 ≤ c) {m : ℕ} (hm : m < n)
    (dual : ∀ z ≠ 0, (gs P (n - 1))⁻¹ ≤ c * quadZ P⁻¹ z) :
    ∏ i ∈ range m, gs P (n - 2 - i) ≤ (c * (m + 1 : ℕ)) ^ (m + 1) * gs P (n - 1) ^ m := by
  have reversed := hP.inv.submatrix Fin.rev_injective
  have last := gs_pos hP (n - 1)
  have minkowski := pow_le_mul_det (posDef_lead reversed hm) m.succ_pos (inv_pos.2 last).le hc fun z hz => by
    rw [← quadZ_resizeVec, quadZ, quad_rev]
    exact dual (resizeVec n z ∘ Fin.rev) fun e =>
      resizeVec_ne_zero hm hz (funext fun i => by simpa using congrFun e i.rev)
  have norms (i) (hi : i < n) : gs (P⁻¹.submatrix Fin.rev Fin.rev) i = (gs P (n - 1 - i))⁻¹ := by
    rw [gs, dite_eq_left hi, gsSq_dual_rev hP.isSymm (gsSq_ne_zero hP), gs, dite_eq_left (by omega)]
    exact congrArg (gsSq P ·)⁻¹ (Fin.ext (by simp; omega))
  have volume : (lead (P⁻¹.submatrix Fin.rev Fin.rev) hm).det =
      ((∏ i ∈ range m, gs P (n - 2 - i)) * gs P (n - 1))⁻¹ := by
    rw [det_lead_eq reversed, vol, prod_congr rfl fun i hi => norms i ((mem_range.1 hi).trans_le hm), prod_inv_distrib,
      prod_range_succ', Nat.sub_zero]
    exact congrArg (· * _)⁻¹ (prod_congr rfl fun i _ => congrArg _ (by omega))
  rw [volume, inv_pow, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
    (mul_pos (prod_pos fun _ _ => gs_pos hP _) last), one_mul, pow_succ (gs P _), ← mul_assoc] at minkowski
  exact le_of_mul_le_mul_right minkowski last

private theorem pow_succ_le {p : ℕ} (pos : 1 ≤ p) (lt : p < k) :
    ((4 / 3) ^ 2 * (p + 1 : ℕ) : ℚ) ^ (p + 1) ≤ (8 * k) ^ p := by
  have bernoulli : (1 : ℚ) + p * 3 ≤ (1 + 3) ^ p := one_add_mul_le_pow (by norm_num) p
  have pos' : (1 : ℚ) ≤ p := mod_cast pos
  have lt' : (p + 1 : ℚ) ≤ k := mod_cast lt
  calc ((4 / 3) ^ 2 * (p + 1 : ℕ) : ℚ) ^ (p + 1) = (16 / 9 * (p + 1)) * (16 / 9 * (p + 1)) ^ p := by
        push_cast
        ring
    _ ≤ (1 + 3) ^ p * (2 * k) ^ p := by
        gcongr
        exacts [le_trans (by linarith) bernoulli, by linarith]
    _ = (8 * k) ^ p := by
        rw [← mul_pow]
        congr 1
        ring

variable (hP : P.PosDef) (h : IsSlideReduced k P)
include hP h

/-- The dual block ends at `b_k`, and so do its projections. -/
private theorem prod_le_pow {a p : ℕ} (a_pos : 1 ≤ a) (p_pos : 1 ≤ p) (sum : a + p = k) (hn : k < n) :
    ∏ i ∈ range p, gs P (a + i) ≤ (8 * k) ^ p * gs P k ^ p := by
  have in_block (i) (hi : i < k) : gs (block P 1 k) i = gs P (1 + i) := by
    rw [gs, dite_eq_left hi, gsSq_block hP (by omega)]
  have last : gs (block P 1 k) (k - 1) = gs P k := (in_block _ (by omega)).trans (congrArg _ (by omega))
  have bound := prod_le_of_dual (posDef_block hP 1 k) (c := (4 / 3) ^ 2) (by positivity) (m := p) (by omega) <| by
    simpa [last, DualSharp] using h.dual k hn dvd_rfl (by omega)
  calc ∏ i ∈ range p, gs P (a + i) = ∏ i ∈ range p, gs (block P 1 k) (k - 2 - i) := by
        rw [← prod_range_reflect]
        refine prod_congr rfl fun i hi => ?_
        have lt := mem_range.1 hi
        exact (congrArg _ (by omega)).trans (in_block _ (by omega)).symm
    _ ≤ (8 * k) ^ p * gs P k ^ p :=
        (last ▸ bound).trans (mul_le_mul_of_nonneg_right (pow_succ_le p_pos (by omega)) (pow_pos (gs_pos hP k) p).le)

/-- The first block is HKZ-reduced. -/
private theorem pow_le_prod (hj : j < k) (hn : k < n) :
    gs P j ^ (k - j) ≤ (k - j : ℕ) ^ (k - j) * ∏ i ∈ range (k - j), gs P (j + i) := by
  have shortest := h.primal j (by omega)
  rw [Sharp, blockEnd, Nat.div_eq_of_lt hj, zero_add, one_mul, min_eq_left hn.le] at shortest
  have minkowski := pow_le_mul_det (posDef_block hP j (k - j)) (by omega) (gs_pos hP j).le zero_le_one
    (by simpa using shortest)
  rw [one_mul, det_eq_prod_gsSq (gsSq_ne_zero (posDef_block hP j _))] at minkowski
  simp only [gsSq_block hP (show k - j + j ≤ n by omega)] at minkowski
  rwa [Fin.prod_univ_eq_prod_range fun i => gs P (j + i)] at minkowski

variable (hk : 2 ≤ k)
include hk

/-- The Gram-Schmidt vectors of the first block are at most `O(k)` times as long as the first one of the second
block. -/
private theorem gs_le_gs (hj : j < k) (hn : k < n) : gs P j ≤ 16 * k ^ 2 * gs P k := by
  obtain ⟨p, p_pos, start⟩ : ∃ p, 1 ≤ p ∧ max j 1 + p = k := ⟨k - max j 1, by omega, by omega⟩
  have pos := gs_pos hP
  have rest : 0 < ∏ i ∈ range p, gs P (max j 1 + i) := prod_pos fun _ _ => pos _
  have hkz := pow_le_prod hP h hj hn
  have primal : gs P j ^ p ≤ (2 * k) ^ p * ∏ i ∈ range p, gs P (max j 1 + i) := by
    rcases Nat.eq_zero_or_pos j with rfl | j_pos
    · obtain rfl : k = p + 1 := by omega
      have two_pow : ((p + 1 : ℕ) : ℚ) ≤ 2 ^ p := mod_cast Nat.lt_two_pow_self
      rw [Nat.sub_zero, prod_range_succ', pow_succ, pow_succ, ← mul_assoc] at hkz
      refine (le_of_mul_le_mul_right hkz (pos 0)).trans ?_
      simp only [zero_add, add_comm 1, max_eq_right zero_le_one, mul_pow, mul_comm (2 ^ p : ℚ)] at rest ⊢
      gcongr
    · have le : (p : ℚ) ≤ 2 * k := mod_cast (by omega : p ≤ 2 * k)
      rw [max_eq_left j_pos] at *
      rw [show k - j = p by omega] at hkz
      exact hkz.trans (by gcongr)
  refine le_of_pow_le_pow_left₀ (by omega : p ≠ 0) (mul_nonneg (by positivity) (pos k).le) ?_
  calc gs P j ^ p ≤ (2 * k) ^ p * ((8 * k) ^ p * gs P k ^ p) :=
        primal.trans (mul_le_mul_of_nonneg_left (prod_le_pow hP h (le_max_right ..) p_pos start hn) (by positivity))
    _ = (16 * k ^ 2 * gs P k) ^ p := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring

/-- With two blocks, the first vector of every projection of the basis is within `O(k)` of a shortest vector of the
projected lattice, whose points `w` have integer coordinates `z` from `j` on. -/
private theorem gs_le_quad (hn : n ≤ 2 * k) {w : Fin n → ℚ} {z : Fin n → ℤ} (same : ∀ l : Fin n, j ≤ l → w l = z l)
    {l : Fin n} (hl : j ≤ l) (ne : z l ≠ 0) : gs P j ≤ 16 * k ^ 2 * quad P w := by
  have inside {a : ℕ} (le : j ≤ a) {l : Fin n} (hl : a ≤ l) (ne : z l ≠ 0)
      (beyond : ∀ i : Fin n, min ((a / k + 1) * k) n ≤ i → z i = 0) : gs P a ≤ quad P w :=
    (h.primal a (hl.trans_lt l.2)).gs_le_quad hP (min_le_right ..) (fun l hl => same l (le.trans hl)) hl ne beyond
  have second {a : ℕ} (ha : k ≤ a) (i : Fin n) (hi : min ((a / k + 1) * k) n ≤ i) : z i = 0 := by
    have blocks : 2 * k ≤ (a / k + 1) * k := Nat.mul_le_mul_right k (Nat.succ_le_succ (Nat.div_pos ha (by omega)))
    omega
  have factor : quad P w ≤ 16 * k ^ 2 * quad P w :=
    le_mul_of_one_le_left (Matrix.PosSemidef.quad_nonneg hP.posSemidef w) (by num)
  rcases le_or_gt k j with late | early
  · exact (inside le_rfl hl ne (second late)).trans factor
  by_cases first : ∀ i : Fin n, k ≤ i → z i = 0
  · refine (inside le_rfl hl ne fun i hi => first i ?_).trans factor
    rw [Nat.div_eq_of_lt early] at hi
    omega
  · obtain ⟨i, hi, ne⟩ : ∃ i : Fin n, k ≤ i ∧ z i ≠ 0 := by simpa using first
    refine (gs_le_gs hP h hk early (hi.trans_lt i.2)).trans ?_
    gcongr
    exact inside early.le hi ne (second le_rfl)

omit hP h hk

/-! ## From the dual lattice to the covering radius -/

variable (H) in
/-- The covering radius of `Λ_i` is at most `h ‖b_i*‖`, for all `i` from `1` to `n`, as printed (rational points, which
are dense, suffice). -/
@[expose] def SmallCovering (h : ℕ) : Prop := ∀ (i : Fin n) (s : Fin n → ℚ), (∀ l : Fin n, i.1 + 1 ≤ l → s l = 0) →
  ∃ y ∈ unitFlag n (i + 1), far H s y ≤ h ^ 2 * gsSq H i

/-- `μ(2Λ_i) = 2μ(Λ_i)` bounds the shortest vectors of the classes modulo `2Λ_i`. -/
theorem SmallCovering.thin {h : ℕ} (small : SmallCovering H h) : Thin H (2 * h) := fun i x hx shortest => by
  obtain ⟨y, hy, near⟩ := small i (-(2 : ℚ)⁻¹ • ratV x) fun l hl => by simp [mem_unitFlag.1 hx l hl]
  calc quadZ H x ≤ quadZ H (x + 2 • y) := shortest.le _ (modEq_two_iff.2 ⟨y, hy, rfl⟩)
    _ = 4 * far H (-(2 : ℚ)⁻¹ • ratV x) y := quadZ_add_two_smul_eq_far ..
    _ ≤ 4 * (h ^ 2 * gsSq H i) := by gcongr
    _ = (2 * h : ℕ) ^ 2 * gsSq H i := by push_cast; ring

private theorem SmallCovering.of_smul {c : ℚ} {h : ℕ} (hc : 0 < c) (small : SmallCovering (c • H) h) :
    SmallCovering H h := fun i s hs => (small i s hs).imp fun y ⟨hy, near⟩ => ⟨hy, by
  rwa [far, map_smul, Pi.smul_apply, smul_eq_mul, gsSq_smul hc.ne', mul_left_comm, mul_le_mul_iff_right₀ hc] at near⟩

/-- The dual of `Λ_i`, for the reversed dual basis, is a projection of the slide-reduced basis; it has no short
vector. -/
private theorem le_quadZ_dual (hP : P.PosDef) (h : IsSlideReduced k P) (hk : 2 ≤ k) (hn : n ≤ 2 * k) (i : Fin n)
    (z : Fin (i + 1) → ℤ) (hz : z ≠ 0) :
    gs P i.rev / (16 * k ^ 2) ≤ quadZ (lead (P⁻¹.submatrix Fin.rev Fin.rev) i.2)⁻¹ z := by
  set G := P⁻¹.submatrix Fin.rev Fin.rev
  have fits : i.1 + 1 ≤ n := i.2
  have front := posDef_lead (hP.inv.submatrix Fin.rev_injective) fits
  let y := (lead G fits)⁻¹ *ᵥ ratV z
  let u : Fin n → ℚ := fun l => if h : l.1 < i + 1 then y ⟨l, h⟩ else 0
  have beyond (l : Fin n) (hl : i.1 + 1 ≤ l) : u l = 0 := dite_eq_right hl.not_gt
  have restrict : (fun l : Fin (i + 1) => u (l.castLE fits)) = y := funext fun l => dite_eq_left l.2
  have solves : lead G fits *ᵥ y = ratV z := by
    rw [mulVec_inv_cancel _ front.isUnit_det]
  have coord (l : Fin (i + 1)) : (G *ᵥ u) (l.castLE fits) = z l :=
    (congrFun (lead_mulVec fits beyond) l).symm.trans (congrFun (restrict ▸ solves) l)
  have norm : quad P ((G *ᵥ u) ∘ Fin.rev) = quadZ (lead G fits)⁻¹ z := by
    rw [rev_mulVec, quad_inv_mulVec_self hP, ← quad_rev, ← bilin_self, ← bilin_lead fits beyond beyond, restrict,
      bilin_self, quad_inv_mulVec_self front]
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hz
  rw [div_le_iff₀' (by positivity), ← norm]
  refine gs_le_quad hP h hk hn (z := resizeVec n z ∘ Fin.rev) (fun l hl => ?_) (l := (l.castLE fits).rev) ?_ ?_
  · have lt : l.rev.1 < i + 1 := by simp at hl ⊢; omega
    exact (coord ⟨_, lt⟩).trans (by simp only [Function.comp, resizeVec, extendByZero, lt, dite_true])
  · simp
    omega
  · simpa [resizeVec, extendByZero, Nat.lt_succ_iff.1 l.2] using hl

/-- [MV13, Lemma 2.1]: `μ(Λ_i) / ‖b_i*‖ ≤ 2 n k` for the reversed dual basis of a slide-reduced basis
with two blocks. -/
private theorem smallCovering_of_slide (hP : P.PosDef) (h : IsSlideReduced k P) (hk : 2 ≤ k) (hn : n ≤ 2 * k) :
    SmallCovering (P⁻¹.submatrix Fin.rev Fin.rev) (2 * n * k) := by
  intro i s hs
  set G := P⁻¹.submatrix Fin.rev Fin.rev with G_eq
  have fits : i.1 + 1 ≤ n := i.2
  have first := gs_pos hP i.rev
  obtain ⟨y, transference⟩ :=
    Euclid.exists_quad_sub_le (posDef_lead (hP.inv.submatrix Fin.rev_injective) fits) (by positivity)
    (le_quadZ_dual hP h hk hn i) fun l => s (l.castLE fits)
  have radius : gs P i.rev / (16 * k ^ 2) * far G s (resizeVec n y) ≤ n ^ 2 / 4 :=
    (far_resizeVec fits hs y ▸ transference).trans (by gcongr)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_inv_mul_iff₀ first] at radius
  refine ⟨_, resizeVec_mem_unitFlag y, radius.trans_eq ?_⟩
  rw [G_eq, gsSq_dual_rev hP.isSymm (gsSq_ne_zero hP), gs, dite_eq_left i.rev.2]
  push_cast
  ring

/-! ## Preprocess and the whole algorithm -/

variable {S S' : Interface} {ans : AllowedAnswers S} {Q : Matrix (Fin n) (Fin n) ℚ}

theorem subst_fastCell {h : ∀ q : S.Query, Alg S' (S.Answer q)} : (fastCell Q).subst h = fastCell Q := by
  refine (subst_voronoiCell fun _ _ _ _ => subst_vRelevantFast).trans (congrArg (voronoiCell Q · _) ?_)
  simp [preprocess, Alg.subst, Alg.subst_subst, subst_svp, subst_basicCell]

private theorem blockSize_pos : 0 < blockSize n := lt_max_of_lt_left two_pos

variable (hQ : Q.PosDef)
include hQ

private theorem posDef_dual : (Q⁻¹.num.map (Int.cast : ℤ → ℚ)).PosDef :=
  Q⁻¹.map_num ▸ hQ.inv.smul (Nat.cast_pos.2 Q⁻¹.den_pos)

/-- The basic algorithm answers the queries of slide reduction. -/
private theorem sure_oracle (q : formSig.Query) (asked : (slideReduce (blockSize n) Q⁻¹.num).Asked Shortest q) :
    (svp q.2 (basicCell q.2)).Sure ans (Shortest q) :=
  have ⟨rank, _, pos⟩ := (abides_slideReduce (posDef_dual hQ) blockSize_pos).asks q asked
  svp_sure pos (basicCell_sure pos) (by omega)

/-- [MV13, Lemma 5.1], the output: `μ(Λ_i) / ‖b_i*‖ ≤ 2 n max(2, ⌈n/2⌉)`. -/
theorem preprocess_sure :
    (preprocess Q).Sure ans fun B => IsUnit B.det ∧ SmallCovering (rowsGram Q B) (2 * n * blockSize n) := by
  refine ((abides_slideReduce (posDef_dual hQ) blockSize_pos).sure.subst_asked (sure_oracle hQ)).bind
    fun U ⟨unit, _, reduced⟩ => .step ⟨?_, ?_⟩
  · rw [show U⁻¹ᵀ.submatrix Fin.rev id = U⁻¹ᵀ.submatrix Fin.revPerm id from rfl, det_permute, det_transpose]
    exact .mul (by simp) (isUnit_nonsing_inv_det U unit)
  have den : (0 : ℚ) < Q⁻¹.den := Nat.cast_pos.2 Q⁻¹.den_pos
  have small := smallCovering_of_slide (posDef_rowsGram (posDef_dual hQ) unit.ne_zero) reduced (le_max_left ..)
    (by unfold blockSize; omega)
  have dual : (rowsGram (ratM Q⁻¹.num) U)⁻¹.submatrix Fin.rev Fin.rev =
      (Q⁻¹.den : ℚ)⁻¹ • rowsGram Q (U⁻¹ᵀ.submatrix Fin.rev id) := by
    have := invertibleOfNonzero den.ne'
    rw [inv_rowsGram unit, ratM, map_num, inv_smul _ _ hQ.inv.isUnit_det, invOf_eq_inv,
      nonsing_inv_nonsing_inv _ hQ.isUnit_det, rowsGram_eq, rowsGram_eq, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  exact .of_smul (inv_pos.2 den) (dual ▸ small)

/-- [MV13, Theorem 5.4], the output. -/
theorem fastCell_sure : (fastCell Q).Sure ans (Cell Q ⊤) :=
  voronoiCell_sure hQ (Good := (SmallCovering · (2 * n * blockSize n))) (preprocess_sure hQ) fun _ _ _ pos small =>
    vRelevantFast_sure pos small.thin

end QL.MV13

namespace QL.MV13

open Voronoi Slide Matrix

variable {Γ : Ctx} {B : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {n T : Γ.ι → ℕ} {S : Γ.ι → Interface}
  {ans : ∀ i, AllowedAnswers (S i)} {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

private theorem poly_reverse {U : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ} (format : Square Γ n) (hU : Poly Γ U) :
    Poly Γ fun i => (U i)⁻¹ᵀ.submatrix Fin.rev id := by
  have inverse : Low Γ fun i => (U i)⁻¹ := .of_int ((PBd.const 2).mul hU.leafCount) fun i j l => by
    have unit : |Ring.inverse (U i).det| ≤ 1 := by
      by_cases h : IsUnit (U i).det
      · exact (Int.isUnit_iff_abs_eq.1 (isUnit_ringInverse.2 h)).le
      · simp [Ring.inverse_non_unit _ h]
    rw [inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) unit).trans (ht_int.1 (.adjugate (U i)) j l)
  have reversed : Poly Γ fun i => (U i)⁻¹ᵀ.submatrix Fin.rev id := by poly
  exact (inverse.sub fun _ _ _ => ⟨_, _, rfl⟩).sized (.const 1) format reversed

section
variable (hQ : GivenForm Γ Q)
include hQ

private theorem brisk_slide : Brisk Γ (fun _ => Shortest) fun i => slideReduce (blockSize (n i)) (Q i)⁻¹.num :=
  have rank := hQ.rank
  have dual := (Low.inv_of_poly hQ.poly).num.sized (.const 1) hQ.format hQ.poly.matrix_inv.matrix_num
  have size : PolyU Γ fun i => blockSize (n i) := by poly [blockSize]
  letI := Pace.brisk
  feas_slideReduce dual (fun i => posDef_dual (hQ.pos i)) size (fun _ => blockSize_pos) hQ.format

private theorem small_slide : Small Γ _ fun i => ((slideReduce (blockSize (n i)) (Q i)⁻¹.num).subst (S := formSig)
    fun q => svp q.2 (basicCell q.2)).Out (ans i) :=
  (brisk_slide hQ).small.mono fun i => Alg.Sure.subst_asked (fun _ => id) (sure_oracle (hQ.pos i))

private theorem small_preprocess : Small Γ _ fun i => (preprocess (Q i)).Out (ans i) :=
  ((small_slide (ans := ans) hQ).bind (poly_reverse hQ.format.weaken .var).small).mono
    fun _ _ ⟨U, o, last⟩ => ⟨U, o, by exact Alg.out_step.1 last⟩

variable [∀ i, SigBig (S i)] (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (hM : Fit Γ M fun i => 2 ^ n i)
include hT hM

omit hQ in
/-- A call of the basic algorithm in rank `m ≤ max(2, ⌈n/2⌉)` takes the time `2^(3.5 m) ≤ 4⁴ · 4ⁿ`. -/
private theorem paced_oracle [∀ i, InterfaceCode (S i)] {m : Γ.ι → ℕ} {P : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ}
    (hP : Poly Γ P) (format : Square Γ n) (valid : ∀ i, Admissible (min (blockSize (n i)) (n i)) ⟨m i, P i⟩) :
    Paced Γ B T M ans fun i => svp (P i) (basicCell (P i)) := by
  have half i : 2 * m i ≤ n i + 4 := by
    have le : m i ≤ max 2 ((n i + 1) / 2) := (valid i).2.1.trans (min_le_left ..)
    omega
  have fits i : m i ≤ n i := (valid i).2.1.trans (min_le_right ..)
  refine paced_basicSvp hP (fun i => (valid i).2.2) ((hM.mul (.const (2 ^ 2))).of_le fun i => ?_)
    ((hT.mul (.const (4 ^ 4))).of_le fun i => ?_) (format.inside fits fits)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := half i; omega)
  · rw [← pow_add, show 8 = 2 ^ 3 from rfl, show 4 ^ (4 + n i) = (2 ^ 2) ^ (4 + n i) from rfl, ← pow_mul, ← pow_mul,
      ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by have := half i; omega)

/-- [MV13, Lemma 5.1], the time `4ⁿ` and the space `2ⁿ`. -/
private theorem paced_preprocess [∀ i, InterfaceCode (S i)] : Paced Γ B T M ans fun i => preprocess (Q i) := by
  let Δ := Γ.query (fun _ => formSig) fun i => (slideReduce (blockSize (n i)) (Q i)⁻¹.num).Asked Shortest
  have valid (p : Δ.ι) : Admissible (min (blockSize (n p.1)) (n p.1)) p.2.1 :=
    (abides_slideReduce (posDef_dual (hQ.pos _)) blockSize_pos).asks _ p.2.2
  have form : Poly Δ fun p => p.2.1.2 := poly_queryForm
  refine .bindSmall (.subst (D := T) (brisk_slide hQ) (paced_oracle hT.weaken hM.weaken form hQ.format.weaken valid)
    (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) (feas_ask (pace := .free) form (fun p => (valid p).2.2) form.format).small
    (fun i => sure_oracle (hQ.pos i)) .refl) (small_slide hQ)
    (.stepSmall _ (poly_reverse hQ.format.weaken .var))

end

variable (hQ : Poly Γ Q) (hp : ∀ i, (Q i).PosDef)
include hQ hp

section
variable [∀ i, SigBig (S i)] (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (hM : Fit Γ M fun i => 2 ^ n i)
include hT hM

private theorem stored_fastCell_of_kept [∀ i, InterfaceCode (S i)] (format : Square Γ n) :
    Stored Γ B T M (fun i => 2 ^ (n i + 2)) ans fun i => fastCell (Q i) :=
  have form := GivenForm.mk format hQ hp
  have rank := form.rank
  stored_voronoiCell_fast form hM hT (by poly [blockSize]) (paced_preprocess form hT hM) (small_preprocess form)
    fun i => (preprocess_sure (hp i)).mono fun _ => And.imp_right SmallCovering.thin

private theorem stored_fastSvp_of_kept [∀ i, InterfaceCode (S i)] (format : Square Γ n) :
    Stored Γ B T M (fun i => 2 ^ (n i + 2)) ans fun i => svp (Q i) (fastCell (Q i)) :=
  (stored_fastCell_of_kept hQ hp hT hM format).bind (.paced (paced_least hQ hp hM (fun i => fastCell_sure (hp i))
    (hT.of_le fun _ => Nat.pow_le_pow_left (by norm_num) _)))

/-- [MV13, Corollary 5.5], the part on SVP: time and space. -/
theorem stored_fastSvp [∀ i, InterfaceCode (S i)] (format : Known hQ.format := by poly) :
    Stored Γ B T M (fun i => 2 ^ (n i + 2)) ans fun i => svp (Q i) (fastCell (Q i)) :=
  .given (.small hQ) hQ.leafCount fun kept =>
    stored_fastSvp_of_kept kept (fun _ => hp _) hT.weaken hM.weaken (Format.weaken format)

end

/-- On a host without arrays the memory is the log of all writes, and each read scans it. -/
theorem feas_fastSvp [∀ i, InterfaceCode (S i)] {pace : Pace} (hn : PBd Γ fun i => 2 ^ n i)
    (format : Known hQ.format := by poly) : Feas Γ ans fun i => svp (Q i) (fastCell (Q i)) :=
  have time : PBd Γ fun i => 4 ^ n i := (hn.mul hn).of_le fun _ => (mul_pow 2 2 _).le
  ((stored_fastSvp hQ hp .refl .top format).toFeas time).compute.congr fun _ =>
    subst_svp.trans (congrArg _ subst_fastCell)

end QL.MV13
