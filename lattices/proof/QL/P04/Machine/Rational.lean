/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P04.Machine.Jacobi
public import QL.Algo.Lattice.Routines
import QL.Cited.MV13.Thin
public import QL.Data.ZModule.Vectors
import QL.Lattice.Euclid.Short.Minima
import QL.P04.Prelim.Lattice
import QL.Algo.Lattice.Rat.Chol
import QL.Num.Logs.Basic
import QL.Text.Alg.Value.Compute
import QL.Lattice.Reduce.Gram.Profile
import QL.LinAlg.Matrix.Inverse
import QL.Comb.Sequence

/-! # Paper 4, Appendix A.1: rational linear algebra; Lemma 2.5 -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real Euclid
open scoped MatrixOrder ENNReal NNReal Matrix.Norms.L2Operator Kronecker

/-! ## Appendix A: real images of rational matrices, norms, rounding errors -/

section

variable {ι κ : Type}

/-! ### The passage from `ℚ` to `ℝ` -/

attribute [simp] re_apply re_add re_sub re_smul re_zero re_one re_transpose re_mul re_diagonal

theorem cast_mulVec [Fintype κ] (A : Matrix ι κ ℚ) (z : κ → ℚ) :
    (fun i => ((A *ᵥ z) i : ℝ)) = re A *ᵥ fun j => (z j : ℝ) := by
  ext; simp [mulVec, dotProduct]

variable {n f : ℕ}

@[simp] theorem re_slack (Q : Op n f ℚ) (Z) : re (slack Q Z) = slack (re Q) (re Z) := by
  ext; simp [slack, one_apply, apply_ite ((↑) : ℚ → ℝ)]
@[simp] theorem re_tr₁ (S : Op n f ℚ) : re (tr₁ S) = tr₁ (re S) := by ext; simp [tr₁]
@[simp] theorem re_tr₂ (S : Op n f ℚ) : re (tr₂ S) = tr₂ (re S) := by ext; simp [tr₂]

theorem isSymm_tr₁ {R : Type} [AddCommMonoid R] {S : Op n f R} (h : S.IsSymm) : (tr₁ S).IsSymm :=
  .ext fun a b => Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h.apply (i, a) (i, b)

theorem isSymm_tr₂ {R : Type} [AddCommMonoid R] {S : Op n f R} (h : S.IsSymm) : (tr₂ S).IsSymm :=
  .ext fun a b => Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => h.apply (a, i) (b, i)

theorem symm_of_psd {A : Matrix ι ι ℚ} (h : (re A).PosSemidef) : A.IsSymm := isSymm_re.1 h.isSymm

variable [Fintype ι] [Fintype κ]

theorem cast_trace (A : Matrix ι ι ℚ) : ((A.trace : ℚ) : ℝ) = (re A).trace := by simp [trace]

theorem cast_dot (z : ι → ℚ) : ((z ⬝ᵥ z : ℚ) : ℝ) = (fun i => (z i : ℝ)) ⬝ᵥ fun i => (z i : ℝ) := by simp [dotProduct]

/-! ### Norms -/

theorem abs_le_of_sq {x : ℝ} {y : ℕ} (h : x ^ 2 ≤ 2 ^ y) : |x| ≤ 2 ^ y :=
  abs_le_of_sq_le_sq (h.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)) (by positivity)

theorem cast_frobIp (A : Matrix ι κ ℚ) : ((frobIp A A : ℚ) : ℝ) = frob (re A) ^ 2 :=
  (cast_dot (vec A)).trans (frob_sq_eq (re A)).symm

theorem frob_tr₂_le (S : Op n f ℝ) : frob (tr₂ S) ≤ f * frob S := by
  have e : tr₂ S = ∑ a, S.submatrix (·, a) (·, a) := by ext; simp [tr₂, Matrix.sum_apply]
  have h (a : Fin f) : frob (S.submatrix (·, a) (·, a)) ≤ frob S :=
    frob_submatrix_le S (Prod.mk_left_injective a) (Prod.mk_left_injective a)
  rw [e]
  refine (frob_sum_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun a _ => h a

theorem quad_mul_transpose (E : Matrix ι κ ℝ) (w : ι → ℝ) : quad (E * Eᵀ) w = norm₂ (Eᵀ *ᵥ w) ^ 2 :=
  (norm₂_mulVec_sq Eᵀ w).symm

theorem abs_trace_le (A : Matrix ι ι ℝ) : |A.trace| ≤ Fintype.card ι * frob A :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by simpa using! Finset.sum_le_card_nsmul _ _ _ fun i _ => abs_le_frob A i i)

variable [DecidableEq ι] [DecidableEq κ]

/-- A symmetric matrix of norm at most `c` is at least `-c I`. -/
theorem psd_add {A : Matrix ι ι ℝ} (h : A.IsSymm) {c : ℝ} (hc : frob A ≤ c) :
    (A + c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  simpa using le_iff.1 ((h.norm_le_iff ((norm_nonneg (matVec A)).trans hc)).1 ((l2_opNorm_le_frob A).trans hc)).1

theorem frob_one : frob (1 : Matrix ι ι ℝ) ≤ Fintype.card ι := by
  simpa using frob_le_card_mul (A := (1 : Matrix ι ι ℝ)) zero_le_one fun i j => by rw [one_apply]; split <;> simp

/-! ### Rounding -/

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem isSymm_roundMat (ν : ℕ) {A : Matrix ι ι ℚ} (h : A.IsSymm) : (roundMat ν A).IsSymm := h.map _

theorem abs_round_sub {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] (ν : ℕ) (y : K) :
    |round (2 ^ ν * y) / 2 ^ ν - y| ≤ 1 / 2 ^ ν / 2 := by
  have e : round (2 ^ ν * y) / 2 ^ ν - y = -(2 ^ ν * y - round (2 ^ ν * y)) / 2 ^ ν := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (show (0 : K) < 2 ^ ν by positivity), div_right_comm]
  gcongr
  exact abs_sub_round _

theorem abs_re_roundMat_sub (ν : ℕ) (A : Matrix ι κ ℚ) (i j) : |(re (roundMat ν A) - re A) i j| ≤ 1 / 2 ^ ν / 2 := by
  have := Rat.cast_le (K := ℝ).2 (abs_round_sub ν (A i j))
  simpa [roundMat] using this

theorem frob_roundMat_sub [Fintype ι] (ν : ℕ) (A : Matrix ι ι ℚ) :
    frob (re (roundMat ν A) - re A) ≤ Fintype.card ι * (1 / 2 ^ ν / 2) :=
  frob_le_card_mul (by positivity) (abs_re_roundMat_sub ν A)

/-- The effect of the rounding on the norms of images, if `‖w‖ ≤ 2^y t` and the precision is large. -/
theorem abs_norm₂_roundMat_sub {r ν y : ℕ} (hν : y + r + 10 ≤ ν) (A : Matrix (Fin r) (Fin r) ℚ) {w : Fin r → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hw : norm₂ w ≤ 2 ^ y * t) : |norm₂ (re (roundMat ν A) *ᵥ w) - norm₂ (re A *ᵥ w)| ≤ t / 2048 :=
  calc _ ≤ ‖re (roundMat ν A) - re A‖ * norm₂ w :=
        (abs_norm_sub_norm_le ..).trans ((congrArg norm₂ (sub_mulVec ..).symm).trans_le (norm₂_mulVec_le _ w))
    _ ≤ _ := by
        grw [hw, l2_opNorm_le_frob, frob_roundMat_sub, Fintype.card_fin]
        logs

end

/-! ## Appendix A.1: rational linear algebra -/

section
variable {r : ℕ}

/-- PAPER. P04 Appendix A.1: the rational matrix `E = Uᵀ diag(r_l)` satisfies `(1 - 2^(-ν)) A ⪯ E Eᵀ ⪯ A`. -/
theorem ldlRoot_spec (ν : ℕ) {A : Matrix (Fin r) (Fin r) ℚ} (hA : (re A).PosDef) :
    (1 - 1 / 2 ^ ν : ℝ) • re A ≤ re (ldlRoot ν A) * (re (ldlRoot ν A))ᵀ ∧ re (ldlRoot ν A) * (re (ldlRoot ν A))ᵀ ≤
      re A := by
  have hs := hA.isSymm
  have sy : (re (ldlRoot ν A) * (re (ldlRoot ν A))ᵀ).IsSymm := isSymm_mul_transpose_self _
  have q := quad_cholBelow (K := ℝ) (Matrix.posDef_map_ratCast_iff.1 hA) ν
  exact ⟨le_of_quad (hs.smul _) sy fun x => (congrFun (map_smul quad ..) x).trans_le (q x).1, le_of_quad sy hs fun x =>
    (q x).2⟩

/-- If `(1 - η) A ⪯ E Eᵀ ⪯ A` with `η ≤ 0.001`, the rounded matrix `Eᵀ` gives the norm of `A` up to the factors `0.999`
and `1.001`, for vectors `c` with `‖c‖` at most `2^y` times this norm; the margin `1.003 ≥ √(200/199)` is for the
matrix `S` of Appendix A.2. -/
theorem norm₂_round_root {ν y : ℕ} (hν : y + r + 10 ≤ ν) {A : Matrix (Fin r) (Fin r) ℝ} {E : Matrix (Fin r) (Fin r) ℚ}
    (hA : A.PosDef) {η : ℝ} (hη : η ≤ 0.001) (root : (1 - η) • A ≤ re E * (re E)ᵀ ∧ re E * (re E)ᵀ ≤ A)
    {c : Fin r → ℝ} (hc : norm₂ c ≤ 2 ^ y * (1.003 * √(quad A c))) :
    0.999 * √(quad A c) ≤ norm₂ (re (roundMat ν Eᵀ) *ᵥ c) ∧ norm₂ (re (roundMat ν Eᵀ) *ᵥ c) ≤ 1.001 * √(quad A c) := by
  have nonneg := Matrix.PosSemidef.quad_nonneg hA.posSemidef c
  obtain ⟨lower, upper⟩ := root.imp (quad_mono · c) (quad_mono · c)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, quad_mul_transpose] at lower
  rw [quad_mul_transpose] at upper
  have exact_ge : 0.99949 * √(quad A c) ≤ norm₂ ((re E)ᵀ *ᵥ c) := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    grw [← lower, hη, mul_pow, sq_sqrt nonneg]
    gcongr
    norm_num
  have exact_le : norm₂ ((re E)ᵀ *ᵥ c) ≤ √(quad A c) := le_sqrt_of_sq_le upper
  have rounding := abs_le.1 (abs_norm₂_roundMat_sub hν Eᵀ (by positivity) hc)
  rw [re_transpose] at rounding
  constructor <;> linarith [sqrt_nonneg (quad A c)]

/-- PAPER. P04 Appendix A.1, before (A.1): `‖b_i‖² ≤ β_i² + (1/4) ∑_(l<i) β_l² ≤ 2^(i-1) β_i²`, with the indices counted
from zero. -/
theorem IsReduced.diag_le {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (h : IsReduced G) (i : Fin r) :
    G i i ≤ gsSq G i + 1 / 4 * ∑ l ∈ Finset.Iio i, gsSq G l ∧
      gsSq G i + 1 / 4 * ∑ l ∈ Finset.Iio i, gsSq G l ≤ 2 ^ (i : ℕ) * gsSq G i :=
  ⟨h.size.diag_le hG i, add_quarter_sum_le_two_pow (fun _ => h.gsSq_le) (gsSq_pos hG i).le⟩

/-- PAPER. P04 (A.1), for the Gram matrix `G` of the reduced basis; the rows of `X` are the coordinates of the linearly
independent vectors `x_j`. -/
theorem eq_reduced {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.PosDef) (h : IsReduced G) (X : Matrix (Fin r) (Fin r) ℤ)
    (hX : X.det ≠ 0) (i : Fin r) : √(G i i) ≤ 2 ^ (((r : ℝ) - 1) / 2) * ⨆ j, √(quad G fun l => X j l) := by
  obtain ⟨j, m, hm, outside_span⟩ : ∃ j m, i ≤ m ∧ X j m ≠ 0 := by
    by_contra! H
    exact hX (det_eq_zero_of_column_eq_zero ⟨r - 1, by have := i.2; omega⟩ fun j => H j _ (Nat.le_pred_of_lt i.2))
  obtain ⟨l, hl, ne, last⟩ := Fin.exists_last_ne_zero outside_span
  have le_max : √(quad G fun l => X j l) ≤ ⨆ j, √(quad G fun l => X j l) :=
    le_ciSup (f := fun j => √(quad G fun l => X j l)) (Set.finite_range _).bddAbove j
  have le_norm : gsSq G l ≤ quad G fun k => X j k := gsSq_le_quad hG ne last
  have siegel : gsSq G i ≤ 2 ^ (r - 1 - i) * gsSq G l := by
    refine (h.gsSq_le (hm.trans hl)).trans (mul_le_mul_of_nonneg_right ?_ (gsSq_pos hG l).le)
    exact pow_le_pow_right₀ one_le_two (by omega)
  have squares : G i i ≤ 2 ^ (r - 1) * quad G fun k => X j k :=
    calc G i i ≤ 2 ^ (i : ℕ) * gsSq G i := (h.diag_le hG i).1.trans (h.diag_le hG i).2
      _ ≤ 2 ^ (i : ℕ) * (2 ^ (r - 1 - i) * quad G fun k => X j k) := by grw [siegel, le_norm]
      _ = _ := by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_sub_one_of_lt i.2)]
  grw [squares, sqrt_mul (by positivity), le_max, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul zero_le_two,
    Nat.cast_pred i.pos, mul_one_div]

theorem poly_ldlRoot {Γ : Ctx} {ν : Γ.ι → ℕ} {r : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℚ} (hν : PolyU Γ ν)
    (hA : Poly Γ A) (h : ∀ i, (re (A i)).PosDef) : Poly Γ fun i => ldlRoot (ν i) (A i) :=
  (poly_cholBelow hν hA fun i => Matrix.posDef_map_ratCast_iff.1 (h i)).transpose_sq

end

/-! ## Lemma 2.5: short vectors -/

variable {n : ℕ}

/-- The matrix `G` of the proof, for the Gram matrix of the reduced basis. -/
private abbrev lastGram (G : Matrix (Fin n) (Fin n) ℚ) := leadGram G (lastSmall_le G)

/-- The matrix `E₀`. -/
private def rounded (G : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin (lastSmall G)) (Fin (lastSmall G)) ℚ :=
  roundMat (5 * n ^ 2 + 10) (ldlRoot 14 (lastGram G))ᵀ

section
variable {G : Matrix (Fin n) (Fin n) ℚ}

private theorem first_eq {i : Fin n} (hi : i.1 = 0) : first G = gsSq G i := by
  obtain _ | n := n
  · exact i.elim0
  · obtain rfl : i = 0 := Fin.ext hi
    simp [first]

private theorem re_lastGram : re (lastGram G) = (first G : ℝ)⁻¹ • lead (re G) (lastSmall_le G) := by
  ext; simp [leadGram, lead, re]

private theorem nm_eq (c : Fin (lastSmall G) → ℝ) :
    quad (re ((rounded G)ᵀ * rounded G)) c = norm₂ (re (rounded G) *ᵥ c) ^ 2 := by
  rw [norm₂_mulVec_sq, re_mul, re_transpose]

private theorem one_le_lastSmall (hn : 1 ≤ n) : 1 ≤ lastSmall G :=
  Finset.le_sup (f := fun i : Fin n => i.1 + 1) (b := ⟨0, hn⟩) (by simp [first_eq (G := G) (i := ⟨0, hn⟩) rfl])

variable (hG : (re G).PosDef) (h : IsReduced (re G))
include hG

private theorem first_pos (i : Fin n) : (0 : ℝ) < first G := by
  rw [first_eq (i := ⟨0, i.pos⟩) rfl, ← gsSq_re]; exact gsSq_pos hG _

private theorem posDef_lastGram : (re (lastGram G)).PosDef := by
  rcases isEmpty_or_nonempty (Fin (lastSmall G)) with e | ⟨⟨i⟩⟩
  · exact posDef_iff_quad.2 ⟨Subsingleton.elim .., fun x hx => absurd (Subsingleton.elim ..) hx⟩
  · exact re_lastGram ▸ (hG.submatrix (Fin.castLE_injective _)).smul
      (inv_pos.2 (first_pos hG (i.castLE (lastSmall_le G))))

private theorem quad_lead {z : Fin n → ℤ} (hz : ∀ i, lastSmall G ≤ i.1 → z i = 0) (i : Fin n) :
    quad (re G) (fun i => z i) = first G * quad (re (lastGram G)) fun i => z (i.castLE (lastSmall_le G)) := by
  rw [re_lastGram, map_smul, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (first_pos hG i).ne']
  have beyond j (hj : j ∉ Set.range (Fin.castLE (lastSmall_le G))) : (z j : ℝ) = 0 :=
    Int.cast_eq_zero.2 (hz j (not_lt.1 fun c => hj ⟨⟨j, c⟩, rfl⟩))
  exact (Matrix.bilin_submatrix (Fin.castLE_injective _) (re G) beyond beyond).symm

include h

/-- `2^(-i) ≤ β_i²/β₁² ≤ 2^(l-i)` for `i ≤ l`; here the indices are counted from zero. -/
private theorem ratio_mem (i : Fin (lastSmall G)) :
    (2 ^ (i + 1 : ℕ))⁻¹ ≤ gsSq (re (lastGram G)) i ∧ gsSq (re (lastGram G)) i ≤ 2 ^ (lastSmall G - (i + 1)) := by
  have first_pos := first_pos hG (i.castLE (lastSmall_le G))
  obtain ⟨m, hm, last⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter fun i => gsSq G i ≤ first G)
    (Finset.nonempty_iff_ne_empty.2 fun e => i.pos.ne' (by rw [lastSmall, e]; rfl)) fun i => i.1 + 1
  replace last : lastSmall G = m + 1 := last
  have last_le : gsSq (re G) m ≤ first G := gsSq_re G m ▸ Rat.cast_le.2 (Finset.mem_filter.1 hm).2
  have from_first := h.gsSq_le (j := ⟨0, m.pos⟩) (i := i.castLE (lastSmall_le G)) (Nat.zero_le _)
  have to_last := h.gsSq_le (j := i.castLE (lastSmall_le G)) (i := m) (Nat.le_of_lt_succ (i.2.trans_eq last))
  rw [gsSq_re, ← first_eq rfl] at from_first
  rw [re_lastGram, gsSq_smul (inv_pos.2 first_pos).ne', gsSq_lead, le_inv_mul_iff₀ first_pos,
    mul_inv_le_iff₀' (by positivity), inv_mul_le_iff₀' first_pos, show lastSmall G - (i + 1) = m - i by omega]
  refine ⟨from_first.trans ?_, to_last.trans (mul_le_mul_of_nonneg_left last_le (by positivity))⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ _)) (gsSq_pos hG _).le

/-- The entries of `G` are at most `2^l` in absolute value. -/
private theorem abs_entry_le (i j : Fin (lastSmall G)) : |re (lastGram G) i j| ≤ 2 ^ lastSmall G := by
  have diag_le (i : Fin (lastSmall G)) : re (lastGram G) i i ≤ 2 ^ lastSmall G := by
    have first_pos := first_pos hG (i.castLE (lastSmall_le G))
    have reduced := h.diag_le hG (i.castLE (lastSmall_le G))
    calc re (lastGram G) i i ≤ 2 ^ (i : ℕ) * gsSq (re (lastGram G)) i := by
          rw [re_lastGram, gsSq_smul (inv_pos.2 first_pos).ne', gsSq_lead, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (reduced.1.trans reduced.2) (inv_pos.2 first_pos).le
      _ ≤ 2 ^ (i : ℕ) * 2 ^ (lastSmall G - (i + 1)) := by grw [(ratio_mem hG h i).2]
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  have symm := (posDef_lastGram hG).isSymm.apply i j
  have nonneg := Matrix.PosSemidef.quad_nonneg (posDef_lastGram hG).posSemidef
  have sum := nonneg (Pi.single i 1 + Pi.single j 1)
  have difference := nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [quad_apply, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_one_dotProduct,
    mulVec_single_one,
    Pi.add_apply, Pi.sub_apply, col_apply] at sum difference
  exact abs_le.2 ⟨by linarith [diag_le i, diag_le j], by linarith [diag_le i, diag_le j]⟩

/-- The least eigenvalue of `G` is at least `2^(-l²) (l 2^l)^(1-l) ≥ 2^(-3 l²)`. -/
private theorem least (c : Fin (lastSmall G) → ℝ) :
    (2 ^ (3 * lastSmall G ^ 2))⁻¹ * c ⬝ᵥ c ≤ quad (re (lastGram G)) c := by
  rcases isEmpty_or_nonempty (Fin (lastSmall G)) with e | ⟨⟨i₀⟩⟩
  · simp [quad_apply]
  have definite := posDef_lastGram hG
  have entries := abs_entry_le hG h
  have ratios (i) := (ratio_mem hG h i).1
  generalize re (lastGram G) = A at *
  generalize lastSmall G = l at *
  have l_pos : 0 < l := i₀.pos
  have : Nonempty (Fin l) := ⟨i₀⟩
  have le_det : (2 ^ l ^ 2)⁻¹ ≤ A.det :=
    calc ((2 : ℝ) ^ l ^ 2)⁻¹ = ∏ _ : Fin l, (2 ^ l)⁻¹ := by simp [sq, pow_mul]
      _ ≤ ∏ i, gsSq A i := Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ =>
          (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two i.2)).trans (ratios i)
      _ = A.det := (det_eq_prod_gsSq (gsSq_ne_zero definite)).symm
  have trace_le : A.trace ≤ l * 2 ^ l := by
    simpa [trace] using Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => (le_abs_self _).trans (entries i i)
  have power_le : ((l : ℝ) * 2 ^ l) ^ (l - 1) ≤ 2 ^ (2 * l ^ 2) := by
    grw [Nat.cast_le_two_pow l, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.sub_le l 1])
  have squares : 0 ≤ c ⬝ᵥ c := norm₂_sq c ▸ sq_nonneg _
  calc ((2 : ℝ) ^ (3 * l ^ 2))⁻¹ * c ⬝ᵥ c = (2 ^ l ^ 2)⁻¹ / 2 ^ (2 * l ^ 2) * c ⬝ᵥ c := by field
    _ ≤ (2 ^ l ^ 2)⁻¹ / (l * 2 ^ l) ^ (l - 1) * c ⬝ᵥ c := by gcongr
    _ ≤ A.det / A.trace ^ (l - 1) * c ⬝ᵥ c := by
        have := definite.trace_pos
        gcongr
    _ ≤ quad A c := by simpa [quad_one] using quad_mono definite.det_div_trace_pow_smul_one_le c

/-- For `(1 - 10⁻⁴) G ⪯ E Eᵀ ⪯ G` and the rounded matrix `E₀`:
`0.999 (cᵀ G c)^(1/2) ≤ ‖E₀ c‖ ≤ 1.001 (cᵀ G c)^(1/2)`. -/
private theorem rounded_spec (c : Fin (lastSmall G) → ℝ) :
    0.999 * √(quad (re (lastGram G)) c) ≤ norm₂ (re (rounded G) *ᵥ c) ∧
      norm₂ (re (rounded G) *ᵥ c) ≤ 1.001 * √(quad (re (lastGram G)) c) := by
  have definite := posDef_lastGram hG
  obtain ⟨lower, upper⟩ := ldlRoot_spec 14 definite
  replace lower : (1 - 1 / 10 ^ 4 : ℝ) • re (lastGram G) ≤
      re (ldlRoot 14 (lastGram G)) * (re (ldlRoot 14 (lastGram G)))ᵀ :=
    (smul_le_smul_of_nonneg_right (by norm_num) definite.posSemidef.nonneg).trans lower
  have rank_le := lastSmall_le G
  have nonneg := Matrix.PosSemidef.quad_nonneg definite.posSemidef c
  have eigenvalue := (inv_mul_le_iff₀ (by positivity)).1 (least hG h c)
  refine norm₂_round_root (y := 2 * n ^ 2) (by nlinarith) definite (by norm_num) ⟨lower, upper⟩
    (norm₂_le_of_sq (by positivity) (eigenvalue.trans ?_))
  logs

omit hG h in
/-- PAPER. P04, proof of Lemma 2.5: the entries of `E₀` have bit lengths that are polynomial in `n`. -/
theorem entries_rounded (hG : (re G).PosDef) (h : IsReduced (re G)) {E₀}
    (hE : E₀ = roundMat (5 * n ^ 2 + 10) (ldlRoot 14 (leadGram G (lastSmall_le G)))ᵀ) (i j) :
    (E₀ i j).den ≤ 2 ^ (5 * n ^ 2 + 10) ∧ |E₀ i j| ≤ 2 ^ (n + 1) := by
  obtain rfl : E₀ = rounded G := hE
  refine ⟨(onGrid_roundMat _ _).den_le i j, (Rat.cast_le (K := ℝ)).1 ?_⟩
  have rank_le := lastSmall_le G
  have diag_le := (le_abs_self _).trans (abs_entry_le hG h j j)
  calc ((|rounded G i j| : ℚ) : ℝ) ≤ norm₂ (re (rounded G) *ᵥ Pi.single j 1) := by
        simpa using abs_le_norm₂ (re (rounded G) *ᵥ Pi.single j 1) i
    _ ≤ 1.001 * √(re (lastGram G) j j) := by simpa [quad_apply] using (rounded_spec hG h (Pi.single j 1)).2
    _ ≤ 1.001 * √(2 ^ lastSmall G) := by gcongr
    _ ≤ _ := by logs

private theorem posDef_rounded : ((rounded G)ᵀ * rounded G).PosDef := by
  refine Matrix.posDef_map_ratCast_iff.1 (posDef_iff_quad.2 ⟨isSymm_re.2 (isSymm_transpose_mul_self _), fun c hc => ?_⟩)
  have form_pos : 0 < √(quad (re (lastGram G)) c) := sqrt_pos.2 ((posDef_lastGram hG).quad_pos hc)
  have norm_pos : 0 < norm₂ (re (rounded G) *ᵥ c) := by linarith [(rounded_spec hG h c).1]
  exact (pow_pos norm_pos 2).trans_eq (nm_eq c).symm

/-- The coefficients `c` give a nonzero vector that is shortest up to the factor `1.001/0.999`. -/
private def NearShortest (G : Matrix (Fin n) (Fin n) ℚ) (c : Fin n → ℤ) : Prop :=
  c ≠ 0 ∧ ∀ z : Fin n → ℤ, z ≠ 0 → √(quad (re G) fun i => c i) ≤ 1.001 / 0.999 * √(quad (re G) fun i => z i)

omit h in
/-- A vector that is not in the lattice `L'` generated by `b_1, …, b_l` has norm greater than `β₁ = ‖b₁‖`. -/
private theorem first_lt_of_outside {z : Fin n → ℤ} {i : Fin n} (hi : lastSmall G ≤ i.1) (ne : z i ≠ 0) :
    first G < quad (re G) fun i => z i := by
  obtain ⟨m, le, hm, last⟩ := Fin.exists_last_ne_zero ne
  have large : first G < gsSq G m := not_le.1 fun small =>
    (Finset.le_sup (f := fun i : Fin n => i.1 + 1) (b := m) (by simpa)).not_gt (Nat.lt_succ_of_le (hi.trans le))
  refine lt_of_lt_of_le ?_ (gsSq_le_quad hG hm last)
  rw [gsSq_re]
  exact_mod_cast large

omit h in
/-- `λ₁(L) = λ₁(L')`: for every nonzero vector of `L` there is one of `L'` that is not longer. -/
private theorem exists_lead_le (hn : 1 ≤ n) {z : Fin n → ℤ} (ne : z ≠ 0) : ∃ z' : Fin n → ℤ, z' ≠ 0 ∧
    (∀ i, lastSmall G ≤ i.1 → z' i = 0) ∧ quad (re G) (fun i => z' i) ≤ quad (re G) fun i => z i := by
  by_cases inside : ∀ i, lastSmall G ≤ i.1 → z i = 0
  · exact ⟨z, ne, inside, le_rfl⟩
  push Not at inside
  obtain ⟨i, hi, outside⟩ := inside
  have one_le := one_le_lastSmall (G := G) hn
  refine ⟨Pi.single ⟨0, hn⟩ 1, by simp, fun j hj => Pi.single_eq_of_ne (fun e => by simp [e] at hj; omega) _,
    le_trans (le_of_eq ?_) (first_lt_of_outside hG hi outside).le⟩
  obtain _ | n := n
  · omega
  · simp [quad_apply, first, Fin.sum_univ_succ, dotProduct, mulVec, re_apply]

/-- The coefficients of a shortest vector for `E₀` give a vector `u ∈ L'` with `‖u‖ ≤ (1.001/0.999) λ₁(L)`. -/
private theorem nearShortest_resizeVec (hn : 1 ≤ n) {s} (hs : Voronoi.IsShortest ((rounded G)ᵀ * rounded G) s) :
    NearShortest G (resizeVec n s) := by
  obtain ⟨s_ne, shortest⟩ := hs
  have first_pos := first_pos hG ⟨0, hn⟩
  have coefficients (i : Fin (lastSmall G)) : (resizeVec n s : Fin n → ℤ) (i.castLE (lastSmall_le G)) = s i :=
    dite_eq_left i.2
  refine ⟨fun e => s_ne (funext fun i => (coefficients i).symm.trans (congrFun e _)), fun z₀ ne₀ => ?_⟩
  obtain ⟨z, ne, inside, le⟩ := exists_lead_le hG hn ne₀
  set y : Fin (lastSmall G) → ℤ := fun i => z (i.castLE (lastSmall_le G)) with hy
  have y_ne : y ≠ 0 := fun e => ne (funext fun i =>
    (lt_or_ge i.1 (lastSmall G)).elim (fun c => congrFun e ⟨i, c⟩) (inside i))
  have image_le : norm₂ (re (rounded G) *ᵥ fun i => s i) ≤ norm₂ (re (rounded G) *ᵥ fun i => y i) := by
    have := (Rat.cast_le (K := ℝ)).2 (shortest y y_ne)
    simp only [← quad_re] at this
    exact le_of_sq_le_sq ((nm_eq _).ge.trans (this.trans (nm_eq _).le)) (norm_nonneg _)
  have form_le : √(quad (re (lastGram G)) fun i => s i) ≤ 1.001 / 0.999 * √(quad (re (lastGram G)) fun i => y i) := by
    linarith [(rounded_spec hG h fun i => s i).1, (rounded_spec hG h fun i => y i).2]
  grw [← le, quad_lead hG inside ⟨0, hn⟩, quad_lead hG (fun i hi => dite_eq_right hi.not_gt) ⟨0, hn⟩,
    sqrt_mul first_pos.le, sqrt_mul first_pos.le, mul_left_comm]
  simp only [coefficients]
  gcongr

end

/-- The LLL algorithm gives a reduced basis. -/
theorem isReduced_lllRat {G : Matrix (Fin n) (Fin n) ℚ} (hG : (re G).PosDef) : IsUnit (lllRat G).det ∧
    (re (rowsGram G (lllRat G))).PosDef ∧ IsReduced (re (rowsGram G (lllRat G))) := by
  obtain ⟨unit, reduced⟩ := lllRat_spec (Matrix.posDef_map_ratCast_iff.1 hG)
  have pos : (re (rowsGram G (lllRat G))).PosDef := by
    rw [re_rowsGram]
    exact rowsGram_eq (re G) _ ▸ posDef_rowsGram hG unit.ne_zero
  exact ⟨unit, pos, .of_isLLL (gsSq_pos pos) (isLLL_map_ratCast.2 reduced)⟩

private theorem posDef_re_gram {B : Matrix (Fin n) (Fin n) ℚ} (hB : IsUnit B.det) : (re (B * Bᵀ)).PosDef :=
  re_mul_transpose B B ▸ posDef_mul_transpose (isUnit_det_re hB)

private theorem short_spec (hn : 1 ≤ n) {B : Matrix (Fin n) (Fin n) ℚ} (hB : IsUnit B.det) {s}
    (hs : NearShortest (rowsGram (B * Bᵀ) (lllRat (B * Bᵀ))) s) : s ᵥ* lllRat (B * Bᵀ) ≠ 0 ∧
      norm₂ ((fun i => ((s ᵥ* lllRat (B * Bᵀ)) i : ℝ)) ᵥ* re B) ≤ 1.01 * successiveMinimum (rowLat (re B)) 1 := by
  obtain ⟨u, -⟩ := isReduced_lllRat (posDef_re_gram hB)
  obtain ⟨s0, min⟩ := hs
  set T := lllRat (B * Bᵀ) with hT
  have norm (z : Fin n → ℤ) :
      √(quad (re (rowsGram (B * Bᵀ) T)) fun i => z i) = norm₂ ((fun i => ((z ᵥ* T) i : ℝ)) ᵥ* re B) := by
    rw [re_rowsGram, quad_mul_mul, re_mul, re_transpose,
      show re B * (re B)ᵀ = re B * (1 : Matrix _ _ ℝ) * (re B)ᵀ by rw [Matrix.mul_one], quad_mul_mul, quad_one,
      norm₂_eq_sqrt_dot]
    congr 3 <;> ext <;> simp [vecMul, dotProduct]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have gram := posDef_mul_transpose (isUnit_det_re hB)
  obtain ⟨x, hx, x0, e⟩ := exists_shortest (isLat_rowLat gram).1 (rowLat_ne_bot gram)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have ec : (c ᵥ* T⁻¹) ᵥ* T = c := by rw [inv_vecMul_cancel _ u]
  refine ⟨fun e => s0 (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (e.trans (zero_vecMul T).symm)), ?_⟩
  have := min (c ᵥ* T⁻¹) fun e => x0 (by rw [e, zero_vecMul] at ec; simp [← ec])
  rw [norm, norm, ec] at this
  refine this.trans (mul_le_mul (by norm_num) (Eq.trans_le ?_ e.le) (norm_nonneg _) (by norm_num))
  rw [norm₂]
  congr 1
  ext
  simp [vecMul, dotProduct]

section
variable {S : Interface} {ans : AllowedAnswers S} {B : Matrix (Fin n) (Fin n) ℚ}

private theorem shortReduced_sure (hn : 1 ≤ n) (pos : (re B).PosDef) (red : IsReduced (re B)) :
    (shortReduced B).Sure ans (NearShortest B) := by
  have definite := posDef_rounded pos red
  have shortest :=
    MV13.svp_sure (ans := ans) definite (MV13.fastCell_sure definite) (Nat.ne_of_gt (one_le_lastSmall hn))
  refine .step_bind (.step_bind (.bind (.step_bind (.step_bind (.step_bind shortest))) fun _ hs => ?_))
  exact .pure (nearShortest_resizeVec pos red hn hs)

/-- Lemma 2.5, the output. -/
theorem shortVector_sure (hn : 1 ≤ n) (hB : IsUnit B.det) : (shortVector B).Sure ans fun u =>
    u ≠ 0 ∧ norm₂ ((fun i => (u i : ℝ)) ᵥ* re B) ≤ 1.01 * successiveMinimum (rowLat (re B)) 1 := by
  obtain ⟨-, pos, red⟩ := isReduced_lllRat (posDef_re_gram hB)
  refine .bind' (.step (.bind (sure_lllText (Matrix.posDef_map_ratCast_iff.1 (posDef_re_gram hB))) ?_))
  rintro _ rfl
  exact .bind' (.step (.bind (shortReduced_sure hn pos red) fun _ hs => .step (short_spec hn hB hs)))

private instance {l : ℕ} {G : Matrix (Fin l) (Fin l) ℚ} : Alg.NoCalls (shortLead n G : Alg S _) :=
  ⟨.step_bind <| .step_bind <| .step_bind <| .of_compute (MV13.subst_svp.trans (congrArg _ MV13.subst_fastCell))⟩

instance : Alg.NoCalls (shortVector B : Alg S _) := by walk [shortVector, shortReduced]

end

variable {Γ : Ctx} {pace : Pace} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {n : Γ.ι → ℕ} {G B : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ}

private theorem feas_shortLead {l : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (l i)) (Fin (l i)) ℚ} (hn : PolyU Γ n)
    (hG : Poly Γ G) (pos : ∀ i, (re (G i)).PosDef)
    (pos' : ∀ i, ((roundMat (5 * n i ^ 2 + 10) (ldlRoot 14 (G i))ᵀ)ᵀ *
      roundMat (5 * n i ^ 2 + 10) (ldlRoot 14 (G i))ᵀ).PosDef) (hl : PBd Γ fun i => 2 ^ l i) :
    Feas Γ ans fun i => shortLead (n i) (G i) := by
  have := hG.enum_of_matrix
  refine .bind (.step _ (poly_ldlRoot (.const (UnaryNumber.mk 14)) hG pos)) (.bind (.step _ (roundMat.poly (by poly)
    Poly.var.transpose_sq)) (.bind (.step _ (by poly)) (MV13.feas_fastSvp .var (fun p => ?_) hl.weaken⁺)))
  rw [Alg.out_step.1 p.2.2, Alg.out_step.1 p.1.2.2, Alg.out_step.1 p.1.1.2.2]
  exact pos' _

private theorem feas_shortReduced (hG : Poly Γ G) (pos : ∀ i, (re (G i)).PosDef) (red : ∀ i, IsReduced (re (G i)))
    (hn : PBd Γ fun i => 2 ^ n i) : Feas Γ ans fun i => shortReduced (G i) := by
  have enum := hG.enum_of_matrix
  have rank := enum.un
  have pivots (i k) : gsSq (G i) k ≠ 0 := fun e => (gsSq_pos (pos i) k).ne' ((gsSq_re _ k).trans (by simp [e]))
  have start : Poly Γ fun i => first (G i) := by poly [first]
  have last : Poly _ fun i => lastSmall (G i) := by poly [lastSmall]
  refine .step_share last.fin_mk fun {P} last => ?_
  have leading : Poly (Γ.ext _ P) fun p => lastGram (G p.1) := start.weaken.rat_inv.share fun scale =>
    (hG.weaken.lead (h := fun p => lastSmall_le (G p.1)) last.fin_val).weaken.matrix_scale scale
  refine .bind (.step _ leading) (.bind (feas_shortLead rank.weaken⁺ .var
    (fun p => ?_) (fun p => ?_) (hn.weaken.weaken.of_le fun _ => Nat.pow_le_pow_right two_pos (lastSmall_le _)))
    (by poly [resizeVec])) <;> rw [Alg.out_step.1 p.2.2]
  exacts [posDef_lastGram (pos _), posDef_rounded (pos _) (red _)]

/-- Lemma 2.5, the time: polynomial in `2^n` and in the bit length of the input. -/
theorem feas_shortVector (hB : Poly Γ B) (h : ∀ i, IsUnit (B i).det) (hn : PBd Γ fun i => 2 ^ n i) :
    Feas Γ ans fun i => shortVector (B i) := by
  have := hB.enum_of_matrix
  have definite (i) : (B i * (B i)ᵀ).PosDef := Matrix.posDef_map_ratCast_iff.1 (posDef_re_gram (h i))
  choose _ pos reduced using fun i => isReduced_lllRat (posDef_re_gram (h i))
  refine .step_share (by poly) fun gram => .bind (feas_lllText gram fun p => definite p.1)
    (.bind (.step _ (Poly.rowsGram gram.weaken .var))
      (.bind (feas_shortReduced .var (fun p => ?_) (fun p => ?_) hn.weaken⁺) (by poly))) <;>
    rw [Alg.out_step.1 p.2.2, sure_lllText (definite _) _ p.1.2.2]
  exacts [pos _, reduced _]

end QL.P04
