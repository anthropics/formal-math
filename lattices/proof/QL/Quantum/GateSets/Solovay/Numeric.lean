/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.GaussRat
public import QL.Ket.Distance.Operator
public import QL.Data.Real.Rounding
import QL.Analysis.Matrix.OpNorm
import QL.LinAlg.Form.Rational

/-! # [vMW12] Section 4.3: finite-precision matrices

Matrices of Gaussian rationals, their truncation, the exact test for the operator norm, bounds of the operator norm by
the entries, nets of words up to a global phase. -/

public section

namespace QL.VMW12

open Matrix Crypto.Quantum Complex
open scoped Matrix.Norms.L2Operator

variable {n G : Type} [Fintype n] [DecidableEq n]

/-- Finite-precision matrices. -/
abbrev Mat (n : Type) : Type := Matrix n n QI

/-- The complex matrix that a finite-precision matrix is. -/
@[expose] noncomputable def val : Mat n →+* Matrix n n ℂ := QI.toC.mapMatrix

/-- A matrix with truncated entries; so many bits are kept that the matrix moves by at most `2⁻ᵖ`. -/
@[expose] def trunc (p : ℕ) (A : Mat n) : Mat n := A.map (QI.round (p + 1 + Nat.clog 2 (Fintype.card n)))

/-- The real matrix of twice the size that acts as `A` on real and imaginary parts. -/
@[expose] def realify (A : Mat n) : Matrix (n ⊕ n) (n ⊕ n) ℚ :=
  fromBlocks (A.map (·.re)) (A.map (-·.im)) (A.map (·.im)) (A.map (·.re))

/-- The rational test for `‖A‖ ≤ r`. -/
@[expose]
def NormLe (A : Mat n) (r : ℚ) : Prop := (r ^ 2 • (1 : Matrix (n ⊕ n) (n ⊕ n) ℚ) - (realify A)ᵀ * realify A).PosSemidef

/-! ### The operator norm and the entries -/

section

variable {A : Matrix n n ℂ} {r : ℝ}

theorem norm_entry_le (A : Matrix n n ℂ) (j k : n) : ‖A j k‖ ≤ ‖A‖ := by
  have column_le := A.l2_opNorm_mulVec (EuclideanSpace.single k 1)
  simpa using (PiLp.norm_apply_le _ j).trans column_le

/-- Schur's test. -/
theorem norm_le_of_sums (hr : 0 ≤ r) (rows : ∀ j, ∑ k, ‖A j k‖ ≤ r) (cols : ∀ k, ∑ j, ‖A j k‖ ≤ r) : ‖A‖ ≤ r := by
  refine (Ket.norm_le_iff_knorm hr).2 fun φ => le_of_sq_le_sq ?_ (mul_nonneg hr (knorm_nonneg φ))
  have entry_le (j) : ‖(A *ᵥ φ) j‖ ^ 2 ≤ r * ∑ k, ‖A j k‖ * ‖φ k‖ ^ 2 :=
    calc ‖(A *ᵥ φ) j‖ ^ 2 ≤ (∑ k, ‖A j k‖ * ‖φ k‖) ^ 2 := by
          gcongr
          exact norm_sum_le_of_le _ fun k _ => norm_mul_le ..
      _ ≤ (∑ k, ‖A j k‖) * ∑ k, ‖A j k‖ * ‖φ k‖ ^ 2 :=
          Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) (fun _ _ => by positivity)
            fun _ _ => le_of_eq (by ring)
      _ ≤ r * ∑ k, ‖A j k‖ * ‖φ k‖ ^ 2 := by gcongr; exact rows j
  calc knorm (A *ᵥ φ) ^ 2 = ∑ j, ‖(A *ᵥ φ) j‖ ^ 2 := (nsq_eq_sq_knorm _).symm
    _ ≤ ∑ j, r * ∑ k, ‖A j k‖ * ‖φ k‖ ^ 2 := Finset.sum_le_sum fun j _ => entry_le j
    _ = r * ∑ k, (∑ j, ‖A j k‖) * ‖φ k‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ r * ∑ k, r * ‖φ k‖ ^ 2 := by gcongr; exact cols _
    _ = (r * knorm φ) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow, ← nsq_eq_sq_knorm, sq r, mul_assoc]
        rfl

theorem norm_le_card_mul (hr : 0 ≤ r) (entries : ∀ j k, ‖A j k‖ ≤ r) : ‖A‖ ≤ Fintype.card n * r := by
  refine norm_le_of_sums (by positivity) (fun j => ?_) fun k => ?_
  · simpa using Finset.sum_le_card_nsmul .univ _ r fun k _ => entries j k
  · simpa using Finset.sum_le_card_nsmul .univ _ r fun j _ => entries j k

end

/-! ### Finite-precision matrices -/

@[simp] theorem val_apply (A : Mat n) (j k : n) : val A j k = (A j k).toC := rfl

@[simp] theorem val_conjTranspose (A : Mat n) : val Aᴴ = (val A)ᴴ := ext fun _ _ => QI.toC_star _

@[simp] theorem val_smul (w : QI) (A : Mat n) : val (w • A) = w.toC • val A := ext fun _ _ => map_mul QI.toC _ _

@[simp] theorem val_diagonal (v : n → QI) : val (diagonal v) = diagonal fun j => (v j).toC :=
  diagonal_map (map_zero _)

theorem norm_trunc_sub_le (p : ℕ) (A : Mat n) : ‖val (trunc p A) - val A‖ ≤ 2⁻¹ ^ p := by
  set c := Nat.clog 2 (Fintype.card n)
  have card_le : (Fintype.card n : ℝ) ≤ 2 ^ c := mod_cast Nat.le_pow_clog one_lt_two _
  calc ‖val (trunc p A) - val A‖ ≤ Fintype.card n * 2⁻¹ ^ (p + c) := by
        rw [trunc, Nat.add_right_comm]
        exact norm_le_card_mul (by positivity) fun j k => QI.norm_round_sub_le ..
    _ ≤ 2 ^ c * 2⁻¹ ^ (p + c) := by gcongr
    _ = 2⁻¹ ^ p := by
        simp only [pow_add, inv_pow]
        field

omit [DecidableEq n] in
theorem den_trunc (p : ℕ) (A : Mat n) (j k : n) : Den (2 ^ (p + 1 + Nat.clog 2 (Fintype.card n))) (trunc p A j k) := by
  have part {d : ℕ} {q : ℚ} : Den d q → d * q ∈ (⊥ : Subring ℚ) := fun ⟨z, hz⟩ => ⟨z, hz.symm⟩
  have of_parts {d : ℕ} {w : QI} (re : Den d w.re) (im : Den d w.im) : Den d w :=
    ⟨by simpa using part re, by simpa using part im⟩
  exact of_parts (.grid ⟨_, rfl⟩) (.grid ⟨_, rfl⟩)

/-- The real and imaginary parts of a vector. -/
private def parts (φ : n → ℂ) : EuclideanSpace ℝ (n ⊕ n) := .toLp 2 (Sum.elim (fun j => (φ j).re) fun j => (φ j).im)

omit [Fintype n] [DecidableEq n] in
private theorem parts_surjective : (parts (n := n)).Surjective := fun x =>
  ⟨fun j => ⟨x (.inl j), x (.inr j)⟩, PiLp.ext fun j => by cases j <;> rfl⟩

omit [DecidableEq n] in
private theorem norm_parts (φ : n → ℂ) : ‖parts φ‖ = knorm φ := by
  simp [EuclideanSpace.norm_eq, knorm, nsq, parts, Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, ← sq]

private theorem lin_realify (A : Mat n) (φ : n → ℂ) : lin ((realify A).map (↑)) (parts φ) = parts (val A *ᵥ φ) := by
  ext j
  cases j <;> simp [parts, realify, mulVec, dotProduct, sub_eq_add_neg, Finset.sum_add_distrib, add_comm]

theorem normLe_iff {A : Mat n} {r : ℚ} (hr : 0 ≤ r) : NormLe A r ↔ ‖val A‖ ≤ r := by
  have hr' : (0 : ℝ) ≤ r := mod_cast hr
  have cast_eq : (r ^ 2 • 1 - (realify A)ᵀ * realify A).map (Rat.castHom ℝ) =
      (r : ℝ) ^ 2 • 1 - ((realify A).map (↑))ᵀ * (realify A).map (↑) := by
    ext j k
    simp [mul_apply, one_apply, apply_ite]
  rw [NormLe, ← Matrix.posSemidef_map_ratCast_iff, cast_eq, ← le_iff, transpose_mul_le_iff hr', l2_opNorm_le_iff hr',
    parts_surjective.forall, Ket.norm_le_iff_knorm hr']
  simp only [lin_realify, norm_parts]

/-! ### Words -/

theorem word_reverse_map_inv {M : Type} [Group M] {mat : G → M} {adj : G → G} (inv : ∀ g, mat (adj g) = (mat g)⁻¹)
    (w : List G) : wordProd mat (w.reverse.map adj) = (wordProd mat w)⁻¹ := by
  simp [map_wordProd_reverse mat inv_one mul_inv_rev, wordProd, Function.comp_def, inv]

/-! ## Approximation of unitary matrices up to a global phase; nets of words -/

variable {U : Matrix n n ℂ} {c : ℂ} {η : ℝ} {mat : G → unitaryGroup n ℂ}

theorem norm_det_of_mem (hU : U ∈ unitaryGroup n ℂ) : ‖U.det‖ = 1 :=
  CStarRing.norm_of_mem_unitary (det_of_mem_unitary hU)

theorem smul_mem_unitaryGroup (hc : ‖c‖ = 1) (hU : U ∈ unitaryGroup n ℂ) : c • U ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, hU.2, star_def, mul_conj, normSq_eq_norm_sq, hc]
  simp

/-- The hypothesis of Theorem 4.3: products of gates approximate every unitary operator up to a global phase. -/
@[expose] def UniversalUpToPhase (mat : G → unitaryGroup n ℂ) : Prop :=
  ∀ U : unitaryGroup n ℂ, ∀ ε > 0, ∃ w, NearUpToPhase ε U (wordProd mat w).1

/-- Every operator in `SU(d)` is within `η` of a global phase shift of the product of a word in the list. -/
@[expose] def NetUpToPhase (mat : G → unitaryGroup n ℂ) (η : ℝ) (net : List (List G)) : Prop :=
  ∀ U : specialUnitaryGroup n ℂ, ∃ w ∈ net, NearUpToPhase η U (wordProd mat w).1

end QL.VMW12
