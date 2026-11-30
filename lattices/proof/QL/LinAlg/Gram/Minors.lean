/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Pivoted
public import QLStatement.Base.Tasks.Gram
import QL.LinAlg.Det.Entries
import QL.LinAlg.Matrix.Select

/-! # Leading blocks and leading minors -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

theorem lead_apply {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k ≤ n) (i j) :
    lead Γ h i j = Γ (i.castLE h) (j.castLE h) := rfl

/-- The leading block of a product with an upper triangular factor on the right. -/
theorem lead_mul {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) {T : Matrix (Fin n) (Fin n) R}
    (upper : T.IsUpperTriangular) {k : ℕ} (h : k ≤ n) : lead (A * T) h = lead A h * lead T h :=
  Matrix.ext fun i j => (dotProduct_comp (Fin.castLE_injective h) (A (i.castLE h)) fun l hl =>
    upper (j.2.trans_le (by simpa using hl))).symm

theorem schur_lead (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) {k : ℕ} (h : k + 1 ≤ n + 1) :
    schur (lead Γ h) = lead (schur Γ) (Nat.le_of_succ_le_succ h) := by
  ext a b
  simp [schur, lead]

theorem pivoted_lead : ∀ {n k : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (h : k ≤ n) (m : ℕ),
    pivoted (lead Γ h) m = lead (pivoted Γ m) h
  | _, _, _, _, 0 => by simp
  | _, 0, _, _, _ + 1 => Subsingleton.elim ..
  | 0, _ + 1, _, h, _ + 1 => absurd h (by omega)
  | n + 1, k + 1, Γ, h, m + 1 => by
    ext a b
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp [pivoted_zero_left, pivoted_zero_right, pivoted_succ_succ, schur_lead, pivoted_lead, lead_apply]

/-- The Gram-Schmidt norms of a leading block are those of the whole matrix. -/
theorem gsSq_lead {k : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (h : k ≤ n) (i : Fin k) :
    gsSq (lead Γ h) i = gsSq Γ (Fin.castLE h i) := by
  rw [← pivoted_diag _ le_rfl, pivoted_lead, lead_apply, pivoted_diag _ (by simp)]

/-- So are the Gram-Schmidt coefficients. -/
theorem gsMu_lead {k : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (h : k ≤ n) (j i : Fin k) :
    gsMu (lead Γ h) j i = gsMu Γ (Fin.castLE h j) (Fin.castLE h i) := by
  simp [gsMu_eq_pivoted _ le_rfl, pivoted_lead, lead_apply]

/-- The leading minors are the partial products of the squared Gram-Schmidt norms. -/
theorem det_lead {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) {k : ℕ} (h : k ≤ n) :
    (lead Γ h).det = ∏ i : Fin k, gsSq Γ (Fin.castLE h i) := by
  rw [det_eq_prod_gsSq fun i => by rw [gsSq_lead]; exact h0 _]
  exact Finset.prod_congr rfl fun i _ => gsSq_lead Γ h i

theorem det_lead_ne_zero {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) {k : ℕ} (h : k ≤ n) :
    (lead Γ h).det ≠ 0 := det_lead h0 h ▸ Finset.prod_ne_zero_iff.2 fun _ _ => h0 _

/-- One more row and column multiply the leading minor by the next squared Gram-Schmidt norm. -/
theorem det_lead_succ {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) {k : ℕ} (h : k + 1 ≤ n) :
    (lead Γ h).det = (lead Γ (Nat.le_of_succ_le h)).det * gsSq Γ ⟨k, h⟩ := by
  rw [det_lead h0, det_lead h0, Fin.prod_univ_castSucc]
  rfl

/-! ## Definite matrices -/

section
variable [LinearOrder K] [IsStrictOrderedRing K] [StarRing K]

theorem det_lead_pos {Γ : Matrix (Fin n) (Fin n) K} (hΓ : Γ.PosDef) {k : ℕ} (h : k ≤ n) : 0 < (lead Γ h).det :=
  (hΓ.submatrix (Fin.castLE_injective h)).det_pos

/-- The leading minors of a positive definite integer matrix are at least 1. -/
theorem one_le_det_lead {M : Matrix (Fin n) (Fin n) ℤ} (hM : (M.map (Int.castRingHom K)).PosDef) {k : ℕ} (h : k ≤ n) :
    1 ≤ (lead (M.map (Int.castRingHom K)) h).det :=
  one_le_det_of_int (fun _ _ => ⟨_, rfl⟩) (det_lead_pos hM h)

end

end QL
