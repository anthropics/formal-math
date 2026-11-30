/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Minors
public import QL.LinAlg.Gram.Coordinates

/-! # The Gram-Schmidt numbers are quotients of minors -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The rows `0, …, k - 1, j`. -/
@[expose] def rowSel {k : ℕ} (h : k + 1 ≤ n) (j : Fin n) (a : Fin (k + 1)) : Fin n :=
  if a.val < k then Fin.castLE h a else j

theorem rowSel_zero {k : ℕ} (h : k + 2 ≤ n + 1) (j : Fin (n + 1)) : rowSel h j 0 = 0 := by
  simp [rowSel]

theorem rowSel_succ {k : ℕ} (h : k + 2 ≤ n + 1) (j : Fin n) (a : Fin (k + 1)) :
    rowSel h j.succ a.succ = (rowSel (Nat.le_of_succ_le_succ h) j a).succ := by
  simp only [rowSel, Fin.val_succ, Nat.add_lt_add_iff_right]
  split_ifs <;> simp

/-- The leading block of size `k` bordered by row `a` and the column `z`. -/
@[expose] def bordered {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k + 1 ≤ n) (a : Fin n) (z : Fin n → R) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  of fun i j => if j.val < k then Γ (rowSel h a i) (j.castLE h) else z (rowSel h a i)

theorem bordered_col {R : Type*} (Γ : Matrix (Fin n) (Fin n) R) {k : ℕ} (h : k + 1 ≤ n) (a b : Fin n) :
    bordered Γ h a (Γ.col b) = Γ.submatrix (rowSel h a) (rowSel h b) :=
  Matrix.ext fun _ _ => (apply_ite (Γ _) ..).symm

theorem eliminated_eq_gsDual : ∀ {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) (z), eliminated Γ n z = gsDual Γ z
  | 0, _, _ => Subsingleton.elim ..
  | _ + 1, Γ, z => by rw [gsDual_cons, ← eliminated_eq_gsDual, eliminated]

/-- Each entry is a bordered leading minor over a leading minor; their size `c` is the number of pivots that changed
the entry. -/
theorem eliminated_mul_det : ∀ {n : ℕ} {Γ : Matrix (Fin n) (Fin n) K}, (∀ i, gsSq Γ i ≠ 0) →
    ∀ {m c : ℕ} {a : Fin n} (z) (h : c + 1 ≤ n), c = min m a →
      eliminated Γ m z a * (lead Γ (Nat.le_of_succ_le h)).det = (bordered Γ h a z).det
  | 0, _, _, _, _, a, _, _, _ => a.elim0
  | n + 1, Γ, h0, m, 0, a, z, h, e => by
    rw [det_isEmpty, mul_one, det_fin_one]
    cases m <;> cases a using Fin.cases <;> first | rfl | simp at e
  | n + 1, Γ, h0, m, c + 1, a, z, h, e => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < m by omega)
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.2 (show a ≠ 0 by rintro rfl; simp at e)
    have corner : lead Γ (Nat.le_of_succ_le h) 0 0 = Γ 0 0 := by simp [lead]
    have corner' : bordered Γ h a.succ z 0 0 = Γ 0 0 := by simp [bordered, rowSel_zero]
    have rest : schur (bordered Γ h a.succ z) =
        bordered (schur Γ) (Nat.le_of_succ_le_succ h) a fun j => z j.succ - gsMu Γ j.succ 0 * z 0 := by
      ext i j
      by_cases lt : j.val < c <;> simp [schur, bordered, rowSel_zero, rowSel_succ, lt, div_mul_eq_mul_div]
    rw [det_eq_mul_det_schur _ (corner ▸ h0 0), det_eq_mul_det_schur _ (corner' ▸ h0 0), corner, corner', rest,
      schur_lead, ← eliminated_mul_det (m := m) (fun i => h0 i.succ) _ _ (by simp at e; omega), mul_left_comm]
    rfl

variable {Γ : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0)
include h0

theorem pivoted_mul_det {m c : ℕ} {a b : Fin n} (h : c + 1 ≤ n) (e : c = min m (min a b)) :
    pivoted Γ m a b * (lead Γ (Nat.le_of_succ_le h)).det = (bordered Γ h a (Γ.col b)).det :=
  eliminated_mul_det h0 _ h (by omega)

/-- `⟨z, β̃ₖ⟩` times the leading minor of size `k`: the next minor with `z` for its last column. -/
theorem gsDual_mul_det (z : Fin n → K) (k : Fin n) : gsDual Γ z k * (lead Γ k.2.le).det = (bordered Γ k.2 k z).det :=
  eliminated_eq_gsDual Γ z ▸ eliminated_mul_det h0 z k.2 (min_eq_right k.2.le).symm

/-- `μⱼᵢ` times the leading minor of size `i + 1`: the minor with row `j` for the last row. -/
theorem gsMu_mul_det {i j : Fin n} (lt : i < j) : gsMu Γ j i * (lead Γ i.2).det = (bordered Γ i.2 j (Γ.col i)).det := by
  rw [← pivoted_mul_det h0 (m := i) i.2 (by simp [lt.le]), ← pivoted_div Γ le_rfl lt, pivoted_diag Γ le_rfl,
    det_lead_succ h0, mul_comm _ (gsSq ..), ← mul_assoc, div_mul_cancel₀ _ (h0 _)]

end QL
