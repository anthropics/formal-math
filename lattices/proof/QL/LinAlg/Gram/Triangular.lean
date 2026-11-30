/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Coordinates

/-! # Gram-Schmidt data under a lower triangular change of the basis; uniqueness of the `LDLᵀ` decomposition -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

section
variable (N Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hN : ∀ l : Fin n, N 0 l.succ = 0)
include hN

private theorem conj_apply_zero (j) : (N * Γ * Nᵀ) j 0 = (∑ k, N j k * Γ k 0) * N 0 0 := by
  rw [mul_apply, Fin.sum_univ_succ]
  simp [hN, mul_apply]

variable (ha : N 0 0 ≠ 0) (hγ : Γ 0 0 ≠ 0)
include ha hγ

/-- The Schur complement after a change of basis that keeps the line of the first vector. -/
theorem schur_conj_lower :
    schur (N * Γ * Nᵀ) = N.submatrix Fin.succ Fin.succ * schur Γ * (N.submatrix Fin.succ Fin.succ)ᵀ := by
  let σ := finSplit 1 n
  have blocks : N.submatrix σ σ = fromBlocks (N.submatrix σ σ).toBlocks₁₁ 0 (N.submatrix σ σ).toBlocks₂₁
      (N.submatrix Fin.succ Fin.succ) := by
    ext (i | i) (j | j) <;> simp [σ, toBlocks₁₁, toBlocks₂₁, finSplit_inl, finSplit_inr,
      Subsingleton.elim _ (0 : Fin 1), hN]
  rw [schur_eq_schurComplement, schur_eq_schurComplement, ← submatrix_mul_equiv _ _ _ σ, ← submatrix_mul_equiv _ _ _ σ,
    ← transpose_submatrix, blocks, schurComplement_conj (det_corner Γ ▸ hγ.isUnit) (det_corner N ▸ ha.isUnit)]

/-- The coefficients `μⱼ₀` after such a change. -/
theorem gsMu_conj_lower_zero (j : Fin n) :
    gsMu (N * Γ * Nᵀ) j.succ 0 = (N j.succ 0 + ∑ k : Fin n, N j.succ k.succ * gsMu Γ k.succ 0) / N 0 0 := by
  simp only [gsMu_succ_zero, conj_apply_zero N Γ hN, Fin.sum_univ_succ, hN, zero_mul, Finset.sum_const_zero, add_zero,
    mul_div_assoc']
  rw [← Finset.sum_div]
  field

end

private theorem conj_lower : ∀ {n : ℕ} {N Γ : Matrix (Fin n) (Fin n) K}, N.IsLowerTriangular → (∀ i, N i i ≠ 0) →
    (∀ i, gsSq Γ i ≠ 0) → (∀ i, gsSq (N * Γ * Nᵀ) i = N i i ^ 2 * gsSq Γ i) ∧
      ∀ i j, i < j → gsMu (N * Γ * Nᵀ) j i = (N * (ldlU Γ)ᵀ) j i / N i i
  | 0, _, _, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, N, Γ, lower, diag, ne => by
    have first (l : Fin n) : N 0 l.succ = 0 := lower l.succ_pos
    have rest := schur_conj_lower N Γ first (diag 0) (ne 0)
    obtain ⟨sq, mu⟩ := conj_lower (lower.submatrix Fin.strictMono_succ) (fun _ => diag _) fun i => ne i.succ
    have corner : gsSq (N * Γ * Nᵀ) 0 = N 0 0 ^ 2 * gsSq Γ 0 := by
      simp [conj_apply_zero N Γ first, Fin.sum_univ_succ, first, pow_two, mul_right_comm]
    refine ⟨Fin.cases corner fun i => (congrArg (gsSq · i) rest).trans (sq i), fun i j lt => ?_⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 lt.ne_bot
    rw [transpose_ldlU_succ, mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero => simpa using gsMu_conj_lower_zero N Γ first (diag 0) (ne 0) j
    | succ i => simpa [rest, mul_apply] using mu i j (Fin.succ_lt_succ_iff.1 lt)

section
variable {N Γ : Matrix (Fin n) (Fin n) K} (lower : N.IsLowerTriangular) (diag : ∀ i, N i i ≠ 0)
  (ne : ∀ i, gsSq Γ i ≠ 0)
include lower diag ne

theorem gsSq_conj_lower (i) : gsSq (N * Γ * Nᵀ) i = N i i ^ 2 * gsSq Γ i := (conj_lower lower diag ne).1 i

theorem gsMu_conj_lower {i j} (lt : i < j) : gsMu (N * Γ * Nᵀ) j i = (N * (ldlU Γ)ᵀ) j i / N i i :=
  (conj_lower lower diag ne).2 i j lt

end

/-- A lower unitriangular change of the basis keeps the Gram-Schmidt norms. -/
theorem gsSq_rowsGram_unitri {Γ : Matrix (Fin n) (Fin n) K} {N : Matrix (Fin n) (Fin n) ℤ} (h0 : ∀ i, gsSq Γ i ≠ 0)
    (hN : N.IsLowerUnitriangular) (i) : gsSq (rowsGram Γ N) i = gsSq Γ i := by
  simpa [hN.diag, rowsGram_eq] using gsSq_conj_lower (hN.lower.map (Int.castRingHom K)) (by simp [hN.diag]) h0 i

/-! ## Diagonal matrices and the matrices `L D Lᵀ` -/

theorem schur_diagonal (d : Fin (n + 1) → K) : schur (diagonal d) = diagonal (Fin.tail d) := by
  ext i j
  simp [schur, diagonal_apply, Fin.tail]

theorem gsSq_diagonal : ∀ {n : ℕ} (d : Fin n → K), gsSq (diagonal d) = d
  | 0, _ => Subsingleton.elim ..
  | _ + 1, d => funext (Fin.cases (by simp) fun i => by rw [gsSq_succ, schur_diagonal, gsSq_diagonal, Fin.tail])

theorem ldlU_diagonal : ∀ {n : ℕ} (d : Fin n → K), ldlU (diagonal d) = 1
  | 0, _ => Subsingleton.elim ..
  | _ + 1, d => by
    rw [← transpose_eq_one, transpose_ldlU_succ, schur_diagonal, ldlU_diagonal, transpose_one]
    simpa using! lowerCons_smul_one (1 : K)

theorem gsSq_one (i : Fin n) : gsSq (1 : Matrix (Fin n) (Fin n) K) i = 1 := congrFun (gsSq_diagonal fun _ => 1) i

theorem gsMu_one (j i : Fin n) : gsMu (1 : Matrix (Fin n) (Fin n) K) j i = 0 := by
  simpa [ldlU_eq] using congrFun₂ (ldlU_diagonal fun _ : Fin n => (1 : K)) i j

variable {L : Matrix (Fin n) (Fin n) K} {d : Fin n → K} (hL : L.IsLowerUnitriangular) (ne : ∀ i, d i ≠ 0)
include hL ne

theorem gsSq_ldl : gsSq (L * diagonal d * Lᵀ) = d := funext fun i => by
  simp [gsSq_conj_lower hL.lower (by simp [hL.diag]) (gsSq_diagonal d ▸ ne :), hL.diag, gsSq_diagonal]

theorem gsMu_ldl {i j} (lt : i < j) : gsMu (L * diagonal d * Lᵀ) j i = L j i := by
  simp [gsMu_conj_lower hL.lower (by simp [hL.diag]) (gsSq_diagonal d ▸ ne :) lt, hL.diag, ldlU_diagonal]

theorem ldlU_ldl : ldlU (L * diagonal d * Lᵀ) = Lᵀ := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [ldlU, h.ne, gsMu_ldl hL ne h]
  · simp [hL.diag]
  · exact ((isLowerUnitriangular_ldlU _).lower h).trans (hL.lower h).symm

end QL
