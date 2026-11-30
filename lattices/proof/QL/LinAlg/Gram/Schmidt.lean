/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Block

/-! # Gram-Schmidt data of a Gram matrix over any field: the recursion by Schur complements

`gsSq G i` is `‖ẽᵢ‖²` and `gsMu G j i` is `⟨eⱼ, ẽᵢ⟩ / ‖ẽᵢ‖²` for the family `(eᵢ)` with Gram matrix `G`
(P01 Section A.1). -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

@[simp] theorem gsSq_zero (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : gsSq G 0 = G 0 0 := rfl

@[simp] theorem gsSq_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin n) :
    gsSq G i.succ = gsSq (schur G) i := rfl

@[simp] theorem gsMu_succ_zero (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j : Fin n) :
    gsMu G j.succ 0 = G j.succ 0 / G 0 0 := rfl

@[simp] theorem gsMu_succ_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (j i : Fin n) :
    gsMu G j.succ i.succ = gsMu (schur G) j i := rfl

@[simp] theorem gsMu_zero_left (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin (n + 1)) :
    gsMu G 0 i = 0 := by
  cases i using Fin.cases <;> rfl

theorem gsMu_eq_zero : ∀ {n : ℕ} (G : Matrix (Fin n) (Fin n) K) {i j : Fin n}, j ≤ i → gsMu G j i = 0
  | 0, _, i, _, _ => i.elim0
  | _ + 1, G, i, j, h => by
    induction j using Fin.cases with
    | zero => exact gsMu_zero_left G i
    | succ j =>
      induction i using Fin.cases with
      | zero => exact absurd h (Fin.not_le.mpr (Fin.succ_pos j))
      | succ i => exact gsMu_eq_zero (schur G) (Fin.succ_le_succ_iff.mp h)

/-! ## `schur` is the Schur complement of the first coordinate -/

section
variable (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K)

theorem schur_eq_schurComplement : schur G = schurComplement (G.submatrix (finSplit 1 n) (finSplit 1 n)) := by
  ext i j
  simp [schur, schurComplement, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    mul_apply, inv_subsingleton, finSplit_inl, finSplit_inr, div_eq_mul_inv, mul_right_comm]

theorem det_corner : (G.submatrix (finSplit 1 n) (finSplit 1 n)).toBlocks₁₁.det = G 0 0 := det_fin_one _

theorem det_eq_mul_det_schur (h0 : G 0 0 ≠ 0) : G.det = G 0 0 * (schur G).det := by
  rw [← det_submatrix_equiv_self (finSplit 1 n), det_eq_mul_det_schurComplement (det_corner G ▸ h0.isUnit),
    det_corner, schur_eq_schurComplement]

theorem schur_map (f : K →+* L) : schur (G.map f) = (schur G).map f := by
  rw [schur_eq_schurComplement, schur_eq_schurComplement, ← schurComplement_map, submatrix_map]

theorem schur_smul {c : K} (hc : c ≠ 0) : schur (c • G) = c • schur G := by
  rw [schur_eq_schurComplement, schur_eq_schurComplement, ← schurComplement_smul hc]
  rfl

theorem isSymm_schur {G : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hG : G.IsSymm) : (schur G).IsSymm :=
  schur_eq_schurComplement G ▸ isSymm_schurComplement (hG.submatrix _)

end

theorem det_eq_prod_gsSq : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) K}, (∀ i, gsSq G i ≠ 0) → G.det = ∏ i, gsSq G i
  | 0, _, _ => by simp
  | _ + 1, G, h0 => by
    simp [det_eq_mul_det_schur G (h0 0), det_eq_prod_gsSq fun i => h0 i.succ, Fin.prod_univ_succ]

/-! ## Positive definite Gram matrices -/

variable {F : Type*} [Field F] [LinearOrder F] [StarRing F] [TrivialStar F]

theorem posDef_schur {G : Matrix (Fin (n + 1)) (Fin (n + 1)) F} (hG : G.PosDef) : (schur G).PosDef :=
  schur_eq_schurComplement G ▸ posDef_schurComplement (hG.submatrix (finSplit 1 n).injective)

@[sign] theorem gsSq_pos : ∀ {n : ℕ} {G : Matrix (Fin n) (Fin n) F}, G.PosDef → ∀ i, 0 < gsSq G i
  | 0, _, _, i => i.elim0
  | _ + 1, _, hG, i => by
    induction i using Fin.cases with
    | zero => exact hG.diag_pos
    | succ i => exact gsSq_pos (posDef_schur hG) i

theorem gsSq_ne_zero {G : Matrix (Fin n) (Fin n) F} (hG : G.PosDef) (i) : gsSq G i ≠ 0 := (gsSq_pos hG i).ne'

end QL
