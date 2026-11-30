/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Minors
public import QL.LinAlg.Gram.Triangular
import QL.LinAlg.Det.Entries
import QL.LinAlg.Positive.Relative
public import QL.LinAlg.Gram.Exchange

/-! # The potential `D` of [LLL82, (1.23)]

Size reduction keeps it. An exchange where Lovász's condition fails multiplies it by less than 3/4. It is `≥ 1` for
positive definite integer matrices. -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The product of the leading minors of sizes 1 to `n`. -/
@[expose] def pot (Γ : Matrix (Fin n) (Fin n) K) : K := ∏ k : Fin n, (lead Γ (Nat.succ_le_of_lt k.isLt)).det

/-- The potential depends on the Gram-Schmidt norms only. -/
theorem pot_congr {Γ Γ' : Matrix (Fin n) (Fin n) K} (h0 : ∀ i, gsSq Γ i ≠ 0) (h : ∀ i, gsSq Γ' i = gsSq Γ i) :
    pot Γ' = pot Γ :=
  Finset.prod_congr rfl fun k _ => by
    rw [det_lead h0, det_lead fun i => by rw [h]; exact h0 i]
    exact Finset.prod_congr rfl fun i _ => h _

variable [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]

/-- Lovász's condition fails for the basis vectors `i` and `i + 1`. -/
@[expose] def ViolatesLovasz (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (i : Fin n) : Prop :=
  gsSq Γ i.succ < (3 / 4 - gsMu Γ i.succ i.castSucc ^ 2) * gsSq Γ i.castSucc

/-- [LLL82, (1.23)]: an exchange where Lovász's condition fails reduces `d_(k-1)` by a factor `< 3/4` and leaves the
other `d_i` unchanged. -/
theorem pot_nbSwap_lt {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K} {i : Fin n} (hΓ : Γ.PosDef) (hv : ViolatesLovasz Γ i) :
    pot (Γ.submatrix (nbSwap i) (nbSwap i)) < 3 / 4 * pot Γ := by
  have hi : i.val + 1 ≤ n + 1 := by omega
  have after := det_lead_succ (gsSq_ne_zero (hΓ.submatrix (nbSwap i).injective)) hi
  have before := det_lead_succ (gsSq_ne_zero hΓ) hi
  rw [det_lead_nbSwap Γ i (Nat.le_of_succ_le hi) (Nat.lt_succ_self _).ne,
    show (⟨i.val, hi⟩ : Fin (n + 1)) = i.castSucc from rfl, gsSq_nbSwap hΓ.isHermitian.isSymm
      (gsSq_ne_zero hΓ)] at after
  rw [show (⟨i.val, hi⟩ : Fin (n + 1)) = i.castSucc from rfl] at before
  have reduced : (lead (Γ.submatrix (nbSwap i) (nbSwap i)) hi).det < 3 / 4 * (lead Γ hi).det := by
    rw [after, before, mul_left_comm]
    exact mul_lt_mul_of_pos_left (by unfold ViolatesLovasz at hv; linarith) (det_lead_pos hΓ (Nat.le_of_succ_le hi))
  have unchanged : ∏ k ∈ Finset.univ.erase i.castSucc,
      (lead (Γ.submatrix (nbSwap i) (nbSwap i)) (Nat.succ_le_of_lt k.isLt)).det =
      ∏ k ∈ Finset.univ.erase i.castSucc, (lead Γ (Nat.succ_le_of_lt k.isLt)).det :=
    Finset.prod_congr rfl fun k hk => det_lead_nbSwap Γ i _ fun h =>
      (Finset.mem_erase.mp hk).1 (Fin.ext (by simpa using h))
  rw [pot, pot, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.castSucc),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i.castSucc), ← mul_assoc, unchanged]
  exact mul_lt_mul_of_pos_right reduced (Finset.prod_pos fun k _ => det_lead_pos hΓ _)

omit [TrivialStar K] in
theorem one_le_pot {M : Matrix (Fin n) (Fin n) ℤ} (hM : (M.map (Int.cast : ℤ → K)).PosDef) :
    1 ≤ pot (M.map (Int.cast : ℤ → K)) :=
  Finset.one_le_prod₀ fun k _ => one_le_det_lead hM (Nat.succ_le_of_lt k.isLt)

/-- There is a positive lower bound for `D` that only depends on the lattice. -/
theorem exists_le_pot {Γ : Matrix (Fin n) (Fin n) ℝ} (hΓ : Γ.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ T, T.det ≠ 0 → m ≤ pot (rowsGram Γ T) := by
  obtain ⟨ε, hε, h⟩ := Matrix.exists_smul_le hΓ PosSemidef.one
  refine ⟨∏ k : Fin n, ε ^ (k.1 + 1), by positivity, fun T hT => Finset.prod_le_prod₀ (fun _ _ => by positivity)
    fun k _ => ?_⟩
  have hk := Nat.succ_le_of_lt k.isLt
  have standard : rowsGram (1 : Matrix (Fin n) (Fin n) ℝ) T = (T * Tᵀ).map (↑) := by
    simpa using rowsGram_intCast (K := ℝ) 1 T
  have pos := standard ▸ posDef_rowsGram (F := ℝ) PosDef.one hT
  have difference := (h.mul_mul_conjTranspose_same (T.map (Int.castRingHom ℝ))).submatrix (Fin.castLE hk)
  calc ε ^ (k.1 + 1) ≤ ε ^ (k.1 + 1) * (lead ((T * Tᵀ).map (↑)) hk).det :=
        le_mul_of_one_le_right (by positivity) (one_le_det_lead pos hk)
    _ = (ε • lead ((T * Tᵀ).map (↑)) hk).det := by rw [det_smul, Fintype.card_fin]
    _ ≤ (lead (rowsGram Γ T) hk).det := by
      refine ((pos.posSemidef.submatrix _).smul hε.le).det_mono (le_iff.2 ?_)
      simpa [← standard, rowsGram_eq, Matrix.mul_sub, Matrix.sub_mul, lead, submatrix_sub,
        submatrix_smul] using difference

end QL
