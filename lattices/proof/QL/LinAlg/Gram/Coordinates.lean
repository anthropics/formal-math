/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Pivoted
public import QL.LinAlg.Matrix.Triangular
public import QLStatement.Base.Tasks.Gram
import QL.LinAlg.Matrix.Inverse

/-! # The triangular matrix of the Gram-Schmidt coefficients, and the coordinates that it gives -/

public section

namespace QL

open Matrix Finset

variable {n : ℕ} {K L : Type*} [Field K] [Field L]

/-! ## The centers -/

@[simp] theorem gsCenter_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Fin (n + 1) → K) (i : Fin n) :
    gsCenter G x i.succ = gsCenter (schur G) (Fin.tail x) i := by
  simp [gsCenter, Fin.sum_univ_succ, Fin.tail]

theorem gsCenter_zero (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Fin (n + 1) → K) :
    gsCenter G x 0 = -∑ j : Fin n, G j.succ 0 / G 0 0 * x j.succ := by
  simp [gsCenter, Fin.sum_univ_succ]

/-- The center for the coordinate `i` depends on the later coordinates only. -/
theorem gsCenter_congr {G : Matrix (Fin n) (Fin n) K} {x y : Fin n → K} {i : Fin n}
    (h : ∀ j, i < j → x j = y j) : gsCenter G x i = gsCenter G y i :=
  congrArg _ (Finset.sum_congr rfl fun j _ =>
    (lt_or_ge i j).elim (fun l => by rw [h j l]) fun l => by simp [gsMu_eq_zero G l])

theorem gsCenter_eq_zero {G : Matrix (Fin n) (Fin n) K} {x : Fin n → K} {i : Fin n}
    (h : ∀ j, i < j → x j = 0) : gsCenter G x i = 0 :=
  (gsCenter_congr (y := 0) h).trans (by simp [gsCenter])

theorem gsCenter_map (f : K →+* L) (G : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i : Fin n) :
    gsCenter (G.map f) (castVec f x) i = f (gsCenter G x i) := by
  simp [gsCenter, gsMu_map]

/-! ## The triangular factor -/

theorem ldlU_eq (G : Matrix (Fin n) (Fin n) K) : ldlU G = 1 + (of (gsMu G))ᵀ := by
  ext i j
  rcases eq_or_ne i j with rfl | ne
  · simp [ldlU, gsMu_eq_zero G le_rfl]
  · simp [ldlU, ne]

@[simp] theorem ldlU_apply_self (G : Matrix (Fin n) (Fin n) K) (i) : ldlU G i i = 1 := by simp [ldlU]

theorem isLowerUnitriangular_ldlU (G : Matrix (Fin n) (Fin n) K) : (ldlU G)ᵀ.IsLowerUnitriangular :=
  ⟨fun i j (lt : i < j) => by simp [ldlU, lt.ne', gsMu_eq_zero G lt.le], ldlU_apply_self G⟩

@[simp] theorem det_ldlU (G : Matrix (Fin n) (Fin n) K) : (ldlU G).det = 1 :=
  (det_transpose _).symm.trans (isLowerUnitriangular_ldlU G).det

theorem ldlU_map (f : K →+* L) (G : Matrix (Fin n) (Fin n) K) : ldlU (G.map f) = (ldlU G).map f := by
  ext i j
  simp [ldlU, gsMu_map, apply_ite f]

/-- `U x` is the vector of the Gram-Schmidt coordinates of `x`. -/
theorem ldlU_mulVec (G : Matrix (Fin n) (Fin n) K) (x i) : (ldlU G *ᵥ x) i = x i - gsCenter G x i := by
  rw [ldlU_eq, add_mulVec, one_mulVec, gsCenter, sub_neg_eq_add]
  rfl

theorem transpose_ldlU_succ (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (ldlU G)ᵀ = lowerCons 1 (fun j => gsMu G j.succ 0) (ldlU (schur G))ᵀ := by
  ext i j
  induction i using Fin.cases <;> induction j using Fin.cases <;>
    simp [ldlU, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem quad_ldl (G : Matrix (Fin n) (Fin n) K) (h x : Fin n → K) :
    quad ((ldlU G)ᵀ * diagonal h * ldlU G) x = ∑ i, h i * (x i - gsCenter G x i) ^ 2 := by
  simpa only [transpose_transpose, ldlU_mulVec] using quad_conj_diagonal (ldlU G)ᵀ h x

/-! ## Dual vectors -/

theorem gsDual_eq_iff (G : Matrix (Fin n) (Fin n) K) {y w : Fin n → K} :
    gsDual G y = w ↔ ∀ i, w i = y i - ∑ j, gsMu G i j * w j := by
  have unit : IsUnit (ldlU G)ᵀ.det := by simp
  have entry (i) : ((ldlU G)ᵀ *ᵥ w) i = w i + ∑ j, gsMu G i j * w j := by
    rw [ldlU_eq, transpose_add, transpose_one, add_mulVec, one_mulVec]
    rfl
  simp only [eq_sub_iff_add_eq, ← entry, ← funext_iff]
  exact ⟨fun e => e ▸ mulVec_inv_cancel _ unit y, fun e => e ▸ inv_mulVec_cancel _ unit w⟩

theorem gsDual_eq (G : Matrix (Fin n) (Fin n) K) (y : Fin n → K) (i : Fin n) :
    gsDual G y i = y i - ∑ j, gsMu G i j * gsDual G y j := (gsDual_eq_iff G).1 rfl i

/-- Forward substitution. -/
theorem gsDual_cons (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (y : Fin (n + 1) → K) :
    gsDual G y = Fin.cons (y 0) (gsDual (schur G) fun j => y j.succ - gsMu G j.succ 0 * y 0) := by
  refine (gsDual_eq_iff G).2 (Fin.cases (by simp) fun i => ?_)
  simp only [Fin.cons_succ, Fin.cons_zero, Fin.sum_univ_succ, gsMu_succ_succ, ← sub_sub]
  exact gsDual_eq ..

theorem gsDual_eq_of_zero (G : Matrix (Fin n) (Fin n) K) {y : Fin n → K} {i : Fin n} (h : ∀ j < i, y j = 0) :
    gsDual G y i = y i :=
  (isLowerUnitriangular_ldlU G).inv.mulVec_apply h

/-! ## The Gram-Schmidt vectors in the coordinates of the basis -/

theorem dotProduct_gsCoef (G : Matrix (Fin n) (Fin n) K) (y : Fin n → K) (i : Fin n) :
    gsCoef G i ⬝ᵥ y = gsDual G y i := by
  rw [gsDual, ← transpose_nonsing_inv]
  rfl

theorem gsCoef_apply (G : Matrix (Fin n) (Fin n) K) (i j : Fin n) : gsCoef G i j = gsDual G (Pi.single j 1) i := by
  simp [← dotProduct_gsCoef]

theorem gsCoef_eq (G : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    gsCoef G i = Pi.single i 1 - ∑ j, gsMu G i j • gsCoef G j := by
  funext k
  rw [gsCoef_apply, gsDual_eq]
  simp [gsCoef_apply, Pi.single_apply, eq_comm]

theorem gsCoef_of_le (G : Matrix (Fin n) (Fin n) K) {i j : Fin n} (h : i ≤ j) :
    gsCoef G i j = Pi.single (M := fun _ => K) j 1 i :=
  (gsCoef_apply ..).trans (gsDual_eq_of_zero G fun _ hk => Pi.single_eq_of_ne (hk.trans_le h).ne _)

end QL
