/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Schmidt
public import QLStatement.Base.Tasks.Gram

/-! # Gram-Schmidt data and leading minors under the exchange of neighbors -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The exchange of the indices `i` and `i + 1`. -/
@[expose] def nbSwap (i : Fin n) : Equiv.Perm (Fin (n + 1)) := Equiv.swap i.castSucc i.succ

theorem nbSwap_succ_zero (i : Fin n) : nbSwap i.succ 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

theorem nbSwap_succ_succ (i : Fin n) (k : Fin (n + 1)) : nbSwap i.succ k.succ = (nbSwap i k).succ :=
  (Fin.succ_injective _).swap_apply i.castSucc i.succ k

/-- The Schur complement commutes with an exchange among the later vectors. -/
theorem schur_submatrix_nbSwap (Γ : Matrix (Fin (n + 2)) (Fin (n + 2)) K) (i : Fin n) :
    schur (Γ.submatrix (nbSwap i.succ) (nbSwap i.succ)) = (schur Γ).submatrix (nbSwap i) (nbSwap i) := by
  ext a b
  simp [schur, nbSwap_succ_zero, nbSwap_succ_succ]

/-- After the exchange at `i`: `‖β̃ᵢ‖²` becomes `‖β̃ᵢ₊₁‖² + μ² ‖β̃ᵢ‖²`. -/
theorem gsSq_nbSwap : ∀ {n : ℕ} {Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) K}, Γ.IsSymm → (∀ i, gsSq Γ i ≠ 0) →
    ∀ i : Fin n, gsSq (Γ.submatrix (nbSwap i) (nbSwap i)) i.castSucc =
      gsSq Γ i.succ + gsMu Γ i.succ i.castSucc ^ 2 * gsSq Γ i.castSucc
  | 0, _, _, _, i => i.elim0
  | n + 1, Γ, symm, ne, i => by
    induction i using Fin.cases with
    | zero =>
      have first : Γ 0 0 ≠ 0 := ne 0
      change Γ 1 1 = Γ 1 1 - Γ 1 0 * Γ 0 1 / Γ 0 0 + (Γ 1 0 / Γ 0 0) ^ 2 * Γ 0 0
      rw [symm.apply 1 0]
      field
    | succ i =>
      rw [← Fin.succ_castSucc, gsSq_succ, gsSq_succ, gsSq_succ, gsMu_succ_succ, schur_submatrix_nbSwap]
      exact gsSq_nbSwap (isSymm_schur symm) (fun j => ne j.succ) i

/-- An exchange at `i` moves no index of a block of size at most `i`. -/
private theorem nbSwap_castLE_of_le (i : Fin n) {k : ℕ} (h : k ≤ n + 1) (hk : k ≤ i.val) (a : Fin k) :
    nbSwap i (Fin.castLE h a) = Fin.castLE h a :=
  Equiv.swap_apply_of_ne_of_ne (by simp only [ne_eq, Fin.ext_iff, Fin.val_castLE, Fin.val_castSucc]; grind)
    (by simp only [ne_eq, Fin.ext_iff, Fin.val_castLE, Fin.val_succ]; grind)

/-- The exchange at `i` changes no leading minor except the one of size `i + 1`. -/
theorem det_lead_nbSwap {R : Type*} [CommRing R] (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i : Fin n) {k : ℕ}
    (h : k ≤ n + 1) (hk : k ≠ i.val + 1) :
    (lead (Γ.submatrix (nbSwap i) (nbSwap i)) h).det = (lead Γ h).det := by
  rcases Nat.lt_or_ge k (i.val + 1) with place | place
  · congr 1
    ext a b
    simp [lead, nbSwap_castLE_of_le i h (Nat.le_of_lt_succ place)]
  · let a : Fin k := ⟨i, by omega⟩
    let b : Fin k := ⟨i + 1, by omega⟩
    have inside (x) : nbSwap i (Fin.castLE h x) = Fin.castLE h (Equiv.swap a b x) :=
      (Fin.castLE_injective h).swap_apply a b x
    rw [← det_submatrix_equiv_self (Equiv.swap a b) (lead Γ h)]
    congr 1
    ext a b
    simp [lead, inside]

end QL
