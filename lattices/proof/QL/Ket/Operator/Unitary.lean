/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.Basic

/-! # Unitary matrices -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix

variable {A B : Type} [Fintype A] [DecidableEq A] {U : Matrix A A ℂ}

theorem IsUnitary.one : IsUnitary (1 : Matrix A A ℂ) := by simp [IsUnitary]

theorem IsUnitary.mul {U V : Matrix A A ℂ} (hU : IsUnitary U) (hV : IsUnitary V) : IsUnitary (U * V) :=
  mul_isometry hU hV

theorem IsUnitary.adj (h : IsUnitary U) : IsUnitary Uᴴ := by
  rw [IsUnitary, conjTranspose_conjTranspose, mul_eq_one_comm.1 h]

theorem IsUnitary.listProd {l : List (Matrix A A ℂ)} (h : ∀ U ∈ l, IsUnitary U) : IsUnitary l.prod :=
  List.prod_induction _ (fun _ _ => .mul) .one h

theorem IsUnitary.pow (h : IsUnitary U) (k : ℕ) : IsUnitary (U ^ k) :=
  List.prod_replicate k U ▸ .listProd fun _ hV => List.eq_of_mem_replicate hV ▸ h

theorem IsUnitary.prodRev {n : ℕ} {U : Fin n → Matrix A A ℂ} (h : ∀ i, IsUnitary (U i)) : IsUnitary (prodRev U) :=
  prodRev_unitary h

theorem IsUnitary.submatrix [Fintype B] [DecidableEq B] (h : IsUnitary U) (e : B ≃ A) :
    IsUnitary (U.submatrix e e) := by
  rw [IsUnitary, conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]

theorem isUnitary_diagonal {u : A → ℂ} (h : ∀ a, ‖u a‖ = 1) : IsUnitary (diagonal u) := by
  rw [IsUnitary, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun a => by simp [Complex.conj_mul', h])

theorem isUnitary_ite (p : A → Prop) [DecidablePred p] : IsUnitary (diagonal fun a => if p a then (-1 : ℂ) else 1) :=
  isUnitary_diagonal fun _ => by split <;> simp

end QL.Ket
