/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Tensor
public import QL.Ket.Operator.Sequence

/-! # Operators that are controlled by a register -/

public section

namespace QL.Ket

open Crypto Crypto.Quantum Matrix
open scoped Kronecker

variable {A B : Type} [DecidableEq A]

theorem ctl_conjTranspose {C : Type} (U : A → Matrix C B ℂ) : (ctl U)ᴴ = ctl fun a => (U a)ᴴ := by
  ext x y; by_cases h : x.1 = y.1 <;> simp [ctl, h, eq_comm]

theorem ctl_const {C : Type} (U : Matrix C B ℂ) : (ctl fun _ : A => U) = 1 ⊗ₖ U := by
  ext; simp [ctl, one_apply]

theorem ctl_const_swap {C : Type} (U : Matrix C B ℂ) :
    (ctl fun _ : A => U).submatrix Prod.swap Prod.swap = U ⊗ₖ 1 := by
  ext; simp [ctl, one_apply]

@[simp] theorem ctl_one [DecidableEq B] : ctl (fun _ : A => (1 : Matrix B B ℂ)) = 1 := by
  ext x y; simp [ctl, one_apply, Prod.ext_iff, ite_and]

variable [Fintype A] [Fintype B]

theorem ctl_mulVec {C : Type} (U : A → Matrix C B ℂ) (ψ : A × B → ℂ) :
    ctl U *ᵥ ψ = fun x => (U x.1 *ᵥ fun b => ψ (x.1, b)) x.2 := by
  ext x; simp [ctl, mulVec, dotProduct, Fintype.sum_prod_type]

theorem ctl_mulVec_tensorOfTwo {C : Type} (U : A → Matrix C B ℂ) (φ : A → ℂ) (ψ : B → ℂ) :
    ctl U *ᵥ tensorOfTwo φ ψ = fun p => φ p.1 * (U p.1 *ᵥ ψ) p.2 := by
  rw [ctl_mulVec]
  exact funext fun p => congrFun (mulVec_smul _ (φ p.1) ψ) p.2

theorem ctl_mulVec_tensorOfTwo_ket {C : Type} (U : A → Matrix C B ℂ) (a : A) (ψ : B → ℂ) :
    ctl U *ᵥ tensorOfTwo (ket a) ψ = tensorOfTwo (ket a) (U a *ᵥ ψ) := by
  rw [ctl_mulVec]
  funext ⟨a', b⟩
  obtain rfl | h := eq_or_ne a' a <;> simp [tensorOfTwo_apply, *, ← Pi.zero_def]

theorem ctl_mul {C D : Type} (U : A → Matrix C B ℂ) (V : A → Matrix B D ℂ) :
    ctl U * ctl V = ctl fun a => U a * V a := by
  ext x y; by_cases h : x.1 = y.1 <;> simp [ctl, mul_apply, Fintype.sum_prod_type, h]

variable [DecidableEq B]

theorem isUnitary_ctl {U : A → Matrix B B ℂ} (hU : ∀ a, IsUnitary (U a)) : IsUnitary (ctl U) := by
  simp only [IsUnitary, ctl_conjTranspose, ctl_mul, hU, ctl_one]

theorem prodRev_ctl {r : ℕ} (U : Fin r → A → Matrix B B ℂ) :
    prodRev (fun l => ctl (U l)) = ctl fun a => prodRev fun l => U l a := by
  induction r with
  | zero => simp
  | succ r ih => simp only [prodRev_succ, ih, ctl_mul]

end QL.Ket
