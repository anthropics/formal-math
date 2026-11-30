/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.State.Basic

/-! # The reflection in the hyperplane orthogonal to a vector -/

public noncomputable section

namespace QL.Ket

open Crypto.Quantum Matrix

variable {A : Type} [Fintype A] [DecidableEq A]

/-- `1 - 2 |v⟩⟨v| / ‖v‖²`; the identity for `v = 0`. -/
@[expose] def mirror (v : A → ℂ) : Matrix A A ℂ := 1 - ((2 / nsq v : ℝ) : ℂ) • vecMulVec v (star v)

theorem mirror_mulVec (v ψ : A → ℂ) : mirror v *ᵥ ψ = ψ - (((2 / nsq v : ℝ) : ℂ) * braket v ψ) • v := by
  rw [mirror, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, braket]
  simp [smul_smul]

theorem mirror_conjTranspose (v : A → ℂ) : (mirror v)ᴴ = mirror v := by
  simp [mirror, conjTranspose_vecMulVec]

theorem isUnitary_mirror (v : A → ℂ) : IsUnitary (mirror v) := by
  refine ext_of_mulVec_single fun i => ?_
  rw [mirror_conjTranspose, ← mulVec_mulVec, one_mulVec, mirror_mulVec, mirror_mulVec, braket_sub_right,
    braket_smul_right, braket_self, sub_sub, ← add_smul]
  obtain h | h := eq_or_ne (nsq v) 0
  · simp [h]
  · have : (nsq v : ℂ) ≠ 0 := by exact_mod_cast h
    rw [sub_eq_self]
    convert zero_smul ℂ v
    push_cast
    field

/-- The reflection along `a - b` maps `a` to `b`. -/
theorem mirror_sub_mulVec {a b : A → ℂ} (h : nsq a = nsq b) (h' : braket a b = braket b a) :
    mirror (a - b) *ᵥ a = b := by
  obtain rfl | hne := eq_or_ne a b
  · simp [mirror_mulVec]
  have h0 : (nsq (a - b) : ℂ) ≠ 0 := by exact_mod_cast nsq_eq_zero_iff.not.2 (sub_ne_zero.2 hne)
  have : (nsq (a - b) : ℂ) = 2 * braket (a - b) a := by
    simp only [← braket_self, braket_sub_left, braket_sub_right, h']
    rw [braket_self, braket_self, h]; ring
  rw [mirror_mulVec, show ((2 / nsq (a - b) : ℝ) : ℂ) * braket (a - b) a = 1 by push_cast; field_simp; exact this.symm]
  simp

theorem mul_mirror_mul {U : Matrix A A ℂ} (hU : IsUnitary U) (v : A → ℂ) : U * mirror v * Uᴴ = mirror (U *ᵥ v) := by
  rw [mirror, mirror, nsq_mulVec_of_isometry U hU, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.1 hU,
    Matrix.mul_smul, Matrix.smul_mul, star_mulVec, mul_vecMulVec, vecMulVec_mul]

theorem mirror_ket (a : A) : mirror (ket a) = diagonal fun b => if b = a then -1 else 1 := by
  ext x y
  by_cases h : x = y <;> by_cases h' : x = a <;> simp_all [mirror, vecMulVec_apply, Pi.single_apply, one_apply, eq_comm]
  norm_num

/-- A unit vector is a column of a unitary. -/
theorem exists_unitary_mulVec_ket {ω : A → ℂ} (unit : nsq ω = 1) (w : A) :
    ∃ U : Matrix A A ℂ, IsUnitary U ∧ U *ᵥ ket w = ω := by
  obtain ⟨c, norm_c, real⟩ := Complex.exists_norm_eq_mul_self (ω w)
  have conj_mul : star c * c = 1 := by simp [Complex.conj_mul', norm_c]
  have symm : braket (ket w) (c • ω) = braket (c • ω) (ket w) := by
    rw [← star_star (braket (c • ω) _)]
    simp [braket, ← real]
  have mirrored := mirror_sub_mulVec (by simp [nsq_smul, norm_c, unit]) symm
  refine ⟨star c • mirror (ket w - c • ω), ?_, by rw [smul_mulVec, mirrored, smul_smul, conj_mul, one_smul]⟩
  rw [IsUnitary, conjTranspose_smul, star_star, smul_mul_smul_comm, mul_comm c, conj_mul, one_smul]
  exact isUnitary_mirror _

end QL.Ket
