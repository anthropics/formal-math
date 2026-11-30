/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Quantum.Ket
public import QLStatement.Base.Registers.Residues
public import QLStatement.Base.Math.Modulo
import QL.Ket.Operator.Tensor
public import QL.Algebra.AddChar.Signs
public import Crypto.Quantum.Products
import QL.Algebra.AddChar.Basic
public import PaperDetails.Common.Fourier
public import PaperDetails.Common.ResidueVectors

/-! # The Fourier transform over `(ℤ/M)^m` (P01 Construction B.1, operation 4); Hadamard gates -/

public section

namespace QL.Ket

open Crypto Matrix Real

variable {ι : Type} [Fintype ι] (M : ℕ) [NeZero M]

/-- The transform over `ℤ/M`: `|k⟩ ↦ M^(-1/2) ∑_j exp(-2πi k j / M) |j⟩`. -/
@[expose] noncomputable def dft₁ : Matrix (ZMod M) (ZMod M) ℂ :=
  .of fun j k => ((√M : ℝ) : ℂ)⁻¹ * ZMod.stdAddChar (-(k * j))

/-- The entries, on integer representatives. -/
theorem fourierMatrix_red (j k : ι → ℤ) : fourierMatrix M ι (residueOf M j) (residueOf M k) =
    ((√M : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * Complex.exp (-(2 * π * Complex.I * (∑ i, (k i : ℂ) * j i) / M)) := by
  have : -(residueOf M k ⬝ᵥ residueOf M j) = ((-∑ i, k i * j i : ℤ) : ZMod M) := by simp [residueOf, dotProduct]
  rw [fourierMatrix, of_apply, this, ZMod.stdAddChar_coe]
  congr 2
  push_cast
  ring

/-- The transform acts on each coordinate. -/
theorem fourierMatrix_eq_piKron : fourierMatrix M ι = piKron fun _ : ι => dft₁ M := by
  ext j k
  simp only [fourierMatrix, dft₁, piKron, of_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    dotProduct, ← Finset.sum_neg_distrib]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ h => rw [Finset.sum_cons, Finset.prod_cons, AddChar.map_add_eq_mul, h]

theorem dft₁_isometry : (dft₁ M)ᴴ * dft₁ M = 1 := by
  ext k k'
  have h (j : ZMod M) : star (dft₁ M j k) * dft₁ M j k' = (M : ℂ)⁻¹ * ZMod.stdAddChar (j * (k - k')) := by
    have : (M : ℂ) = (√M : ℝ) * (√M : ℝ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt M.cast_nonneg]; simp
    simp only [dft₁, of_apply, star_mul', Complex.star_def, ← AddChar.map_neg_eq_conj, map_inv₀, Complex.conj_ofReal]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← mul_inv, ← this]
    congr 2
    ring
  simp only [mul_apply, conjTranspose_apply, h, ← Finset.mul_sum, one_apply]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M)]
  simp [sub_eq_zero, NeZero.ne]

theorem fourierMatrix_isometry [DecidableEq ι] : (fourierMatrix M ι)ᴴ * fourierMatrix M ι = 1 := by
  rw [fourierMatrix_eq_piKron]
  exact isUnitary_piKron fun _ => dft₁_isometry M

end QL.Ket

namespace QL.F2

/-- PAPER. P01 Definition 4.7, «Hadamard gates to `n` qubits»: `walsh n` is their tensor product. -/
theorem walsh_eq_prod (n : ℕ) : walsh n = .of fun y x => ∏ i, Ket.had (y i) (x i) := by
  ext; simp [Ket.had, walsh, Finset.prod_mul_distrib, dotProduct, AddChar.map_sum]

end QL.F2
