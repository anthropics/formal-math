/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! TRUSTED; no machine here. The symmetric dilation of a matrix; the factors of the block LDL decomposition (paper 4,
(2.2)). -/

public section

/-- The symmetric matrix of the form `F̂((x, y), (x', y')) = F(x, y') + F(x', y)` (paper 1, proof of Lemma 19.5). -/
@[expose] def Matrix.dilation {ι κ R : Type*} [Zero R] (F : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks 0 F F.transpose 0

namespace QL

variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The matrix `X = Ω₁₁⁻¹ Ω₁₂` of regression coefficients. -/
@[expose] noncomputable def regr (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K) : Matrix ι κ K := Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

/-- The Schur complement `Ω♭ = Ω₂₂ - Ω₂₁ Ω₁₁⁻¹ Ω₁₂` of the first block. -/
@[expose] noncomputable def schurComplement (Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) K) : Matrix κ κ K :=
  Ω.toBlocks₂₂ - Ω.toBlocks₂₁ * Ω.toBlocks₁₁⁻¹ * Ω.toBlocks₁₂

end QL
