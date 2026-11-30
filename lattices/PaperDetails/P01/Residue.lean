/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Linear
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperDetails.Common.Tree

/-! # Paper 1, Remark 42.2: the lattice `𝖬` of Proposition 42.1, and how `U` is read off its summands

The space `ℚ^m × ℚ^m` is `ι ⊕ ι → ℚ`. -/

@[expose] public section

namespace QL.Pair

open Matrix

/-- An output of the algorithm of Theorem 31.1: a matrix and, for each column, the number of its block. -/
abbrev Blocks (m : ℕ) : Type := Matrix (Fin m) (Fin m) ℤ × (Fin m → ℕ)

/-- The Gram matrix of `b((u, w), (u', w')) = (uᵀ G₁ u' + (c - 1) wᵀ G₂ w') / c`. -/
def Residue.form {ι : Type} (G₁ G₂ : Matrix ι ι ℤ) (c : ℤ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℚ :=
  (1 / c : ℚ) • fromBlocks (ratM G₁) 0 0 ((c - 1 : ℚ) • ratM G₂)

/-- `G₁`, `G₂`, `c`, a matrix `R ≡ U` modulo `c`, and `ε`. -/
structure ResidueQuery where
  m : ℕ
  G₁ : Matrix (Fin m) (Fin m) ℤ
  G₂ : Matrix (Fin m) (Fin m) ℤ
  c : ℤ
  R : Matrix (Fin m) (Fin m) ℤ
  ε : ℚ

instance encResidueQuery : Enc ResidueQuery := ⟨fun q => enc (UnaryNumber.mk q.m, q.G₁, q.G₂, q.c, q.R, q.ε)⟩

namespace ResidueQuery

variable (q : ResidueQuery)

/-- The columns are a basis of `𝖬`. -/
def basis : Matrix (Fin q.m ⊕ Fin q.m) (Fin (q.m + q.m)) ℚ :=
  (fromBlocks 1 0 (ratM q.R) ((q.c : ℚ) • 1)).submatrix id finSumFinEquiv.symm

/-- The Gram matrix of this basis. -/
abbrev gram : Matrix (Fin (q.m + q.m)) (Fin (q.m + q.m)) ℚ := q.basisᵀ * Residue.form q.G₁ q.G₂ q.c * q.basis

open Classical in
/-- The columns of the blocks on which `b((u, w), (u', w')) = uᵀ G₁ u'` are kept, the others are replaced by zero; `A`
is the basis of `𝖬` and `G` its Gram matrix. -/
noncomputable def kept (A : Matrix (Fin q.m ⊕ Fin q.m) (Fin (q.m + q.m)) ℚ)
    (G : Matrix (Fin (q.m + q.m)) (Fin (q.m + q.m)) ℚ) (V : Blocks (q.m + q.m)) :
    Matrix (Fin q.m ⊕ Fin q.m) (Fin (q.m + q.m)) ℚ :=
  let B := A * ratM V.1
  let D := (ratM V.1)ᵀ * G * ratM V.1 - B.toRows₁ᵀ * ratM q.G₁ * B.toRows₁
  of fun a i => if ∀ j, V.2 j = V.2 i → ∀ j', V.2 j' = V.2 i → D j j' = 0 then B a i else 0

/-- The map whose graph the columns of `K` span. -/
noncomputable def read (K : Matrix (Fin q.m ⊕ Fin q.m) (Fin (q.m + q.m)) ℚ) : Matrix (Fin q.m) (Fin q.m) ℚ :=
  K.toRows₂ * K.toRows₁ᵀ * (K.toRows₁ * K.toRows₁ᵀ)⁻¹

/-- The map whose graph is the sum of the blocks of `V` that are kept. -/
noncomputable abbrev recovered (V : Blocks (q.m + q.m)) : Matrix (Fin q.m) (Fin q.m) ℚ :=
  q.read (q.kept q.basis q.gram V)

end ResidueQuery

end QL.Pair
