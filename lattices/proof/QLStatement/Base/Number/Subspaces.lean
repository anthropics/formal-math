/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import PaperDetails.Common.ResidueSpaces
public import PaperDetails.Common.Spans

/-! TRUSTED. No machine here. Families of vectors; residue spaces and their subspaces. -/

public section

namespace QL

/-! ## Greedy choice of a basis -/

section

variable {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq κ]

variable (K) in
/-- The indices of the vectors that are not in the span of the vectors before them (`Consistency.mem_indepRows`). -/
@[expose]
noncomputable def indepRows [Enumeration κ] (v : κ → V) : Finset κ := (keepIndep K v Enumeration.list).toFinset

end

/-! ## Residue spaces -/

section

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (q : Ideal R) (U : Submodule R V)

/-- For Definition 24.2: the image `S_W` in `U/𝔭U` of a submodule `W` of `U`. -/
@[expose] def Residue.image (W : Submodule R V) : Submodule (R ⧸ q) (Residue q U) where
  __ := ((W.comap U.subtype).map (q • (⊤ : Submodule R U)).mkQ).toAddSubmonoid
  smul_mem' c x hx := by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨c • y, Submodule.smul_mem _ c hy, rfl⟩

end

/-! ## Subspaces over the field with two elements -/

namespace Echelon

open Matrix

variable {δ : ℕ}

/-- Square matrices over `𝔽₂`. -/
abbrev Mat (δ : ℕ) : Type := Matrix (Fin δ) (Fin δ) (ZMod 2)

/-- The entries, row by row, in the lexicographic order. -/
@[expose] def key (A : Mat δ) : Lex (Fin δ ×ₗ Fin δ → ℕ) := toLex fun p => (A (ofLex p).1 (ofLex p).2).val

theorem key_injective : Function.Injective (key (δ := δ)) := fun _ _ h =>
  Matrix.ext fun i j => ZMod.val_injective 2 (congrFun (toLex.injective h) (toLex (i, j)))

open Classical in
/-- The matrices in reduced row echelon form after `A`, the unit matrix apart, in increasing order. -/
@[expose] noncomputable def after (A : Mat δ) : List (Mat δ) :=
  letI := LinearOrder.lift' key (key_injective (δ := δ))
  (Finset.univ.filter fun B => B.IsReducedRowEchelon ∧ B ≠ 1 ∧ key A < key B).sort (· ≤ ·)

end Echelon

open Echelon

variable {V : Type*} [AddCommGroup V] {δ : ℕ}

/-- The linear combination of the `x_j` that represents the `i`-th row of `A`. -/
@[expose] def rowVec (x : Fin δ → V) (A : Mat δ) (i : Fin δ) : V := ∑ j, (A i j).val • x j

end QL
