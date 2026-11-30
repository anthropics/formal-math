/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Reduce
public import PaperDetails.Common.Linear

/-! A basis from independent lattice vectors; linear systems modulo `q`. Both are computed by Hermite normal forms. -/

@[expose] public section

namespace QL

open Matrix

section
variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- A basis whose first `i` members are a basis of `L ∩ (ℚ v₁ + ⋯ + ℚ vᵢ)`: `V = N E` with `N` lower triangular. -/
noncomputable def flagBasis (V : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (hnfTransform Vᵀ)ᵀ

/-- The basis of paper 1, Lemma A.1: size reduction of `flagBasis V`. -/
noncomputable def basisOfFullRank (G : Matrix (Fin n) (Fin n) K) (V : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  sizeRed (rowsGram G (flagBasis V)) * flagBasis V

end

section
variable {I J : Type} [Enumeration I] [Enumeration J] [DecidableEq J] {q : ℕ}

/-- The columns of `A` and of `q · 1`, as rational vectors. -/
noncomputable def modGens (A : Matrix J I (ZMod q)) (k : Fin (Enumeration.card (I ⊕ J))) : J → ℚ :=
  (Enumeration.equiv (I ⊕ J) k).elim (fun i j => ((A j i).cast : ℤ)) fun j => Pi.single j q

/-- A solution of `A x = b` over `ℤ_q`, from an integer solution of `A x + q y = b`. -/
noncomputable def solveMod (A : Matrix J I (ZMod q)) (b : J → ZMod q) : I → ZMod q := fun i =>
  intSolve (modGens A) (fun j => (((b j).cast : ℤ) : ℚ)) ((Enumeration.equiv (I ⊕ J)).symm (.inl i))

end

end QL
