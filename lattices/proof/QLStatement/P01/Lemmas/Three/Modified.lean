/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.P01.Text.Three.Find

/-! TRUSTED. Paper 1: the lattices `U_S` of Construction 24.6 (a) on the machine. Nothing is assumed. -/

public section

namespace QL.Part3

open Matrix Echelon

variable {k δ : ℕ}

/-- The subspace `S` of `U/𝔭U` with the basis `A`, in the basis of the images of the `x_i e_i`. -/
@[expose] noncomputable def rowImage (U : LatData (EN k) (Fin δ)) (A : Mat δ) :
    Submodule (ON k ⧸ prime2 k) (U.lat.Residue (prime2 k)) :=
  Residue.image _ _ (.span _ (Set.range (rowVec U.residueVec A)))

/-- `V` is an encoding of the lattice `M`; the columns of `B` are the vectors of the pseudo-basis. -/
@[expose] def IsEncoding (M : HermitianLattice (EN k) (Fin δ)) (V : LatData (EN k) (Fin δ))
    (B : Matrix (Fin δ) (Fin δ) (EN k)) :
    Prop :=
  IsUnit B ∧ (∀ x, x ∈ V.lat.carrierModule ↔ B *ᵥ x ∈ M.carrierModule) ∧ ∀ v x y,
    V.h.bilinearAt v x y = M.metric.bilinearAt v (B *ᵥ x) (B *ᵥ y)

/-- Text after Construction 24.6: the program `P` computes the encoding of one lattice `U_S` in polynomial time, as in
(a). That the metric is defined over `E_N` is part of the type of an encoding. -/
@[expose] def Modifies (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  PolyTime P C ∧ ∀ k δ (U : LatData (EN k) (Fin δ)) (A : Mat δ), 1 ≤ δ →
    MapsBy P C (U, A) (U.residueText.bind (U.modifText · A)) ∧
      ∃ V B, Maps P C (U, A) (V, B) ∧ IsEncoding (U.lat.modif (prime2 k) (rowImage U A)) V B

end QL.Part3
