/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lattice
public import QLStatement.Base.Tie.Run.Trace
public import PaperDetails.P01.FullRank

/-! TRUSTED. Paper 1, Lemma A.1 on the machine: a basis from a full-rank set. `G` is the Gram matrix of a basis `(u_j)`
of the lattice; the rows of `V` are the coordinates of the `v_i`. Nothing is assumed. -/

public section

namespace QL

open InnerProductSpace (gramSchmidt)
open Matrix

open Euclid in
/-- Lemma A.1: the program executes `basisOfFullRankText` in polynomial time. The rows of its output `B` are the
coordinates of a size-reduced basis `(e_i)` of `L` with `‖ẽ_i‖ ≤ ‖ṽ_i‖`, whose Gram matrix has polynomially many
bits. -/
@[expose] def LemBasis (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ B : ∀ x : FullRank, Matrix (Fin x.n) (Fin x.n) ℤ, FPBy P C (fun x : FullRank => (x.G, x.V)) B ∧ ∀ x,
    MapsBy P C (x.G, x.V) (basisOfFullRankText x.G x.V) ∧ ∃ H : Matrix (Fin x.n) (Fin x.n) ℚ,
      leafCount H ≤ (leafCount (x.G, x.V) + 2) ^ C ∧
      ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : Submodule ℤ F) (u : Fin x.n → F),
        IsBasis u L → gram ℝ u = x.G.map (↑) → let v i := ∑ j, x.V i j • u j; let e i := ∑ j, B x i j • u j
        IsBasis e L ∧ (∀ i, ‖gramSchmidt ℝ e i‖ ≤ ‖gramSchmidt ℝ v i‖) ∧ SizeReduced e ∧ gram ℝ e = H.map (↑)

end QL
