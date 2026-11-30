/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Law.Basic
public import QL.Gauss.Continuous.Line
public import QL.Prob.Distance.Fibers

/-! # Masses of cosets as sums; cosets of nearly constant mass -/

public section

namespace QL

open Euclid Real
open scoped ENNReal NNReal InnerProductSpace

variable {ι : Type*} {s ε : ℝ}

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : Submodule ℤ F}

theorem ofReal_rhoCoset (h : IsDiscreteLattice L) (hs : 0 < s) (u : F) :
    .ofReal (rhoCoset s L u) = ∑' y : L, ENNReal.ofReal (gaussianWeight s (y + u)) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos ..).le) (summable_rho h hs u)

theorem NearConst.proportional_tsum (h : IsDiscreteLattice L) (hs : 0 < s) {u : ι → F}
    (flat : NearConst ε fun i => rhoCoset s L (u i)) :
    Proportional (nearRatio ε) (fun i => ∑' y : L, .ofReal (gaussianWeight s (y + u i))) fun _ => 1 :=
  flat.proportional.congr (fun _ => (ofReal_rhoCoset h hs _).symm) fun _ => rfl

end QL
