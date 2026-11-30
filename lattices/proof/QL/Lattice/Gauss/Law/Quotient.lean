/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Gauss.Law.Basic
import QL.Algebra.Group.Coset
import QL.Lattice.Euclid.Sub.Quot
import QL.Prob.Distance.Fibers

/-! # Discrete Gaussians modulo a sublattice -/

public section

namespace QL

open Euclid Submodule Set

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L L' : Submodule ℤ F}
  {s : ℝ} {c x : F}

/-- The probability of a coset of a sublattice. -/
theorem pr_cosetLaw_coset (h : IsDiscreteLattice L) (hs : 0 < s) (le : L' ≤ L) (hx : x - c ∈ L) :
    (cosetLaw L s c).prob {y | y - x ∈ L'} = rhoCoset s L' x / rhoCoset s L c := by
  rw [pr_cosetLaw_eq_div h hs, inter_eq_right.2 fun y hy => by simpa using add_mem (le hy) hx, gaussianMass_sub_mem]

end QL
