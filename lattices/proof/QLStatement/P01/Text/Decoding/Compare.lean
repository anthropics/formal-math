/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic
import QLStatement.Base.Lattice.Coordinates
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! TRUSTED; no machine here. The comparison in Lemma 11.6 (a) of paper 1. -/

public section

namespace QL

/-- Proof of Lemma 11.6 (a), for the Gram matrix `G` of `W` and `L = λ^(2a)`: the numbers `(covol W)^(2a)` and
`λ^(2a rk W)` are compared; the output says which of `<`, `=`, `>` holds. -/
@[expose] def compareNd {S : Interface} {r : ℕ} (G : Matrix (Fin r) (Fin r) ℚ) (a : ℕ) (L : ℚ) :
    Alg S (Bool × Bool × Bool) :=
  (Alg.step [11, 6, 1] (G.det ^ a, L ^ r)).bind fun p => .pure (p.1 < p.2, p.1 = p.2, p.2 < p.1)

end QL
