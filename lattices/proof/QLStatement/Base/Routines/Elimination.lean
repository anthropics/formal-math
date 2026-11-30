/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Basic
public import QLStatement.Base.Tasks.Linear
import QLStatement.Base.Tasks.Gram

/-! TRUSTED; no machine here. Gaussian elimination on a positive definite matrix, as a text. Readings in textbook
form: `QL/Algo/Readings`. -/

public section

namespace QL.Alg

open Matrix

/-- Gaussian elimination: the upper triangular matrix `U` with diagonal entries `1` and the numbers `d_i` with
`G = Uᵀ diag(d) U` (`Consistency.ldl_spec`). -/
@[expose] def ldl {S : Interface} {n : ℕ} (line : List ℕ) (G : Matrix (Fin n) (Fin n) ℚ) :
    Alg S (Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ)) := do
  let M ← forEach (List.finRange n) G fun i M =>
    .step (line ++ [0]) (of fun j l => if i < j then M j l - M j i / M i i * M i l else M j l)
  .step (line ++ [1]) (of fun i j => M i j / M i i, fun i => M i i)

end QL.Alg
