/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! TRUSTED; no machine here. `V ⊗ ℝ^ι` is the space of families of columns, with the Frobenius inner product. -/

public section

namespace QL.Euclid

/-- `V ⊗ E` for `E = ℝ^ι`: the linear map `X` is held by its columns `X e_i`. -/
abbrev Tens (V ι : Type) : Type := PiLp 2 fun _ : ι => V

/-- The matrix with the columns of `X`. -/
@[expose] def Tens.mat {m ι : Type} (X : Tens (EuclideanSpace ℝ m) ι) : Matrix m ι ℝ := .of fun i j => X j i

end QL.Euclid
