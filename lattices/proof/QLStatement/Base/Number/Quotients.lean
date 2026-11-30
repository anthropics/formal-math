/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Tensor
public import QLStatement.Base.Number.Modules
public import PaperDetails.Common.NumberFieldLattices

/-! TRUSTED. No machine here. The image of a module in a Euclidean space; quotients and exterior powers are in
`PaperDetails/Common/NumberFieldLattices`. -/

public section

namespace QL

open NumberField Module Matrix

variable {E : Type} [Field E] {ι : Type}

/-- The group `φ(W)`. -/
@[expose] def imageZ {F : Type} [NormedAddCommGroup F] (φ : (ι → E) →+ F) (W : Submodule (𝓞 E) (ι → E)) :
    Submodule ℤ F :=
  (W.restrictScalars ℤ).map φ.toIntLinearMap

end QL
