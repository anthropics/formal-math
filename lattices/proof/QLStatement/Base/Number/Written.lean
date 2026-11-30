/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.NumberField
public import QLStatement.Base.Number.Description
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import PaperDetails.Common.NumberField

/-! TRUSTED; no machine here. How the elements and ideals of a given number field (`PaperDetails/Common/NumberField`)
are written inside an algorithm. -/

public section

/-! An element carries the description of the field, so that one program multiplies in all fields. This is the form of
recorded values, queries and results. The string of an element, and that of an ideal, is computed in polynomial time
from `Given.data` and the coordinates of the element, or of any basis (`QL/Consistency/Written`). -/

namespace QL.NumberFields

open NumberField Module Matrix QL.FieldInput
open scoped nonZeroDivisors

/-- The field is given. -/
class Based (K : Type) [Field K] [NumberField K] where
  given : FieldInput.Given K

export Based (given)

variable (K : Type) [Field K] [NumberField K] [Based K]

/-- The given basis of `R` as a basis of `K`. -/
@[expose] noncomputable def basisQ : Basis (Fin (finrank ℚ K)) ℚ K := (given (K := K)).o.localizationLocalization ℚ ℤ⁰ K

noncomputable scoped instance (priority := low) encK : Enc K :=
  ⟨fun x => enc (orderHeader (basisQ K) (given (K := K)).data, (basisQ K).equivFun x)⟩
noncomputable scoped instance (priority := low) qcoordK : QCoord K := ⟨finrank ℚ K, (basisQ K).equivFun⟩
noncomputable scoped instance : Enc (FractionalIdealOf K) := ⟨fun I => enc (grp I)⟩

variable {K}

/-- The coordinates. -/
noncomputable abbrev coordQ (x : K) : Fin (finrank ℚ K) → ℚ := (basisQ K).equivFun x

/-- The basis in Hermite normal form. -/
@[expose] noncomputable def idealBasis (I : FractionalIdealOf K) : Fin (finrank ℚ K) → K := rankBasis _ (grp I)

end QL.NumberFields
