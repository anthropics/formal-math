/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Sizes.Unary
public import QL.Data.Basic.Prefix
public import QL.Poly.Given.Arguments
public import QL.Data.Index.Choices
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Asymptotics.SuperpolynomialDecay
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Convex.Extreme

/-! # What is given may be read: a rule of `poly` -/

public section

namespace QL

open Cryptography

attribute [poly] Poly.le_given

end QL
