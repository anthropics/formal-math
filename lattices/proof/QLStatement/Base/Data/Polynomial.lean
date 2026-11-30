/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import QLStatement.Base.Data.Tree

/-! TRUSTED. How polynomials are written. -/

public section

namespace QL

open Polynomial

/-- A polynomial: its coefficients up to the degree. -/
noncomputable instance {R : Type} [Semiring R] [Enc R] : Enc R[X] :=
  ⟨fun p => enc ((List.range (p.natDegree + 1)).map p.coeff)⟩

end QL
