/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Tasks that the papers cite without giving a procedure: a text takes any method that meets the specification as an
instance argument. If a task has many solutions, the method may return any of them, as in the papers. -/

@[expose] public section

namespace QL

/-- A deterministic method that solves every instance of `A`. -/
class Common.Search.Method {I : Type} {O : I → Type} (A : Common.Search I O) where
  /-- the output -/
  out : ∀ x, O x
  spec : ∀ x, A.IsInstance x → A.IsSolution x (out x)

end QL
