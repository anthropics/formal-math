/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Unitary
public import Mathlib.Basic.Complex.Basic
public import PaperDetails.Common.Tensors

/-! Basis states. The product `φ ⊗ ψ` of the states of two registers is `tensorOfTwo φ ψ`. -/

@[expose] public section

namespace QL.Ket

variable {A : Type}

/-- The basis state `|a⟩`. -/
abbrev ket [DecidableEq A] (a : A) : A → ℂ := Pi.single a 1

end QL.Ket
