/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc

/-! TRUSTED; no machine here. Orders with an involution and their modules, as data. -/

public section

namespace QL.Eight

/-- The multiplication table of a basis of `A` and the matrix of `x ↦ x̄`; the Gram matrix of a basis of `Λ` and the
matrices of multiplication by the basis of `A`. -/
structure CMData where
  n : ℕ
  table : Fin n → Matrix (Fin n) (Fin n) ℤ
  bar : Matrix (Fin n) (Fin n) ℤ
  m : ℕ
  G : Matrix (Fin m) (Fin m) ℤ
  mul : Fin n → Matrix (Fin m) (Fin m) ℤ

instance : Enc CMData := ⟨fun x => enc (UnaryNumber.mk x.n, x.table, x.bar, UnaryNumber.mk x.m, x.G, x.mul)⟩

end QL.Eight
