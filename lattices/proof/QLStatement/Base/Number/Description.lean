/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Linear
public import Mathlib.RingTheory.Trace.Basic

/-! TRUSTED; no machine here. The description of an order that its elements carry inside an algorithm, so that one
program multiplies in all orders. It serves number fields (`Base/Number/Written`) and CM-orders
(`Cited/Text/Lattice/LS19`). -/

public section

namespace QL

open Module Matrix

variable {K δ : Type} [CommRing K] [Algebra ℚ K] [Enc δ] {n : ℕ}

/-- The length of the padding. -/
@[expose] noncomputable def orderPadding (b : Basis (Fin n) ℚ K) (x : δ) : ℕ :=
  8 * n * (leafCount (Algebra.traceMatrix ℚ b)⁻¹ + leafCount x + 2 * n + 8)

/-- The data `x` of the order with the basis `b`, the inverse of the matrix of the trace form and the coordinates of
`1`, which are thus found once, and a padding that makes them longer than the heights require. -/
@[expose] noncomputable def orderHeader (b : Basis (Fin n) ℚ K) (x : δ) :
    δ × Matrix (Fin n) (Fin n) ℚ × (Fin n → ℚ) × UnaryNumber :=
  (x, (Algebra.traceMatrix ℚ b)⁻¹, b.equivFun 1, ⟨orderPadding b x⟩)

end QL
