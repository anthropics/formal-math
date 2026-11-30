/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Members
public import QLStatement.Base.Machine.Bits
public import QLStatement.Cited.Text.Groups.HBD17Notions

/-! TRUSTED. The time of the methods for aligning in Babai's algorithm. -/

public section

namespace QL.Bab16

open scoped Sets

/-- Aligning takes polynomial time ([HBD17], Section 5.3, «it is trivial to find `τ_i`»): for every family of sets `Γ`
with structures `X` and `Y`, however the points are written, one program finds the generators and the alignment. -/
@[expose] def Methods.Quick [Methods] : Prop :=
  ∀ (ι : Type) (Ω : ι → Type) [∀ i, DecidableEq (Ω i)] [∀ i, Enc (Ω i)] [∀ i, Enc.Injective (Ω i)]
    (Γ : ∀ i, Finset (Finset (Ω i))) (X Y : ∀ i, Shape (Ω i)),
    FP (fun i => (Γ i, X i, Y i)) fun i => (shapeAuts (Γ i) (X i), shapeAlign (Γ i) (X i) (Y i))

end QL.Bab16
