/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Bases
public import QLStatement.Base.Tie.Run.Asking

/-! TRUSTED; no machine here. Calls of solvers that err are repeated, and the best answer is kept. -/

public section

namespace QL.Common

open Alg Matrix

variable {I α : Type} {O : I → Type} {d n : ℕ}

/-- Every call is made `k` times, and an answer of least cost among those that pass the test is kept. -/
@[expose]
def again (k : ℕ) (test : ∀ q, O q → Bool) (cost : ∀ q, O q → ℚ) (t : Alg (askSig I O) α) : Alg (askSig I O) α :=
  t.subst fun q => best k (test q) (cost q) (ask (S := askSig I O) q)

/-- The text is stopped («failure») at a call that is not answered. -/
@[expose] def answered (t : Alg (askSig I O) (Option α)) : Alg (askSig I O) (Option α) :=
  (t.attempted fun q => (ask (S := askSig I O) q).bind fun o => .pure (o.map some)).bind fun o => .pure o.join

open Classical in
/-- A lattice vector. -/
@[expose] noncomputable def cvpTest (q : RatMatrix d n × RatVector d) (y : RatVector d) : Bool := decide (y ∈ qlat q.1)

/-- The square of the distance to the target. -/
@[expose] def cvpCost (q : RatMatrix d n × RatVector d) (y : RatVector d) : ℚ := (y - q.2) ⬝ᵥ (y - q.2)

open Classical in
/-- A nonzero lattice vector. -/
@[expose] noncomputable def svpTest (q : RatMatrix d n) (y : RatVector d) : Bool := decide (y ∈ qlat q ∧ y ≠ 0)

/-- The square of the norm. -/
@[expose] def svpCost (_ : RatMatrix d n) (y : RatVector d) : ℚ := y ⬝ᵥ y

end QL.Common
