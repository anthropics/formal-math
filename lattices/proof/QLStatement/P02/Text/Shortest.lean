/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Lwe
public import QLStatement.P02.Text.Trial
public import QLStatement.P02.Text.Five

/-! TRUSTED. Paper 2: the algorithms of the main theorems, followed by the choice of a solution among their vectors
(text after Definition 1.2). For `SVP` and Theorem A (a) this is `svpText`. -/

public section

namespace QL.P02

open Common Alg End Five

variable {n : ℕ} [Reals] [Draw.Reals]

/-- The vectors of Theorem A (a), ordered by their norms. -/
@[expose] noncomputable def smpText (n m q : ℕ) [NeZero q] (bsq : ℕ) (δ : ℚ) (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (Fin n → QVec n)) :=
  (thmA₁ n m q bsq δ B).bind fun o => .step [1, 2, 1] (o.map sorted)

/-- A shortest one among the vectors of Theorem A (a) that are not in the given subspace. -/
@[expose] noncomputable def sapText (n m q : ℕ) [NeZero q] (bsq : ℕ) (δ : ℚ) (x : RatMatrix n n × List (QVec n)) :
    Alg (SisAsk n m q) (Option (QVec n)) :=
  (thmA₁ n m q bsq δ x.1).bind fun o => .step [1, 2, 2] (o.bind (avoiding x.2))

/-- A shortest one among the vectors of Theorem B (c). -/
@[expose] noncomputable def svpHsvp [Rand.Logs] (g δ : ℚ) (B : RatMatrix n n) :
    Alg (Rand.AskM n (QVec n)) (Option (QVec n)) :=
  (Rand.hsvpText g δ B).bind fun o => .step [1, 2, 3] (o.bind fun v => shortest (.ofFn v))

/-- A shortest one among the vectors that the quantum algorithm `A` finds. -/
@[expose] def shortestOf (A : Printed (Option (Fin n → QVec n))) : Printed (Option (QVec n)) :=
  A.within fun t => t.bind fun o => .step [1, 2, 3] (o.bind fun v => shortest (.ofFn v))

end QL.P02
