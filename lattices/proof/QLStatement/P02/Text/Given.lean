/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Trial

/-! TRUSTED; no machine here. Paper 2, Proposition A.4: a combining procedure that is given to a program. It is cut at
its uniform choices; the parts between them, which may query an oracle, are the answers of an oracle of the program. -/

public section

namespace QL.P02

open Alg

variable {n m : ℕ} {q : Fin m → ℕ}

/-- Where a part begins: the input, the state of the procedure, and the number that was drawn last. -/
abbrev Stage (n : ℕ) (q : Fin m → ℕ) : Type := Input n q × List Bool × ℕ

/-- How a part ends: with the output, or with the request for a uniform element of `{0, …, a}` and the new state. -/
abbrev Move (m : ℕ) : Type := Option (Fin m → ℤ) ⊕ ℕ × List Bool

/-- One part, and the uniform choice after it. -/
@[expose] def nextPart (a : Input n q) (s : List Bool × ℕ) :
    Alg (Ideal n (Stage n q) fun _ => Move m) ((List Bool × ℕ) ⊕ Option (Fin m → ℤ)) :=
  (consult (a, s)).bind fun o => (o.getD (.inl none)).elim (fun ζ => .pure (.inr ζ)) fun x =>
    (pick (x.1 + 1)).bind fun j => .pure (.inl (x.2, j))

/-- The run on the input `a` of a procedure with at most `l` parts. -/
@[expose] def givenText (l : ℕ) (a : Input n q) : Alg (Ideal n (Stage n q) fun _ => Move m) (Option (Fin m → ℤ)) :=
  (forEachUntil (.range l) ([], 0) fun _ => nextPart a).bind fun r => .pure (r.getRight?.bind id)

/-! ## After Proposition 11.5 -/

variable [Reals] [Draw.Reals] (r : Fin m → ℚ) (δ b P η rs : ℚ) (l : ℕ)

/-- The trial of Proposition A.4 from the procedure; a part takes three steps. -/
noncomputable abbrev givenTrial : (trialSig n).Query → Alg (Common.Ask (Stage n q) fun _ => Move m) (QOut n) :=
  combTrial r (givenText l) δ b η rs (3 * l + 1)

/-- Theorem 6.6 with these trials, whose parameters are `(κ, 2 K)`. -/
@[expose] noncomputable def givenMinima (B : RatMatrix n n) :
    Alg (Common.Ask (Stage n q) fun _ => Move m) (Option (Fin n → QVec n)) := do
  let y ← Alg.step [11, 5, 1] (0.4 * δ, (2 * trialK 1 n m δ b η rs : ℚ))
  minimaText b P y.1 y.2 η (givenTrial r δ b η rs l) B

/-- Theorem 8.3 with these trials, for CVP in dimension `n`. -/
@[expose] noncomputable def givenClosest (x : RatMatrix n n × QVec n) :
    Alg (Common.Ask (Stage (n + 1) q) fun _ => Move m) (Option (QVec n)) := do
  let y ← Alg.step [11, 5, 2] (0.4 * δ, (2 * trialK 1 (n + 1) m δ b η rs : ℚ))
  closestText b P y.1 y.2 η (givenTrial r δ b η rs l) x

end QL.P02
