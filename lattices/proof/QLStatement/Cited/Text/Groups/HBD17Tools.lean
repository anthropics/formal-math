/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enum
public import QLStatement.Base.Data.Members
public import QLStatement.Base.Routines.Sims
public import QLStatement.Cited.Text.Groups.HBD17Notions

/-! TRUSTED; no machine here. [HBD17], Section 2.1: the solutions of Exercise 2.1, and orbits by the solution of
Exercise B.2. The marks begin with `1717`, as in `HBD17`. -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv PermGroup

section
variable {G U : Type} [Group G] [MulAction G U]

open scoped Sets in
/-- Lifting: an element that induces `π` on `T`, if there is one. The chain begins with the points of `T`. -/
@[expose] def above [DecidableEq U] [Enc U] {T : Finset U} (C : List (List G)) (π : Perm T) : Option G :=
  compose C ((Enumeration.list : List T).map fun a => (a.1, (π a).1))

/-- The union of the members of `P` whose sizes have the property `p`. -/
@[expose] def ofSize [DecidableEq U] (P : Finset (Finset U)) (p : ℕ → Prop) [DecidablePred p] : Finset U :=
  (P.filter fun O => p #O).biUnion id

end

namespace Text

open Alg
open PermGroup.Text (schreierSims)

section
variable {G U : Type} [Group G] [MulAction G U] [DecidableEq U] [Enc U] {X : Interface} (A : List G)

/-- Exercise B.2, one step: `s` consists of the set `S_x₀` and of its points that are not yet examined. The set `A_x` is
formed when `x` is examined. -/
@[expose] def orbitRound (s : Finset U × Finset U) : Alg X ((Finset U × Finset U) ⊕ Finset U) := do
  let s ← .step [1717, 2, 1, 2, 1] s
  (first? s.2).elim (.pure (.inr s.1)) fun x => do
    let new ← .step [1717, 2, 1, 2, 2] ((A.map (· • x)).toFinset \ s.1)
    return .inl (s.1 ∪ new, s.2.erase x ∪ new)

/-- The orbit of `x₀` under `⟨A⟩`. -/
@[expose] def orbit (x₀ : U) : Alg X (Finset U) := loop (orbitRound A) ({x₀}, {x₀})

/-- Exercise B.2: the orbits of `⟨A⟩` on `V`. -/
@[expose] def orbits (V : Finset U) : Alg X (Finset (Finset U)) :=
  forEach (elems V) ∅ fun x found => do
    let x ← .step [1717, 2, 1, 2, 3] x
    if ∃ O ∈ found, x ∈ O then return found else (insert · found) <$> orbit A x

end

variable {Ω : Type} [Fintype Ω] [Enumeration Ω] [Enc Ω] {X : Interface}

/-- At most `|Ω|²` generators. -/
@[expose] def tidy (S : List (Perm Ω)) : Alg X (List (Perm Ω)) := do
  let C ← schreierSims (stabilizers (Enumeration.list : List Ω)) (Fintype.card Ω) S
  .step [1717, 2, 1, 4] C.flatten

/-- Exercise 2.1 (b): representatives of the cosets of `⟨S⟩ ∩ H` in `⟨S⟩`, and generators of `⟨S⟩ ∩ H`. -/
@[expose] def describe (H : Subgroup (Perm Ω)) (S : List (Perm Ω)) : Alg X (List (Perm Ω) × List (Perm Ω)) := do
  let C ← schreierSims (prepend H (stabilizers (Enumeration.list : List Ω))) (Fintype.card Ω + 1) S
  .step [1717, 2, 1, 5] (C.headD [], C.tail.flatten)

/-- Exercise 2.1 (c): the chain begins with the points of `T`, a part of another set on which the group acts. -/
@[expose] def through {U : Type} [MulAction (Perm Ω) U] [Enc U] (T : Finset U) (S : List (Perm Ω)) :
    Alg X (List (List (Perm Ω))) :=
  schreierSims (stabilizers (union (elems T) (Enumeration.list : List Ω))) (#T + Fintype.card Ω) S

/-- At most `|Ω|²` generators of the pointwise stabilizer of `T`. -/
@[expose] def fixGens {U : Type} [MulAction (Perm Ω) U] [Enc U] (S : List (Perm Ω)) (T : Finset U) :
    Alg X (List (Perm Ω)) := do
  let C ← through T S
  .step [1717, 2, 1, 6] (C.drop #T).flatten

variable [DecidableEq Ω] (S : List (Perm Ω)) (T : Finset (Finset Ω))

open scoped Pointwise in
/-- Section 6.1.1: does the action of `⟨S⟩` on `T` contain the 3-cycles, which generate `Alt(T)`? -/
@[expose] def isGiant : Alg X Bool := do
  let C ← through T S
  .step [1717, 6, 1, 3] (decide (∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c →
    (compose C ((elems T).map fun z => (z, swap a b (swap a c z)))).isSome))

/-- Section 6.1.1: the points that are affected by `⟨S⟩` (Definition 4.2). -/
@[expose] def affected : Alg X (Finset Ω) :=
  unionOver Enumeration.list fun ω => do
    let stabilizer ← fixGens S {ω}
    if ← isGiant stabilizer T then return ∅ else return {ω}

end Text

end QL.Bab16
