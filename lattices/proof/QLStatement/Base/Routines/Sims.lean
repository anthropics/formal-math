/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.GroupTheory.Solvable

/-! TRUSTED; no machine here. The algorithm of Schreier and Sims: [HBD17], Algorithm 1 (the mark `[2, 1, 1, c]` is its
line `c`), with the chains and the products of Exercise 2.1.

A chain `G = G₀ > G₁ > … > G_d = {e}` is given by subgroups `L i` with `G_(i+1) = G_i ∩ L i`. Groups act on the left:
line 15 is then as printed, and the products in line 9 are read from right to left. The callers follow the chain of
stabilizers up to the last point, one step further than [HBD17]. -/

public noncomputable section

namespace QL.PermGroup

section
variable {G U : Type} [Group G] [MulAction G U]

/-- The chain of the stabilizers of the points `x`. -/
@[expose] def stabilizers (x : List U) (i : ℕ) : Subgroup G := ⨅ a ∈ x[i]?, MulAction.stabilizer G a

/-- The chain `G > H > H₁ > H₂ > …` of Exercise 2.1 (b). -/
@[expose] def prepend (H : Subgroup G) (L : ℕ → Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | i + 1 => L i

/-- Exercise 2.1 (c): a product of representatives that sends `a` to `b` for all pairs `(a, b)` of `f`, if there is one.
The first points of the chain are the `a`. -/
@[expose] def compose [DecidableEq U] (C : List (List G)) (f : List (U × U)) : Option G :=
  (C.zip f).foldl (fun found p => found.bind fun g => (p.1.find? fun h => (g * h) • p.2.1 = p.2.2).map (g * ·)) (some 1)

end

namespace Text

open Alg

variable {G : Type} [Group G] [Enc G] {X : Interface} (L : ℕ → Subgroup G)

open Classical in
/-- Lines 13 to 18, for `s = (i, γ)`. -/
@[expose] def filterRound (C : List (List G)) (s : ℕ × G) : Alg X ((ℕ × G) ⊕ (ℕ × G)) :=
  C[s.1]?.elim (.pure (.inr (s.1, 1))) fun Cᵢ => do
    let found ← .step [2, 1, 1, 14] (Cᵢ.find? fun h => h⁻¹ * s.2 ∈ L s.1)
    found.elim (.pure (.inr s)) fun h => do
      let γ ← .step [2, 1, 1, 15] (h⁻¹ * s.2)
      return .inl (s.1 + 1, γ)

/-- The function Filter. -/
@[expose] def filter (C : List (List G)) (g : G) : Alg X (ℕ × G) := loop (filterRound L C) (0, g)

open Classical in
/-- Lines 4 to 10, for `s = ((C_i), B)`. -/
@[expose] def simsRound (s : List (List G) × List G) : Alg X ((List (List G) × List G) ⊕ List (List G)) := do
  let s ← .step [2, 1, 1, 4] s
  s.2.head?.elim (.pure (.inr s.1)) fun g => do
    let p ← filter L s.1 g
    if p.2 = 1 then return .inl (s.1, s.2.tail)
    else
      let C ← .step [2, 1, 1, 8] (s.1.modify p.1 (· ++ [p.2]))
      let B ← .step [2, 1, 1, 9]
        (s.2.tail ++ (C.take (p.1 + 1)).flatten.map (p.2 * ·) ++ (C.drop p.1).flatten.map (· * p.2))
      return .inl (C, B)

/-- Algorithm 1, for a chain of length `d`: the sets `C_i` of representatives of `G_i / G_(i+1)` in `G = ⟨A⟩`. -/
@[expose] def schreierSims (d : ℕ) (A : List G) : Alg X (List (List G)) := loop (simsRound L) (.replicate d [1], A)

end Text

end QL.PermGroup
