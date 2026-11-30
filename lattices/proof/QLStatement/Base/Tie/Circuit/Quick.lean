/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Quick
public import QLStatement.Base.Tie.Circuit.Gates

/-! TRUSTED. Paper 1, Appendix A.3: the words and approximations of circuits are computed in polynomial time, and the
words are short. -/

public section

namespace QL

open Real

/-- Convention A.9, Classical computations, and Fact A.10 (b). A gate is written as two bits; `e` and `j` count in
unary. -/
structure Means.Quick [Means] : Prop where
  words : let code := List.map fun g : OneQubit.Letter => (decide (g = .h), decide (g = .t))
    FPIn (fun p : ℕ × Σ j, Fin j => p.1 + p.2.1) (fun p => (p.1, p.2.1, p.2.2))
      fun p => (code (Means.half p.1 p.2.1 p.2.2), code (Means.turn p.1 p.2.1 p.2.2))
  /-- the words have the size `poly (log (j / ε))`, where `ε = 2^(-e)` -/
  short : ∃ C, ∀ e j b, b < j → (Means.half e j b).length + (Means.turn e j b).length ≤ (e + j.log2 + 2) ^ C
  angle : letI := Means.angle; QuickApp (fun p : ℚ => arcsin √p / (2 * π)) id
  root : letI := Means.root; QuickApp (fun x : ℚ => √x) id
  /-- the circuits have `x ≥ 0` -/
  gauss : letI := Means.gauss; QuickApp (fun x : ℚ => exp (-π * x)) id (⌈-·⌉₊)

end QL
