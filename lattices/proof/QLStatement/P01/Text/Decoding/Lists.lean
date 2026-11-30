/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Reduce
public import QLStatement.Base.Lattice.Coordinates
public import PaperDetails.P01.ListDecoding
public import QLStatement.Base.Tasks.Basic

/-! TRUSTED; no machine here. The algorithms of Section 11 of paper 1: list decoding with a filtration oracle. The text
of Construction 11.13 is in `PaperDetails/P01/ListDecoding`. -/

public section

namespace QL

open Matrix Module
open Alg hiding pure bind

variable {S : Interface} {r : ℕ} (n : ℕ) (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ)

/-! ## Construction 11.13, with the algorithm of [LLL82] in instruction 6 -/

/-- Construction 11.13. -/
@[expose] noncomputable def decode : Alg filtSig (Decoding r) := decodeBy n q τ R J lllText

/-! ## Corollary 11.17 -/

/-- The test `j ≥ 1` and `v_j < γ`, by comparing `γ^(2j)` with `v_j^(2j)`. -/
@[expose] def VJLt (γ : ℚ) (j : ℕ) : Prop := 1 ≤ j ∧ ((j : ℚ) + 1) ^ (j + 1) < γ ^ (2 * j) * (j : ℚ) ^ j
deriving Decidable

/-- The least `J` with `v_J < γ`, by the tests for `j = 1, 2, …` -/
@[expose] def searchJ (γ : ℚ) : Alg S ℕ :=
  loop (fun j => do
    let below ← Alg.step [11, 17, 1] (j, decide (VJLt γ j))
    pure (if below.2 then .inr j else .inl (j + 1))) 1

/-- Given `D = α^(2g)`, `g`, `γ` and `J` with `v_J < γ`, find `ϱ²` with `α / γ ≤ ϱ < α / v_J`. -/
@[expose] def gapTask : Common.Search (ℚ × ℕ × ℚ × ℕ) fun _ => ℚ where
  IsInstance | (D, g, γ, J) => 0 < D ∧ 1 ≤ g ∧ 1 ≤ J ∧ ModuleLattices.decodingRatio J < γ
  IsSolution | (D, g, γ, J), R => ∀ α : ℝ,
    0 < α → α ^ (2 * g) = D → α / γ ≤ √R ∧ √R < α / ModuleLattices.decodingRatio J

/-- Proof of Corollary 11.17: the numbers `ϱ²` and `J`. The first term `X₁` of the canonical filtration has
`nd X₁ = nd_min Λ`. -/
@[expose] noncomputable def radiusBelow [gapTask.Method] (γ : ℚ) : Alg filtSig (ℚ × ℕ) := do
  let Y ← ask (S := filtSig) ⟨n, r, q⟩
  let p := (termPairs Y).getD 0 (⊥, ⊥)
  let α ← Alg.step [11, 17, 0] (p.det q.G, p.rank)
  let J ← searchJ γ
  let R ← Alg.step [11, 17, 2] (gapTask.run (α.1, α.2, γ, J))
  pure (R, J)

/-- The algorithm of Corollary 11.17: it returns `ϱ²` and the list. -/
@[expose] noncomputable def decodeBelow [gapTask.Method] (γ : ℚ) : Alg filtSig (ℚ × List (Fin r → ℤ)) := do
  let x ← radiusBelow n q γ
  let y ← decode n q τ x.1 x.2
  pure (x.1, y.elim id fun _ => [])

end QL
