/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Blocks
public import PaperDetails.Common.Gram
public import PaperDetails.Common.Alg.Loops
public import Mathlib.LinearAlgebra.Matrix.Integer

/-! Reduced bases, size reduction and the nearest plane algorithm [Bab86] on Gram matrices. A basis is given by integer
coordinates (rows) in the basis whose Gram matrix is the input. [Bab86] numbers no lines: the marks `[86, 1]` and
`[86, 2]` are the coefficients and a round of the nearest plane algorithm. -/

@[expose] public section

namespace QL

open Matrix

section
variable {n : ℕ} {K : Type*} [Field K]

variable [LinearOrder K]

/-- A basis is size-reduced (paper 1, A.1) if all `|μⱼᵢ| ≤ 1/2`. -/
def IsSizeReduced {n : ℕ} (Γ : Matrix (Fin n) (Fin n) K) : Prop := ∀ j i, |gsMu Γ j i| ≤ 1 / 2

/-- [LLL82, (1.4) and (1.5)]: size-reduced, and `‖ẽⱼ + μⱼᵢ ẽᵢ‖² ≥ (3/4) ‖ẽᵢ‖²` for neighbors `j = i + 1`. -/
structure IsLLL (Γ : Matrix (Fin n) (Fin n) K) : Prop where
  size : IsSizeReduced Γ
  lovasz : ∀ i j : Fin n, (j : ℕ) = i + 1 → (3 / 4 - gsMu Γ j i ^ 2) * gsSq Γ i ≤ gsSq Γ j

/-- The matrix of size reduction: row `j` says which combination of the basis replaces `βⱼ`. -/
def sizeRed [FloorRing K] : {n : ℕ} → Matrix (Fin n) (Fin n) K → Matrix (Fin n) (Fin n) ℤ
  | 0, _ => 1
  | _ + 1, Γ =>
    lowerCons 1 (fun j => -round (∑ k, (sizeRed (schur Γ) j k : K) * gsMu Γ k.succ 0)) (sizeRed (schur Γ))

end

/-! ## The nearest plane algorithm -/

/-- The subscripts below `m`, the largest first; they are counted from zero. -/
def LLL.below (d m : ℕ) : List (Fin d) := ((List.finRange d).take m).reverse

open Alg (forEach)

variable {n : ℕ} {S : Interface} {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K]

/-- The nearest plane algorithm finds the coordinate `i` from the later ones. -/
def planeRound (μ : Matrix (Fin n) (Fin n) K) (t : Fin n → K) (v : Fin n → ℤ) (i : Fin n) : Fin n → ℤ :=
  Function.update v i ⌈t i + ∑ j, μ j i * (t j - v j) - 1 / 2⌉

/-- [Bab86, Section 3]: the nearest plane algorithm for the target `t` finds the coordinates from the last to the
first. -/
def planeText (G : Matrix (Fin n) (Fin n) K) (t : Fin n → K) : Alg S (Fin n → ℤ) := do
  let μ ← Alg.step [86, 1] (of (gsMu G))
  forEach (LLL.below n n) 0 fun i v => Alg.step [86, 2] (planeRound μ t v i)

end QL
