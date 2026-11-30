/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Decoder.Algorithms
public import QL.P02.Q.Draw
import QL.Algo.Lattice.Basis.ListsPoly

/-! # Paper 2, Part 3: the numbers that the decoder reads are computed in polynomial time -/

public section

namespace QL.P02

open Alg Matrix Real

variable {Γ : Ctx} {k q : Γ.ι → ℕ}

@[poly] theorem poly_extend {k' : Γ.ι → ℕ} {a : ∀ i, Fin (k' i) → ZMod (q i)} {a' : ∀ i, Fin (k i) → ZMod (q i)}
    (ha : Poly Γ a) (ha' : Poly Γ a') : Poly Γ fun i => extend (a i) (a' i) := by
  have entries : Poly Γ fun i (j : Fin (k i)) => (List.ofFn (a i)).getD j (a' i j) := by poly
  refine entries.congr fun i => funext fun j => ?_
  unfold extend
  split <;> simp [*]

derive_poly frobSq matJ varpi theta0 given (K := ℚ)
derive_poly matK scoreOf statMat statCol statPath given (K := ℚ), unary n
derive_poly K0

end QL.P02
