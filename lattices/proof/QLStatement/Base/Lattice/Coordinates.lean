/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Coordinates
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Data.Rat.Star
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! TRUSTED; no machine here. Module lattices in coordinates, beyond `PaperDetails/P01/Coordinates`: duals and
quotients, the queries of Theorem 11.14 (b), the test of Lemma 11.6 (a). -/

public section

namespace QL

open Matrix Module Submodule

variable {r : ℕ}

namespace Given

variable (q : Given r) (W : Submodule ℤ (Fin r → ℤ))

/-- The data of `X^*` in the dual basis. -/
@[expose] noncomputable def dual : Given r := ⟨q.G⁻¹, q.Z⁻¹ᵀ⟩

/-- The vectors of `X^*` that are orthogonal to `W`, in the dual basis. -/
@[expose] noncomputable def perp : Submodule ℤ (Fin r → ℤ) := LinearMap.ker (hnfOf W).mulVecLin

/-- The data of `X / W`, which is the dual of `X^* ∩ W^⊥`. -/
@[expose] noncomputable def quot : Given (finrank ℤ (perp W)) := (q.dual.sub (perp W)).dual

end Given

/-- The queries of Theorem 11.14 (b): nonzero module lattices of ring degree `n` and rank `k + 1`, or of ring degree
`n_h`, `1 ≤ h ≤ lg n`, and rank at most `2J - 1`. -/
@[expose] def IsDecodingQuery (n k J : ℕ) (x : FiltQuery) : Prop :=
  x.Valid ∧ 1 ≤ x.k ∧ (x.n = n ∧ x.k = k + 1 ∨ ∃ h, 1 ≤ h ∧ h ≤ n.log2 ∧ x.n = n / 2 ^ h ∧ x.k ≤ 2 * J - 1)

/-- Lemma 11.6(a): the test `nd (W₂ / W₁) ≤ λ` on rational numbers, given `L = λ^(2a)`. -/
@[expose] def StepLe (G : Matrix (Fin r) (Fin r) ℚ) (a : ℕ) (L : ℚ) (W₁ W₂ : Submodule ℤ (Fin r → ℤ)) : Prop :=
  TermPair.det G (W₁, W₂) ^ a ≤ L ^ TermPair.rank (W₁, W₂)

end QL
