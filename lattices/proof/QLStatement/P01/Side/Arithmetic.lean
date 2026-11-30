/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QLStatement.Base.Number.RealSubfield
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! TRUSTED. Paper 1, Appendix C, text before (Canonical encoding), on the machine. Nothing is assumed. -/

public section

namespace QL.AppC

open Matrix

/-- The text after Definition C.2: arithmetic and linear algebra over `E`, of degree `N = 2^k`, and Hermite normal forms
take polynomial time. Sizes that an empty matrix would not show are given in unary; a subspace is written as its
orthogonal projector. -/
structure Arithmetic (V : Fin 5 → Crypto.Prog Empty Empty) (C : ℕ) : Prop where
  time : ∀ i, PolyTime (V i) C
  numbers : ∀ k (x y : EN k), Maps (V 0) C (x, y) (x + y, x - y, x * y, x⁻¹)
  products : ∀ k r s t (A A' : Matrix (Fin r) (Fin s) (EN k)) (B : Matrix (Fin s) (Fin t) (EN k)),
    Maps (V 1) C (UnaryNumber.mk (2 ^ k), UnaryNumber.mk s, UnaryNumber.mk t, A, A', B) (A + A', A * B)
  inverses : ∀ k r (A : Matrix (Fin r) (Fin r) (EN k)), Maps (V 2) C (UnaryNumber.mk (2 ^ k), A) (A.det, A⁻¹)
  equations : ∀ k r s (A : Matrix (Fin r) (Fin s) (EN k)) (b : Fin r → EN k), ∃ x, ((∃ y, A *ᵥ y = b) → A *ᵥ x = b) ∧
    Maps (V 3) C (UnaryNumber.mk (2 ^ k), UnaryNumber.mk s, A, b) (A.rank, LinearMap.ker A.mulVecLin,
      LinearMap.range A.mulVecLin, x)
  hermite : ∀ r s (A : Matrix (Fin r) (Fin s) ℤ), ∃ (r' : ℕ) (T : Matrix (Fin r') (Fin s) ℤ),
    IsHNF T ∧ rowSpan T = rowSpan A ∧ Maps (V 4) C (UnaryNumber.mk s, A) T

end QL.AppC
