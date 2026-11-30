/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P02
public import QLStatement.Base.Math.Ring
public import QLStatement.P02.Smoothing
public import QLStatement.Base.Lattice.Problems

/-! TRUSTED. Paper 2: the conclusion on sublattices; instances of SIS.

The search problems on bases are those of `PaperDefs`: `MinimaFiltration` for P02 Definition 1.2 and P03 Definition 1.4,
`SmoothingFiltration` for P02 Definition 3.8, and `ModuleSIS` for P02 Definition 10.1. -/

public section

namespace QL.P02.End

open Common Module Submodule
open Euclid (smoothingParameter)

/-! ## The displayed conclusion of Theorems A (a), 10.2 and C -/

variable {n : ℕ}

/-- Every sublattice `L' ≠ 0` of `L = B ℤ^n` lies in the span of the `v i` with `‖v i‖ ≤ c η_ε(L')`. -/
@[expose] def Covers (B : RatMatrix n n) (c ε : ℝ) (v : Fin n → RatVector n) : Prop :=
  ∀ L' ≤ latticeOf B, L' ≠ ⊥ → ∀ x ∈ L', x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (c * smoothingParameter ε L')

/-! ## SIS -/

/-- P02 Definition 1.1; P03 Definition 1.3: instances of SIS; the problem is `Common.SIS`. -/
abbrev SisInst (n m q : ℕ) : Type := Matrix (Fin n) (Fin m) (ZMod q)

/-- The hypotheses of Corollary 9.1. -/
structure ClassNumbers (n m q : ℕ) (γ δ : ℚ) : Prop where
  two_le_n : 2 ≤ n
  one_le_m : 1 ≤ m
  two_le_q : 2 ≤ q
  coprime : q.Coprime 3
  le : 4 * m * q ^ n ≤ 2 ^ (m - 1)
  one_le : 1 ≤ γ
  pos : 0 < δ
  le_one : δ ≤ 1

end QL.P02.End
