/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Form
public import PaperDetails.Common.Laws

/-! TRUSTED. No machine here. Sampling instances (paper 1, Definition 9.5). -/

public section

open scoped Matrix

namespace QL

/-- The data of a sampling instance (Definition 9.5). -/
structure SamplingInstance where
  /-- the dimension -/
  D : ℕ
  /-- the Gram matrix of the integral lattice -/
  b : Matrix (Fin D) (Fin D) ℤ
  /-- the form that defines the discrete Gaussian -/
  S : Matrix (Fin D) (Fin D) ℚ
  /-- the center -/
  c : Fin D → ℚ
  /-- whether `ε` is `1/8`; otherwise it is `1/4` -/
  eighth : Bool

namespace SamplingInstance

variable (I : SamplingInstance)

/-- The number `ε ∈ {1/4, 1/8}`. -/
@[expose] def eps : ℚ := if I.eighth then 1 / 8 else 1 / 4

/-- The Gram matrix `b` over the reals. -/
abbrev bR : Matrix (Fin I.D) (Fin I.D) ℝ := I.b.map (↑)

/-- The form `S` over the reals. -/
abbrev SR : Matrix (Fin I.D) (Fin I.D) ℝ := I.S.map (↑)

/-- The center over the reals. -/
abbrev cR : Fin I.D → ℝ := fun i => I.c i

/-- The conditions on a sampling instance (Definition 9.5). -/
structure Valid : Prop where
  posDef_b : I.bR.PosDef
  posDef_S : I.SR.PosDef
  trace_le : (I.SR⁻¹ * I.bR).trace ≤ 1 / (4 * Real.log (2 / I.eps))

/-- The discrete Gaussian `D_{L^∨,√S,c}` of a sampling instance. -/
@[expose] noncomputable def law : PMF (Fin I.D → ℤ) := dualLaw I.SR I.cR

/-- The law `μ` of an answer is within `ε` of the discrete Gaussian, as for a Gaussian sampling oracle. -/
@[expose] def Close (μ : PMF (Fin I.D → ℤ)) : Prop := μ.totalVariation I.law ≤ I.eps

end SamplingInstance

end QL
