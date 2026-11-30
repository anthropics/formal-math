/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Unitary
import PaperDetails.Common.ResidueVectors
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The Fourier transform on registers for residues (paper 2). -/

@[expose] public section

namespace QL

open Matrix

namespace Ket

export Lwe (residueOf)

/-- The Fourier transform over `(ℤ/M)^m`: `|k⟩ ↦ M^(-m/2) ∑_j exp(-2πi k·j / M) |j⟩`. -/
noncomputable def fourierMatrix (M : ℕ) [NeZero M] (ι : Type) [Fintype ι] : Matrix (ι → ZMod M) (ι → ZMod M) ℂ :=
  .of fun j k => ((√M : ℝ) : ℂ)⁻¹ ^ Fintype.card ι * ZMod.stdAddChar (-(k ⬝ᵥ j))

end Ket

end QL
