/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import QLStatement.Base.Data.Enum
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! TRUSTED; no machine here. Registers for integer vectors and their residues, beyond `PaperDetails/Common/Fourier`. -/

public section

namespace QL

open Matrix

namespace Regev

/-- A register for `m` integers of `w` bits. -/
abbrev Words (m w : ℕ) : Type := Fin m → ZMod (2 ^ w)

/-! Equality, enumeration and the code of such registers. -/

instance {m w : ℕ} : DecidableEq (Words m w) := inferInstance
instance {m w : ℕ} : Fintype (Words m w) := inferInstance
instance {m w : ℕ} : Enc (Words m w) := inferInstance

/-- The integers that the register holds, in `(-2^(w-1), 2^(w-1)]`. -/
@[expose] def Words.val {m w : ℕ} (z : Words m w) : Fin m → ℤ := fun i => (z i).valMinAbs

/-- Construction B.1: the member of `𝒬` in the class `j`, for a real or a rational center. -/
@[expose] def rep {ι 𝕜 : Type} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] (M : ℕ) (c : ι → 𝕜) (j : ι → ZMod M) : ι → ℤ :=
  fun i => (j i).val - M * ⌈(((j i).val : 𝕜) - c i) / M - 1 / 2⌉

variable {X A T N : Type}

/-- The first register `X` with the ancillas `A` of its preparation, the second register `T`, the ancillas `N` of the
phase shifts. -/
abbrev Short (X A T N : Type) : Type := ((X × A) × T) × N

/-- The content of the first register. -/
@[expose] def Short.first (r : Short X A T N) : X := r.1.1.1

/-- The content of the second register. -/
@[expose] def Short.second (r : Short X A T N) : T := r.1.2

/-- A subtraction from the first register; the other three parts are kept. -/
@[expose] def Short.minus [Sub X] (r : Short X A T N) (x : X) : Short X A T N :=
  let (((y, ancillas), second), spare) := r
  (((y - x, ancillas), second), spare)

end Regev

end QL
