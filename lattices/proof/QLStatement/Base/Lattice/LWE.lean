/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperDetails.Common.Rounding
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Analysis.Convex.Extreme
public import PaperDetails.Common.GaussianMeasure

/-! TRUSTED; no machine here. LWE samples with continuous errors; rounding of their digits to residues. -/

public section

namespace QL.Common

open MeasureTheory

/-- The elements of `ℤ_q^k × ℝ/ℤ`. -/
abbrev Pair (k q : ℕ) : Type := (Fin k → ZMod q) × UnitAddCircle

variable {k q : ℕ} [NeZero q]

/-- `(a, b + ⟨a, s⟩/q)` -/
@[expose]
noncomputable def shiftPair (s : Fin k → ZMod q) (z : Pair k q) : Pair k q := (z.1, z.2 + ZMod.toAddCircle (z.1 ⬝ᵥ s))

/-- The law `A_(s,κ)` of `(a, e + ⟨a, s⟩/q)` for uniform `a` and `e ∼ κ`. -/
@[expose] noncomputable def noisySample (κ : Measure UnitAddCircle) (s : Fin k → ZMod q) : Measure (Pair k q) :=
  ((uniformLaw (Fin k → ZMod q)).toMeasure.prod κ).map (shiftPair s)

/-- `A_(s,Ψ_α)` -/
noncomputable abbrev torusSample (α : ℝ) (s : Fin k → ZMod q) : Measure (Pair k q) := noisySample (Lwe.torusNoise α) s

/-- The uniform law. -/
@[expose]
noncomputable def unifPair (k q : ℕ) [NeZero q] : Measure (Pair k q) :=
  (uniformLaw (Fin k → ZMod q)).toMeasure.prod volume

/-- The multiple of `1/q` nearest to `b/2^p` (`roundDigits_eq`). -/
@[expose] def roundDigits {p : ℕ} (q : ℕ) (b : ZMod (2 ^ p)) : ZMod q := Lwe.roundMod q b

end QL.Common
