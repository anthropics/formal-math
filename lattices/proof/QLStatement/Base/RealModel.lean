/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import PaperDefs.Common.Probability
public import PaperDetails.Common.DiscreteGaussian

/-! TRUSTED. A model of computation with real numbers and exact Gaussian samples. -/

public section

namespace QL.Common

open MeasureTheory Real ProbabilityTheory
open scoped ENNReal

/-! ## The model

Real numbers are handled by straight-line programs, which an algorithm writes down and hands to the oracle `realSpec`;
so an operation on real numbers and the drawing of a sample cost a number of steps that is polynomial in the sizes of
the rational constants that they use. The operations are affine maps with rational coefficients, integer parts and
samples. There is no product of two registers: together with integer parts it would count subset sums in polynomial
time. What an algorithm learns from the oracle (rational constants in, integer parts out) it can compute with random
bits, within `2^-t`, if the discrete Gaussians have widths at least one: `P04.End.LemMaps`. -/

/-- An operation on a real number; a rational parameter `ρ` is the square of a width. -/
inductive ROp : Type
  | keep
  | floor
  | gauss (ρ : ℚ)
  | unif
  | disc (ρ : ℚ)

/-- An operation is written as its number and its parameter. -/
@[expose] def ROp.code : ROp → ℕ × ℚ
  | keep => (0, 0)
  | floor => (1, 0)
  | gauss ρ => (2, ρ)
  | unif => (3, 0)
  | disc ρ => (4, ρ)

instance : Enc ROp := ⟨fun o => enc o.code⟩

/-- The law of the result of an operation on `x`: `x` itself; `⌊x⌋`; `x` plus a continuous Gaussian of width `√ρ`
(`ρ = 0` adds nothing); `x` plus a uniform number in `[0, 1)`; an integer with the discrete Gaussian law of width `√ρ`
and center `x` (meant for `ρ > 0`). -/
@[expose] noncomputable def ROp.law : ROp → ℝ → Measure ℝ
  | keep, x => .dirac x
  | floor, x => .dirac (⌊x⌋ : ℤ)
  | gauss ρ, x => (realGaussian √ρ).map (x + ·)
  | unif, x => (volume.restrict (.Ico 0 1)).map (x + ·)
  | disc ρ, x => (integerGaussianAt √ρ x).toMeasure.map (↑)

/-- A cell computes a rational affine form (coefficients, constant) of the registers and applies an operation to it. -/
abbrev RCell : Type := List ℚ × ℚ × ROp

/-- The value of the affine form. -/
noncomputable abbrev RCell.affine (c : RCell) (s : ℕ → ℝ) : ℝ := ∑ j : Fin c.1.length, (c.1[j] : ℝ) * s j + c.2.1

/-- The law of the value of a cell. -/
@[expose] noncomputable def RCell.law (c : RCell) (s : ℕ → ℝ) : Measure ℝ := c.2.2.law (c.affine s)

/-- A layer: the new registers are the values of its cells, with independent samples; further registers are zero. -/
@[expose] noncomputable def layerLaw (l : List RCell) (s : ℕ → ℝ) : Measure (ℕ → ℝ) :=
  (Measure.pi fun i : Fin l.length => l[i].law s).map fun y j => if h : j < l.length then y ⟨j, h⟩ else 0

/-- A program is a list of layers. -/
abbrev RProg : Type := List (List RCell)

/-- The law of the registers after a run that starts with the registers `s`. -/
@[expose] noncomputable def RProg.run : RProg → (ℕ → ℝ) → Measure (ℕ → ℝ)
  | [], s => .dirac s
  | l :: P, s => (layerLaw l s).bind (RProg.run P)

/-- The squares of the widths of the discrete Gaussians of the program are at least `w`. -/
@[expose] def RProg.Above (P : RProg) (w : ℝ) : Prop := ∀ l ∈ P, ∀ c ∈ l, ∀ ρ, c.2.2 = .disc ρ → w ≤ ρ

/-- The answer to `(P, n)`: the integer parts of the first `n` registers. -/
abbrev RAns (q : RProg × ℕ) : Type := Fin q.2 → ℤ

/-- The oracle that runs a program on the registers `0`, with fresh samples. -/
@[expose]
def realSpec :
    OracleClass (RProg × ℕ) RAns := fun q => {μ | ∀ y, μ (some y) = q.1.run 0 {s | ∀ i : Fin q.2, ⌊s i⌋ = y i}}

/-! ## Texts over real numbers -/

/-- Coins and real numbers. -/
abbrev RAsk : Interface := Ask (RProg × ℕ) RAns

/-- The size (`leafCount`) up to which answers are read; a longer answer counts as none. -/
@[expose] def realBd (x : RProg × ℕ) : ℕ := 4 * (leafCount x.1 + 2) ^ 2

end QL.Common
