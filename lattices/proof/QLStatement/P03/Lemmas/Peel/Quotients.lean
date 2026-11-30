/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import QLStatement.Base.Lattice.Sublattices
public import QLStatement.P03.Text.Two.Sivp

/-! TRUSTED; no machine here. Paper 3, Section 17.1: quotients of Haar-random lattices by discrete Gaussian samples,
peelings and the comparison process. Nothing is assumed. The Euclidean space of the lattices is a subspace `W` of `E`,
and `mean μ W v F` is the integral of `F` against `μ_(W,v)`. -/

public section

namespace QL.P03

open MeasureTheory Module Euclid Haar Submodule Real
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Peelings -/

/-- `M/ℤx`, or `M ∩ x^⊥`. -/
@[expose] noncomputable def peelOff (M : Submodule ℤ E) (ς : Bool) (x : E) : Submodule ℤ E :=
  bif ς then quotientLattice (span ℤ {x}) M else hyper M x

/-- The block `M_i`. -/
@[expose] noncomputable def block (X : Submodule ℤ E) : Hist E → Submodule ℤ E
  | [] => X
  | p :: h => peelOff (block X h) p.1 p.2

/-- Every step of the history satisfies `R`, a condition on the earlier history, the sign and the vector. -/
@[expose] def Hist.All {V : Type} (R : Hist V → Bool → V → Prop) : Hist V → Prop
  | [] => True
  | p :: h => All R h ∧ R h p.1 p.2

/-- The block `M_i` is defined: all vectors are primitive. -/
@[expose] def Defined (X : Submodule ℤ E) : Hist E → Prop := Hist.All fun h ς x => IsPrim (side (block X h) ς) x

/-- The choices: whether the process goes on, the sign, the width. -/
structure Strategy (E : Type) : Type where
  go : Hist E → Prop
  sign : Hist E → Bool
  s : Hist E → ℝ

/-- In rank `n`, the process ends when the block has rank `2`; widths are positive. -/
structure Strategy.Valid (c : Strategy E) (n : ℕ) : Prop where
  rank : ∀ h, c.go h → h.length + 3 ≤ n
  pos : ∀ h, c.go h → (∀ p ∈ h, p.2 ≠ 0) → 0 < c.s h

/-- `i` steps of the Markov chain with the kernel `κ`. -/
@[expose] noncomputable def markov {α : Type} (κ : α → PMF α) : ℕ → α → PMF α
  | 0, a => .pure a
  | i + 1, a => (κ a).bind (markov κ i)

open Classical in
/-- One step of a peeling. -/
@[expose] noncomputable def peelStep (X : Submodule ℤ E) (c : Strategy E) (h : Hist E) : PMF (Hist E) :=
  if Defined X h ∧ c.go h then (cosetLaw (side (block X h) (c.sign h)) (c.s h) 0).map fun x => (c.sign h, x) :: h
  else .pure h

/-- P03 Definition 17.3: the history of a peeling of `X` after `i` steps, given the coins; see `Peeling` for the
conditions on the choices. -/
@[expose]
noncomputable def traj (X : Submodule ℤ E) (c : Strategy E) (i : ℕ) : PMF (Hist E) := markov (peelStep X c) i []

open Classical in
/-- The expectation of the product of `ψ` and the indicator of the event that `M_i` is defined. -/
@[expose]
noncomputable def peelEx (X : Submodule ℤ E) (c : Strategy E) (i : ℕ) (ψ : Hist E → Submodule ℤ E → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' h, traj X c i h * if h.length = i ∧ Defined X h then ψ h (block X h) else 0

/-- The event `ℱ` for the step `i + 1`, and `R` of the lattice `Λ`, the width `s` and the vector `x`. -/
@[expose] def Drawn (i : ℕ) (R : Submodule ℤ E → ℝ → E → Prop) (c : Strategy E) (X : Submodule ℤ E) (h : Hist E) :
    Prop :=
  ∃ ς x h', h = (ς, x) :: h' ∧ h'.length = i ∧ R (side (block X h') ς) (c.s h') x

/-- The block `M_i` is defined, the peeling ends in the step `i + 1`, and `R` holds of this block. -/
@[expose] def Ended (i : ℕ) (R : Submodule ℤ E → Prop) (c : Strategy E) (X : Submodule ℤ E) (h : Hist E) : Prop :=
  h.length = i ∧ Defined X h ∧ ¬c.go h ∧ R (block X h)

variable [MeasurableSpace E] {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]

/-- The choices are measurable functions of a point `a` (the coins, `det X`) and the history. -/
structure StratMeas (c : α → Strategy E) : Prop where
  go : ∀ i, MeasurableSet {p : α × (Fin i → Bool × E) | (c p.1).go (List.ofFn p.2)}
  sign : ∀ i, Measurable fun p : α × (Fin i → Bool × E) => (c p.1).sign (List.ofFn p.2)
  s : ∀ i, Measurable fun p : α × (Fin i → Bool × E) => (c p.1).s (List.ofFn p.2)

/-- `ψ` is a measurable function of a point, a history of length `i` and a lattice. -/
abbrev HistMeas (i : ℕ) (ψ : α → Hist E → Submodule ℤ E → ℝ≥0∞) : Prop :=
  LatMeas fun p : α × (Fin i → Bool × E) => ψ p.1 (List.ofFn p.2)

/-- Definition 17.3: the choices `c` for a peeling of the random lattice `Y` are measurable functions of `det Y`, of
coins with the distribution `Q`, which are independent of `Y` (see `peelPr`), and of the history. -/
structure Peeling (P : Measure Ω) (Y : Ω → Submodule ℤ E) (Q : Measure α) (c : ℝ × α → Strategy E) : Prop where
  probP : IsProbabilityMeasure P
  probQ : IsProbabilityMeasure Q
  haar : UpToScaling P Y
  two_le : 2 ≤ finrank ℝ E
  meas : StratMeas c
  valid : ∀ v a, 0 < v → (c (v, a)).Valid (finrank ℝ E)

/-- The probability that the history after `i` steps satisfies `A`. -/
@[expose] noncomputable def peelPr (P : Measure Ω) (Y : Ω → Submodule ℤ E) (Q : Measure α) (c : ℝ × α → Strategy E)
    (i : ℕ) (A : Strategy E → Submodule ℤ E → Hist E → Prop) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ a, (traj (Y ω) (c (covolume (Y ω), a)) i).toOuterMeasure {h | A (c (covolume (Y ω), a)) (Y ω) h} ∂Q ∂P

/-! ## The comparison process -/

/-- The space `E_i`. -/
@[expose] noncomputable def space (W : Submodule ℝ E) : Hist E → Submodule ℝ E
  | [] => W
  | p :: h => space W h ⊓ (span ℝ {p.2})ᗮ

/-- The number `v_i = v ∏ ‖x_l‖^(∓1)`. -/
@[expose] noncomputable def vol (v : ℝ) : Hist E → ℝ
  | [] => v
  | p :: h => bif p.1 then vol v h / ‖p.2‖ else vol v h * ‖p.2‖

variable [BorelSpace E]

open Classical in
/-- The expectation of `φ` over the vectors of the comparison process with `i` steps, none of which ends the process. -/
@[expose] noncomputable def cmpVec (W : Submodule ℝ E) (c : Strategy E) : ℕ → (Hist E → ℝ≥0∞) → ℝ≥0∞
  | 0, φ => φ []
  | i + 1, φ => cmpVec W c i fun h => if c.go h then
      ∫⁻ x : space W h, φ ((c.sign h, x) :: h) ∂gaussianMeasure (space W h) (c.s h) else 0

/-- P03 Definition 17.4: the expectation of `ψ` in the comparison process with `i` steps. -/
@[expose] noncomputable def cmpEx (μ : ∀ k, Measure (LatticeSpace k)) (W : Submodule ℝ E) (v : ℝ)
    (c : Strategy E) (i : ℕ) (ψ : Hist E → Submodule ℤ E → ℝ≥0∞) : ℝ≥0∞ :=
  cmpVec W c i fun h => mean μ (space W h) (vol v h) (ψ h)

end QL.P03
