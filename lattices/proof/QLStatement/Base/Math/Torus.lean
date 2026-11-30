/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! TRUSTED. The torus `V / L` of a lattice, its uniform distribution, periodic functions. -/

public section

namespace QL.Euclid

open MeasureTheory

variable {V : Type} [NormedAddCommGroup V]

/-- The torus `V / L`, with the quotient metric and the quotient σ-algebra. -/
abbrev Torus (L : Submodule ℤ V) : Type := V ⧸ L.toAddSubgroup

/-- The quotient metric, read from the seminorm of the quotient whether or not `L` is known to be closed. -/
noncomputable instance (L : Submodule ℤ V) : PseudoEMetricSpace (Torus L) := inferInstance

/-- The projection `V → V / L`. -/
abbrev pr (L : Submodule ℤ V) : V → Torus L := QuotientAddGroup.mk

/-- `f` is `L`-periodic. -/
@[expose] def Periodic {α : Type} (L : Submodule ℤ V) (f : V → α) : Prop := ∀ v ∈ L, ∀ y, f (y + v) = f y

/-- The uniform distribution on `V / L`: the translation invariant probability measure, for `L` of full rank
(instances `IsProbabilityMeasure`, `IsAddHaarMeasure` in `QL/Lattice/Torus/Haar`). -/
@[expose] noncomputable def haar [MeasurableSpace V] (L : Submodule ℤ V) : Measure (Torus L) :=
  Classical.epsilon fun ν => IsProbabilityMeasure ν ∧ ν.IsAddLeftInvariant

end QL.Euclid
