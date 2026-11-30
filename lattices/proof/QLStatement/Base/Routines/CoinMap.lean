/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Coupling
public import QLStatement.Base.Math.Median
public import QLStatement.Base.Routines.Draw

/-! TRUSTED; no machine here. Values that are computed from a string of random bits, their couplings with exact
variables. -/

public section

namespace QL

/-- A value that is computed from `len` random bits. -/
structure CoinMap (α : Type) : Type where
  len : ℕ
  run : (Fin len → Bool) → α

namespace CoinMap

variable {α α' : Type}

/-- A function of the value. -/
@[expose] def map (s : CoinMap α) (f : α → α') : CoinMap α' := ⟨s.len, fun ω => f (s.run ω)⟩

/-- Two values, from disjoint blocks of bits. -/
@[expose] def prod (s : CoinMap α) (t : CoinMap α') : CoinMap (α × α') :=
  ⟨s.len + t.len, fun ω => (s.run fun i => ω (i.castAdd _), t.run fun i => ω (i.natAdd _))⟩

/-- `r` values, from disjoint blocks of bits. -/
@[expose] def pi (s : CoinMap α) (r : ℕ) : CoinMap (Fin r → α) :=
  ⟨r * s.len, fun ω i => s.run fun j => ω (finProdFinEquiv (i, j))⟩

/-- One bit. -/
@[expose] def bit : CoinMap Bool := ⟨1, (· 0)⟩

/-- A uniform multiple of `2^(-c)` in `[0, 1)`. -/
@[expose] def unif (c : ℕ) : CoinMap ℚ := ⟨c, fun ω => Draw.num ω / 2 ^ c⟩

/-- An approximation of a variable with distribution `ν_1`. -/
@[expose] noncomputable def gauss [∀ x : ℚ, HasApp (Draw.cdf x)] (c : ℕ) : CoinMap ℚ := ⟨5 * c, Draw.contOf c⟩

open MeasureTheory

/-- The uniform distribution of the bits. -/
noncomputable abbrev bits (len : ℕ) : Measure (Fin len → Bool) := (PMF.uniformOfFintype _).toMeasure

/-- The value is in the relation `R` with a variable with the law `ν`, except with probability `ε`. -/
@[expose] def Near {β : Type} [MeasurableSpace β] (s : CoinMap α) (R : α → β → Prop) (ν : Measure β) (ε : ℝ) : Prop :=
  Measure.Coupled (fun ω y => R (s.run ω) y) (bits s.len) ν ε

end CoinMap

end QL
