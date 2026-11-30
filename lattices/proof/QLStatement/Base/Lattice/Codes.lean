/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Module.ZMod
public import QLStatement.Base.Math.Perp
public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Math.Measure

/-! TRUSTED; no machine here. The integer vectors over a subgroup of `(ℤ/q)^ι`; linear codes, Construction A and the
Gaussian heuristic (paper 1, Definition 42.5). -/

public section

/-- The vectors of `ℤ^ι` whose class modulo `q` lies in `C`. -/
@[expose] def QL.Codes.preimage {ι : Type} {q : ℕ} (C : AddSubgroup (ι → ZMod q)) : Submodule ℤ (ι → ℤ) :=
  C.toIntSubmodule.comap (castVec (Int.castRingHom (ZMod q)))

namespace QL.Codes

open Euclid

variable {q m : ℕ} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Definition 42.5: a linear code over `ℤ/q` of length `m` is a subgroup of `(ℤ/q)^m`. -/
abbrev Code (q m : ℕ) : Type := AddSubgroup (Fin m → ZMod q)

/-- The dual code `C^⊥`: the vectors `y` with `x ⬝ᵥ y = 0` for all `x ∈ C`. -/
@[expose] def dualCode (C : Code q m) : Code q m := (C.toZModSubmodule q).perp.toAddSubgroup

/-- The hull `C ∩ C^⊥`. -/
@[expose] def hull (C : Code q m) : Code q m := C ⊓ dualCode C

/-- The Construction A lattice `C + qℤ^m`, with the standard inner product. -/
@[expose] def consA (C : Code q m) : Submodule ℤ (EuclideanSpace ℝ (Fin m)) := (preimage C).map integerPoint

/-- The Gaussian heuristic: the radius of a ball of volume `covol L` in `L_ℝ`. -/
@[expose] noncomputable def gh (L : Submodule ℤ F) : ℝ :=
  (covolume L / ballVol (latticeRank L)) ^ (1 / latticeRank L : ℝ)

/-- The primal-dual gap to the Gaussian heuristic. -/
@[expose] noncomputable def gap (L : Submodule ℤ F) : ℝ :=
  max (gh L / successiveMinimum L 1) (gh (dual L) / successiveMinimum (dual L) 1)

end QL.Codes
