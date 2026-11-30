/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The last minimum of an ideal, the codifferent, multiplication tables; how a number field `K` of degree `d` with
ring of integers `R` is given to an algorithm. -/

@[expose] public section

open NumberField Module
open scoped nonZeroDivisors

namespace QL.NumberFields

variable {K : Type} [Field K] [NumberField K]

/-- `y` consists of linearly independent elements of `I` of norm at most `t`. -/
def IsShortFamily {n : ℕ} (I : FractionalIdealOf K) (t : ℝ) (y : Fin n → K) : Prop :=
  LinearIndependent ℚ y ∧ ∀ i, y i ∈ I ∧ canonicalNorm (y i) ≤ t

/-- The last minimum `λ_d(I)`, `d = [K : ℚ]`: the least `t` for which there are `d` such elements. -/
noncomputable def lastMinimum (I : FractionalIdealOf K) : ℝ :=
  sInf {t | ∃ y : Fin (finrank ℚ K) → K, IsShortFamily I t y}

variable (K) in
/-- The codifferent `R^∨`, the dual of the ring of integers `R` for the trace form. -/
noncomputable def codifferent : FractionalIdealOf K := FractionalIdeal.dual ℤ ℚ 1

/-- The multiplication table: the coordinates of `o_i o_j` in the basis `o`. -/
noncomputable def mulTable {n : ℕ} (o : Basis (Fin n) ℤ (𝓞 K)) (i j : Fin n) : Fin n → ℤ := o.equivFun (o i * o j)

end QL.NumberFields

namespace QL.FieldInput

open NumberFields

variable (K : Type) [Field K] [NumberField K]

/-- `K` is a subfield of `ℚ(ζ_m)`, and `σ u` is the restriction of `ζ_m ↦ ζ_m^u`. -/
def InCyclotomic (m : ℕ) (σ : ℕ → K ≃ₐ[ℚ] K) : Prop :=
  ∃ (φ : K →+* ℂ) (ζ : ℂ), IsPrimitiveRoot ζ m ∧ ∀ x, ∃ f : Polynomial ℚ, φ x = f.aeval ζ ∧
    ∀ u, u.Coprime m → φ (σ u x) = f.aeval (ζ ^ u)

/-- A basis `o` of `R`, a basis of `R^∨` by its coordinates, and `m`, which is `0` if `K` is not given as a subfield
of `ℚ(ζ_m)`. For `u` prime to `m` the map `σ u` is determined by `m`; it is not written. -/
structure Given : Type where
  o : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)
  dual : Matrix (Fin (finrank ℚ K)) (Fin (finrank ℚ K)) ℚ
  isBasis : IsIdealBasis (codifferent K) fun i => element o (dual i)
  m : ℕ
  σ : ℕ → K ≃ₐ[ℚ] K
  cyc : m ≠ 0 → InCyclotomic K m σ

variable {K} (F : Given K)

/-- The multiplication table, the basis of `R^∨`, the number `m`. -/
abbrev FieldData (d : ℕ) : Type := (Fin d → Fin d → Fin d → ℤ) × Matrix (Fin d) (Fin d) ℚ × ℕ

/-- The input that describes the field. -/
noncomputable def Given.data : FieldData (finrank ℚ K) := (mulTable F.o, F.dual, F.m)

end QL.FieldInput
