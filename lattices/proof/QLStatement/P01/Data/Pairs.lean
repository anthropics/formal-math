/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Gram
public import QLStatement.Base.Tasks.Linear
public import QLStatement.Base.Lattice.Rational
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! TRUSTED; no machine here. Paper 1, Part 5: pairs of lattices and endomorphism structures. The quadratic space is
`ι → ℚ` with the Gram matrix `S`, so `b = S.bilin`; lattices are subgroups of it, and linear maps are matrices that act
by `*ᵥ`. -/

public section

namespace QL

/-- `0 < ε ≤ 1/2` -/
@[expose] def SmallEps (ε : ℚ) : Prop := 0 < ε ∧ ε ≤ 1 / 2

/-- (31.1): `T_k(m, β) = (k m)^(2 lg m) β^C`, `T₀(m, β) = β^C`. -/
@[expose] noncomputable def Iso.T (C k m β : ℕ) : ℝ :=
  (if k = 0 then 1 else ((k * m : ℕ) : ℝ) ^ (2 * Real.logb 2 m)) * β ^ C

end QL

namespace QL.Pair

open Matrix

/-! ## Pairs and queries -/

section

open scoped Pointwise

/-! ### Lattices -/

section
variable {ι ι' : Type} {r : ℕ}

/-- `dim A/B` over `𝔽₂`, if `2 A ⊆ B ⊆ A`; in general `lg [A : A ∩ B]`. -/
@[expose] noncomputable def dimTwo {M : Type} [AddCommGroup M] (A B : Submodule ℤ M) : ℕ :=
  Nat.log 2 (B.toAddSubgroup.relIndex A.toAddSubgroup)

noncomputable instance [Enumeration ι] [Enumeration ι'] : QCoord (Matrix ι ι' ℚ) :=
  inferInstanceAs (QCoord (ι → ι' → ℚ))

variable [Fintype ι]

/-- `g L` -/
@[expose] def act (g : Matrix ι' ι ℚ) (L : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι' → ℚ) :=
  L.map (g.mulVecLin.restrictScalars ℤ)

/-- `(v_i)` is a full-rank set in `L` whose Gram-Schmidt norm is at most `√RSq`. -/
structure IsFrame (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (v : Fin r → ι → ℚ) (RSq : ℝ) : Prop where
  card : Fintype.card ι = r
  mem : ∀ i, v i ∈ L
  indep : LinearIndependent ℚ v
  short : ∀ i, quad S (S.bilin.gramSchmidt v i) ≤ RSq

/-- `g` is an isometry of `L` onto `L'`. -/
structure IsIsometry [Fintype ι'] (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (S' : Matrix ι' ι' ℚ)
    (L' : Submodule ℤ (ι' → ℚ)) (g : Matrix ι' ι ℚ) : Prop where
  form : gᵀ * S' * g = S
  onto : act g L = L'

end

/-! ### Endomorphism structures; the ring `𝔯` -/

variable {ι ι' : Type}

/-- Definition 31.3: an endomorphism structure `Ω = (Ω_i)_i`; see `EndStr.Valid`. -/
abbrev EndStr (ι : Type) : Type := List (Finset (Matrix ι ι ℚ))

/-- Definition 31.3: `ω` is an operator of `Ω`. -/
@[expose] def EndStr.IsOp (Ω : EndStr ι) (ω : Matrix ι ι ℚ) : Prop := {ω} ∈ Ω

variable [Fintype ι]

/-- The endomorphism structure that is given by lists of matrices. -/
@[expose] def endStr (Ω : List (List (Matrix ι ι ℚ))) : EndStr ι := Ω.map List.toFinset

/-- Definition 31.3: `g Ω_i g⁻¹ = Ω'_i` for all `i`, written as `g Ω_i = Ω'_i g`. -/
@[expose] def Respects [Fintype ι'] (g : Matrix ι' ι ℚ) (Ω : EndStr ι) (Ω' : EndStr ι') : Prop :=
  List.Forall₂ (fun (A : Finset _) (A' : Finset _) => (g * ·) '' (A : Set _) = (· * g) '' (A' : Set _)) Ω Ω'

/-- A pair of nested lattices `N ⊆ L` of rank `card ι ≥ 1` (Definition 31.3). -/
structure IsPair (S : Matrix ι ι ℚ) (N L : Submodule ℤ (ι → ℚ)) : Prop where
  posDef : S.PosDef
  latN : N.IsLattice ℚ
  latL : L.IsLattice ℚ
  le : N ≤ L
  pos : Nonempty ι

/-- Definition 31.3: `𝔯 = 𝔫_Ω`, the `X ∈ 𝔫` that commute with all operators of `Ω`. -/
@[expose] def rr (L N : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) : Submodule ℤ (Matrix ι ι ℚ) where
  carrier := {X | X ∈ nn L N ∧ ∀ ω, Ω.IsOp ω → X * ω = ω * X}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun ω h => by rw [add_mul, mul_add, ha.2 ω h, hb.2 ω h]⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, fun ω h => by rw [smul_mul_assoc, mul_smul_comm, ha.2 ω h]⟩

/-- Definition 33.1: `𝔅(L, N)`, the orthogonal projections `p` with `p L ⊆ N`. -/
@[expose] def BB (S : Matrix ι ι ℚ) (L N : Submodule ℤ (ι → ℚ)) : Set (Matrix ι ι ℚ) :=
  {p | p * p = p ∧ pᵀ * S = S * p ∧ p ∈ nn L N}

variable [DecidableEq ι]

/-- Definition 35.2: `𝔮₀ ⊇ ⋯ ⊇ 𝔮_(j₀) = 2𝔯` is an admissible chain of length `j₀` in `𝔯`. -/
structure IsChain (r : Submodule ℤ (Matrix ι ι ℚ)) (q : ℕ → Submodule ℤ (Matrix ι ι ℚ)) (j₀ : ℕ) : Prop where
  le : q 0 ≤ r
  anti : ∀ j < j₀, q (j + 1) ≤ q j
  last : q j₀ = (2 : ℤ) • r
  ideal : ∀ j ≤ j₀, q 0 * q j ⊔ q j * q 0 ≤ q j
  sq : ∀ j < j₀, q j * q j ≤ q (j + 1)

end

/-! ### Inputs and outputs of the circuits -/

/-- The parameters (but for `β` and the type of `Ω`) and the input of Theorem 36.3; `j₀` is the length of `μ`, and `b`,
`b'` are the given bases of `L` and `N`. -/
structure GenQuery (r : ℕ) (ι : Type) where
  D : ℕ
  D₂ : ℕ
  μ : List ℕ
  R₁sq : ℚ
  Rsq : ℚ
  S : Matrix ι ι ℚ
  L : Submodule ℤ (ι → ℚ)
  N : Submodule ℤ (ι → ℚ)
  Ω : List (List (Matrix ι ι ℚ))
  chain : List (Submodule ℤ (Matrix ι ι ℚ))
  v : Fin r → ι → ℚ
  v' : Fin r → ι → ℚ
  b : Fin r → ι → ℚ
  b' : Fin r → ι → ℚ

namespace GenQuery

variable {r : ℕ} {ι : Type} (q : GenQuery r ι)

/-- `𝔮_j` -/
@[expose] def term (j : ℕ) : Submodule ℤ (Matrix ι ι ℚ) := q.chain.getD j ⊥

/-- `𝔯` -/
abbrev ring [Fintype ι] : Submodule ℤ (Matrix ι ι ℚ) := rr q.L q.N (endStr q.Ω)

noncomputable instance _root_.QL.Pair.encGenQuery [Enumeration ι] [Enc ι] : Enc (GenQuery r ι) :=
  ⟨fun q => enc ((UnaryNumber.mk r, UnaryNumber.mk q.D, UnaryNumber.mk q.D₂, q.μ, q.R₁sq, q.Rsq), q.S, q.L, q.N,
    q.Ω, q.chain, q.v, q.v', q.b, q.b')⟩

end GenQuery

/-- A finite type that numbers the coordinates. -/
structure Coord : Type 1 where
  T : Type
  [fintype : Fintype T]
  [decEq : DecidableEq T]
  [enum : Enumeration T]
  [enc : Enc T]

attribute [instance] Coord.fintype Coord.decEq Coord.enum Coord.enc

/-- Names for the types of coordinates that occur. -/
inductive Ix : Type
  | fin (n : ℕ)
  | sum (I J : Ix)
  | prod (I J : Ix)

/-- The type that a name stands for, with its instances. -/
@[expose, reducible] def Ix.coord : Ix → Coord
  | fin n => ⟨Fin n⟩
  | sum I J => ⟨I.coord.T ⊕ J.coord.T⟩
  | prod I J => ⟨I.coord.T × J.coord.T⟩

/-- The type that a name stands for. -/
abbrev Ix.T (I : Ix) : Type := I.coord.T

end QL.Pair

/-! ## The ideal of Definition 37.1 -/

namespace QL.Four

open Pair
open scoped Pointwise

variable {A : Type} [Ring A]

/-- `𝔠̃ = {X ∈ 𝔯 : X 𝔯 + 𝔯 X ⊆ 2 𝔯}` (Definition 37.1). -/
@[expose] def ctilde (r : Submodule ℤ A) : Submodule ℤ A where
  carrier := {X | X ∈ r ∧ ∀ Y ∈ r, X * Y ∈ (2 : ℤ) • r ∧ Y * X ∈ (2 : ℤ) • r}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, fun Y hY => by
    rw [add_mul, mul_add]; exact ⟨add_mem (ha.2 Y hY).1 (hb.2 Y hY).1, add_mem (ha.2 Y hY).2 (hb.2 Y hY).2⟩⟩
  smul_mem' c _ ha := ⟨Submodule.smul_mem _ c ha.1, fun Y hY => by
    rw [smul_mul_assoc, mul_smul_comm]
    exact ⟨Submodule.smul_mem _ c (ha.2 Y hY).1, Submodule.smul_mem _ c (ha.2 Y hY).2⟩⟩

end QL.Four
