/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Lifting
public import QLStatement.Base.Lattice.Rational
public import QLStatement.P01.Data.Gram
public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.FinEnum

/-! TRUSTED; no machine here. Paper 1, Sections 2 to 5: the classical lines of the circuits. The group `Γ`, the
classical lines of Construction 4.3 and Algorithm 4.10 and the numbers of Table 5.1 are in `PaperDetails/P01/Lifting`.
A lattice `J` is `ℤ^r` with the Gram matrix `G`; an element of `J^♯` is given by its products with the basis, a
full-rank set `(χ_i)` by the matrix `W` of these rows. -/

public section

namespace QL

open Matrix

namespace Pair

variable {ι : Type}

variable [Fintype ι]

variable [DecidableEq ι]

/-- `J^♯` -/
abbrev dualLat (G : Matrix ι ι ℤ) : Submodule ℤ (ι → ℚ) := sharp (ratM G) (integerVectors ι)

/-- The vectors of `J^♯` whose products with the basis are the rows of `W`. -/
@[expose] noncomputable def dualRows {κ : Type} (G : Matrix ι ι ℤ) (W : Matrix κ ι ℤ) : κ → ι → ℚ :=
  fun i => (ratM G)⁻¹ *ᵥ ratV (W i)

end Pair

namespace Sieve

open Pair

/-! ## Projections -/

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℤ)

/-- `𝔫 = Hom(J^♯, J)`, the maps `X` with `X J^♯ ⊆ J`. -/
@[expose] def nn : Submodule ℤ (Matrix ι ι ℤ) :=
  (Pair.nn (dualLat G) (integerVectors ι)).comap (Algebra.linearMap ℤ ℚ).mapMatrix

/-- Definition 2.2: `𝔅(J)`, the orthogonal projections `p` with `p J^♯ ⊆ J`. -/
@[expose] def BB : Set (Matrix ι ι ℤ) := {p | p * p = p ∧ pᵀ * G = G * p ∧ p ∈ nn G}

/-- The sublattice `p J^♯` of `J`, for `p ∈ 𝔅(J)`; see `act_ratM_sharp`. -/
@[expose] def image (p : Matrix ι ι ℤ) : Submodule ℤ (ι → ℤ) := LinearMap.range p.mulVecLin

end

variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

/-- The integer matrix with entries in `[0, 2^k)` that represents `x`. -/
@[expose] def Gamma.lift (x : Gamma G k) : Matrix (Fin r) (Fin r) ℤ := x.mat.map fun a => (a.val : ℤ)

/-! ## Theorem 5.2, Steps 1 and 2; Corollary 5.3 -/

variable (W : Matrix (Fin r) (Fin r) ℤ)

/-- Step 1: the integers `n_ij`. The rows of `W` are the `χ_i`, so `b(X χ_i, χ_j)` is `W j ⬝ᵥ x *ᵥ W i`; `κ - 1 = k`. -/
@[expose] def pairings (x : Gamma G k) : Matrix (Fin r) (Fin r) ℤ :=
  of fun i j => (-(W j ⬝ᵥ x.lift *ᵥ W i : ℤ) : ZMod (2 ^ k)).valMinAbs

variable (G) in
/-- Step 1: the linear map `p` with `b(p χ_i, χ_j) = n_ij`, if `I` is the inverse of `W`. -/
@[expose] def mapWith (I : Matrix (Fin r) (Fin r) ℚ) (n : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℚ :=
  I * (ratM n)ᵀ * Iᵀ * ratM G

variable (G) in
/-- Step 1: `p` is retained if `p ∈ 𝔅(J)` (`retain_eq_some_iff`). The columns of `I`, the inverse of `G`, are a basis of
`J^♯`. -/
@[expose] def retain (I p : Matrix (Fin r) (Fin r) ℚ) : Option (Matrix (Fin r) (Fin r) ℤ) :=
  if p * p = p ∧ pᵀ * ratM G = ratM G * p ∧ ∀ i j, ((p * I) i j).den = 1 then some (p.map Rat.num) else none

/-- Corollary 5.3: the first of the lists with the largest number of members. -/
@[expose] def longest {n : ℕ} {α : Type} (x : Fin n → List α) : List α := ((List.ofFn x).argmax List.length).getD []

end Sieve

end QL
