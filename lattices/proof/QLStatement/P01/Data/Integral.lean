/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions
public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Machine.Program
public import QLStatement.P01.Data.Gram

/-! TRUSTED. Part 1 of paper 1: integral lattices, lists of sublattices, time and inputs. -/

public section

namespace QL

open Crypto Matrix Real

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- (Width) in Theorem 1.4 (c): `(Tr Σ⁻¹)^(1/2) + (4 log(8/ε) ‖Σ⁻¹‖)^(1/2) ≤ (2π)^(1/2)`; `‖Σ⁻¹‖` is the largest
eigenvalue. -/
@[expose] def Sampler.WidthCond (Sg : Matrix ι ι ℝ) (ε : ℝ) : Prop :=
  √Sg⁻¹.trace + √(4 * log (8 / ε) * sSup (spectrum ℝ Sg⁻¹)) ≤ √(2 * π)

/-- `(Tr Σ⁻¹)^(1/2) + (28 log(2/ε) ‖Σ⁻¹‖)^(1/2) ≤ w`. Cases: (Width for radius `1`), `w = (8π)^(1/2)`; (Width for radius
`1 - τ`), `w = (1 - τ) (8π)^(1/2)`; (Width for radius `1/√2`), `w = (4π)^(1/2)`. -/
@[expose] def Ball.TraceCond (Sg : Matrix ι ι ℝ) (ε w : ℝ) : Prop :=
  √Sg⁻¹.trace + √(28 * log (2 / ε) * sSup (spectrum ℝ Sg⁻¹)) ≤ w

end

namespace IntLat

open Pair (ofDual)

/-! ## Integral lattices

Coordinates are as in `P01/Data/Gram`. -/

/-- `P` equals its dual in `P_ℚ`. -/
@[expose] def IsSelfDual {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (P : Submodule ℤ (ι → ℤ)) : Prop :=
  (G.map (↑) : Matrix ι ι ℚ).bilin.IsUnimodular (P.map ((Algebra.linearMap ℤ ℚ).compLeft ι))

/-- `P` is an orthogonal summand of `Λ` that equals its dual in `P_ℚ`. -/
@[expose] def IsUnimodularSummand {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (P : Submodule ℤ (ι → ℤ)) : Prop :=
  G.bilin.IsSummand P ⊤ ∧ IsSelfDual G P

section
variable {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)

/-- The probability of `S` under `D_{Λ♯,√Σ,c}` of Definition 1.3 (`gaussProb_eq_sharpLaw`). -/
@[expose] noncomputable def gaussProb (Sg : Matrix (Fin m) (Fin m) ℚ) (c : Fin m → ℚ) (S : Set (Fin m → ℤ)) : ℝ :=
  gaussianShare (fun n => ((ratM G).bilin (ofDual G n - c) (Sg⁻¹ *ᵥ (ofDual G n - c)) : ℚ)) S

/-- `Σ` is positive definite and symmetric with respect to `b` (the matrix `G Σ` of `b(·, Σ ·)` is positive definite:
`Sampler.posDef_mul_iff_pair`), and (Width) holds. -/
structure IsWide (Sg : Matrix (Fin m) (Fin m) ℚ) (ε : ℚ) : Prop where
  posDef : (ratM G * Sg).PosDef
  width : Sampler.WidthCond (matR Sg) ε

/-- `Σ` is positive definite and symmetric with respect to `b`, and `TraceCond` holds. -/
structure IsWideFor (Sg : Matrix (Fin m) (Fin m) ℚ) (ε : ℚ) (w : ℝ) : Prop where
  posDef : (ratM G * Sg).PosDef
  width : Ball.TraceCond (matR Sg) ε w

/-- A list of pairwise orthogonal unimodular summands. -/
@[expose] def IsSummandList (l : List (Submodule ℤ (Fin m → ℤ))) : Prop :=
  (∀ P ∈ l, IsUnimodularSummand G P) ∧ l.Pairwise fun P Q => ∀ u ∈ P, ∀ v ∈ Q, (ratM G).bilin (ratV u) (ratV v) = 0

/-- The list of all indecomposable unimodular summands. -/
@[expose] def IsFullList (l : List (Submodule ℤ (Fin m → ℤ))) : Prop :=
  ∀ P, P ∈ l ↔ IsUnimodularSummand G P ∧ G.bilin.IsIndecomposable P

/-! ### Time and inputs -/

/-- (1.1): `T(m, β) = m^(4 lg m + 4 lg lg 4m) β^C`. -/
@[expose] noncomputable def TT (C m β : ℕ) : ℝ :=
  (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) * β ^ C

/-- The hypotheses of Theorem 1.4 (b) to (d) on `G`, `(χ_i)` and `ε`. -/
structure IsInput {m : ℕ} (G X : Matrix (Fin m) (Fin m) ℤ) (ε : ℚ) : Prop where
  form : Matrix.PosDef G
  short : IsShortDual G X ((12 * m) ^ 2)
  pos : 0 < ε
  le : ε ≤ 1 / 2

/-- `‖v - t‖ < 1/2` -/
@[expose] def IsNear (t : Fin m → ℚ) (v : Fin m → ℤ) : Prop := quad (ratM G) (ratV v - t) < 1 / 4

end

end IntLat

end QL
