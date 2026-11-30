/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.DedekindDomain.Different
public import PaperDetails.Common.RatLattice
public import PaperDefs.P01.PartFive
public import PaperDetails.P01.Pairs
public import PaperDetails.P01.PartOne
public import PaperDetails.Common.Spans

/-! # Paper 1, Sections 33 and 34: class states of lattices with a level structure; the encoding of classes -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real
open scoped Pointwise

variable {r ν : ℕ} {V : Type} [AddCommGroup V]

/-- `Gram_ω(B) = (b(B_i, ω B_j))`; for `ω = 1` it is `Gram(B)`. -/
def twistedGram (G ω : Square r ℚ) (B : Fin r → Fin r → ℚ) : Square r ℚ := of fun i j => B i ⬝ᵥ G *ᵥ ω *ᵥ B j

/-- The basis states `|a, Gram(B), ({Gram_ω(B) : ω ∈ Ω_i})_i, T⟩`, where `a` is a tuple in `A`. -/
abbrev LevelBasisState (A : Type) (r ν : ℕ) : Type :=
  (Fin r → A) × Square r ℚ × List (Finset (Square r ℚ)) × Matrix (Fin r) (Fin ν) ℤ

section

variable (G : Square r ℚ) (Ω : EndomorphismStructure r) (L : Sublattice r) (s sStar : ℝ)

/-- The pairs `(B, T)` of a basis of `L` and a matrix in Hermite normal form. -/
def levelPairs (ν : ℕ) : Set ((Fin r → L) × Matrix (Fin r) (Fin ν) ℤ) :=
  {p | IsBasis (p.1 · : Fin r → Fin r → ℚ) L ℚ ∧ IsHNF p.2}

variable {L}

open Classical in
/-- `f(B, T)`, for the tuple `Y = B T`. -/
noncomputable def levelAmplitude (p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ) : ℝ :=
  let Y (j : Fin ν) : Fin r → ℚ := ∑ i, p.2 i j • (p.1 i).1
  if ∀ j, √(Y j ⬝ᵥ G *ᵥ Y j : ℚ) ≤ sStar then exp (-π / (2 * s ^ 2) * (∑ j, Y j ⬝ᵥ G *ᵥ Y j : ℚ)) else 0

open Classical in
/-- Definition 33.5: the class state `Θ(L, ψ) = Z^(-1/2) ∑ f(B, T) |ψ(B), Gram_Ω(B), T⟩`, `Z = ∑ f(B, T)²`, for a map
`ψ` on `L`. Under `IsLevelData` the sums are finite. -/
noncomputable def levelState (ν : ℕ) {A : Type} (ψ : L → A) : LevelBasisState A r ν → ℂ :=
  ((√(∑ᶠ p ∈ levelPairs L ν, levelAmplitude G s sStar p ^ 2) : ℝ) : ℂ)⁻¹ •
    ∑ᶠ p ∈ levelPairs L ν, (levelAmplitude G s sStar p : ℂ) •
      Pi.single (ψ ∘ p.1, twistedGram G 1 (p.1 ·), Ω.map (Finset.image (twistedGram G · (p.1 ·))), p.2) 1

/-- Definitions 33.4 and 33.5: `L` is a lattice that its vectors of norm at most `s_*` span, `Ω` is an endomorphism
structure, and `ψ` is a level structure with `ker ψ ⊆ 4 L`. -/
def IsLevelData (ψ : L →ₗ[ℤ] V) : Prop :=
  G.PosDef ∧ L.IsLattice ℚ ∧ (∀ A ∈ Ω, A.Nonempty) ∧
    Submodule.span ℚ {y | y ∈ L ∧ √(y ⬝ᵥ G *ᵥ y : ℚ) ≤ sStar} = ⊤ ∧
    Function.Surjective ψ ∧ ∀ y, ψ y = 0 → y.1 ∈ (4 : ℤ) • L

end

/-- `ψ' g = ψ` -/
def Carries {L L' : Sublattice r} (g : Square r ℚ) (ψ : L →ₗ[ℤ] V) (ψ' : L' →ₗ[ℤ] V) : Prop :=
  ∀ (y : L) (y' : L'), y'.1 = g *ᵥ y.1 → ψ' y' = ψ y

/-- `U_γ Φ`, where `U_γ |a, 𝗀, T⟩ = |γ a, 𝗀, T⟩`. -/
def moved (γ : V ≃ₗ[ℤ] V) (Φ : LevelBasisState V r ν → ℂ) : LevelBasisState V r ν → ℂ :=
  fun l => Φ (γ.symm ∘ l.1, l.2)

/-- The family `e` is size-reduced, and `e'` is the family of its Gram-Schmidt vectors. -/
def IsSizeReduced (G : Square r ℚ) (e e' : Fin r → Fin r → ℚ) : Prop :=
  ∀ i, e i - e' i ∈ Submodule.span ℚ (e '' Set.Iio i) ∧ (∀ j < i, e j ⬝ᵥ G *ᵥ e' i = 0) ∧
    ∀ j > i, |e j ⬝ᵥ G *ᵥ e' i| ≤ e' i ⬝ᵥ G *ᵥ e' i / 2

/-- Definition 34.1: `(e_i)` and `(e'_i)` are size-reduced bases of `L` and `M♯`, and `code y` consists of the
coordinates, in the basis `(e_i)`, of the element `y'` of `y + M` with all `b(y', ẽ'_i)` in `(-1/2, 1/2]`. -/
def EncodesClasses (G : Square r ℚ) (L M : Sublattice r) (e e' : Fin r → Fin r → ℚ) (code : L → Fin r → ℤ) : Prop :=
  ∃ eGS e'GS, IsBasis e L ℚ ∧ IsSizeReduced G e eGS ∧ IsBasis e' (G.toBilin'.dualSubmodule M) ℚ ∧
    IsSizeReduced G e' e'GS ∧
    ∀ y, ∑ i, code y i • e i - y.1 ∈ M ∧ ∀ l, (∑ i, code y i • e i) ⬝ᵥ G *ᵥ e'GS l ∈ Set.Ioc (-(1 / 2) : ℚ) (1 / 2)

/-- Lemma A.1: `‖ẽ_i‖ ≤ ‖ṽ_i‖` for all `i`, that is, `e_i` is as close to the span of the vectors before it as `v_i`. -/
def GramSchmidtNoLonger (G : Square r ℚ) (e v : Fin r → Fin r → ℚ) : Prop :=
  ∀ i, ∀ u ∈ Submodule.span ℚ (v '' Set.Iio i), ∃ w ∈ Submodule.span ℚ (e '' Set.Iio i),
    (e i - w) ⬝ᵥ G *ᵥ (e i - w) ≤ (v i - u) ⬝ᵥ G *ᵥ (v i - u)

/-- The function of Lemma A.1 is applied to the lattice with the basis `u` and to the full-rank set `v` in it (rows): to
the Gram matrix of `u` and the coordinates of `v`. The rows of the result are the vectors of the new basis. -/
noncomputable def basisFromSet (G u v : Square r ℚ) : Square r ℚ :=
  rational (basisOfFullRank (u * G * uᵀ) ((v * u⁻¹).map Rat.num)) * u

/-- The inputs of Theorem 34.3: the Gram matrix of `L = ℤ^r`, a basis `B` of `M ⊆ 4 L`, `Ω`, and full-rank sets in `L`
and in `M♯` with (Product of norms). -/
structure ClassInput (r β : ℕ) (R₁sq : ℚ) : Type where
  G : Square r ℚ
  B : Fin r → Fin r → ℚ
  Ω : EndomorphismStructure r
  (v v' : Fin r → Fin r → ℚ)
  posDef : G.PosDef
  independent : LinearIndependent ℚ B
  le : .span ℤ (.range B) ≤ (4 : ℤ) • ℤ^r
  nonempty : ∀ A ∈ Ω, A.Nonempty
  short : IsFullRankSet G ℤ^r (of v) R₁sq
  dualShort : ∃ RMsq, IsFullRankSet G (G.toBilin'.dualSubmodule (.span ℤ (.range B))) (of v') RMsq ∧
    64 * R₁sq * RMsq ≤ 1
  bits : bitSize (G, B, Ω, v, v') ≤ β

/-- What the circuit reads. -/
abbrev ClassInput.data {β : ℕ} {R₁sq : ℚ} (x : ClassInput r β R₁sq) := (x.G, x.B, x.Ω, x.v, x.v')

end QL.P01
