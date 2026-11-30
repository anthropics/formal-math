/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.P01.Gamma
public import PaperDefs.P01.Notions
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Paper 1: the subgroup `H` of `Γ` and the class state (Definitions 2.2, 2.4 and 3.4)

`J` is an integral lattice of rank `r` with the Gram matrix `G`. A map of `J_ℚ` is written in the given basis of `J`.
The map `X : J♯ → J` with the matrix `x`, that is `X e_j^* = ∑ x_ij e_i`, is `x G` in this basis, and `G x` on the
integers that represent a dual vector. The Hermite normal form is defined in `PaperDefs/Common/Lattices`. -/

@[expose] public section

namespace QL.P01

open Matrix Real

variable {r ν : ℕ} (G : Square r)

/-- Definition 2.2: `𝔅(J)`, the orthogonal projections `p` with `p J♯ ⊆ J`. -/
def projections : Set (Square r) := {p | p * p = p ∧ pᵀ * G = G * p ∧ ∃ x, p = x * G}

/-- Definition 2.4: the subgroup `H` of `Γ`, the classes of the matrices of `-p` for `p ∈ 𝔅(J)`; `k = κ - 1`. -/
def hiddenSubgroup (k : ℕ) : Set (Sieve.Gamma G k) := {g | ∃ x, -(x * G) ∈ projections G ∧ g = ⟨x.map (↑)⟩}

/-- `J♯ / 2^κ J` -/
abbrev DualClasses (κ : ℕ) : Type := (Fin r → ℤ) ⧸ LinearMap.range ((2 : ℤ) ^ κ • G).mulVecLin

/-- The map `1 + 2X` on `J♯ / 2^κ J`, for `X` with the matrix `x`. -/
def actionOnClasses (κ : ℕ) (x : Square r) : DualClasses G κ →ₗ[ℤ] DualClasses G κ :=
  Submodule.mapQ _ _ (1 + 2 • (G * x)).mulVecLin fun _ ⟨u, e⟩ => ⟨(1 + 2 • (x * G)) *ᵥ u, by
    simp only [← e, mulVecLin_apply, mulVec_mulVec, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      mul_assoc, smul_comm (2 : ℕ), smul_add]⟩

/-- The basis states `|a, M, T⟩`. -/
abbrev BasisState (κ ν : ℕ) : Type := (Fin r → DualClasses G κ) × Square r ℚ × Matrix (Fin r) (Fin ν) ℤ

/-- The pairs `(B, T)`: the columns of `B` are a basis of `J♯`, and `T` is in Hermite normal form. -/
def basisPairs (r ν : ℕ) : Set (Square r × Matrix (Fin r) (Fin ν) ℤ) := {p | IsUnit p.1 ∧ IsHNF p.2}

/-- The Gram matrix of the dual vectors that the columns of `Y` represent. -/
noncomputable def dualGram (Y : Matrix (Fin r) (Fin ν) ℤ) : Square ν ℚ :=
  of fun i j => form G (dualVector G (Y.col i)) (dualVector G (Y.col j))

/-- `|B mod 2^κ J, Gram(B), T⟩` -/
noncomputable def basisState (κ : ℕ) (p : Square r × Matrix (Fin r) (Fin ν) ℤ) : BasisState G κ ν :=
  (fun i => Submodule.Quotient.mk (p.1.col i), dualGram G p.1, p.2)

open Classical in
/-- `f(B, T)`; the Gram matrix of the tuple `B T` is `Tᵀ Gram(B) T`. -/
noncomputable def amplitude (s sStar : ℝ) (p : Square r × Matrix (Fin r) (Fin ν) ℤ) : ℝ :=
  let M := dualGram G (p.1 * p.2)
  if ∀ j, √(M j j : ℚ) ≤ sStar then exp (-π / (2 * s ^ 2) * (M.trace : ℚ)) else 0

open Classical in
/-- Definition 3.4: the class state `Θ = Z^(-1/2) ∑ f(B, T) |B mod 2^κ J, Gram(B), T⟩`, `Z = ∑ f(B, T)²`. -/
noncomputable def classState (κ ν : ℕ) (s sStar : ℝ) : BasisState G κ ν → ℂ :=
  ((√(∑ᶠ p ∈ basisPairs r ν, amplitude G s sStar p ^ 2) : ℝ) : ℂ)⁻¹ •
    ∑ᶠ p ∈ basisPairs r ν, (amplitude G s sStar p : ℂ) • Pi.single (basisState G κ p) 1

/-! ## The preparation of the class state -/

/-- The rows of `X` are a full-rank set in the dual lattice, of squared norm at most `R`. -/
def IsDualSet (X : Square r) (R : ℚ) : Prop := X.det ≠ 0 ∧ ∀ i, form G (dualVector G (X i)) (dualVector G (X i)) ≤ R

/-- A Gram matrix and `r` independent dual vectors of squared norm at most `R`, in at most `β` bits: the input of
Proposition 3.8 and Theorem 5.2. -/
def IsSummandsInput (X : Square r) (β : ℕ) (R : ℚ) : Prop :=
  bitSize (G, X) ≤ β ∧ IsGramMatrix G ∧ IsDualSet G X R

/-- After Definition 3.4: a class modulo `2^κ J` is written as its element `(c_i)` with `0 ≤ c_i < τ_i`, where the `τ_i`
are the diagonal entries of the Hermite normal form `T` of `2^κ G`. For a Gram matrix there is exactly one such code. -/
def WritesClasses (κ : ℕ) (code : DualClasses G κ → Fin r → ℤ) : Prop :=
  ∃ T U : Square r, IsHNF T ∧ IsUnit U ∧ (2 : ℤ) ^ κ • G = U * T ∧
    ∀ a, Submodule.Quotient.mk (code a) = a ∧ ∀ i, 0 ≤ code a i ∧ code a i < T i i

open Crypto Common in
/-- The gates of `𝒞` are applied to `|x⟩ |0⟩ |0⟩`: the amplitude of `|x⟩ |y⟩ |0⟩`, with the string `y` in the output
register; it is zero if `y` is too long for this register. -/
noncomputable def finalAmplitude {gate : Type} [Gates gate] [Gates.Matrices gate] (𝒞 : QuantumCircuit gate)
    (x y : List Bool) : ℂ :=
  if y.length ≤ 𝒞.outputQubits then circuitOperator 𝒞.gates (𝒞.join x y 0) (𝒞.join x [] 0) else 0

/-- The inner product of two vectors with finitely many nonzero entries. -/
noncomputable def innerProduct {Λ : Type} (Φ Ψ : Λ → ℂ) : ℂ := ∑ᶠ l, star (Φ l) * Ψ l

end QL.P01
