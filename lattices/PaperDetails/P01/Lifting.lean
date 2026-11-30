/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDefs.Common.Probability
public import PaperDetails.Common.Qubits
public import PaperDetails.P01.Gamma
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-! # Paper 1, Sections 2.2, 4 and 5.1: the group `Γ`, Construction 4.3, Algorithm 4.10 and Table 5.1

The algorithm is given by the states that it prepares and by the law of its output. A register is a finite type of basis
states, a representation `Δ` is given by its matrices, and `k = κ - 1`. The elements of `Γ` are defined in
`PaperDetails/P01/Gamma`. -/

@[expose] public section

namespace QL

open Matrix

namespace Sieve

open F2

/-! ## The group `Γ`, written multiplicatively: its neutral element, the matrix `0`, is `1` -/

variable {r k : ℕ}

variable {G : Matrix (Fin r) (Fin r) ℤ}

instance instEncGamma : Enc (Gamma G k) := ⟨fun x => enc x.mat⟩

namespace Gamma

/-- (2.1): `x * y = x + y + 2 x G y`. -/
instance instMul : Mul (Gamma G k) := ⟨fun x y => ⟨x.mat + y.mat + 2 • (x.mat * G.map Int.cast * y.mat)⟩⟩

instance instOne : One (Gamma G k) := ⟨⟨0⟩⟩

/-- `2^i z`, for `z ∈ 𝔽₂^(r × r)` regarded as a matrix with entries `0` and `1`. -/
def digit (G : Matrix (Fin r) (Fin r) ℤ) (k i : ℕ) (z : V (r * r)) : Gamma G k :=
  ⟨2 ^ i • of fun a b => ((z (finProdFinEquiv (a, b))).val : ZMod (2 ^ k))⟩

/-- The string of `r² k` bits that represents `x`: the entries of its matrix, in binary. -/
def bits {k : ℕ} (x : Gamma G k) (q : Fin (r * r * k)) : Bool :=
  (x.mat q.divNat.divNat q.divNat.modNat).val.testBit q.modNat

end Gamma

open Gamma

/-! ## The numbers of Section 4 and of Table 5.1 -/

/-- `μ = r² + ⌈lg (16 κ (r + 1))⌉`, the number of outcomes in each application of Simon's algorithm. -/
def outcomes (r κ : ℕ) : ℕ := r * r + Nat.clog 2 (16 * κ * (r + 1))

/-- (4.1): `N = 2 μ w^(κ-2)`, `w = r² + 1`. -/
def copies (r κ : ℕ) : ℕ := 2 * outcomes r κ * (r * r + 1) ^ (κ - 2)

section
variable (r : ℕ) (R : ℚ)

/-- Table 5.1: `λ = ⌈lg (4 r R)⌉`, the least integer with `2^λ ≥ 4 r R`. -/
def parLam : ℕ := Nat.clog 2 ⌈4 * r * R⌉₊

/-- `d = 16 λ²` -/
def parD : ℕ := 16 * parLam r R ^ 2

/-- `κ`, the least integer with (3.2), `2^κ ≥ 2 d R`. -/
def parKappa : ℕ := Nat.clog 2 ⌈2 * parD r R * R⌉₊

/-- `N(r, R)` -/
def parN : ℕ := copies r (parKappa r R)

end

/-! ## Fourier sampling (Definition 4.7) -/

section
variable {Γ Y : Type} [Fintype Y] {n : ℕ} (Δ : Γ → Matrix Y Y ℂ) (F : V n → Γ) (Φ : Y → ℂ)

/-- Hadamard gates on `n` fresh qubits, the operation `|v⟩|Ξ⟩ ↦ |v⟩ Δ(F v) |Ξ⟩`, and again Hadamard gates are applied to
`|0⟩ ⊗ Φ`. -/
noncomputable def fourierState : V n × Y → ℂ := fun (o, y) => ∑ v, walsh n o v * (Δ (F v) *ᵥ walsh n v 0 • Φ) y

/-- The `n` qubits are measured. For a unit vector `Φ` and unitary operators the weights add up to one. -/
noncomputable def fourierOutcome : PMF (V n) :=
  .weighted (fun o => .ofReal (∑ y, ‖fourierState Δ F Φ (o, y)‖ ^ 2)) 0

end

/-! ## Construction 4.3 -/

section
variable {w D : ℕ}

/-- `y ≠ 0` and `∑ j, y_j η_j = 0`. -/
def IsRelation (η : Fin w → V D) (y : V w) : Prop := y ≠ 0 ∧ ∑ j, y j • η j = 0

open Classical in
/-- Operation 2: the relation `y` for which the integer `∑ j, y_j 2^(j-1)` is least. -/
noncomputable def leastRel (η : Fin w → V D) : V w :=
  if h : ∃ y, IsRelation η y ∧ ∀ y', IsRelation η y' → Bits.val y ≤ Bits.val y' then h.choose else 0

end

/-- The qubits of `y` and, for each `j ≤ w`, those of `η_j` and the register `j`. -/
abbrev _root_.QL.Stab.Node (w μ : ℕ) (Y : Type) : Type := V w × (Fin w → V μ × Y)

/-- The same for `w = r² + 1` registers and vectors `η_j` of `r²` bits. -/
abbrev Node (r : ℕ) (Y : Type) : Type := Stab.Node (r * r + 1) (r * r) Y

section
variable {Y : Type} (Δ : Gamma G k → Matrix Y Y ℂ)

/-- The state after the operations 1 and 2, applied to `w` copies of `Φ`: the `η_j` are written as in Fourier sampling
with respect to `z ↦ 2^i z`, but not measured, and `y` is computed from them. -/
noncomputable def converted [Fintype Y] (i : ℕ) (Φ : Y → ℂ) : Node r Y → ℂ := fun (y, x) =>
  if y = leastRel fun j => (x j).1 then ∏ j, fourierState Δ (digit G k i) Φ (x j) else 0

/-- The representation `∑ y, |y⟩⟨y| ⊗ ⨂ j, Δ_j(g)`, the product over the `j` with `y_j = 1`: it is the identity on the
other registers and on the qubits of the `η_j`. -/
def onChosen [DecidableEq Y] (g : Gamma G k) : Matrix (Node r Y) (Node r Y) ℂ := of fun (y, x) (y', x') =>
  if y = y' ∧ ∀ j, (x j).1 = (x' j).1 then ∏ j, (if y j = 1 then Δ g else 1) (x j).2 (x' j).2 else 0

end

/-! ## The circuits `U_i` of Corollary 4.6 -/

/-- The register of `U_(k-n)` over the register `Λ` of `Prep`. -/
def Tree (r : ℕ) (Λ : Type) : ℕ → Type
  | 0 => Λ
  | n + 1 => Node r (Tree r Λ n)

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

instance Tree.fintype : ∀ n, Fintype (Tree r Λ n)
  | 0 => ‹_›
  | n + 1 => have := Tree.fintype n; inferInstanceAs (Fintype (Node r _))

instance Tree.decEq : ∀ n, DecidableEq (Tree r Λ n)
  | 0 => ‹_›
  | n + 1 => have := Tree.decEq n; inferInstanceAs (DecidableEq (Node r _))

variable (Δ : Gamma G k → Matrix Λ Λ ℂ) (ψ : Λ → ℂ)

/-- The representation on the register of `U_(k-n)`, if `Δ` is that on the register of `Prep`. -/
def treeOperator : ∀ n, Gamma G k → Matrix (Tree r Λ n) (Tree r Λ n) ℂ
  | 0 => Δ
  | n + 1 => onChosen (treeOperator n)

/-- `U_(k-n) |0⟩` for `ψ = Prep |0⟩`: `U_k` is `Prep`; `U_i` applies `U_(i+1)` to `w` sets of fresh qubits, and then
Construction 4.3. -/
noncomputable def treeState : ∀ n, Tree r Λ n → ℂ
  | 0 => ψ
  | n + 1 => converted (treeOperator Δ n) (k - (n + 1)) (treeState n)

/-- `U_i` is applied to `μ` sets of fresh qubits, and Fourier sampling with respect to `F` to each register: the law of
the outcomes. -/
noncomputable def outcomesLaw {D : ℕ} (i : ℕ) (F : V D → Gamma G k) : PMF (Fin (outcomes r (k + 1)) → V D) :=
  PMF.pi fun _ => fourierOutcome (treeOperator Δ (k - i)) F (treeState Δ ψ (k - i))

/-! ## Algorithm 4.10 -/

/-- Lemma 4.9 (b): `F(a, z) = g^a * 2^(i-1) z` on `𝔽₂ × 𝔽₂^(r × r)`; here `j = i - 1`. -/
def liftMap (g : Gamma G k) (j : ℕ) (v : V (r * r + 1)) : Gamma G k :=
  (if v 0 = 1 then g else 1) * digit G k j (Fin.tail v)

/-- `basis o` is a basis of the space of the vectors orthogonal to all `o l`. The paper leaves the choice open. -/
def IsOrthBasis {μ D : ℕ} (basis : (Fin μ → V D) → List (V D)) : Prop :=
  ∀ o, LinearIndependent (ZMod 2) (basis o).get ∧ Submodule.span (ZMod 2) {z | z ∈ basis o} = orth o

/-- What the paper leaves open in Step 1 of Algorithm 4.10: the basis of the space that is computed. -/
class _root_.QL.Elimination where
  basis : ∀ {μ D : ℕ}, (Fin μ → V D) → List (V D)
  spec : ∀ μ D, IsOrthBasis (basis (μ := μ) (D := D))

/-- Step 1: the first `r` members of the basis, as elements of `Γ`; the entry `0` pads the list. -/
def firstList (G : Matrix (Fin r) (Fin r) ℤ) (k : ℕ) (b : List (V (r * r))) (l : Fin r) : Gamma G k :=
  digit G k 0 (b.getD l 0)

open Classical in
/-- Step 2: the vector `z`, if exactly one `(1, z)` is orthogonal to all outcomes. -/
noncomputable def solution {μ D : ℕ} (o : Fin μ → V (D + 1)) : Option (V D) :=
  if h : ∃! z, (Fin.cons 1 z : V (D + 1)) ∈ orth o then some h.choose else none

/-- Step 2, for one `g` and `i = j + 1`: `g * 2^(i-1) z` if there is such a `z`, otherwise `0`. -/
def nextEntry (g : Gamma G k) (j : ℕ) (z : Option (V (r * r))) : Gamma G k := z.elim 1 (g * digit G k j ·)

/-- Algorithm 4.10: `liftLaw Δ ψ basis j` is the law of the list `𝓛_(j+1)`; the output is `𝓛_k`. The map of Lemma 4.9
(a) is `digit G k 0`. -/
noncomputable def liftLaw (basis : (Fin (outcomes r (k + 1)) → V (r * r)) → List (V (r * r))) :
    ℕ → PMF (Fin r → Gamma G k)
  | 0 => do
    let o ← outcomesLaw Δ ψ 1 (digit G k 0)
    return firstList G k (basis o)
  | j + 1 => do
    let L ← liftLaw basis j
    PMF.pi fun l => do
      let o ← outcomesLaw Δ ψ (j + 2) (liftMap (L l) (j + 1))
      return nextEntry (L l) (j + 1) (solution o)

end Sieve

end QL
