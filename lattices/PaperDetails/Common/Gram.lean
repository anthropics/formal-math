/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Forms
public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Order

/-! Forms as Gram matrices and their Gram-Schmidt data, as the texts of algorithms read them; enumeration. -/

@[expose] public section

namespace QL

open scoped MatrixOrder in
/-- Vectors with the Gram matrix `G` (`IsGram G (vecsOf G)` if `G` is positive definite): the columns of `√G`. -/
noncomputable def vecsOf {ι : Type} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℚ)
    (j : ι) : EuclideanSpace ℝ ι :=
  .toLp 2 ((CFC.sqrt (G.map (↑) : Matrix ι ι ℝ)).col j)

section

open Matrix

variable {ι : Type*} [Fintype ι] {R : Type*} [CommRing R] {n : ℕ} {K : Type*} [Field K]

/-- The value `vᵀ M v` of the form `M`. -/
def quad : Matrix ι ι R →ₗ[R] (ι → R) → R where
  toFun M v := M.bilin v v
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- The Gram matrix of the form `G` at the rows of `V`; it is `V G Vᵀ`. -/
def gramQ {κ : Type*} (G : Matrix ι ι R) (V : Matrix κ ι R) : Matrix κ κ R := gramOn G.bilin V.row

/-- The Gram matrix of vectors with integer coordinates, the rows of `B`. -/
def rowsGram {κ : Type*} (G : Matrix ι ι K) (B : Matrix κ ι ℤ) : Matrix κ κ K := gramQ G (B.map (Int.castRingHom K))

/-- The Gram matrix of the lattice projected orthogonally to the first basis vector. -/
def schur (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  .of fun i j => G i.succ j.succ - G i.succ 0 * G 0 j.succ / G 0 0

/-- `‖β̃ᵢ‖²`, the squared norms of the Gram-Schmidt vectors. -/
def gsSq : {n : ℕ} → Matrix (Fin n) (Fin n) K → Fin n → K
  | 0, _, i => i.elim0
  | _ + 1, G, i => Fin.cases (G 0 0) (gsSq (schur G)) i

/-- `μⱼᵢ = ⟨βⱼ, β̃ᵢ⟩ / ‖β̃ᵢ‖²` for `i < j`, and 0 otherwise. -/
def gsMu : {n : ℕ} → Matrix (Fin n) (Fin n) K → Fin n → Fin n → K
  | 0, _, j, _ => j.elim0
  | _ + 1, G, j, i =>
    Fin.cases (Fin.cases 0 (fun j' => G j'.succ 0 / G 0 0) j)
      (fun i' => Fin.cases 0 (fun j' => gsMu (schur G) j' i') j) i

/-- The center `cᵢ(x) = -∑_{j>i} μⱼᵢ xⱼ`, with `x = ∑ᵢ (xᵢ - cᵢ) β̃ᵢ`; the sign is that of paper 2, Lemma A.2. -/
def gsCenter (G : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i : Fin n) : K := -∑ j, gsMu G j i * x j

end

/-! ## Enumeration of lattice points along the Gram-Schmidt vectors -/

variable {n : ℕ}

/-- The integers `k` with `(k - c)² ≤ ρ`. -/
def intsNear (c ρ : ℚ) : List ℤ :=
  ((List.range (2 * ⌈ρ⌉₊.sqrt + 3)).map fun k : ℕ => ⌊c⌋ - (⌈ρ⌉₊.sqrt + 1 : ℕ) + k).filter fun k => (k - c) ^ 2 ≤ ρ

variable (G : Matrix (Fin n) (Fin n) ℚ) (t : Fin n → ℚ) (ρ : ℚ)

/-- For each member `z` of `L`, all values of the coordinate `i` for which the component of `z - t` along `β̃ᵢ` has
squared norm at most `ρ`. -/
def gsStep (i : Fin n) (L : List (Fin n → ℤ)) : List (Fin n → ℤ) :=
  L.flatMap fun z => (intsNear (t i + gsCenter G (fun j => z j - t j) i) (ρ / gsSq G i)).map (Function.update z i)

end QL
