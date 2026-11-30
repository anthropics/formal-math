/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Reduce
public import PaperDetails.P01.Coordinates

/-! Paper 1: Construction 11.13, list decoding with a filtration oracle, as a text. The marks of the steps name places
in the print (`[11, 13, i, …]` is instruction `i`, `[11, 6, …]` is Lemma 11.6) and change no output. The reduction of a
basis in instruction 6, which the print cites, is a parameter. -/

@[expose] public section

namespace QL

open Matrix Module
open Alg hiding pure bind

variable {S : Interface} {r g : ℕ}

/-- The query `(W, ζ)` for a submodule `W` of the module lattice `q` of ring degree `n`; the terms of the answer are
written in the coordinates of `q`. -/
noncomputable def askFiltration (n : ℕ) (q : Given r) (W : Submodule ℤ (Fin r → ℤ)) :
    Alg filtSig (List (Submodule ℤ (Fin r → ℤ))) := do
  let Y ← Alg.ask (S := filtSig) ⟨n, _, q.sub W⟩
  pure (Y.map (Submodule.map (hnfOf W).vecMulLinear))

/-- The matrix of `ζ` on `R` in the basis `(ζⁱ)`. -/
def shiftMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  of fun i j => if (i : ℕ) = j + 1 then 1 else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n then -1 else 0

/-- The embedding lattice `X` of Definition 11.9 for the point with the coordinates `τ` and `w² = W`, in the basis
formed by that of `Λ` and the vectors `ζⁱ (t, 1)`, `0 ≤ i < n` (Step 3 of the proof of Theorem 11.14). -/
def Given.kannan (n : ℕ) (q : Given r) (τ : Fin r → ℚ) (W : ℚ) : Given (r + n) :=
  let P : Matrix (Fin r) (Fin (r + n)) ℚ :=
    of fun a => Fin.append ((1 : Matrix _ _ ℚ) a) fun i => (q.Z ^ (i : ℕ) *ᵥ τ) a
  { G := Pᵀ * q.G * P + W • diagonal (Fin.append 0 1)
    Z := of (Fin.append (fun a => Fin.append (q.Z a) 0) fun c => Fin.append 0 (shiftMatrix n c)) }

/-- The coordinates at the basis vectors of `Λ`. -/
def headZ (r n : ℕ) : (Fin (r + n) → ℤ) →ₗ[ℤ] (Fin r → ℤ) := .funLeft ℤ ℤ (Fin.castAdd n)

/-- The last coordinate `z : X → R`. -/
def lastZ (r n : ℕ) : (Fin (r + n) → ℤ) →ₗ[ℤ] (Fin n → ℤ) := .funLeft ℤ ℤ (Fin.natAdd r)

/-- The element `1` of `R`. -/
def oneZ (n : ℕ) : Fin n → ℤ := fun j => if (j : ℕ) = 0 then 1 else 0

/-- The subring `R_h` of `R`. -/
def subringZ (n h : ℕ) : Submodule ℤ (Fin n → ℤ) := rowSpan (diagonal fun j : Fin n => if 2 ^ h ∣ (j : ℕ) then 1 else 0)

/-- `F ∩ Λ`, as a sublattice of `Λ`. -/
def meetZ {n : ℕ} (F : Submodule ℤ (Fin (r + n) → ℤ)) : Submodule ℤ (Fin r → ℤ) :=
  (F ⊓ LinearMap.ker (lastZ r n)).map (headZ r n)

/-- A point `x₀ ∈ Λ` with `(t - x₀, 1) ∈ F`, if `1 ∈ z(F)`. -/
noncomputable def basePoint {n : ℕ} (F : Submodule ℤ (Fin (r + n) → ℤ)) : Fin r → ℤ :=
  -headZ r n (zSolve F (lastZ r n) (oneZ n))

/-- The test `‖t - x‖² ≤ ϱ² = R`. -/
def IsNear (G : Matrix (Fin r) (Fin r) ℚ) (τ : Fin r → ℚ) (R : ℚ) (x : Fin r → ℤ) : Prop :=
  quad G (τ - fun i => (x i : ℚ)) ≤ R

/-- The first row of a matrix. -/
def firstRow (B : Matrix (Fin g) (Fin r) ℤ) : Fin r → ℤ := (List.ofFn B.row).headD 0

/-- The outputs of Construction 11.13: a list of points or a sublattice. -/
abbrev Decoding (r : ℕ) : Type := List (Fin r → ℤ) ⊕ Submodule ℤ (Fin r → ℤ)

open Classical in
/-- The points near `t` among those of `x₀ + D` that have the coordinates `l` in the basis `B` of `D`. -/
noncomputable def nearAmong (G : Matrix (Fin r) (Fin r) ℚ) (τ : Fin r → ℚ) (R : ℚ) (B : Matrix (Fin g) (Fin r) ℤ)
    (x₀ : Fin r → ℤ) (l : List (Fin g → ℤ)) : List (Fin r → ℤ) :=
  (l.map fun a => x₀ + a ᵥ* B).filter fun x => IsNear G τ R x

/-- The enumeration in instruction 7, from the last coordinate to the first: after the round for `i` the list holds the
families of coordinates with indices from `i` on, the earlier ones being zero. -/
def enumerateNear (Γ : Matrix (Fin g) (Fin g) ℚ) (c : Fin g → ℚ) (R : ℚ) : Alg S (List (Fin g → ℤ)) :=
  forEach (List.finRange g).reverse [0] fun i families => Alg.step [11, 13, 7, 2] (gsStep Γ c R i families)

variable (n : ℕ) (q : Given r) (τ : Fin r → ℚ) (R : ℚ) (J : ℕ)

/-- The lattices `Z` and `D` that are passed on. -/
abbrev Passing (r n : ℕ) : Type := Submodule ℤ (Fin (r + n) → ℤ) × Submodule ℤ (Fin r → ℤ)

open Classical in
/-- Instructions 2 to 5 of Construction 11.13. The equation `z(u) = 1` is solved in `F`, if it has a solution; a vector
`(y, 1)` is held as the point `t - y`. For `h = lg n` the lattice `F` is passed on. -/
noncomputable def decodeExit (h : ℕ) (F : Submodule ℤ (Fin (r + n) → ℤ)) : Alg S (Passing r n ⊕ Decoding r) := do
  let u ← Alg.step [11, 13, 2, 1] (zSolve F (lastZ r n) (oneZ n))
  let one ← Alg.step [11, 13, 2, 2] (decide (lastZ r n u = oneZ n))
  if one then
    let D ← Alg.step [11, 13, 3, 1] (meetZ F)
    let zero ← Alg.step [11, 13, 3, 2] (decide (D = ⊥))
    if zero then
      let x ← Alg.step [11, 13, 3, 3] (-headZ r n u)
      let near ← Alg.step [11, 13, 3, 4] (decide (IsNear q.G τ R x))
      pure (.inr (.inl (if near then [x] else [])))
    else
      let large ← Alg.step [11, 13, 4] (decide (J * (n / 2 ^ h) ≤ finrank ℤ D))
      if large then pure (.inr (.inr D))
      else
        let Z ← Alg.step [11, 13, 5] (if h < n.log2 then F ⊓ (subringZ n (h + 1)).comap (lastZ r n) else F)
        pure (.inl (Z, D))
  else pure (.inr (.inl []))

/-- Instructions 1 to 5 of Construction 11.13 for the lattice `X`; `X'` is `X` with `ζ_h`, and `λ² = ϱ² (1 + 1/J)`. -/
noncomputable def decodeRound (X : Given (r + n)) (h : ℕ) (Z : Submodule ℤ (Fin (r + n) → ℤ)) :
    Alg filtSig (Passing r n ⊕ Decoding r) := do
  let X' ← Alg.step [11, 13, 1, 0] (X.pow (2 ^ h))
  let Y ← askFiltration (n / 2 ^ h) X' Z
  let c ← Alg.step [11, 6, 3] (compared X.G 1 (R * (1 + 1 / J)) Y)
  let F ← Alg.step [11, 13, 1, 1] (belowOf Y c)
  decodeExit n q τ R J h F

/-- Let `w² = ϱ² / J`, begin with `Z = X`, and carry out the instructions 1 to 5 for `h = 0, 1, …, lg n`. -/
noncomputable def decodeLoop : Alg filtSig (Passing r n ⊕ Decoding r) := do
  let X ← Alg.step [11, 13, 0] (q.kannan n τ (R / J))
  forEachUntil (List.range (n.log2 + 1)) (⊤, ⊥) fun h p => decodeRound n q τ R J X h p.1

variable (reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Alg S (Matrix (Fin g) (Fin g) ℤ)) in
/-- Instructions 6 and 7 of Construction 11.13. The routine `reduce` is run on the HNF basis of `D`. The test in
instruction 6 and the enumeration read the Gram matrix `Γ` of `(b_i)`. With `x₀ = t - y₀`, the enumeration reads the
coordinates `c` of the orthogonal projection of `y₀` to the span of `D`; it lists the coordinates of `y₀ - y`. -/
noncomputable def decodeLastBy (F : Submodule ℤ (Fin (r + n) → ℤ)) (D : Submodule ℤ (Fin r → ℤ)) :
    Alg S (Decoding r) := do
  let G ← Alg.step [11, 13, 6, 0] (gramOf q.G D)
  let U ← reduce G
  let B ← Alg.step [11, 13, 6, 1] (U * hnfOf D)
  let Γ ← Alg.step [11, 13, 6, 2] (rowsGram q.G B)
  let short ← Alg.step [11, 13, 6, 3] (decide ((List.ofFn Γ.diag).headD 0 ≤ R))
  if short then pure (.inr (ℤ ∙ firstRow B))
  else
    let x₀ ← Alg.step [11, 13, 7, 0] (basePoint F)
    let c ← Alg.step [11, 13, 7, 1] (Γ⁻¹ *ᵥ B.map (Int.cast : ℤ → ℚ) *ᵥ q.G *ᵥ (τ - fun i => (x₀ i : ℚ)))
    let families ← enumerateNear Γ c R
    let points ← Alg.step [11, 13, 7, 3] (nearAmong q.G τ R B x₀ families)
    pure (.inl points)

variable (reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Alg filtSig (Matrix (Fin g) (Fin g) ℤ)) in
/-- Construction 11.13: list decoding for the module lattice `q` of ring degree `n`, the point with the coordinates `τ`,
the radius `ϱ` with `ϱ² = R`, and the integer `J`. -/
noncomputable def decodeBy : Alg filtSig (Decoding r) := do
  let y ← decodeLoop n q τ R J
  y.casesOn (fun p => decodeLastBy n q τ R reduce p.1 p.2) .pure

/-- The reduction that instruction 6 cites: given the Gram matrix `G` of a basis, the rows of `reduce G` are the
coordinates of an LLL-reduced basis of the same lattice, with the constant `3/4` in [LLL82, (1.5)]. -/
def ReducesBases (reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Matrix (Fin g) (Fin g) ℤ) : Prop :=
  ∀ (g : ℕ) (G : Matrix (Fin g) (Fin g) ℚ), G.PosDef → IsUnit (reduce G).det ∧ IsLLL (rowsGram G (reduce G))

end QL
