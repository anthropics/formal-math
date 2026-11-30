/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Draw

/-! TRUSTED; no machine here. Paper 1, Remark 1.6 (b), (c) and Section 26.3: classical samplers on the dual lattice, and
classical list decoding. `Λ = ℤ^m` has the Gram matrix `G`; an element `y` of `Λ♯` is given by the integers
`b(y, e_i)`. -/

public section

namespace QL.Part1

open Matrix Draw Klein

variable {m m' : ℕ} (D : Matrix (Fin m) (Fin m) ℚ → (Fin m → ℚ) → Alg coinSig (Fin m → ℤ))
  (G X : Matrix (Fin m) (Fin m) ℤ) (c : Fin m → ℚ) (sq : ℚ)

/-- The coordinates of `-c` in the basis `B` of `Λ♯`. -/
@[expose] noncomputable def shiftIn (B : Matrix (Fin m) (Fin m) ℤ) : Fin m → ℚ := -(ratM G *ᵥ c) ᵥ* (ratM B)⁻¹

/-- From the Gram matrix `G⁻¹` of the dual basis and the full-rank set `X` the algorithm of Lemma A.1 computes a basis
`B` of `Λ♯`; the sampler `D` is applied to its Gram matrix and the coordinates of `-c`, for the center `c`. -/
@[expose] noncomputable def onDual : Alg coinSig (Fin m → ℤ) := do
  let I ← .step [1, 6, 2] (ratM G)⁻¹
  let B ← basisOfFullRankText I X
  let H ← .step [1, 6, 3] (rowsGram I B)
  let t ← .step [1, 6, 4] (shiftIn G c B)
  let z ← D H t
  .step [1, 6, 5] (z ᵥ* B)

/-- Klein's sampler in the form SampleD of [GPV08, Section 4.2], with integers drawn to the precision `m + 8`, applied
to the basis that the algorithm of Lemma A.1 computes from `X`; `sq = s²`. -/
@[expose] noncomputable def kleinOnDual [Reals] : Alg coinSig (Fin m → ℤ) := onDual (drawAll · · sq (m + 8)) G X c

/-- The rows of `B` are a basis of `Λ ⊆ ℤ^m'`, and the column `j` represents the projection of the standard basis vector
`j`. These are the projections with the numbers `σ i`. -/
abbrev projectionSet (B : Matrix (Fin m) (Fin m') ℤ) (σ : Fin m → Fin m') : Matrix (Fin m) (Fin m) ℤ :=
  Bᵀ.submatrix σ id

/-- The Gram matrix of `Λ` and the projections with the numbers `σ i` are written down; the sampler of
[BLPRS13, Lemma 2.3] for quadratic forms, with the accuracy `n`, is applied to the basis that the algorithm of Lemma A.1
computes from them. -/
@[expose] noncomputable def sublatticeSampler [BLPRS.Reals] (B : Matrix (Fin m) (Fin m') ℤ) (σ : Fin m → Fin m')
    (n : ℕ) : Alg coinSig (Fin m → ℤ) := do
  let G ← .step [1, 6, 0] (B * Bᵀ)
  let X ← .step [1, 6, 1] (projectionSet B σ)
  onDual (BLPRS.sampleZ · · sq (5 * (n + 1)) (5 * (n + 3))) G X c

end QL.Part1

namespace QL.Ball

open Finset Matrix

variable {m m' : ℕ}

/-- The points that differ from `u` in at most four coordinates, each by `± 1`. -/
@[expose] def around (u : Fin m' → ℤ) : Finset (Fin m' → ℤ) :=
  {w ∈ Fintype.piFinset fun j => Icc (u j - 1) (u j + 1) | #{j | w j ≠ u j} ≤ 4}

variable (B : Matrix (Fin m) (Fin m') ℤ)

/-- The rows of `B` are a basis of `Λ ⊆ ℤ^m'`. If `w` lies in `Λ`, these are its coordinates. -/
@[expose] noncomputable def rowCoords (w : Fin m' → ℤ) (i : Fin m) : ℤ := (((ratM (B * Bᵀ))⁻¹ *ᵥ ratV (B *ᵥ w)) i).num

/-- Section 26.3: the coordinates of the target in `ℚ^m'` are rounded; of the points near the result, those in `Λ`
within distance `1` of the target are returned. The target `t` and the output are written in the basis `B`. -/
@[expose] noncomputable def roundPoints {S : Interface} (t : Fin m → ℚ) : Alg S (Finset (Fin m → ℤ)) := do
  let u ← .step [26, 3, 1] fun j => round ((t ᵥ* ratM B) j)
  let candidates ← .step [26, 3, 2] (around u)
  let members ← .step [26, 3, 3] ({w ∈ candidates | rowCoords B w ᵥ* B = w}.image (rowCoords B))
  .step [26, 3, 4] {v ∈ members | quad (ratM (B * Bᵀ)) (ratV v - t) ≤ 1}

end QL.Ball
