/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Decoding.Samples
public import QLStatement.P01.Text.Two.Dense
public import QLStatement.P01.TheoremD

/-! TRUSTED; no machine here. The algorithms of Theorem D (a) of paper 1, for Module-SIS, and of Theorem D (b) on NTRU
lattices. The lines `[0, 4, step, ·]` are those of the proof of Theorem D (a). -/

public section

namespace QL.SIS

open Matrix Module Real Negacyclic ModuleLattices

/-- The inequalities of Step 2 for `ς`, `τ`, `τ'`; `l` is `λ`. -/
structure IsWidths (r : ℕ) (l ς τ τ' : ℝ) : Prop where
  pos : 0 < ς
  pos_two : 0 < τ
  pos_sup : 0 < τ'
  le_width : (√r + 6.97) * l ≤ √(2 * π) * ς
  width_le : √(2 * π) * ς ≤ (√r + 7) * l
  le_two : (√r + 3.17) * ς ≤ √(2 * π) * τ
  two_le : τ ≤ Phi r * l
  le_sup : (1 + √(2 * log (16 * r))) * ς ≤ √(2 * π) * τ'
  sup_le : τ' ≤ supFactor r * l

/-- Step 2: from `r`, `g` and `D = λ^(2g)` the rational numbers `ς²`, `τ²`, `τ'²`. -/
@[expose] def widthsTask : Common.Search (ℕ × ℕ × ℚ) fun _ => ℚ × ℚ × ℚ where
  IsInstance p := 2 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ 0 < p.2.2
  IsSolution p o := ∀ l : ℝ, 1 ≤ l → l ^ (2 * p.2.1) = p.2.2 → IsWidths p.1 l √o.1 √o.2.1 √o.2.2

variable {n q d k : ℕ} [NeZero n]

variable (n k) in
/-- `R^k` in the basis `ζʲ eᵢ`. -/
@[expose] noncomputable def std : Given (k * n) :=
  ⟨1, (expand (scalar _ (zeta ℚ n))).submatrix finProdFinEquiv.symm finProdFinEquiv.symm⟩

omit [NeZero n] in
/-- The vector of `R^k` with the coefficients `x`. -/
@[expose]
noncomputable def vecOf (x : Fin (k * n) → ℤ) : Fin k → Negacyclic ℤ n :=
  fun i => ofCoefficients fun j => x (finProdFinEquiv (i, j))

/-- Step 1: the vectors `y` with `A y = 0` modulo `q`, as a subgroup of `ℤ^(kn)`. -/
@[expose] noncomputable def kerCoords (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) :
    Submodule ℤ (Fin (k * n) → ℤ) :=
  .span ℤ {x | A *ᵥ reduceVector q (vecOf x) = 0}

/-- Step 1: the first nonzero term `X` of the chain `Y` of `M`, in the coordinates of `ℤ^r`. -/
@[expose]
noncomputable def firstTerm {r : ℕ} (M : Submodule ℤ (Fin r → ℤ)) (Y : List (Submodule ℤ (Fin (finrank ℤ M) → ℤ))) :
    Submodule ℤ (Fin r → ℤ) := (Y.getD 1 ⊥).map (hnfOf M).vecMulLinear

open Classical in
/-- Step 3, one sample; `Q` gives the module lattice `X`, and `w = (ς², τ², τ'²)`. -/
@[expose] noncomputable def attempt (X : Submodule ℤ (Fin (k * n) → ℤ)) (Q : Given (finrank ℤ X)) (w : ℚ × ℚ × ℚ) :
    Alg dgsSig (Option (Fin k → Negacyclic ℤ n)) := do
  let z ← Alg.ask (S := dgsSig) ⟨n, finrank ℤ X, Q, 0, 1 / 16, w.1⟩
  let y ← Alg.step [0, 4, 3, 1] (z ᵥ* hnfOf X)
  Alg.step [0, 4, 3, 2]
    (if y ≠ 0 ∧ (normSq y : ℤ) ≤ w.2.1 ∧ ∀ l, (y l : ℚ) ^ 2 ≤ w.2.2 then some (vecOf y) else none)

variable [widthsTask.Method]

/-- The data of `X` and `λ` (end of Step 1), Steps 2 and 3: up to 12 samples are drawn. For `λ = nd X` and `g = rk X`
the number `λ^(2g)` is the determinant of
the Gram matrix of `X`. -/
@[expose] noncomputable def draw (X : Submodule ℤ (Fin (k * n) → ℤ)) :
    Alg dgsSig (Option (Fin k → Negacyclic ℤ n)) := do
  let Q ← Alg.step [0, 4, 1, 5] ((std n k).sub X)
  let l ← Alg.step [0, 4, 2, 1] (finrank ℤ X, Q.G.det)
  let w ← Alg.step [0, 4, 2, 2] (widthsTask.run (k * n, l))
  Alg.tries 12 (attempt X Q w)

/-- The algorithm of Theorem D (a); that of Corollary 9.9 is executed at most twice. -/
@[expose] noncomputable def find (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) :
    Alg Both (Option (Fin k → Negacyclic ℤ n)) := do
  let M ← Alg.step [0, 4, 1, 1] (kerCoords A)
  let Q ← Alg.step [0, 4, 1, 2] ((std n k).sub M)
  (tryFiltration 2 ⟨n, _, Q⟩).inl.andThen fun Y' => do
    let Y ← Alg.step [0, 4, 1, 3] Y'
    let X ← Alg.step [0, 4, 1, 4] (firstTerm M Y)
    (draw X).inr

open MLWE in
/-- The algorithm on the bits `x` of the tables `(q, A)`, for `ModuleSIS`. -/
@[expose] noncomputable def sisText (a κ d k : ℕ) (x : List Bool) : Alg Both (List Bool) :=
  let q := matAt κ x 0 1 1 0 0
  if 2 ≤ q then do
    let o ← find (matOfRows (m := d) (D := k) q.toNat (matAt κ x 1 (d * k) (2 ^ a)))
    pure (o.casesOn [] fun y => rowsBits (κ + k * 2 ^ a) (List.ofFn fun i => (y i).coefficients))
  else pure []

end QL.SIS

namespace QL.NTRU

open MLWE

/-- The pairs `(u, v)` of the HNF basis of `W`, by their coefficients; `B` is the basis of `M_h`. -/
@[expose] noncomputable def lineRows {n : ℕ} [NeZero n] (B : Matrix ((Fin 1 ⊕ Fin 1) × Fin n) (Fin ((1 + 1) * n)) ℚ)
    (W : Submodule ℤ (Fin ((1 + 1) * n) → ℤ)) : List (Fin n → ℤ) :=
  (List.ofFn (hnfOf W)).flatMap fun x => [(pointOf B x (.inl 0)).coefficients, (pointOf B x (.inr 0)).coefficients]

/-- For `n = 2^a`, `q` and `h`: the algorithm of Corollary 9.9 on `M_h`; the line is returned if the chain has three
terms, and otherwise «no line». -/
@[expose] noncomputable def lineText (a q : ℕ) (h : Fin (2 ^ a) → ℤ) :
    Alg trySig (Option (Option (List (Fin (2 ^ a) → ℤ)))) := do
  let B ← Alg.step [13, 8, 0] (basisQ (matOfRows (m := 1) (D := 1) q (.of fun _ => h)))
  let M ← Alg.step [13, 8, 1] (givenA B 1)
  let o ← Alg.ask (S := trySig) ⟨2 ^ a, _, M⟩
  Alg.step [13, 8, 2] (o.map fun Y => if Y.length = 3 then some (lineRows B (Y.getD 1 ⊥)) else none)

end QL.NTRU
