/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Pseudo
public import QLStatement.P01.Three.Descent

/-! TRUSTED. The exact tests and computations of paper 1, Lemma C.4 (a), (c), Lemma C.6 (a), the instance of Lemma
19.2 (a), the vertices in the proof of Proposition 24.1 (a), the number `b` of Construction 17.15, and the test of
answers of Convention 17.8. Appendix C has the number 103 in the marks; in those of C.6 the third entry numbers the
procedures of (a), not the items of the lemma. -/

public section

namespace QL.Test

open Matrix Module RankTwo

/-- The leading principal minors, in the order of the enumeration. -/
@[expose] noncomputable def minors {ι : Type} [Enumeration ι] (Q : Matrix ι ι ℚ) (j : Fin (Enumeration.card ι)) : ℚ :=
  (Q.submatrix (Enumeration.equiv ι ∘ Fin.castLE j.is_lt) (Enumeration.equiv ι ∘ Fin.castLE j.is_lt)).det

variable {S : Interface} {k : ℕ}

section
variable {κ : Type} [Enumeration κ] [Enc κ] {ι : κ → Type} [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
  [∀ a, Enumeration (ι a)] [∀ a, Enc (ι a)]

open Classical in
/-- Lemma C.4 (a), for a family of symmetric matrices: whether all `F a` are positive semidefinite at every place, or
definite if `strict`. The unit vectors that belong to the independent rows `I a` span a complement of the kernel. -/
@[expose] noncomputable def positive (strict : Bool) (F : ∀ a, Matrix (ι a) (ι a) (EN k)) : Alg S Bool := do
  let Q ← Alg.step [103, 4, 1, 1] fun a => trMat (F a)
  let I ← Alg.step [103, 4, 1, 2] fun a => indepRows ℚ (Q a).row
  let d ← Alg.step [103, 4, 1, 3] fun a => List.ofFn (minors ((Q a).submatrix (fun i : I a => i.1) fun i : I a => i.1))
  Alg.step [103, 4, 1, 4] (decide (∀ a, (∀ x ∈ d a, 0 < x) ∧ (strict → LinearMap.ker (Q a).mulVecLin = ⊥)))

/-- Lemma C.4 (a): whether `F a ≤ G a` for all `a`. -/
@[expose] noncomputable def le (F G : ∀ a, Matrix (ι a) (ι a) (EN k)) : Alg S Bool := positive false fun a => G a - F a

/-- Whether `±F a ≤ G a` for all `a`. -/
@[expose]
noncomputable def absLe (F G : ∀ a, Matrix (ι a) (ι a) (EN k)) : Alg S Bool := do return (← le F G) && (← le (-F) G)

open Classical in
/-- Lemma C.6 (a): whether `F a` is `𝓞`-valued on `U a` for all `a`. -/
@[expose] noncomputable def valued (U : ∀ a, LatData (EN k) (ι a)) (F : ∀ a, Matrix (ι a) (ι a) (EN k)) : Alg S Bool :=
  Alg.step [103, 6, 1] (decide (∀ a i l, F a i l ∈ ((U a).ideal i * (U a).ideal l)⁻¹))

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι]

/-- Whether `±F ≤ G`. -/
@[expose] noncomputable def absLe₁ (F G : Matrix ι ι (EN k)) : Alg S Bool := absLe (fun _ : Unit => F) fun _ => G

variable (k ι) in
/-- What the passage from `y` to `χ` needs of the basis `e` of `𝓞^♯ M`: the coordinates of the vectors `θ_j e_m` in `e`,
and a left inverse of the matrix whose rows are the `e_m`. -/
abbrev Reader (D : ℕ) : Type := (Fin D → Fin (2 ^ k) → Fin D → ℤ) × Matrix ι (Fin D) (EN k)

/-- These data for `e`. -/
@[expose] noncomputable def reader {D : ℕ} (e : Fin D → ι → EN k) : Reader k ι D :=
  (fun m j => intSolve e (theta k j • e m), pinv (of e))

/-- They are computed once for each basis. -/
@[expose] noncomputable def readerText {D : ℕ} (e : Fin D → ι → EN k) : Alg S (Reader k ι D) := do
  let A ← Alg.step [103, 6, 3, 1, 1] fun m (j : Fin (2 ^ k)) => intSolve e (theta k j • e m)
  return (A, ← Alg.step [103, 6, 3, 1, 2] (pinv (of e)))

/-- Lemma C.6 (a): the `χ ∈ M^∨` with `tr ∘ χ = y`, from its values `χ(x) = ∑_j y(θ_j x) θ_j / tr(θ_j²)` at the vectors
`x` of the basis of `𝓞^♯ M` on which `y` is given. -/
@[expose] noncomputable def functionalOn {D : ℕ} (r : Reader k ι D) (y : Fin D → ℤ) : Alg S (ι → EN k) := do
  let z ← Alg.step [103, 6, 3, 2] fun m j => r.1 m j ⬝ᵥ y
  let x ← Alg.step [103, 6, 3, 3] fun m => ofCoord fun j => z m j / thetaSq j
  Alg.step [103, 6, 3, 4] (r.2 *ᵥ x)

/-- Lemma C.6 (a): the same, where the basis is computed first. -/
@[expose] noncomputable def functional [QCoord (EN k)] (M : HermitianLattice (EN k) ι)
    (y : Fin (zrk (sharpMod M.carrierModule)) → ℤ) :
    Alg S (ι → EN k) := do
  functionalOn (← readerText (← Alg.step [103, 6, 3, 1] M.sharpBasis)) y

variable (k ι) in
/-- A sampling instance with the data by which its answers are read. -/
abbrev Based : Type := Σ I : SamplingInstance, Reader k ι I.D

/-- Lemma 19.2 (a): the basis `e` of `𝓞^♯ M` (C.6 (a)) and the sampling instance on it; the first line is that of
`functional`. -/
@[expose] noncomputable def instText [QCoord (EN k)] (M : HermitianLattice (EN k) ι) (φ G : Matrix ι ι (EN k))
    (c : ι → EN k) (eighth : Bool) : Alg S (Based k ι) := do
  let e ← Alg.step [103, 6, 3, 1] M.sharpBasis
  let r ← readerText e
  Alg.step [19, 2, 1] ⟨instOn e φ G c eighth, r⟩

/-- Lemma C.4 (c), as the proof of Proposition 24.1 (a) uses it: among points `(rk W, exp(-2N deg W))` the point `w`
belongs to a vertex of the upper boundary: its degree is the highest of its rank, and lies above all chords. -/
@[expose] def IsCorner (P : List (ℕ × ℚ)) (w : ℕ × ℚ) : Prop :=
  (∀ x ∈ P, x.1 = w.1 → w.2 ≤ x.2) ∧
    ∀ x ∈ P, ∀ y ∈ P, x.1 < w.1 → w.1 < y.1 → w.2 ^ (y.1 - x.1) < x.2 ^ (y.1 - w.1) * y.2 ^ (w.1 - x.1)

/-- Construction 17.15, part 1: the least `b ≥ 1` such that `b G` is `𝓞`-valued on `U`. It is the least common multiple
of the denominators of the coordinates of the values of `G` at the pairs of vectors of a `ℤ`-basis (proof of Theorem
17.16, Step 2); the basis is the one that is given with `U` (Definition C.2). -/
@[expose] noncomputable def scale [QCoord (EN k)] (U : LatData (EN k) ι) (G : Matrix ι ι (EN k)) : Alg S ℕ := do
  let V ← Alg.step [17, 15, 1, 1, 2] (gramOn G.bilin U.zBasis)
  Alg.step [17, 15, 1, 1] (Finset.univ.lcm fun p : (_ × _) × Fin (2 ^ k) => (coord (V p.1.1 p.1.2) p.2).den)

open Classical in
/-- Lemma C.4 (c): the numbers `exp(-2N deg X)` for a family of modules `X`, from their pseudo-bases. -/
@[expose]
noncomputable def degrees {κ : Type} [Enumeration κ] [Enc κ] (T : Matrix ι ι (EN k))
    (X : κ → Submodule (ON k) (ι → EN k)) :
    Alg S (κ → ℚ) := do
  let p ← pseudoText ⊥ X
  Alg.step [103, 4, 3, 1] fun a => normDet T (fun i : {i // p.1 a i ≠ 0} => p.1 a i) fun i => p.2 a i

/-- Lemma C.4 (c): whether `2 deg X > a log x`, after multiplication by `-N` and exponentiation. -/
@[expose]
noncomputable def degGt (T : Matrix ι ι (EN k)) (X : Submodule (ON k) (ι → EN k)) (a : ℕ) (x : ℚ) : Alg S Bool := do
  Alg.step [103, 4, 3, 2] (decide ((← degrees T fun _ : Unit => X) () * x ^ (a * 2 ^ k) < 1))

/-- Lemma C.4 (c): whether `2 deg X ≥ log x`. -/
@[expose] noncomputable def degGe (T : Matrix ι ι (EN k)) (X : Submodule (ON k) (ι → EN k)) (x : ℚ) : Alg S Bool := do
  Alg.step [103, 4, 3, 3] (decide ((← degrees T fun _ : Unit => X) () * x ^ 2 ^ k ≤ 1))

open Classical in
/-- Lemma C.4 (c), as the proof of Proposition 24.1 (a) uses it: the members of `l` whose points are vertices of the
upper boundary of the convex hull of all points, with these points. A saturated submodule `W` is given by a basis of
`W_E` (Definition C.2). -/
@[expose] noncomputable def vertices (U : LatData (EN k) ι) (l : List (List (ι → EN k))) :
    Alg S (List (List (ι → EN k) × ℕ × ℚ)) := do
  let r ← degrees U.T fun a => U.lat.intersection (.span (EN k) {x | x ∈ l.get a})
  let P := List.ofFn fun a => (finrank (EN k) (Submodule.span (EN k) {x | x ∈ l.get a}), r a)
  Alg.step [103, 4, 3, 4] ((l.zip P).filter fun p => IsCorner P p.2)

open Classical in
/-- Convention 17.8: whether an answer to `q` is correct for `a₀`. A matrix stands for a form only if it is
symmetric. -/
@[expose] noncomputable def correct (q : Query (EN k)) (a₀ : ℚ) : Answer (EN k) → Alg S Bool
  | .inl H => do
    if ← Alg.step [17, 8] (decide H.IsSymm) then
      return (← positive true fun _ : Unit => H) && (← valued (fun _ : Unit => q.data) fun _ => H) &&
        (← le ![((1 / 3 : ℚ) : EN k) • q.gram, H] ![H, ((a₀ * q.x : ℚ) : EN k) • q.gram])
    else return false
  | .inr Y => do return decide (finrank (EN k) Y.span = 1) && (← degGt q.gram (q.lat.intersection Y.span) 1 q.x)

end QL.Test
