/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Data

/-! TRUSTED. Pseudo-bases (paper 1, Lemma C.3, and the last sentence of Lemma 15.7) as texts. Appendix C has the number
103 in the marks. -/

public section

namespace QL

open NumberField Module Matrix

variable {k δ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The lattice with the ideals `𝔞` and the Gram matrix `T`, if they define one (else `𝓞^ι`). -/
@[expose] noncomputable def LatData.ofParts (𝔞 : ι → FractionalIdealOf (EN k)) (T : Matrix ι ι (EN k)) :
    LatData (EN k) ι :=
  if h : (∀ i, 𝔞 i ≠ 0) ∧ TotPos T then ⟨𝔞, h.1, T, h.2⟩ else .free 1 fun _ => by simpa using PosDef.one

variable [QCoord (EN k)] [Enumeration ι] [Enc ι] {S : Interface}

/-- Lemma C.3 (a) for `G₀ = W'_E` and the basis of unit vectors, for a family of modules `W` and all `i`: the spaces
`G_i`, the modules `W_i`, the functionals `π_i`, the values `π_i(w_l)`, the ideals `𝔟_i`, the numbers `c_l`, the vectors
`f_i`. The `𝔟_i` and `f_i` are returned; they are zero if `W_i = W_(i-1)`. -/
@[expose] noncomputable def pseudoText {κ : Type} [Enumeration κ] [Enc κ] (G₀ : Submodule (EN k) (ι → EN k))
    (W : κ → Submodule (ON k) (ι → EN k)) : Alg S ((κ → ι → FractionalIdealOf (EN k)) × (κ → ι → ι → EN k)) := do
  let G ← Alg.step [103, 3, 0] fun n : Fin (Enumeration.card ι + 1) => pbSpace G₀ n
  let V ← Alg.step [103, 3, 1] fun a i => W a ⊓ (G ((Enumeration.equiv ι).symm i).succ).restrictScalars (ON k)
  let π ← Alg.step [103, 3, 2] fun i =>
    let row := (1 - projOf (G ((Enumeration.equiv ι).symm i).castSucc)) i
    (row i)⁻¹ • row
  let p ← Alg.step [103, 3, 3, 0] fun a i => of (zb (V a i)) *ᵥ π i
  let 𝔟 ← Alg.step [103, 3, 3] fun a i => idealOf (.span (ON k) (Set.range (p a i)))
  let c ← Alg.step [103, 3, 4] fun a i => zSolve ((directSumOfIdeals fun _ => (𝔟 a i)⁻¹).restrictScalars ℤ)
    ((dotProductBilin (EN k) (EN k) (p a i)).restrictScalars ℤ) 1
  return (𝔟, ← Alg.step [103, 3, 5] fun a i => c a i ᵥ* of (zb (V a i)))

/-- Lemma C.3 (a): the encoding of the lattice `W` of full rank with the metric `G`, and the matrix whose columns are
the `f_i`. -/
@[expose] noncomputable def dataText (W : Submodule (ON k) (ι → EN k)) (G : Matrix ι ι (EN k)) :
    Alg S (LatData (EN k) ι × Matrix ι ι (EN k)) := do
  let p ← pseudoText ⊥ fun _ : Unit => W
  return (← Alg.step [103, 3, 6] (.ofParts (p.1 ()) (gramOn G.bilin (p.2 ()))), (of (p.2 ()))ᵀ)

/-- The encoding of a lattice, the vectors `θ_j y_a`, and the pseudo-basis in the basis `(y_a)`. -/
abbrev ZEncoded (r δ k : ℕ) : Type := LatData (EN k) (Fin δ) × CoordMat r δ k × Matrix (Fin δ) (Fin δ) (EN k)

variable (k) in
/-- Lemma C.3 (b), for a lattice of rank `δ` that is given by the Gram matrix of `tr ∘ h'` and the matrix of `θ_1`. -/
@[expose] noncomputable def ZGiven.text {r : ℕ} (q : ZGiven r) (rank : r / 2 ^ k = δ) : Alg S (ZEncoded r δ k) := do
  let C : CoordMat r δ k ← Alg.step [103, 3, 7] (rank ▸ q.coordMat k)
  let W ← Alg.step [103, 3, 8] C.mod
  let p ← dataText W (← Alg.step [103, 3, 9] (C.gram q.G))
  return (p.1, C, p.2)

/-- The columns are the rational coordinates of the vectors `b_j`. -/
@[expose] noncomputable def flatCols {r : ℕ} (b : Fin r → ι → EN k) : Matrix (ι × Fin (2 ^ k)) (Fin r) ℚ :=
  (of fun j => flat (b j))ᵀ

/-- The data of Lemma C.3 (b) for the `ℤ`-basis `b`: its Gram matrix with respect to `tr ∘ G`, and the matrix of the
multiplication by `θ`. -/
@[expose]
noncomputable def ZGiven.ofBasis {r : ℕ} (b : Fin r → ι → EN k) (G : Matrix ι ι (EN k)) (θ : EN k) : ZGiven r :=
  ⟨trGram G b, pinv (flatCols b) * flatCols fun j => θ • b j⟩

/-- The columns are the vectors of the pseudo-basis in `p`, for the `ℤ`-basis `b`. -/
@[expose]
noncomputable def pseudoCols {r l : ℕ} (p : ZEncoded r δ l) (b : Fin r → ι → EN k) : Matrix ι (Fin δ) (EN k) :=
  (of fun a => ∑ j, p.2.1.fromE (p.2.2.col a) j • b j)ᵀ

/-- Lemma 15.7, last sentence: the encoding of the lattice over `𝓞_N` that a module lattice defines. -/
@[expose] noncomputable def Given.overText {r : ℕ} (q : Given r) (n : ℕ) :
    Alg S (ZEncoded r (Given.overRank r n) (halfLog n)) := do
  ZGiven.text (halfLog n) (← Alg.step [15, 7] (q.toZ n)) rfl

end QL
