/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Bases
public import QLStatement.Base.Routines.Fine
public import QLStatement.P01.Text.One.Class

/-! TRUSTED; no machine here. Paper 1, Section 34: the circuit of Theorem 34.3 and the action on its register. -/

public section

namespace QL.Pair

open Matrix Staged Real

variable {r ν : ℕ} {ι A : Type}

/-! ## Definitions 34.1 and 34.4 -/

/-- What the paper leaves open in step (ii) of Definition 34.4: approximations of `(ν ϖ)⁻¹ ∑ sin (2π q_j) c_j`, where
`ϖ = s² exp (-π g s²)`. -/
class Sines where
  mean : ∀ (ν : ℕ) (sSq g : ℚ) (q c : Fin ν → ℚ),
    HasApp ((ν * (sSq * exp (-π * (g * sSq : ℚ))))⁻¹ * ∑ j, sin (2 * π * q j) * c j)

variable [Fintype ι] (S : Matrix ι ι ℚ) (Ω : EndStr ι) (e : Fin r → ι → ℚ) (p : Planes ι r) (b : Bases ι r)

/-- Definition 34.1. The encoding of the class of `y`: the coordinates of its reduced representative with respect to
`(e_i)`. -/
@[expose] noncomputable def encode (y : ι → ℚ) : Fin r → ℤ := intSolve e (reducedBy S p 0 y)

/-- The string begins with `r` encodings. -/
abbrev Encodes (s : Str r ν) : Prop := ∀ i, encode S b.e b.planes (latticePoint b.e (s.1 i)) = s.1 i

/-- The rounds of the nearest plane algorithm for a family of vectors. -/
abbrev Rounds (n : ℕ) (ι : Type) : Type := Fin n → List (ι → ℚ)

/-- The rounds for the images, under the matrix `X`, of the representatives that a string encodes. -/
@[expose] def imagesUnder (X : Matrix ι ι ℚ) (s : Option (Str r ν)) : Rounds r ι :=
  fun i => s.elim [] fun s => planeRounds S b.planes 0 (X *ᵥ latticePoint b.e (s.1 i))

/-- The encodings are replaced by those that the rounds `R` end with; other contents are fixed. -/
@[expose] noncomputable def moveFrom (R : Rounds r ι) : Option (Str r ν) → Option (Str r ν) := Option.map fun s =>
  if Encodes S b s then (fun i => b.coords ((R i).getLastD 0), s.2) else s

/-- Definition 34.1, last sentence: `U_γ` on all strings, for the automorphism `γ` that `X` induces. -/
@[expose] noncomputable def move (X : Matrix ι ι ℚ) (s : Option (Str r ν)) : Option (Str r ν) :=
  moveFrom S b (imagesUnder S b X s) s

open Classical in
/-- For the coordinates `z` of `Y`, if `Y` spans and its members have norm at most `s_*`: the matrix `T` in Hermite
normal form with `Y = B T`, and the rounds for the members of `B`. -/
@[expose] noncomputable def forwardRounds (sStarSq : ℚ) (z : Fin ν → Fin r → ℤ) :
    Option (Matrix (Fin r) (Fin ν) ℤ × Rounds r ι) :=
  if LinearIndependent ℤ (of z)ᵀ.row ∧ ∀ j, quad S (latticePoint b.e (z j)) ≤ sStarSq then
    some (hnf (of z)ᵀ, fun k => planeRounds S b.planes 0 (latticePoint b.e fun i => hnfTransform (of z)ᵀ i k)) else none

/-- The three entries, or `⋆`; the rounds begin with the members of `B`. -/
@[expose] noncomputable def forwardFrom : Option (Matrix (Fin r) (Fin ν) ℤ × Rounds r ι) → Option (Str r ν) :=
  Option.map fun (T, R) =>
    let B k := (R k).headD 0
    (fun k => b.coords ((R k).getLastD 0), gramOn S.bilin B, gramSets S Ω B, T)

/-- Definition 34.4: `F`. -/
@[expose] noncomputable def forward (sStarSq : ℚ) (z : Fin ν → Fin r → ℤ) : Option (Str r ν) :=
  forwardFrom S Ω b (forwardRounds S b sStarSq z)

variable [Sines] (sSq : ℚ)

/-- The numbers `q_j`, `x_j`, `α_j` of a round in the definition of `F'`, and the tuple `y^i`. -/
abbrev Round (ν : ℕ) (ι : Type) : Type := ((Fin ν → ℚ) × (Fin ν → ℚ) × (Fin ν → ℤ)) × (Fin ν → ι → ℚ)

/-- Steps (i) to (iii) of the round `i`. -/
@[expose] noncomputable def roundNumbers (G' : Matrix (Fin ν) (Fin ν) ℚ) (y : Fin ν → ι → ℚ) (i : Fin r) :
    (Fin ν → ℚ) × (Fin ν → ℚ) × (Fin ν → ℤ) :=
  let q : Fin ν → ℚ := fun j => S.bilin (y j) (p.1 i)
  let x : Fin ν → ℚ := fun j => app _ (h := Sines.mean ν sSq (quad S (p.1 i)) q (G' · j)) 3
  (q, x, fun j => ⌈x j - q j - 1 / 2⌉)

/-- The round `i`, with step (iv). -/
@[expose] noncomputable def recoverStep (G' : Matrix (Fin ν) (Fin ν) ℚ) (y : Round ν ι) (i : Fin r) : Round ν ι :=
  let numbers := roundNumbers S p sSq G' y.2 i
  (numbers, fun j => y.2 j + numbers.2.2 j • p.2 i)

/-- The intermediate results in the computation of `F'`. -/
abbrev Recovery (ν : ℕ) (ι : Type) : Type := Rounds ν ι × Matrix (Fin ν) (Fin ν) ℚ × List (Round ν ι)

/-- Definition 34.4: for a string, the rounds that end with the `y_j^0`, the matrix `G'`, and the tuple `y^0` with the
rounds `1, …, r`. -/
@[expose] noncomputable def recoverRounds (s : Str r ν) : Recovery ν ι :=
  let R j := planeRounds S b.planes 0 (∑ i, s.2.2.2 i j • latticePoint b.e (s.1 i))
  let G' := (ratM s.2.2.2)ᵀ * s.2.1 * ratM s.2.2.2
  (R, G', (List.finRange r).scanl (recoverStep S b.planes sSq G') (0, fun j => (R j).getLastD 0))

/-- These intermediate results and `F'`, in coordinates; `F'` is `0` at `⋆` and at strings that do not begin with
encodings. -/
@[expose] noncomputable def backward (s : Option (Str r ν)) : Recovery ν ι × (Fin ν → Fin r → ℤ) :=
  let y := (s.filter (Encodes S b ·)).elim (fun _ => [], 0, []) (recoverRounds S b sSq)
  (y, fun j => b.coords ((y.2.2.getLastD 0).2 j))

/-! ## The circuit of Theorem 34.3 -/

/-- A bound for the bits of the Gram matrix of `(e_i)`, of `s²` and of `a²`, for data of at most `β` bits. -/
@[expose] def copyBits (β : ℕ) : ℕ := 33 * β ^ 3

/-- The number of bits for a coordinate of `y_j`: enough for Lemma 34.2 and for all vectors of norm at most `s_*`. -/
@[expose] def copyWidth (r β ν : ℕ) (aSq ε : ℚ) : ℕ :=
  max (fineReg r aSq (ε / ν) (kleinBits (copyBits β))) (3 * β ^ 2 + β + ν + 2)

variable [Means]

/-- The further qubits of Lemma 34.2. -/
abbrev CopyAnc (r β ν : ℕ) (aSq ε : ℚ) : Type := FineAnc r aSq (ε / ν) (kleinBits (copyBits β))

/-- The register of the circuit. -/
abbrev CopyReg (r β ν : ℕ) (aSq ε : ℚ) : Type :=
  Option (Str r ν) × Samples ν r (copyWidth r β ν aSq ε) (CopyAnc r β ν aSq ε)

variable [DecidableEq ι] [Enumeration ι] [Enc ι]

/-- The circuit after the bases `b` have been computed; the sampler is the circuit of Lemma 34.2 with the error bound
`ε / ν`. -/
@[expose] noncomputable def Input.afterBases (D : Input ι r) (β d ν : ℕ) (aSq R₁Sq ε : ℚ) (b : Bases ι r) :
    Staged Unit (CopyReg r β ν aSq ε) :=
  let rounds (s : Samples ..) := forwardRounds D.S b (aSq * R₁Sq * (r + 2 * d) / 3) s.coords
  classStagesBy (map (fun _ => 0) ⨾ fineSuperposition aSq (ε / ν) (kleinBits (copyBits β)) _ b.forms.1 (aSq * R₁Sq))
    (computing rounds (fun x => rounds x.2) fun R => writes (fun s => (forwardFrom D.S D.Ω b R, s)) (·.1))
    (backward D.S b (aSq * R₁Sq))

/-- The circuit: the bases `(e_i)` and `(e'_i)` are computed as in Lemma A.1, then `(ẽ'_i)` and `(n_l)`, then the Gram
matrix of `(e_i)` and the matrix for coordinates. -/
@[expose]
noncomputable def Input.prep (D : Input ι r) (β d ν : ℕ) (aSq R₁Sq ε : ℚ) : Staged Unit (CopyReg r β ν aSq ε) :=
  given (D.S.bilin.dualFamily D.b') fun u => given (D.flags u) fun F => given (D.coefficients u F) fun μ =>
    given (μ.map reducingRows reducingRows) fun N => given (D.bases u F N) fun b => given (planes D.S b.2) fun p =>
      given (forms D.S b.1) fun G => D.afterBases β d ν aSq R₁Sq ε ⟨b.1, p, G⟩

/-- `U_γ ⊗ 1` on this register, for the automorphism `γ` that `X` induces; the encodings refer to the bases `b`. The
new string is written beside the old one, which it determines and which is then erased. -/
@[expose] noncomputable def Input.move (D : Input ι r) (b : Bases ι r) (X : Matrix ι ι ℚ) :
    Staged (Option (Str r ν) × A) (Option (Str r ν) × A) :=
  onFst fun _ => given X (fun X =>
    computing (imagesUnder D.S b X) (fun x => imagesUnder D.S b X x.2)
      (fun R => writes (fun s => (moveFrom D.S b R s, s)) (·.1)) ⨾
    (map fun s => (s, (Pair.move D.S b X).invFun s)).adj) ⨾ clean enc

end QL.Pair
