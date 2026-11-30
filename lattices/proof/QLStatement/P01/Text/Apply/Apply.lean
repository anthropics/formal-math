/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Apply.Five
public import QLStatement.Base.Lattice.Codes
public import QLStatement.Cited.HBD17

/-! TRUSTED; no machine here, except in `image`, `lip`, `recover`.
The notions and algorithms of Section 42 of paper 1. -/

public section

/-- The Construction A lattice `C + qℤ^m` in `ℚ^m`. -/
@[expose] def QL.Codes.latA {q m : ℕ} (C : AddSubgroup (Fin m → ZMod q)) : Submodule ℤ (Fin m → ℚ) :=
  (preimage C).map ((Algebra.linearMap ℤ ℚ).compLeft _)

namespace QL.Pair

open Matrix Alg

/-! ## Proposition 42.1 and Remark 42.2. The space `ℚ^m × ℚ^m` is `ι ⊕ ι → ℚ`; the form, the query, the basis of `𝖬`
and the reading of `U` are in `PaperDetails.P01.Residue` -/

namespace Residue

variable {ι : Type} [Fintype ι] [DecidableEq ι] (G₁ G₂ U : Matrix ι ι ℤ) (c : ℤ)

/-- `𝖬 = {(u, w) ∈ ℤ^m × ℤ^m | w ≡ U u mod c}`. -/
@[expose] def lat : Submodule ℤ (ι ⊕ ι → ℚ) where
  carrier := {y | ∃ u w : ι → ℤ, y = Sum.elim (ratV u) (ratV w) ∧ ∀ i, w i ≡ (U *ᵥ u) i [ZMOD c]}
  add_mem' := by
    rintro _ _ ⟨u, w, rfl, h⟩ ⟨u', w', rfl, h'⟩
    exact ⟨u + u', w + w', by ext (i | i) <;> simp [castVec], fun i => by simpa [mulVec_add] using (h i).add (h' i)⟩
  zero_mem' := ⟨0, 0, by ext (i | i) <;> simp [castVec], by simp⟩
  smul_mem' := by
    rintro a _ ⟨u, w, rfl, h⟩
    exact ⟨a • u, a • w, by ext (i | i) <;> simp [castVec], fun i => by rw [mulVec_smul]; exact (h i).mul_left a⟩

/-- The map `x ↦ (x, U x)`. -/
@[expose] def graphMap : Matrix (ι ⊕ ι) ι ℚ := fromRows 1 (ratM U)

/-- The map `z ↦ (-(c - 1) z, U z)`. -/
@[expose] def otherMap : Matrix (ι ⊕ ι) ι ℚ := fromRows (-(c - 1 : ℚ) • 1) (ratM U)

/-- `{(x, U x) | x ∈ ℤ^m}`, the graph of `U`. -/
@[expose] def graph : Submodule ℤ (ι ⊕ ι → ℚ) := act (graphMap U) (integerVectors ι)

/-- `{(-(c - 1) z, U z) | z ∈ ℤ^m}`. -/
@[expose] def other : Submodule ℤ (ι ⊕ ι → ℚ) := act (otherMap U c) (integerVectors ι)

/-- `b((u, w), (u', w')) = uᵀ G₁ u'` on `P`. -/
@[expose] def First (P : Submodule ℤ (ι ⊕ ι → ℚ)) : Prop :=
  ∀ y ∈ P, ∀ y' ∈ P, (form G₁ G₂ c).bilin y y' = (ratM G₁).bilin (y ∘ .inl) (y' ∘ .inl)

/-- The hypotheses of Proposition 42.1. -/
structure Hyp : Prop where
  form₁ : Matrix.PosDef G₁
  form₂ : Matrix.PosDef G₂
  unit : IsUnit U.det
  eq : G₁ = Uᵀ * G₂ * U
  three_le : 3 ≤ c

/-- Proposition 42.1: `b` is an integral form on `𝖬`, and `𝖬` is the orthogonal sum of the two sets, on which the form
is `xᵀ G₁ x'` and `(c - 1) zᵀ G₁ z'`. -/
structure Splits : Prop where
  posDef : (form G₁ G₂ c).PosDef
  isLattice : (lat U c).IsLattice ℚ
  integral : lat U c ≤ sharp (form G₁ G₂ c) (lat U c)
  sup_eq : graph U ⊔ other U c = lat U c
  le_perp : other U c ≤ (form G₁ G₂ c).bilin.perp (graph U)
  form_graph : ∀ x x', (form G₁ G₂ c).bilin (graphMap U *ᵥ x) (graphMap U *ᵥ x') = (ratM G₁).bilin x x'
  form_other : ∀ z z', (form G₁ G₂ c).bilin (otherMap U c *ᵥ z) (otherMap U c *ᵥ z') = (c - 1) * (ratM G₁).bilin z z'

end Residue

/-- The call to the algorithm of Theorem 31.1, in rank `2m`. -/
@[expose, reducible] def ResidueQuery.call (q : ResidueQuery) : GramQuery := ⟨q.m + q.m, q.gram, q.ε⟩

/-- The answer is a matrix. -/
@[expose, reducible] def residueSig : Interface := ⟨ResidueQuery, fun q => Matrix (Fin q.m) (Fin q.m) ℚ⟩

/-- The algorithm of Remark 42.2. -/
@[expose] noncomputable def recover (q : ResidueQuery) : Alg blocksSig (residueSig.Answer q) := do
  let A ← .step [42, 2, 0] q.basis
  let G ← .step [42, 2, 1] (Aᵀ * Residue.form q.G₁ q.G₂ q.c * A)
  let V : Blocks (q.m + q.m) ← ask (S := blocksSig) ⟨_, G, q.ε⟩
  let K ← .step [42, 2, 2] (q.kept A G V)
  .step [42, 2, 3] (q.read K)

/-! ## Remark 42.3 -/

/-- The Gram matrix of a basis of `L`, a basis of a subspace `W` of `L/2L`, and `ε`. -/
structure ImageQuery extends GramQuery where
  k : ℕ
  w : Fin k → Fin m → ZMod 2

instance encImageQuery : Enc ImageQuery := ⟨fun q => enc (q.toGramQuery, UnaryNumber.mk q.k, q.w)⟩

namespace ImageQuery

variable (q : ImageQuery)

/-- `W` -/
@[expose] def space : Submodule (ZMod 2) (Fin q.m → ZMod 2) := .span _ (Set.range q.w)

/-- The call to the algorithm of Theorem 31.2 (b), for the preimage `N` of `W` in `L`. -/
@[expose, reducible] def call : PairQuery := ⟨q.m, q.G, integerVectors _, Codes.latA q.space.toAddSubgroup, q.ε⟩

end ImageQuery

/-- The answer is a list of sublattices. -/
@[expose, reducible] def imageSig : Interface := ⟨ImageQuery, fun q => List (Submodule ℤ (Fin q.m → ℚ))⟩

/-- The algorithm of Remark 42.3. -/
@[expose] noncomputable def imageSummands (q : ImageQuery) : Alg summandsSig (imageSig.Answer q) := do
  let N ← .step [42, 3, 1] q.call.N
  ask (S := summandsSig) ⟨q.m, q.G, integerVectors _, N, q.ε⟩

/-! ## Corollary 42.4 -/

namespace FormQuery

variable (q : FormQuery)

/-- The standard basis of `ℤ^m`. -/
@[expose] def units : Fin q.m → Fin q.m → ℚ := fun i => Pi.single i 1

/-- The call to the algorithm of Theorem 31.2 (a), for `N = L = (ℤ^m, G)` and the standard basis. -/
@[expose] def frames : FrameQuery :=
  ⟨⟨q.m, ratM q.G, integerVectors _, integerVectors _, q.ε⟩, q.units, q.units, q.units, q.units⟩

end FormQuery

/-- The answer is a matrix `U` with its blocks. -/
@[expose, reducible] def shortSig : Interface := ⟨FormQuery, fun q => Blocks q.m⟩

/-- The algorithm of Corollary 42.4. -/
@[expose] noncomputable def short (q : FormQuery) : Alg framesSig (shortSig.Answer q) := do
  let l : List (Submodule ℤ (Fin q.m → ℚ)) ← ask (S := framesSig) q.frames
  .step [42, 4, 1] (Eight.blocksOf (ratM q.G) l)

end QL.Pair

/-! ## Corollary 42.6 (a) -/

namespace QL.Codes

open Matrix Pair Alg
open scoped Pointwise

section
variable {q m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `Y = (L ∩ K) / q`, for `K = q L^♯`. -/
@[expose] def hullOf (q : ℕ) (L K : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι → ℚ) := act ((1 / q : ℚ) • 1) (L ⊓ K)

/-- `I = {1, …, m} × {±1}`; the second entry `a` stands for `(-1)^a`. -/
abbrev Signed (m : ℕ) : Type := Fin m × Fin 2

/-- The string `c_P` on `I × I`; `none` is the symbol `*`. -/
@[expose] def string (P : Matrix (Fin m) (Fin m) (ZMod q)) (x y : Signed m) : Option (ZMod q) :=
  if x.1 = y.1 ∧ x.2 ≠ y.2 then none else some ((-1) ^ (x.2 : ℕ) * (-1) ^ (y.2 : ℕ) * P x.1 y.1)

end

variable {m : ℕ} (q : ℕ) (S : Matrix (Fin m) (Fin m) ℚ) (K : Submodule ℤ (Fin m → ℚ))

/-- The columns are the HNF basis of `Y`. -/
@[expose] noncomputable def basisMat (Y : Submodule ℤ (Fin m → ℚ)) : Matrix (Fin m) (Fin m) ℚ :=
  (of (rankBasis m Y))ᵀ

/-- The part in `L` of a vector `y ∈ L + K`. -/
@[expose] noncomputable def part (L K : Submodule ℤ (Fin m → ℚ)) (y : Fin m → ℚ) : Fin m → ℚ :=
  latticePoint (zgen L) fun i => intSolve (Fin.append (zgen L) (zgen K)) y (Fin.castAdd _ i)

/-- The matrix `P` of the projection of `Y/qY` onto `L/qY` along `K/qY`, in the basis `B` of `Y`; `K = qL^♯`,
and `E` is the inverse of `B`. -/
@[expose] noncomputable def projMat (B E : Matrix (Fin m) (Fin m) ℚ) : Matrix (Fin m) (Fin m) (ZMod q) :=
  of fun i j => ((E *ᵥ part (integerVectors _) K (B.col j)) i).num

/-- The string `c_P`, with numbers for the elements of `I` and for the symbols. -/
@[expose] def stringMat {q : ℕ} (P : Matrix (Fin m) (Fin m) (ZMod q)) : Matrix (Fin (m * 2)) (Fin (m * 2)) ℕ :=
  of fun x y => (string P (finProdFinEquiv.symm x) (finProdFinEquiv.symm y)).elim 0 (·.val + 1)

/-- The signed permutation matrix `S` with `Ŝ = τ`. -/
@[expose] def signedOf (τ : Fin (m * 2) → Fin (m * 2)) : Matrix (Fin m) (Fin m) ℚ := of fun k i =>
  let x : Signed m := finProdFinEquiv.symm (τ (finProdFinEquiv (i, 0)))
  if k = x.1 then (-1) ^ (x.2 : ℕ) else 0

/-- `q`, Gram matrices of `L` and `L'`, and `ε`. -/
structure LipQuery extends GramQuery where
  q : ℕ
  G' : Matrix (Fin m) (Fin m) ℚ

instance encLipQuery : Enc LipQuery := ⟨fun x => enc (x.toGramQuery, x.q, x.G')⟩

/-- Step 2: the basis of `Y` that the algorithm of Theorem 31.1 returns. -/
@[expose] noncomputable def frame (Y : Submodule ℤ (Fin m → ℚ)) (ε : ℚ) : Alg blocksSig (Matrix (Fin m) (Fin m) ℚ) := do
  let A ← .step [42, 6, 3] (basisMat Y)
  let V : Blocks m ← ask (S := blocksSig) ⟨m, Aᵀ * S * A, ε⟩
  .step [42, 6, 4] (A * ratM V.1)

/-- The result of `reduce`: the basis `(u'_i)`, the inverse of the basis `(u_i)`, the strings `c_P` and `c_P'`. -/
abbrev Reduced (m : ℕ) : Type := (Matrix (Fin m) (Fin m) ℚ × Matrix (Fin m) (Fin m) ℚ) ×
  Matrix (Fin (m * 2)) (Fin (m * 2)) ℕ × Matrix (Fin (m * 2)) (Fin (m * 2)) ℕ

/-- The map `L_ℚ → L'_ℚ` that corresponds to `τ`. -/
@[expose]
def Reduced.map (d : Reduced m) (τ : Fin (m * 2) → Fin (m * 2)) : Matrix (Fin m) (Fin m) ℚ := d.1.1 * signedOf τ * d.1.2

open Classical in
/-- Steps 2 and 3, up to the two strings; `K = qL^♯`. -/
@[expose] noncomputable def reduce (x : LipQuery) : Alg blocksSig (Option (Reduced x.m)) := do
  let K ← .step [42, 6, 1] ((x.q : ℤ) • sharp x.G (integerVectors _))
  let Y ← .step [42, 6, 2] (hullOf x.q (integerVectors _) K)
  let B ← frame x.G Y (x.ε / 2)
  let E ← .step [42, 6, 5] B⁻¹
  let P ← .step [42, 6, 6] (projMat x.q K B E)
  let K' ← .step [42, 6, 7] ((x.q : ℤ) • sharp x.G' (integerVectors _))
  let Y' ← .step [42, 6, 8] (hullOf x.q (integerVectors _) K')
  let B' ← frame x.G' Y' (x.ε / 2)
  if ← .step [42, 6, 9] (decide (Bᵀ * x.G * B = 1 ∧ B'ᵀ * x.G' * B' = 1 ∧ integerVectors _ ⊔ K' = Y')) then
    let E' ← .step [42, 6, 10] B'⁻¹
    let P' ← .step [42, 6, 11] (projMat x.q K' B' E')
    let c ← .step [42, 6, 12] (stringMat P, stringMat P')
    return some ((B', E), c)
  else return none

/-- The end of Step 3: an isomorphism of the strings, by Babai's algorithm ([Bab16], [HBD17]), and the isometry that
corresponds to it; or "none". -/
@[expose]
noncomputable def conclude [Bab16.Methods] : Option (Reduced m) → Alg noInterface (Option (Matrix (Fin m) (Fin m) ℚ))
  | none => .pure none
  | some d => do
    let τ ← Bab16.Text.graphIso (A := ℕ) d.2.1 d.2.2
    .step [42, 6, 13] (τ.map d.map)

/-- The algorithm of Corollary 42.6 (a). -/
@[expose]
noncomputable def lip [Bab16.Methods] (x : LipQuery) : Alg blocksSig (Option (Matrix (Fin x.m) (Fin x.m) ℚ)) := do
  (conclude (← reduce x)).compute

end QL.Codes

/-! ## Down to the circuits -/

namespace QL.Five.Calls

open Alg Pair

variable [Lagrange.Program] {S : Interface} (𝒞 : Calls S)

/-- Remark 42.2. -/
@[expose]
noncomputable def recover : ∀ q, Alg S (residueSig.Answer q) := answeredBy (S₂ := residueSig) Pair.recover 𝒞.decompose

/-- Remark 42.3. -/
@[expose] noncomputable def image : ∀ q, Alg S (imageSig.Answer q) :=
  answeredBy (S₂ := imageSig) imageSummands 𝒞.summands

/-- Corollary 42.4. -/
@[expose] noncomputable def short : ∀ q, Alg S (shortSig.Answer q) := answeredBy (S₂ := shortSig) Pair.short 𝒞.frames

/-- Corollary 42.6 (a). -/
@[expose] noncomputable def lip [Bab16.Methods] (x : Codes.LipQuery) :
    Alg S (Option (Matrix (Fin x.m) (Fin x.m) ℚ)) := (Codes.lip x).subst 𝒞.decompose

end QL.Five.Calls
