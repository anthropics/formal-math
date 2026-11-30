/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enum
public import QLStatement.Base.Number.Subspaces
public import QLStatement.Base.Lattice.Coordinates
public import QLStatement.P01.Three.Integral
public import QLStatement.Base.Number.RealSubfield

/-! TRUSTED. No machine here. Lattices over `𝓞_N` as data, pseudo-bases, exact tests (paper 1, Appendix C,
Lemma 15.7, Definition 24.2). -/

public section

namespace QL

/-! ## Lattices as data (Definition C.2) -/

section

open NumberField Module Matrix

/-- Definition C.2: a lattice is given by fractional ideals `𝔞_i` and the Gram matrix `(h(e_i, e_j))` over `E`. -/
structure LatData (E : Type) [Field E] (ι : Type) where
  /-- the ideals `𝔞_i` -/
  ideal : ι → FractionalIdealOf E
  ne : ∀ i, ideal i ≠ 0
  /-- the Gram matrix -/
  T : Matrix ι ι E
  pos : TotPos T

variable {E : Type} [Field E] {ι : Type}

open Classical in
/-- A finitely generated submodule of `E` as a fractional ideal (zero for other submodules). -/
@[expose] noncomputable def idealOf (I : Submodule (𝓞 E) E) : FractionalIdealOf E :=
  if h : IsFractional (nonZeroDivisors (𝓞 E)) I then ⟨I, h⟩ else 0

namespace LatData

variable (U : LatData E ι)

/-- The metric. -/
@[expose] def h : Metric E ι := Metric.ofE U.T U.pos

/-- The lattice `𝓞^ι` with the Gram matrix `T`. -/
@[expose] def free (T : Matrix ι ι E) (hT : TotPos T) : LatData E ι := ⟨fun _ => 1, fun _ => one_ne_zero, T, hT⟩

variable [NumberField E] [Fintype ι]

/-- The lattice `⨁ 𝔞_i e_i ⊆ E^ι` with its metric. -/
@[expose] noncomputable def lat : HermitianLattice E ι := HermitianLattice.ofIdeals U.ideal U.h

instance : U.lat.Full := HermitianLattice.full_ofIdeals U.ne _

theorem over : U.lat.metric.Over U.T := Metric.over_ofE _ _

end LatData

section ZBasis

variable [NumberField E] {V : Type} [AddCommGroup V] [Module ℚ V] [Module (𝓞 E) V] [QCoord V] {X : Submodule (𝓞 E) V}

/-- The rank over `ℤ` of an `𝓞`-module. -/
noncomputable abbrev zrk (X : Submodule (𝓞 E) V) : ℕ := finrank ℤ (X.restrictScalars ℤ)

/-- The HNF basis of an `𝓞`-module (Definition C.2). -/
noncomputable abbrev zb (X : Submodule (𝓞 E) V) : Fin (zrk X) → V := zBasis (X.restrictScalars ℤ)

end ZBasis

variable [NumberField E]

/-- The given `ℤ`-basis of a fractional ideal (Definition C.2). -/
noncomputable abbrev idealBasis [QCoord E] (𝔞 : FractionalIdealOf E) : Fin (zrk (𝔞 : Submodule (𝓞 E) E)) → E :=
  zb (𝔞 : Submodule (𝓞 E) E)

end

/-! ## How they are written -/

section

open NumberField

section

variable {E : Type} [Field E] [NumberField E] [Enc E] [QCoord E] {ι : Type} [Enumeration ι] [Enc ι]

/-- An `𝓞`-module is given by its HNF basis over `ℤ`. -/
noncomputable instance instEncSubmoduleRingOfIntegersOfZGen {V : Type} [AddCommGroup V] [Module (𝓞 E) V] [ZGen V]
    [Enc V] : Enc (Submodule (𝓞 E) V) :=
  ⟨fun X => enc (X.restrictScalars ℤ)⟩

end

section

variable {k : ℕ} {ι : Type} [Enumeration ι] [Enc ι]

/-- The least integer `d ≥ 1` with `d 𝔞 ⊆ 𝓞` (`isLeast_idealDen`). -/
@[expose]
noncomputable def idealDen (𝔞 : FractionalIdealOf (EN k)) : ℕ := zDen ((𝔞 : Submodule (ON k) (EN k)).restrictScalars ℤ)

/-- The HNF basis of `d 𝔞` with respect to the basis `(θ_j)` of `𝓞` (`idealHNF_spec`). -/
@[expose] noncomputable def idealHNF (𝔞 : FractionalIdealOf (EN k)) :
    Matrix (Fin (zrk (𝔞 : Submodule (ON k) (EN k)))) (Fin (2 ^ k)) ℤ :=
  hnfBasis _ (zInt (idealDen 𝔞) ((𝔞 : Submodule (ON k) (EN k)).restrictScalars ℤ))

/-- A fractional ideal is given by `d` and the HNF basis of `d 𝔞`. -/
noncomputable instance : Enc (FractionalIdealOf (EN k)) := ⟨fun 𝔞 => enc (idealDen 𝔞, idealHNF 𝔞)⟩

/-- A lattice is given by its ideals and its Gram matrix. -/
noncomputable instance instEncLatDataEN : Enc (LatData (EN k) ι) := ⟨fun U => enc (U.ideal, U.T)⟩

end

section

variable {R ι κ κ' : Type} [CommRing R] [Enc R] [DecidableEq ι] [Enumeration ι] [Enc ι] [Enumeration κ]
  [Enc κ] [Enumeration κ'] [Enc κ']

/-- A linear map with values in matrices: the images of the unit vectors. -/
instance : Enc ((ι → R) →ₗ[R] Matrix κ κ' R) := ⟨fun f => enc fun j => f (Pi.single j 1)⟩

end

end

/-! ## Pseudo-bases (Lemma C.3 (a)) -/

section

open NumberField Module Matrix

variable {E ι : Type} [Field E] [NumberField E] [Fintype ι] [DecidableEq ι] [Enumeration ι] (S : Submodule E (ι → E))
  (W : Submodule (𝓞 E) (ι → E))

/-- The position of an index, counted from 0. -/
@[expose] noncomputable def Enumeration.pos {ι : Type} [Enumeration ι] (i : ι) : ℕ := (Enumeration.equiv ι).symm i

/-- `G_n = W'_E + E y_1 + ⋯ + E y_n`, for `S = W'_E`. -/
@[expose]
def pbSpace (n : ℕ) : Submodule E (ι → E) :=
  S ⊔ Submodule.span E ((fun j => Pi.single j 1) '' {j | Enumeration.pos j < n})

/-- `W_n = W ∩ G_n`. -/
@[expose] def pbStage (n : ℕ) : Submodule (𝓞 E) (ι → E) := W ⊓ (pbSpace S n).restrictScalars (𝓞 E)

/-- A functional `π_i` that vanishes on `G_(i-1)` and has `π_i(y_i) = 1` (zero if `y_i ∈ G_(i-1)`). -/
@[expose] noncomputable def pbFun (i : ι) : ι → E :=
  ((1 - projOf (pbSpace S (Enumeration.pos i))) i i)⁻¹ • (1 - projOf (pbSpace S (Enumeration.pos i))) i

variable [QCoord E]

/-- The `ℤ`-basis `(w_l)` of `W_i`. -/
noncomputable abbrev pbBasis (i : ι) := zb (pbStage S W (Enumeration.pos i + 1))

/-- The values `π_i(w_l)`. -/
@[expose] noncomputable def pbValues (i : ι) : Fin (zrk (pbStage S W (Enumeration.pos i + 1))) → E :=
  of (pbBasis S W i) *ᵥ pbFun S i

/-- `𝔟_i = π_i(W_i)`, which is spanned by the `π_i(w_l)`. -/
@[expose] noncomputable def pbIdeal (i : ι) : FractionalIdealOf E := idealOf (.span (𝓞 E) (Set.range (pbValues S W i)))

/-- Numbers `c_l ∈ 𝔟_i⁻¹` with `∑ c_l π_i(w_l) = 1`, from a linear system over `ℤ`. -/
@[expose] noncomputable def pbCoef (i : ι) : Fin (zrk (pbStage S W (Enumeration.pos i + 1))) → E :=
  zSolve ((directSumOfIdeals fun _ => (pbIdeal S W i)⁻¹).restrictScalars ℤ)
    ((dotProductBilin E E (pbValues S W i)).restrictScalars ℤ) 1

/-- `f_i = ∑ c_l w_l`. -/
@[expose] noncomputable def pbVec (i : ι) : ι → E := pbCoef S W i ᵥ* of (pbBasis S W i)

/-- The indices `i` with `W_i ≠ W_(i-1)`. -/
abbrev PbIdx : Type := {i : ι // pbIdeal S W i ≠ 0}

noncomputable instance : Fintype (PbIdx S W) := Fintype.ofFinite _

end

/-! ## Tests (Lemma C.4) -/

section

open NumberField Module Matrix
open scoped MatrixOrder

variable {k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The coordinates of `x` rounded to nearest multiples of `ε` (proof of Lemma 17.4). -/
@[expose] noncomputable def roundTo (ε : ℚ) (x : EN k) : EN k := roundCoordinates (thetaBasis k) ε x

/-- The `ℚ`-basis `(θ_j e_a)` of `E^ι`. -/
@[expose] noncomputable def thetaUnit (p : ι × Fin (2 ^ k)) : ι → EN k := Pi.single p.1 (theta k p.2)

/-- The rational matrix of the form `tr ∘ F` on `E^r = ℚ^(rN)` (Lemma C.4). -/
@[expose]
noncomputable def trMat (F : Matrix ι ι (EN k)) : Matrix (ι × Fin (2 ^ k)) (ι × Fin (2 ^ k)) ℚ := trGram F thetaUnit

/-- The coordinates of a vector in the basis `(θ_j e_a)`. -/
@[expose] noncomputable def flat (x : ι → EN k) : ι × Fin (2 ^ k) → ℚ := fun p => coord (x p.1) p.2

/-- The power of two `τ₀` of Lemma C.4 (b). -/
@[expose] noncomputable def tau0 (T : Matrix ι ι (EN k)) : ℚ := eigenvalueBound (fun j : Fin (2 ^ k) => theta k j) T

section Integral

variable {E : Type} [Field E] [NumberField E] [QCoord E] [Enumeration ι] {M : HermitianLattice E ι}

omit [DecidableEq ι] [QCoord E] [Enumeration ι] in
/-- The least integer `b ≥ 1` such that `b G` is `𝓞`-valued on `M` (Construction 17.15, part 1). -/
@[expose]
noncomputable def HermitianLattice.denScale (M : HermitianLattice E ι) (G : Matrix ι ι E) : ℕ :=
  sInf {b | 0 < b ∧ M.HasIntegralValues ((b : E) • G)}

end Integral

/-- The `𝓞`-valued functional that an answer `y` of the sampling oracle stands for (proof of Lemma C.6 (a)): it has the
values `χ(x) = ∑_j y(θ_j x) θ_j / tr(θ_j²)` at the vectors `x` of the basis of `𝓞^♯ M`. -/
@[expose] noncomputable def HermitianLattice.ofCoords [Enumeration ι] [QCoord (EN k)] (M : HermitianLattice (EN k) ι)
    (y : Fin (zrk (sharpMod M.carrierModule)) → ℤ) : ι → EN k :=
  pinv (of M.sharpBasis) *ᵥ fun m => ofCoord fun j =>
    (intSolve M.sharpBasis (theta k j • M.sharpBasis m) ⬝ᵥ y : ℤ) / thetaSq j

end

/-! ## Degrees (Lemma C.4 (c)) -/

section

open NumberField Module Matrix Real

section

variable {E ι κ : Type} [Field E] [NumberField E] [IsTotallyReal E] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- The number `Nm(∏ 𝔟_i)² Nm(det(h(f_i, f_l)))` of the proof of Lemma C.4 (c). -/
@[expose] noncomputable def normDet (T : Matrix ι ι E) (𝔟 : κ → FractionalIdealOf E) (f : κ → ι → E) : ℚ :=
  FractionalIdeal.absNorm (∏ i, 𝔟 i) ^ 2 * Algebra.norm ℚ (gramOn T.bilin f).det

end

section

variable {k : ℕ} [QCoord (EN k)] {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {T : Matrix ι ι (EN k)}
  {X : Submodule (ON k) (ι → EN k)}

/-- The rational number `exp(-2N deg X)`, from the pseudo-basis of Lemma C.3. -/
@[expose] noncomputable def expDeg (T : Matrix ι ι (EN k)) (X : Submodule (ON k) (ι → EN k)) : ℚ :=
  normDet T (fun i : PbIdx ⊥ X => pbIdeal ⊥ X i) fun i => pbVec ⊥ X i

end

end

/-! ## Lattices given by a ℤ-basis (Lemma C.3 (b), Lemma 15.7) -/

section

open NumberField Module Matrix

/-- The data that give a lattice `(M', h')` over `𝓞_N` of rank `r` over `ℤ`. -/
structure ZGiven (r : ℕ) where
  /-- the Gram matrix of the `ℤ`-basis with respect to `tr ∘ h'` -/
  G : Matrix (Fin r) (Fin r) ℚ
  /-- the matrix of multiplication by `θ_1`, acting on columns of coordinates -/
  T : Matrix (Fin r) (Fin r) ℚ

instance instEncZGiven {r : ℕ} : Enc (ZGiven r) := ⟨fun q => enc (q.G, q.T)⟩

/-- The columns are the vectors `θ_j y_a` of `ℚ^r`, for a basis `y_1, …, y_δ` over `E`. -/
abbrev CoordMat (r δ k : ℕ) : Type := Matrix (Fin r) (Fin δ × Fin (2 ^ k)) ℚ

namespace ZGiven

variable {r : ℕ} (q : ZGiven r) (k : ℕ)

/-- The matrix of `θ_j` on `ℚ^r`. -/
@[expose] noncomputable def thetaMat (j : ℕ) : Matrix (Fin r) (Fin r) ℚ :=
  if j = 0 then 1 else Polynomial.aeval q.T (Polynomial.Chebyshev.C ℤ j)

open Classical in
/-- The basis vectors that do not lie in the `E`-span of the preceding ones. -/
@[expose] noncomputable def kept : Finset (Fin r) := {i | Pi.single i 1 ∉ Submodule.span ℚ
  (Set.range fun p : Fin (2 ^ k) × Fin r => if p.2 < i then (q.thetaMat p.1).col p.2 else 0)}

/-- The basis `y_1, …, y_δ` of `M'_E` over `E`, taken from the `ℤ`-basis; `δ = r / N`. -/
@[expose] noncomputable def keptIdx (a : Fin (r / 2 ^ k)) : Fin r :=
  ((q.kept k).sort (· ≤ ·)).getD a (a.castLE (Nat.div_le_self _ _))

/-- The vectors `θ_j y_a` for this basis. -/
@[expose] noncomputable def coordMat : CoordMat r (r / 2 ^ k) k := of fun i p => q.thetaMat p.2 i (q.keptIdx k p.1)

end ZGiven

namespace CoordMat

variable {r δ k : ℕ} (C : CoordMat r δ k)

/-- The coordinates over `E`, in the basis `(y_a)`, of a vector of `ℚ^r`. -/
@[expose] noncomputable def toE (w : Fin r → ℚ) : Fin δ → EN k := fun a => ofCoord fun j => (pinv C *ᵥ w) (a, j)

/-- From the coordinates over `E` to `ℚ^r`. -/
@[expose] noncomputable def fromE : (Fin δ → EN k) →ₗ[ℚ] Fin r → ℚ where
  toFun x := C *ᵥ flat x
  map_add' x y := by
    rw [← mulVec_add]
    congr 1
    ext
    simp [flat, coord]
  map_smul' c x := by
    rw [← mulVec_smul]
    congr 1
    ext
    simp [flat, coord]

/-- The lattice `ℤ^r` in these coordinates. -/
@[expose] noncomputable def mod : Submodule (ON k) (Fin δ → EN k) :=
  Submodule.span _ (Set.range fun i => C.toE (Pi.single i 1))

/-- `h'(x, y) = ∑_j tr h'(θ_j x, y) θ_j / tr(θ_j²)` on the basis `(y_a)`; `G` is the Gram matrix of `tr ∘ h'`. -/
@[expose] noncomputable def gram (G : Matrix (Fin r) (Fin r) ℚ) : Matrix (Fin δ) (Fin δ) (EN k) :=
  of fun a b => ofCoord fun j => (Cᵀ * G * C) (a, j) (b, 0) / thetaSq j

/-- The sublattice `U ∩ S` in the coordinates of the `ℤ`-basis; the columns of `B` are the vectors of the pseudo-basis
of `U` in the basis `(y_a)`. -/
@[expose] noncomputable def under (U : LatData (EN k) (Fin δ)) (B : Matrix (Fin δ) (Fin δ) (EN k))
    (S : Submodule (EN k) (Fin δ → EN k)) : Submodule ℤ (Fin r → ℤ) :=
  (((U.lat.intersection S).restrictScalars ℤ).map
    (C.fromE.toAddMonoidHom.comp B.mulVecLin.toAddMonoidHom).toIntLinearMap).comap ratV

end CoordMat

namespace Given

variable {r : ℕ} (q : Given r) (n : ℕ)

/-- The rank over `𝓞_N`. -/
abbrev overRank (r n : ℕ) : ℕ := r / 2 ^ halfLog n

/-- A module lattice is given by `G` and `θ_1 = ζ + ζ⁻¹`; for `n = 1`, `θ_1 = 0`. -/
@[expose] noncomputable def toZ : ZGiven r := ⟨q.G, if 2 ≤ n then q.Z + q.Z⁻¹ else 0⟩

end Given

end

/-! ## The sublattices U_S (Definition 24.2) -/

section

open NumberField Module
open scoped nonZeroDivisors

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι : Type} [Fintype ι] (p : Ideal (𝓞 E))

namespace HermitianLattice

variable (U : HermitianLattice E ι 𝕜)

/-- The space `U/𝔭U`. -/
abbrev Residue : Type := QL.Residue p U.carrierModule

/-- Definition 24.2: the lattice `U_S`. -/
@[expose]
def modif (S : Submodule (𝓞 E ⧸ p) (U.Residue p)) : HermitianLattice E ι 𝕜 :=
  U.sublattice (Residue.preimage p U.carrierModule S) Residue.preimage_le

end HermitianLattice

end

/-! ## How saturated submodules are written (Definition C.2) -/

section

open NumberField Module Matrix

namespace LatData

variable {E ι : Type} [Field E] [NumberField E] [QCoord E] [Fintype ι] [DecidableEq ι] [Enumeration ι] (U : LatData E ι)

/-- The pairs of an index `i` and an index of the given basis of `𝔞_i`. -/
abbrev ZIdx : Type := Σ i, Fin (zrk (U.ideal i : Submodule (𝓞 E) E))

/-- Definition C.2, lattices: the `ℤ`-basis of `M` that the pseudo-basis and the bases of the `𝔞_i` define. -/
@[expose] noncomputable def zBasis (p : Fin (Enumeration.card U.ZIdx)) : ι → E :=
  Pi.single (Enumeration.equiv U.ZIdx p).1 (idealBasis _ (Enumeration.equiv U.ZIdx p).2)

variable {U} (W : U.lat.Saturated)

/-- The coordinates of the vectors of `W` in the `ℤ`-basis of `M`. -/
@[expose]
noncomputable def relSub : Submodule ℤ (Fin (Enumeration.card U.ZIdx) → ℤ) :=
  (W.1.restrictScalars ℤ).comap (latticePoint U.zBasis)

/-- Definition C.2, submodules: the HNF basis of `W` with respect to the `ℤ`-basis of `M`. -/
@[expose] noncomputable def relHNF : Matrix (Fin (finrank ℤ (relSub W))) (Fin (Enumeration.card U.ZIdx)) ℤ :=
  hnfOf (relSub W)

/-- The vectors of the HNF basis. -/
@[expose] noncomputable def relVec (j : Fin (finrank ℤ (relSub W))) : ι → E := latticePoint U.zBasis (relHNF W j)

/-- Definition C.2, submodules: the vectors of the HNF basis that do not lie in the span over `E` of the preceding ones
(`mem_indepRows_fin`). -/
@[expose] noncomputable def relBasis (j : indepRows E (relVec W)) : ι → E := relVec W j

variable (U) in
/-- The basis of `S` that is read off the HNF basis of `U ∩ S`, as a list (Definition C.2; Construction 24.6 (c)). -/
@[expose]
noncomputable def basisOf (S : Submodule E (ι → E)) : List (ι → E) :=
  Enumeration.list.map (relBasis (U.lat.saturatedCut S))

variable (U) in
/-- Definition C.2: how an algorithm returns the saturated submodule `U ∩ S`. -/
@[expose] noncomputable def written (S : Submodule E (ι → E)) : List (List ℤ) :=
  List.ofFn fun j => List.ofFn (relHNF (U.lat.saturatedCut S) j)

variable (U) in
/-- The vectors whose coordinates in the `ℤ`-basis of `M` are the rows of `H`. -/
@[expose] noncomputable def rows (H : List (List ℤ)) : List (ι → E) :=
  H.map fun r => latticePoint U.zBasis fun j => r.getD j 0

variable (U) in
/-- The space that they span: how a returned submodule is read. -/
@[expose] noncomputable def read (H : List (List ℤ)) : Submodule E (ι → E) := .span E {x | x ∈ U.rows H}

/-- The saturated submodules `U ∩ S` as the algorithms hand them on: the value is the span `S`, the string is the HNF
basis (Definition C.2). -/
@[expose] def Sub {E ι : Type} [Field E] (_ : LatData E ι) : Type := Submodule E (ι → E)

noncomputable instance : Enc U.Sub := ⟨fun S => enc (U.written S)⟩

/-- The saturated submodule with the span `S`. -/
abbrev hold {E ι : Type} [Field E] (U : LatData E ι) (S : Submodule E (ι → E)) : U.Sub := S

/-- The span of a saturated submodule. -/
@[expose] def Sub.span {E ι : Type} [Field E] {U : LatData E ι} (S : U.Sub) : Submodule E (ι → E) := S

end LatData

end

end QL
