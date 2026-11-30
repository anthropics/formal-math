/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Reduce
public import QLStatement.Base.Number.Separating
public import QLStatement.P01.Text.One.Loop

/-! TRUSTED; no machine here. The algorithms of Section 30 of paper 1: Proposition 30.1, Lemma 30.2, Algorithm 30.3,
Theorem 26.3, Propositions 30.5 and 30.6. A mark begins with the number of the statement; the rest numbers the lines of
the text, not the steps of the printed proof. -/

public section

namespace QL.NumberFields

open Matrix Alg Sampler Module NumberField

/-! ## The algorithms that Section 30 executes -/

/-- The input of Proposition 30.1. -/
structure ShapeQuery where
  /-- the rank -/
  m : ℕ
  /-- the Gram matrix of `b` -/
  G : Matrix (Fin m) (Fin m) ℤ
  /-- the full-rank set in `Λ♯` -/
  X : Matrix (Fin m) (Fin m) ℤ
  /-- the Gram matrix of `⟨·,·⟩` -/
  H : Matrix (Fin m) (Fin m) ℚ
  /-- `s²` -/
  sSq : ℚ
  ε : ℚ

instance : Enc ShapeQuery := ⟨fun q => enc (UnaryNumber.mk q.m, q.G, q.X, q.H, q.sSq, q.ε)⟩

/-- The algorithm of Proposition 30.1 as an oracle; `none` is "failure". -/
@[expose, reducible] def shapeSig : Interface := ⟨ShapeQuery, fun q => Option (Matrix (Fin q.m) (Fin q.m) ℤ)⟩

/-- The algorithm of Proposition 30.1: `m` blocks of `3 ⌈lg(m/ε)⌉` samples. -/
@[expose] noncomputable def ShapeQuery.alg (q : ShapeQuery) : Alg drawSig (shapeSig.Answer q) := do
  let length ← Alg.step [30, 1, 1] (UnaryNumber.mk (blockLen q.m q.ε))
  gather [30, 1] q.G q.X q.H q.sSq length.n

/-- The algorithm of Proposition 7.5 with `ε = 1/2`, as an oracle. -/
@[expose, reducible]
def dualSig : Interface := ⟨Σ m, Matrix (Fin m) (Fin m) ℤ, fun q => Option (Matrix (Fin q.1) (Fin q.1) ℤ)⟩

/-- The algorithms of Propositions 7.5, 7.3 and 30.1. -/
abbrev Part1 : Interface := dualSig ⊞ (drawSig ⊞ shapeSig)

@[instance_reducible] instance : InterfaceCode dualSig :=
  ⟨fun q => enc (UnaryNumber.mk q.1, q.2), fun q => inferInstanceAs (Enc (Option (Matrix (Fin q.1) (Fin q.1) ℤ)))⟩

@[instance_reducible] instance : InterfaceCode Part1 :=
  @instInterfaceCodeAdd dualSig _ _ (@instInterfaceCodeAdd drawSig shapeSig _ _)

/-- An execution of the circuit of Proposition 7.3. -/
abbrev Part1.draw (q : Draw) : Part1.Query := .inr (.inl q)

/-- An execution of the algorithm of Proposition 30.1. -/
abbrev Part1.shape (q : ShapeQuery) : Part1.Query := .inr (.inr q)

/-- The algorithms that answer these calls; `even` chooses the variant of Proposition 7.5 in Section 38. -/
@[expose] noncomputable def Part1.texts (even : Bool) : ∀ q : Part1.Query, Alg drawSig (Part1.Answer q)
  | .inl q => tick.bind fun _ => dualBy even q.2 (1 / 2)
  | .inr (.inl q) => ask (S := drawSig) q
  | .inr (.inr q) => tick.bind fun _ => q.alg

/-- Execute the algorithm of Proposition 7.5 until its output is not "failure". -/
@[expose] def prepare {m : ℕ} (G : Matrix (Fin m) (Fin m) ℤ) : Alg Part1 (Matrix (Fin m) (Fin m) ℤ) :=
  retry (ask (S := Part1) (.inl ⟨m, G⟩))

/-! ## Forms, lattices and ideals in a number field -/

variable {K : Type} [Field K] [NumberField K] {ι : Type} {m : ℕ} (C₂ : ℕ)

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

/-- The Gram matrix of `b_θ`. -/
@[expose] noncomputable def gram (θ : Conjugation K → K) (e : ι → K) : Matrix ι ι ℚ :=
  of fun i j => traceForm θ (e i) (e j)

/-- The same for a form that is integral on the family. -/
@[expose] noncomputable def intGram (θ : Conjugation K → K) (e : ι → K) : Matrix ι ι ℤ := (gram θ e).map Rat.num

/-- The Gram matrix of `(m/n) b_ω`, for a basis `e` of a subfield of degree `m`. -/
@[expose]
noncomputable def innGram (ω : Conjugation K → K) (e : Fin m → K) : Matrix (Fin m) (Fin m) ℚ := (m / n : ℚ) • gram ω e

/-- The basis dual to `e` for the trace form of a subfield of degree `m`. -/
@[expose] noncomputable def subDual (e : Fin m → K) : Fin m → K := (n / m : ℚ) • traceDualBasis e

/-- (Two-sided bound). -/
@[expose] def TwoSided (ω : Conjugation K → K) (T : ℚ) (θ : Conjugation K → K) : Prop :=
  ∀ x, 2 / 3 * T * traceForm ω x x ≤ traceForm θ x x ∧ traceForm θ x x ≤ 4 / 3 * T * traceForm ω x x

/-- The same on the Gram matrices `Ω` of `b_ω` and `Θ` of `b_θ`: two quadratic forms over `ℚ` are positive
semidefinite. -/
@[expose] def TwoSidedOn (Ω : Matrix (Fin m) (Fin m) ℚ) (T : ℚ) (Θ : Matrix (Fin m) (Fin m) ℚ) : Prop :=
  ∀ x, 0 ≤ quad (Θ - (2 / 3 * T) • Ω) x ∧ 0 ≤ quad ((4 / 3 * T) • Ω - Θ) x

/-- The ideals `I c(I)`. -/
@[expose] noncomputable def twists (I : FractionalIdealOf K) : Conjugation K → FractionalIdealOf K :=
  fun c => I * mapIdeal c.1 I

/-- Section 30.2: `j₁ = ⌊lg n⌋ + 2`. -/
@[expose] def jOne (d : ℕ) : ℕ := Nat.log 2 d + 2

/-! ## Lemma 30.2; `C₂` is the constant of Lemma 29.11, and `ω` is the family of Definition 29.9 -/

variable (K) in
/-- A lattice in `K` with the basis `e`, the Gram matrix `G` of an integral form on it and, once it is computed, a
full-rank set `X` in the dual lattice. -/
structure Piece : Type where
  m : ℕ
  e : Fin m → K
  G : Matrix (Fin m) (Fin m) ℤ
  X : Matrix (Fin m) (Fin m) ℤ

variable (K) in
/-- A call of the circuit of Proposition 7.3 for `Λ_c`, and the basis of `Λ_c^∨` that is dual to the basis of `Λ_c`. -/
structure DualCall : Type where
  draw : Draw
  dual : Fin draw.m → K

/-- The element `ι_c(y)` of the trace dual, from the integers `⟨y, e_i⟩_c`. -/
@[expose] def DualCall.elt (p : DualCall K) (y : Fin p.draw.m → ℤ) : K := ∑ i, (y i : ℚ) • p.dual i

variable (K) in
/-- A number `T` and elements `θ_c`. -/
abbrev Scaled : Type := ℚ × (Conjugation K → K)

variable (K) in
/-- The input of the algorithm of Lemma 30.2. -/
structure PosQuery : Type where
  P : Conjugation K → Piece K
  α : ℚ

variable (K) in
/-- The algorithm of Lemma 30.2 as an oracle. -/
@[expose, reducible] def posSig : Interface := ⟨PosQuery K, fun _ => Scaled K⟩

/-- Proof of Lemma 30.2, Step 1: `s² = (n + 15 j₁) α`. -/
@[expose] noncomputable def PosQuery.sSq (q : PosQuery K) : ℚ := (n + 15 * jOne n) * q.α

variable (K) in
/-- Proof of Lemma 30.2, Step 1: the power of two with `2⁶ C₂² (k + j₁) s² ≤ T² < 2⁸ C₂² (k + j₁) s²`. -/
@[expose] noncomputable def scaleOf (sSq : ℚ) : ℚ := 2 ^ Int.clog 4 (2 ^ 6 * C₂ ^ 2 * (k + jOne n) * sSq)

variable [Based K]

noncomputable scoped instance : Enc (Piece K) := ⟨fun p => enc (UnaryNumber.mk p.m, p.e, p.G, p.X)⟩

noncomputable scoped instance : Enc (DualCall K) := ⟨fun p => enc (p.draw, p.dual)⟩

variable [Enumeration (Conjugation K)]

/-- The input is written with the field. -/
noncomputable scoped instance : Enc (PosQuery K) := ⟨fun q => enc ((1 : K), q.P, q.α)⟩

variable (ω : Conjugation K → K)

/-- The call for `c`: the form `2 b_c`, the set `(χ_i / 2)` (given by the same integers as `(χ_i)`), the inner product
`⟨·,·⟩_c`, the center with `⟨u_c, e_i⟩_c = T Tr_c(ω_c e_i)`, the width `s`, the error bound `1/(16k)`. -/
@[expose] noncomputable def Piece.draw (p : Piece K) (c : Conjugation K) (sSq T : ℚ) : Draw :=
  ⟨p.m, 2 • p.G, innGram ω p.e, p.X, fun i => T * (p.m / n * Algebra.trace ℚ K (ω c * p.e i)), sSq, 1 / (16 * k)⟩

/-- For each `c` sample `y_c` and put `θ_c = ι_c(y_c)`. -/
@[expose] noncomputable def sampleForms (P : Conjugation K → DualCall K) : Alg Part1 (Conjugation K → K) :=
  tab fun c => do
    let y ← ask (Part1.draw (P c).draw)
    .step [30, 2, 3] ((P c).elt y)

namespace PosQuery

variable (q : PosQuery K)

/-- For each `c` compute a full-rank set in the dual lattice of `Λ_c`, and the data that all samples `y_c` share. -/
@[expose] noncomputable def ready (sSq T : ℚ) : Alg Part1 (Conjugation K → DualCall K) :=
  tab fun c => do
    let X ← prepare (q.P c).G
    .step [30, 2, 2] ⟨Piece.draw ω { q.P c with X } c sSq T, subDual (q.P c).e⟩

open Classical in
/-- The algorithm of Lemma 30.2. -/
@[expose] noncomputable def positive : Alg Part1 (Scaled K) := do
  let sSq ← .step [30, 2, 0] q.sSq
  let T ← .step [30, 2, 1] (scaleOf K C₂ sSq)
  let Ω ← .step [30, 2, 4, 0] (gram ω (basisQ K))
  let P ← q.ready ω sSq T
  retry do
    let θ ← sampleForms P
    let Θ ← .step [30, 2, 4, 1] (gram θ (basisQ K))
    let holds ← .step [30, 2, 4, 2] (decide (TwoSidedOn Ω T Θ))
    return if holds then some (T, θ) else none

end PosQuery

/-! ## Algorithm 30.3 -/

/-- The largest of the numbers `α_c`. -/
@[expose] def maxOf [Enumeration ι] (α : ι → ℚ) : ℚ := (Enumeration.list.map α).foldl max 0

variable (K) in
/-- Algorithm 30.3 for the integer `j`, as an oracle. An ideal `𝔳` is written as `q⁻¹` times the basis of `q 𝔳` in
Hermite normal form, where `q ≥ 1` is the least integer with `q 𝔳 ⊆ 𝓞_K` (`zBasis`). -/
@[expose, reducible] def formSig (_j : ℕ) : Interface := ⟨Conjugation K → FractionalIdealOf K, fun _ => Scaled K⟩

/-- The basis of `Λ_c = 𝔳_c ∩ K^c`. -/
@[expose] noncomputable def cutBasis (𝔳 : Conjugation K → FractionalIdealOf K) (c : Conjugation K) :
    Fin (finrank ℤ (c.cut (𝔳 c))) → K :=
  zBasis (c.cut (𝔳 c))

/-- Item 2, from the lattices `Λ_c` with the forms `b_c`, and the numbers `α_c`. -/
@[expose] noncomputable def itemTwo (x : Conjugation K → Piece K × ℚ) : Alg (posSig K) (Scaled K) := do
  let q ← .step [30, 3, 2, 1] (⟨fun c => (x c).1, maxOf fun c => (x c).2⟩ : PosQuery K)
  let r : Scaled K ← ask (S := posSig K) q
  .step [30, 3, 2, 2] r

/-- Item 1 for `j = 0` and one `c`. The algorithm of [LLL82] is run on the basis of `Λ_c^*` that is dual to `e`, with
the Gram matrix `H`; it gives `w_i` by the integers `⟨w_i, e_j⟩_c`. Then `b_c(x, y) = ∑ᵢ ⟨w_i, x⟩_c ⟨w_i, y⟩_c` and
`α_c = ∑ᵢ ⟨w_i, w_i⟩_c`. -/
@[expose] noncomputable def baseItem (𝔳 : Conjugation K → FractionalIdealOf K) (c : Conjugation K) :
    Alg (posSig K) (Piece K × ℚ) := do
  let e ← .step [30, 3, 1, 1] (cutBasis 𝔳 c)
  let H ← .step [30, 3, 1, 2] (innGram ω e)⁻¹
  let w ← lllText H
  let G ← .step [30, 3, 1, 3] (wᵀ * w)
  let α ← .step [30, 3, 1, 4] (∑ i, quad H (ratV (w i)))
  return (⟨_, e, G, 0⟩, α)

/-- Item 1 for `j + 1` and one `c`, with its recursive call: `b_c` is the restriction of `b_θ'`, and `α_c = 4/3 T'`. -/
@[expose] noncomputable def stepItem (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K) (c : Conjugation K) :
    Alg (posSig K ⊞ formSig K j) (Piece K × ℚ) := do
  let e ← .step [30, 3, 1, 1] (cutBasis 𝔳 c)
  let r : Scaled K ← ask (S := posSig K ⊞ formSig K j) (.inr (twists (𝔳 c)))
  let G ← .step [30, 3, 1, 5] (intGram r.2 e)
  let α ← .step [30, 3, 1, 6] (4 / 3 * r.1)
  return (⟨_, e, G, 0⟩, α)

/-- Algorithm 30.3 for `j + 1`, with its recursive calls. -/
@[expose] noncomputable def formStep (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K) :
    Alg (posSig K ⊞ formSig K j) (Scaled K) := do
  let _ ← .step [30, 3, 0] (j + 1, 𝔳)
  let x ← tab (stepItem j 𝔳)
  (itemTwo x).inl

/-- Algorithm 30.3. -/
@[expose] noncomputable def formAlg : ℕ → (Conjugation K → FractionalIdealOf K) → Alg (posSig K) (Scaled K)
  | 0 => fun 𝔳 => do
    let _ ← .step [30, 3, 0] (0, 𝔳)
    let x ← tab (baseItem ω 𝔳)
    itemTwo x
  | j + 1 => fun 𝔳 => (formStep j 𝔳).answer (formAlg j)

/-- The same, with the algorithm of Lemma 30.2 in item 2. -/
@[expose] noncomputable def formBy (j : ℕ) (𝔳 : Conjugation K → FractionalIdealOf K) : Alg Part1 (Scaled K) :=
  (formAlg ω j 𝔳).subst fun q : PosQuery K => tick.bind fun _ => q.positive C₂ ω

/-! ## Theorem 26.3, Propositions 30.5 and 30.6 -/

/-- `(T, θ)` in the proof of Theorem 26.3(a). -/
@[expose] noncomputable def scaled (𝔪 : FractionalIdealOf K) : Alg Part1 (Scaled K) :=
  formBy C₂ ω (jOne n - 1) (twists 𝔪)

variable (K) in
/-- For an ideal `I` of a subfield of degree `m`: `T` and `θ`, the basis `e` of `I^∨`, the Gram matrix `G` of `b_θ` on
it, and the set `(χ_i)`. -/
structure DualPiece (m : ℕ) : Type where
  T : ℚ
  θ : Conjugation K → K
  e : Fin m → K
  G : Matrix (Fin m) (Fin m) ℤ
  X : Matrix (Fin m) (Fin m) ℤ

noncomputable scoped instance : Enc (DualPiece K m) := ⟨fun p => enc (p.T, p.θ, p.e, p.G, p.X)⟩

/-- These data for the ideal `I` with the basis `b`; `𝔪 = I^∨ 𝓞_K`, which is `I^∨` if the subfield is `K`. -/
@[expose] noncomputable def dualPiece (b : Fin m → K) : Alg Part1 (DualPiece K m) := do
  let e ← .step [30, 5, 1, 1] (subDual b)
  let 𝔪 ← .step [30, 5, 1, 2] (spanIdeal e)
  let r ← scaled C₂ ω 𝔪
  let G ← .step [30, 5, 1, 3] (intGram r.2 e)
  let X ← prepare G
  .step [30, 5, 1, 4] ⟨r.1, r.2, e, G, X⟩

variable [∀ d, (Roots.task d).Method]

/-- The algorithm of Theorem 26.3 (a). -/
@[expose] noncomputable def integralForm (𝔪 : FractionalIdealOf K) : Alg Part1 ((Conjugation K → K) × ℚ) := do
  let ω ← approxText K (1 / (8 * k))
  let r ← scaled C₂ ω 𝔪
  .step [26, 3, 0] (r.2, 3 / 2 * r.1)

/-- The algorithm of Theorem 26.3 (b) for `m = n`, where the factors `n / m` are `1` and `b_F = b_ω`; for the ideal with
the basis `b` of a subfield of degree `m` it is that of Proposition 30.5, whose proof repeats these steps. Proposition
30.1 is applied to the form `2 b_θ`, the set `(χ_i / 2)` (given by the same integers as `(χ_i)`), the inner product
`b_F`, `s² = (8/3) T (n / n_F) s_(n_F)²` and `ε = 1/2`. The vectors `y_i = ι(y'_i)` are returned in the basis `b`: their
coordinates are the integers that represent the `y'_i`. -/
@[expose] noncomputable def shortVectors (b : Fin m → K) : Alg Part1 (Matrix (Fin m) (Fin m) ℤ) := do
  let ω ← approxText K (1 / (8 * k))
  let p ← dualPiece C₂ ω b
  let G ← .step [30, 5, 2, 1] (2 • p.G)
  let H ← .step [30, 5, 2, 2] (innGram ω p.e)
  let sSq ← .step [30, 5, 2, 3] (8 / 3 * p.T * (n / m) * widthSq m : ℚ)
  let Y ← retry (ask (Part1.shape ⟨m, G, p.X, H, sSq, 1 / 2⟩))
  .step [30, 5, 3] Y

variable (K) in
/-- The auxiliary data: `T` and `θ`, the set `(χ_i)`, the family `ω̃`. -/
abbrev Aux : Type := Scaled K × Matrix (Fin n) (Fin n) ℤ × (Conjugation K → K)

/-- The algorithm `𝓘₀` of Proposition 30.6. -/
@[expose] noncomputable def idealAux (b : Fin n → K) (ε : ℚ) : Alg Part1 (Aux K) := do
  let ω ← approxText K (1 / (8 * k))
  let p ← dualPiece C₂ ω b
  let ω' ← approxText K (ε / (16 * k * n))
  .step [30, 6, 1] ((p.T, p.θ), p.X, ω')

/-- The algorithm `𝓘₁`: Proposition 7.3 is applied to the form `2 b_θ` on `𝔪 = I^∨`, which has the basis `e`, the set
`(χ_i / 2)`, the inner product `b_ω̃`, the center `ι̃⁻¹(u)`, the width `s` and `ε`. The element `z = ι̃(y)` is returned
in the basis `b`: its coordinates are the integers that represent `y`. -/
@[expose]
noncomputable def idealSample (b : Fin n → K) (ε : ℚ) (u : K) (sSq : ℚ) (x : Aux K) : Alg Part1 (Fin n → ℤ) := do
  let e ← .step [30, 6, 2, 0] (subDual b)
  let G ← .step [30, 6, 2, 1] (2 • intGram x.1.2 e)
  let H ← .step [30, 6, 2, 2] (innGram x.2.2 e)
  let c ← .step [30, 6, 2, 3] fun i => Algebra.trace ℚ K (u * e i)
  let y ← ask (Part1.draw ⟨n, G, H, x.2.1, c, sSq, ε⟩)
  .step [30, 6, 3] y

end QL.NumberFields
