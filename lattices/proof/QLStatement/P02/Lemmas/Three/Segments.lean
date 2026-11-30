/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Chance
public import QLStatement.P02.Lemmas.Three.Overlattice
public import QLStatement.P02.Text.Three.Decoder

/-! TRUSTED; no machine here. Paper 2, Sections 20.4 and 21: the notions that Lemmas 21.3, 21.5, 21.8 and Propositions
20.9, 21.10, 21.12 read. The space `ℝ^n ⊕ ℝ` is `ℝ^(n+1)`, whose last basis vector is `ê`; maps are written as
matrices. -/

public section

namespace QL.P02

open Euclid Real MeasureTheory Matrix

variable {n k k' m q p : ℕ} {X : Submodule ℤ (Vec (Fin n))}

/-! ## Parameter triples and experiments -/

/-- Square real matrices on `ℝ^n ⊕ ℝ`. -/
abbrev EMat (n : ℕ) : Type := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

/-- P02 Definition 20.8: a parameter triple `(σ, ū, χ)`. -/
structure Conf (n : ℕ) : Type where
  σ : ℝ
  u : Vec (Fin n)
  χ : ℝ

/-- The conditions on a parameter triple for the lattice `X`. -/
structure Conf.Valid (c : Conf n) (X : Submodule ℤ (Vec (Fin n))) : Prop where
  σ_pos : 0 < c.σ
  mem : c.u ∈ linearSpan X
  χ_pos : 0 < c.χ

/-- P02 Definition 20.8: `c_ū`. -/
@[expose] noncomputable def cOf (u : Vec (Fin n)) : ℝ := √(1 + ‖u‖ ^ 2)

/-- P02 Definition 20.8: the noise rate. -/
@[expose] noncomputable def Conf.rate (c : Conf n) : ℝ := c.χ * cOf c.u

/-- P02 Definition 20.8: the offset. -/
@[expose] noncomputable def Conf.offset (c : Conf n) : Vec (Fin n) := (c.χ / c.σ) • c.u

/-- The point `(z/σ, e/χ)`. -/
@[expose] noncomputable def Conf.point (c : Conf n) (z : Vec (Fin n)) (e : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (fun j => z j / c.σ) (e / c.χ)

section
variable (χ₀ h : ℝ) (O : Over X k q)

/-- The distribution of `(z, e)` for `z ∼ D_(Y, σ)` and `e ∼ ν_χ`. -/
@[expose] noncomputable def ptLaw (σ χ : ℝ) : Measure (O.Y × ℝ) :=
  (latticeGaussian O.Y σ 0).toMeasure.prod (gaussianMeasure ℝ χ)

/-- P02 Definition 20.8: the distribution of the points of an experiment. -/
@[expose] noncomputable def expLaw (m : ℕ) (c : Conf n) : Measure ((Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) :=
  (Measure.pi fun _ => ptLaw O c.σ c.χ).prod (Measure.pi fun _ => ptLaw O c.σ c.χ)

/-- P02 Definition 20.8: the score matrix `Ξ`. -/
@[expose] noncomputable def score (c : Conf n) (x : (Fin m → O.Y × ℝ) × (Fin m → O.Y × ℝ)) : EMat n :=
  scoreOf (2 * π) (fun i => c.point (x.1 i).1 (x.1 i).2) fun i => c.point (x.2 i).1 (x.2 i).2

variable [NeZero q] (T : Test k m q p)

/-- The conditional probability of acceptance, given the `(zᵢ, eᵢ)`, at the offset `u`. -/
@[expose] noncomputable def accept (u : Vec (Fin n)) (x : Fin m → O.Y × ℝ) : ℝ :=
  (1 + accR T fun i => O.pair u (x i).1 (x i).2) / 2

/-- P02 Definition 20.8: `F(𝔠)`, the probability of acceptance. -/
@[expose] noncomputable def accProb (c : Conf n) : ℝ := ∫ x, accept O T c.offset x.1 ∂expLaw O m c

/-- The distribution of a score matrix of an accepting experiment. -/
@[expose] noncomputable def accLaw (c : Conf n) : Measure (EMat n) :=
  (((ENNReal.ofReal (accProb O T c))⁻¹ • expLaw O m c).withDensity fun x => .ofReal (accept O T c.offset x.1)).map
    (score O c)

/-- P02 Definition 20.8: `Γ(𝔠) = E[Ξ | acceptance]`. -/
@[expose] noncomputable def gam (c : Conf n) : EMat n := of fun i j => ∫ Ξ, Ξ i j ∂accLaw O T c

/-- For a uniform `t ∈ [0, h]`, the score matrices of `c` accepting experiments at `𝔠 t` that are independent given
`t`. -/
@[expose] noncomputable def copyLaw (c : ℕ) (𝔠 : ℝ → Conf n) : Measure (Fin c → EMat n) :=
  (unifSeg h).bind fun t => Measure.pi fun _ => accLaw O T (𝔠 t)

/-! ## Segments -/

variable (σ₀ : ℝ) (u : Vec (Fin n))

/-- P02 Definition 21.2: the triple `𝔠_μ` of the segment `(σ₀, ū)`. -/
@[expose] noncomputable def segConf (μ : ℝ) : Conf n := ⟨exp μ * σ₀, u, exp μ * χ₀⟩

/-- P02 Definition 21.2: `𝔔`. -/
@[expose] noncomputable def segQ : EMat n :=
  of fun i j => 1 / h * ∫ μ in (0 : ℝ)..h, (gam O T (segConf χ₀ σ₀ u μ)).trace * gam O T (segConf χ₀ σ₀ u μ) i j

/-- P02 Definition 21.2: a segment for the lattice `X`. -/
structure IsSeg (X : Submodule ℤ (Vec (Fin n))) (σ₀ : ℝ) (u : Vec (Fin n)) : Prop where
  pos : 0 < σ₀
  mem : u ∈ linearSpan X
  le : ‖u‖ ≤ 1

/-- The components `y_z` of a vector `y` of `ℝ^n ⊕ ℝ`. -/
@[expose] def zPart (y : Fin (n + 1) → ℝ) : Vec (Fin n) := WithLp.toLp 2 fun i => y i.castSucc

/-- P02 Definition 21.2: the segment is decodable. -/
@[expose] def Decodable (δ : ℝ) : Prop :=
  let y := (segQ χ₀ h O T σ₀ u).col (.last n)
  0.4 * theta0 δ h ≤ y (.last n) ∧ ‖zPart y - y (.last n) • u‖ ≤ 1 / 8 * y (.last n)

end

/-! ## Convention 21.1, samplers and decoders -/

/-- The distribution of the answer. -/
@[expose] noncomputable def Test.law {k m q p : ℕ} (T : Test k m q p) :
    ∀ y : (testSig k m q p).Query, PMF ((testSig k m q p).Answer y) :=
  fun y => (T y).map (· == some true)

/-- The exact numbers of Section 21. -/
@[expose] noncomputable def Arith.exact (n m : ℕ) (α δ : ℝ) : Arith ℝ where
  χ₀ := α / √2
  h := lenH m δ α
  τ := 2 * π
  s ϱ := α / (√(2 * n) * ϱ)
  start t := √(2 / (1 + t))
  top := exp (lenH m δ α)
  path := log
  batches p := ⌈32 * log (1 / p)⌉₊
  size v e := ⌈5 * v / e ^ 2⌉₊
  tries N := Nat.clog 2 (32 * N)

variable {K : Type} [Field K] [LinearOrder K] [Emb K]

/-- P02 Convention 21.1: the given numbers and the lattices. -/
structure Setup.Ok {X : Submodule ℤ (Vec (Fin n))} (O : Over X k q) (P : Setup K n O.k' q) (m : ℕ) (ε : ℝ) : Prop where
  m_pos : 1 ≤ m
  n_ge : 16 ≤ n
  α_pos : 0 < P.α
  α_lt : P.α < 1
  δ_pos : 0 < P.δ
  δ_le : P.δ ≤ 1
  ε_pos : 0 < ε
  ε_le : ε ≤ epsMax n m (re P.δ) (re P.α)
  ne : P.B ≠ []
  indep : Indep P.B
  lat_eq : latL P.B = X
  lab : ∀ z (h : toSpace z ∈ O.Y), P.lab z = O.lab ⟨_, h⟩

/-- P02 Definition 21.4: the median of means of `a` batches of `N` vectors. -/
@[expose] noncomputable def medianOfMeans {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ℝ) {a N : ℕ}
    (x : Fin a → Fin N → E) : E :=
  median (fun y z => dist y z ≤ 2 * e) (List.ofFn fun i => (N : ℝ)⁻¹ • ∑ j, x i j)

/-- P02 Definition 21.6: accurate for `N` vectors, for the widths in `I`. -/
@[expose] def Accurate (Y : Submodule ℤ (Vec (Fin n))) (law : K → PMF (QVec n)) (I : Set ℝ) (N : ℕ) : Prop :=
  ∀ σ : Fin N → K, (∀ i, re (σ i) ∈ I) →
    (PMF.pi fun i => (law (σ i)).map toSpace).totalVariation (PMF.pi fun i => cosetLaw Y (re (σ i)) 0) ≤ 1 / 16

/-- The factors `e^(μ₀) = √2 / c_ū` and `e^h` of step 2 of Algorithm 21.11, exact or rounded. -/
@[expose] def Setup.factor {k' : ℕ} (P : Setup K n k' q) (u : Fin n → K) (b : Bool) : K :=
  bif b then P.A.top else P.A.start (u ⬝ᵥ u)

/-- The sampler is accurate for the medians of means of NearOrthogonal, for the widths in `I`. -/
structure Setup.AccDir {k' : ℕ} (P : Setup K n k' q) (m : ℕ) (Y : Submodule ℤ (Vec (Fin n))) (law : K → PMF (QVec n))
    (I : Set ℝ) (σ₀ : K) (u : Fin n → K) (σ' : K) : Prop where
  ray : Accurate Y law I (P.A.vecs m (P.A.size (K0 m n ^ 2 : K) (P.θ₀ / (24000 * n ^ 2))) 2)
  path : ∀ b, 1 < σ' / (P.factor u b * σ₀) →
    Accurate Y law I (P.A.pathCount n m P.δ (P.A.path (σ' / (P.factor u b * σ₀))))

/-- `(σ₀, ū)` is a segment that is not decodable. -/
@[expose] def Setup.Stuck [NeZero q] {O : Over X k q} (P : Setup K n O.k' q) (T : Test k m q p)
    (x : K × (Fin n → K)) : Prop :=
  IsSeg X (re x.1) (vecK x.2) ∧ ¬Decodable (re P.χ₀) (re P.h) O T (re x.1) (vecK x.2) (re P.δ)

variable [FloorRing K]

/-- The sampler is accurate for the medians of means of `Dec_ω`. -/
@[expose] def Setup.AccDec {k' : ℕ} (P : Setup K n k' q) (m : ℕ) (Y : Submodule ℤ (Vec (Fin n)))
    (law : K → PMF (QVec n)) (ϱ : K) : Prop :=
  Accurate Y law (.Icc (re ϱ) (4 ^ P.stages ϱ * exp (re P.h) * re ϱ))
    (P.A.vecs m (P.A.size (K0 m n ^ 2 : K) (P.θ₀ / 240)) 2)

omit [Emb K] in
/-- The distribution of the output of `Dec_ω` on the coset `c`, over the runs of `T` (it exists: `decoderLaw`). -/
@[expose] noncomputable def Setup.decLaw [Enc K] (P : Setup K n k' q) (T : Test k m q p) (l : ℕ) (ϱ : K)
    (ω : Omega K n k m q) (c : Coset P.B.length l) : PMF (Coefficients P.B.length) :=
  @Classical.epsilon _ ⟨.pure 0⟩ (((P.decode p l ϱ ω c).bind fun r => .pure r.1).Distributed (.fresh T.law))

/-- The failure probability of `Dec_ω` at width `s(ϱ)` (Definition 19.3). -/
@[expose] noncomputable def Setup.failure [Enc K] (P : Setup K n k' q) (T : Test k m q p) (l : ℕ) (ϱ : K)
    (ω : Omega K n k m q) : ℝ :=
  1 - decodingProbability (fam P.B) l (re (P.s ϱ)) (P.decLaw T l ϱ ω)

/-- P02 Convention 21.1, the numbers; `χ₀` and `h` up to a rounding error `η` (Appendix B.2). -/
structure Conv (n m : ℕ) (α δ ε η χ₀ h : ℝ) : Prop where
  m_pos : 1 ≤ m
  n_ge : 16 ≤ n
  α_pos : 0 < α
  α_lt : α < 1
  δ_pos : 0 < δ
  δ_le : δ ≤ 1
  ε_pos : 0 < ε
  ε_le : ε ≤ epsMax n m δ α
  η_nonneg : 0 ≤ η
  η_le : η ≤ ε
  χ_le : χ₀ ≤ α / √2
  le_χ : α / √2 ≤ (1 + η) * χ₀
  le_h : lenH m δ α - η ≤ h
  h_le : h ≤ lenH m δ α + η

end QL.P02
