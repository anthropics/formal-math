/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Hermitian
public import PaperDetails.P01.Integral
public import PaperDetails.Common.NumberFieldLattices
public import PaperDetails.P01.Procedures
public import PaperDetails.P01.TensorProducts

/-! # Paper 1, Part 3: the improvement procedure (Constructions 22.10 and 22.16)

Vectors of `V_ν` are given by their coordinates `x_Q`, forms and functionals by their matrices in the dual basis
(Definition C.7). In place of the algorithm in the proof of Proposition 22.6, the improvement step takes any value with
the printed properties, after any calls of the sampling oracle. -/

@[expose] public section

namespace QL.P01

open Crypto Matrix Real NumberField Module Procedure

variable {N δ : ℕ} {E : Type} [Field E] [NumberField E] (θ : Basis (Fin N) ℚ E)

/-! ### Forms on the lattices `L_ν` -/

/-- A triple `(φ, G, s)` on `L_ν`. -/
abbrev Triple (E : Type) (ν : Fin δ → ℕ) : Type := MForm E (SemistandardTableau ν)

/-- How a triple is written. -/
noncomputable def writeForm {ν : Fin δ → ℕ} (c : Triple E ν) : WrittenTriple N ν :=
  (c.φ.map θ.equivFun, c.G.map θ.equivFun, c.s)

/-- The triple that is written. -/
noncomputable def readForm {ν : Fin δ → ℕ} (f : WrittenTriple N ν) : Triple E ν :=
  ⟨f.1.map θ.equivFun.symm, f.2.1.map θ.equivFun.symm, f.2.2⟩

/-- The tensor `γ 𝗉_ν = ⨂_i (γ_1 ∧ … ∧ γ_(c_i))` for the columns `γ_a` of `γ`. -/
def flagVector {F : Type} [Field F] (ν : Fin δ → ℕ) (γ : Matrix (Fin δ) (Fin δ) F) : Tableau ν → F :=
  fun A => ∏ i, wedge (fun r => γ.col (Fin.castLE (IndexSubset.le (A i)) r)) (A i)

/-- The coordinates `x_Q` of a tensor. -/
def semistandard {F : Type} {ν : Fin δ → ℕ} (y : Tableau ν → F) : SemistandardTableau ν → F := fun Q => y Q.1

open Classical in
/-- `T` is the restriction of `⨂_i ∧^(c_i) H` to `V_ν`. -/
def IsRestriction (ν : Fin δ → ℕ) (H : Matrix (Fin δ) (Fin δ) E)
    (T : Matrix (SemistandardTableau ν) (SemistandardTableau ν) E) : Prop :=
  ∀ y ∈ flagSpan δ (columnLength ν) E, ∀ z ∈ flagSpan δ (columnLength ν) E,
    semistandard y ⬝ᵥ T *ᵥ semistandard z = y ⬝ᵥ tensorMatrix ν H *ᵥ z

/-- Definition C.7: `S` is the lattice `L_ν(U)`, and `T` is its metric, for the lattice `U` that `x` encodes. -/
def IsWeylEncoding (x : WrittenLattice N δ) (U : HermitianLattice E (Fin δ)) {ν : Fin δ → ℕ}
    (S : HermitianLattice E (SemistandardTableau ν)) (T : Matrix (SemistandardTableau ν) (SemistandardTableau ν) E) :
    Prop :=
  (∃ L, IsWeylModule ν U L ∧ ∀ z, z ∈ S.carrierModule ↔ ∃ y ∈ L.carrierModule, semistandard y = z) ∧
    IsRestriction ν (x.2.map θ.equivFun.symm) T ∧ S.metric.Over T

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lemma 17.4, the algorithm of the proof, for the metric `T` and the bound `s'`: `G + s T` is rounded to multiples of
the power of two `ε` with `s τ₀ / 8 < r N ε ≤ s τ₀ / 4`. -/
noncomputable def normalize (T : Matrix ι ι E) (c : MForm E ι) (s' : ℚ) : MForm E ι :=
  let ε : ℚ := 2 ^ Int.log 2 (c.s * eigenvalueBound θ T / (4 * (Fintype.card ι * N)))
  ⟨c.φ, (4 / 3 : E) • (c.G + (c.s : E) • T).map (roundCoordinates θ ε), s'⟩

/-- Definition 17.5: the normalization, for the least power of two `s' ≥ 4 s`. -/
noncomputable def normalization (T : Matrix ι ι E) (c : MForm E ι) : MForm E ι :=
  normalize θ T c (2 ^ Int.clog 2 (4 * c.s))

/-- Lemma 19.2 (a): the sampling instance `(4 tr ∘ φ, tr ∘ S, 0, 1/8)` on the family `e`. -/
noncomputable def instanceOn {D : ℕ} (e : Fin D → ι → E) (φ S : Matrix ι ι E) : SamplingInstance :=
  ⟨D, of fun i l => (4 * trGram φ e i l).num, trGram S e, 0, true⟩

end

open Classical in
/-- Definition 17.5: the triple is what the algorithm in the proof of Lemma 17.4 computes from a majorized form. -/
def IsNormalized (x : WrittenLattice N δ) (U : HermitianLattice E (Fin δ)) {ν : Fin δ → ℕ} (c : Triple E ν) : Prop :=
  ∃ T c₀, IsRestriction ν (x.2.map θ.equivFun.symm) T ∧ IsMajorized θ U (writeForm θ c₀) ∧ (∃ i : ℤ, c.s = 2 ^ i) ∧
    4 * c₀.s ≤ c.s ∧ c = normalize θ T c₀ c.s

/-! ### The improvement step and the improvement procedure -/

/-- The oracles, as procedures that answer queries. -/
structure Oracles (N : ℕ) where
  /-- the sampling oracle -/
  sample : ∀ I : SamplingInstance, Procedure (Fin I.rank → ℤ)
  /-- the rank-two oracle -/
  plane : PlaneQuery N → Procedure (PlaneAnswer N)

/-- Both oracles are called. -/
def Oracles.called (N : ℕ) : Oracles N where
  sample I := call (.inl I : SamplingInstance ⊕ PlaneQuery N)
  plane q := do mark (.plane q); call (.inr q : SamplingInstance ⊕ PlaneQuery N)

/-- «With a sampling oracle one computes» a `good` value. -/
abbrev Oracles.computes {α : Type} (𝒪 : Oracles N) (good : α → Prop) : Procedure α :=
  Procedure.computes 𝒪.sample (·.IsValid) good

/-- The input `(𝓞², 𝔤_(r,t))` and `e^(2ϰ)` of a rank-two oracle. -/
noncomputable def planeQuery (r : ℚ) (t : E) (e : ℚ) : PlaneQuery N :=
  ((fun _ => (1, 1), (RankTwo.gram r t).map θ.equivFun), e)

/-- The indices of the coordinates on `L_(m,g)`, `m = 2j`. -/
abbrev RowIndex (δ g j : ℕ) : Type := SemistandardTableau ((2 * j) • fundamentalWeight δ g)

variable (x : WrittenLattice N δ) (U : HermitianLattice E (Fin δ)) {g j : ℕ}

local notation "ν₀" => (2 * j) • fundamentalWeight δ g
local notation "Index" => RowIndex δ g j

/-- The inequality (17.3) for majorized forms on the `L_ν(α)`, where `y = e^(Ω_sum)`. -/
def AreSmallForms (w : EvenPartition δ g j → ℝ) (forms : ∀ α : EvenPartition δ g j, Triple E α.shape) (y : ℚ) : Prop :=
  (∀ α, IsMajorized θ U (writeForm θ (forms α))) ∧ ∑ α, w α * √(forms α).s ≤ y

/-- `R_α(y ⊗ y) = 0` for all `α ∈ 𝒫_j`; here `y'` is `y` as a tensor in `(∧^g)^(⊗ m)`. -/
def IsPure (y : Tableau ν₀ → E) : Prop :=
  ∃ (R : _) (y' : _ → E), AreSquareMaps R ∧ (∀ A B, (∀ i : Fin (2 * j), column A i = (B i).1) → y' B = y A) ∧
    ∀ α : SquareIndex δ g (2 * j), α ≠ .empty → Even α.size → (R α).map (↑) *ᵥ tensorOfTwo y' y' = 0

open Classical in
/-- Proposition 22.6 (a) to (c) on `S = L_(m,g)`, for `μ = λ^(1/2)`, `𝗄 = Θ¹²`, `I = Θ¹² μ`; the line in (c)
is `Σ ∩ E y`. -/
structure IsQuadric (S : HermitianLattice E Index) (Θ μ : ℚ) (q : Matrix Index Index E) (χ : Index → E)
    (G : Matrix Index Index E) : Prop where
  symm : q.IsSymm
  integral : S.HasIntegralValues q
  functional : χ ∈ dualModule S.carrierModule
  metric : TotPos (q + ((Θ : E) ^ 24)⁻¹ • vecMulVec χ χ)
  vanishes : ∀ y, IsFlagVector (columnLength ν₀) y → semistandard y ⬝ᵥ q *ᵥ semistandard y = 0
  upper : ∀ (v : Place E) p, IsUnitFlagVector ν₀ (U.metric.gram v) p →
    ‖(fun Q => (v (χ Q) : ℂ)) ⬝ᵥ semistandard p‖ ≤ 5 / 4 * (Θ ^ 12 * μ)
  lower : ∀ (v : Place E) (p : Tableau ν₀ → ℝ), IsUnitFlagVector ν₀ (U.metric.gram v) (fun A => p A) →
    3 / 4 * (Θ ^ 12 * μ) ≤ |atPlace v χ ⬝ᵥ semistandard p|
  trace : TotPos G ∧ ∀ v : Place E, ((G.map v)⁻¹ * (q + ((Θ : E) ^ 24)⁻¹ • vecMulVec χ χ).map v).trace ≤ 1 ∧
    ∀ p, IsUnitFlagVector ν₀ (U.metric.gram v) p → hermitianProduct (G.map v) (semistandard p) ≤ Θ * μ ^ 2
  lines : ∀ y ∈ flagSpan δ (columnLength ν₀) E, y ≠ 0 →
    0 < (Metric.ofE _ metric).degree (S.intersection (.span E {semistandard y})) → IsPure y

open Classical in
/-- The test `± ι₀(u) ≤ b T'` on `L_(j,g)`. The form `ι₀(u) = u ∘ R'_∅` of Convention 21.12 is the tensor `F` in the
span `V_m` of the `p ⊗ p`, `p = γ 𝗉_(j ω_g)`, that has the values of `u` there. -/
def IsSmallOnHalf (u : Index → E) (b : ℚ) : Prop :=
  let p := flagVector (F := E) (j • fundamentalWeight δ g)
  ∃ F : Matrix _ _ E, F.uncurry ∈ Submodule.span E (Set.range fun γ => tensorOfTwo (p γ) (p γ)) ∧
    (∀ γ, p γ ⬝ᵥ F *ᵥ p γ = u ⬝ᵥ semistandard (flagVector ν₀ γ)) ∧
    ∀ v : Place E, ∀ z ∈ flagSpan δ (columnLength (j • fundamentalWeight δ g)) ℝ,
      |z ⬝ᵥ F.map v *ᵥ z| ≤ b * z ⬝ᵥ tensorMatrix _ (U.metric.gram v) *ᵥ z

variable (𝒪 : Oracles N) (Θ a₀ : ℚ) (w : EvenPartition δ g j → ℝ) (forms : ∀ α : EvenPartition δ g j, Triple E α.shape)

section Step

variable (S : HermitianLattice E (RowIndex δ g j)) (T : Matrix (RowIndex δ g j) (RowIndex δ g j) E)
  (c : Triple E ((2 * j) • fundamentalWeight δ g)) (μ : ℚ) (q G : Matrix (RowIndex δ g j) (RowIndex δ g j) E)
  (χ u : RowIndex δ g j → E)

open Classical in
/-- Construction 22.10, the end of 2 (e), for the new space `J`; `Y = Σ ∩ J` is a line `𝔠 y₀` if `J = E y₀`. -/
noncomputable def afterLine (J : Submodule E (Index → E)) :
    Procedure (Submodule E (Index → E) ⊕ Triple E ν₀ ⊕ U.Saturated) :=
  let Y := S.intersection J
  if 2 ≤ finrank E J then pure (.inl J)
  else if log (c.s / Θ ^ 22) ≤ 2 * S.metric.degree Y ∧
      ∃ y₀ ∈ flagSpan δ (columnLength ν₀) E, y₀ ≠ 0 ∧ J = .span E {semistandard y₀} ∧ IsPure y₀ then do
    let W : U.Saturated ← any fun W => moduleRank W.1 = g ∧ ∀ z, z ∈ Y ↔
      ∃ y ∈ tensorSpanOfFamily fun i => exteriorPowerModule (columnLength ν₀ i) W.1, semistandard y = z
    return .inr (.inr W)
  else pure (.inl ⊤)

open Classical in
/-- Construction 22.10, the test in 2 (c) and the parts 2 (d), (e), for `ξ` and `ξ₀ = ξ°`. The triple in 2 (d) is that
of Proposition 22.8 (a). -/
noncomputable def afterAnswer (J : Submodule E (Index → E)) (ξ ξ₀ : Index → E) (query : PlaneQuery N)
    (answer : PlaneAnswer N) : Procedure (Submodule E (Index → E) ⊕ Triple E ν₀ ⊕ U.Saturated) :=
  if ∃ P, IsPlaneQuery θ query P ∧ IsCorrectAnswer θ a₀ query P answer then
    match answer with
    | .inl 𝔥 =>
      let f := of ![ξ, χ]
      let r := Θ ^ 11
      let a := 3 / 2 * a₀ * Θ ^ 4
      pure (.inr (.inl (normalize θ T ⟨q + fᵀ * 𝔥.map θ.equivFun.symm * f,
        (3 : E) • G + ((3 * a * r : ℚ) : E) • vecMulVec ξ₀ ξ₀ + ((3 * a / r : ℚ) : E) • vecMulVec χ χ,
        3 * (Θ * μ ^ 2) + 3 * a * (3 * r * Θ ^ 2 * μ ^ 2)⟩ (c.s / Θ ^ 2))))
    | .inr rows => do
      let z ← any fun z => ![z, 1] ∈ Submodule.span E {y | y ∈ rows.map (rowVector θ query.1)}
      afterLine U Θ S c (J ⊓ LinearMap.ker (dotProductBilin E E (ξ - z • χ)))
  else pure (.inl J)

open Classical in
/-- Construction 22.10, part 2: a trial, which returns the space `J` for the next trial, or an output. The sampling
instance is written on the `ℤ`-basis `e` of `𝓞^♯ Σ`, and an answer `y` is the functional whose trace has the values `y`
on `e`; `t(ξ) = ξ(u)`. -/
noncomputable def trial {D : ℕ} (e : Fin D → Index → E) (Φ : Matrix Index Index E) (J : Submodule E (Index → E)) :
    Procedure (Submodule E (Index → E) ⊕ Triple E ν₀ ⊕ U.Saturated) := do
  let y ← 𝒪.sample (instanceOn e (q + vecMulVec χ χ) Φ)
  let ξ ← any fun ξ => (∃ a : E, IsIntegral ℤ a ∧ trVal (ξ + a • χ) e = fun i => (y i : ℚ)) ∧
    ∀ i, θ.repr (ξ ⬝ᵥ u) i ∈ Set.Ioc (-(1 / 2) : ℚ) (1 / 2)
  let ξ₀ := ξ - (ξ ⬝ᵥ u) • χ
  if IsSmallOnHalf U ξ₀ (Θ * μ) then
    let query := planeQuery θ (Θ ^ 11) (roundCoordinates θ (1 / (2 ^ 4 * (N * Θ ^ 11))) (ξ ⬝ᵥ u)) (Θ ^ 4)
    afterAnswer θ U Θ a₀ S T c μ q G χ J ξ ξ₀ query (← 𝒪.plane query)
  else pure (.inl J)

open Classical in
/-- Construction 22.10, the improvement step, on `S = L_(m,g)` with the metric `T`; `r = Θ¹¹`, `e^(2ϰ) = Θ⁴`,
`e^Ω = Θ⁻²² s`, `μ = λ^(1/2)`. What Proposition 22.6 computes has its properties if the input is as in Definition 22.5;
`u` and `Φ` are those of Definition 22.7. -/
noncomputable def descentStep : Procedure (Triple E ν₀ ⊕ U.Saturated) := do
  mark .descentStep
  let μ ← any (IsPowerOfTwoNear · √(Θ * (c.s / Θ ^ 22)))
  let (q, χ, G) ← 𝒪.computes fun ((q, χ, G) : _ × (Index → E) × _) => IsMajorized θ U (writeForm θ c) →
    (∃ i : ℤ, c.s = 2 ^ i) → AreSmallForms θ U w forms (c.s / Θ ^ 22) → IsQuadric U S Θ μ q χ G
  let Φ' := (2 ^ 7 * N : E) • G
  let u ← any fun u => χ ⬝ᵥ u = 1 ∧ ∀ z, χ ⬝ᵥ z = 0 → z ⬝ᵥ Φ' *ᵥ u = 0
  let e : Σ D, Fin D → Index → E ← any fun e => IsZBasis (sharpMod S.carrierModule) e.2
  loop (trial θ U 𝒪 Θ a₀ S T c μ q G χ u e.2 (Φ' + (2 ^ 8 * N - u ⬝ᵥ Φ' *ᵥ u) • vecMulVec χ χ)) ⊤

end Step

open Classical in
/-- Construction 22.16, the improvement procedure, for `y = e^(Ω_sum)`. -/
noncomputable def descent (c : Triple E ν₀) (y : ℚ) : Procedure (Triple E ν₀ ⊕ U.Saturated) := do
  let (S, T) ← any fun p : _ × _ => IsWeylEncoding θ x U p.1 p.2
  loop (s := normalization θ T c) fun c : Triple E ν₀ =>
    if Θ ^ 22 * y < c.s then Sum.map id .inr <$> descentStep θ U 𝒪 Θ a₀ w forms S T c else pure (.inr (.inl c))

/-- How a saturated submodule is returned: by its HNF basis (Definition C.2). -/
def writeSubmodule (W : U.Saturated) : Procedure (List (List ℤ)) :=
  any fun rows => IsHNFBasis θ x U rows ∧ submoduleOfRows θ x U rows = W

/-- The improvement procedure with both oracles, from written inputs to written outputs. -/
noncomputable def writtenDescent (form : WrittenTriple N ν₀)
    (forms : ∀ α : EvenPartition δ g j, WrittenTriple N α.shape) (y : ℚ) :
    Procedure (WrittenTriple N ν₀ ⊕ List (List ℤ)) := do
  match ← descent θ x U (.called N) Θ a₀ w (fun α => readForm θ (forms α)) (readForm θ form) y with
  | .inl c => return .inl (writeForm θ c)
  | .inr W => .inr <$> writeSubmodule θ x U W

/-! ### The properties in Theorem 22.4 -/

/-- The input of the rank-two oracle is a lattice `(𝓞², 𝔤_(r,t))` with `r = Θ¹¹`, and `e^(2ϰ) = Θ⁴`. The Gram matrix
and `e^(2ϰ)` have `O(N (N + c_Q))` digits (`2^10` is a value of this constant; the ideals are `𝓞`). -/
def IsDescentQuery (q : PlaneQuery N) : Prop :=
  (∃ P, IsPlaneQuery θ q P) ∧ θ.equivFun.symm (q.1.2 0 0) = Θ ^ 11 ∧ q.2 = Θ ^ 4 ∧
    ∑ a, ∑ b, ∑ t, digits (q.1.2 a b t) + digits q.2 ≤ 2 ^ 10 * N * (N + 22 * log Θ)

/-- What Theorem 22.4 says of Construction 22.16, for `m = 2j`, `y = e^(Ω_sum)` and `c_Q = 22 log Θ`. From majorized
forms on `L_(m ω_g)` and on the `L_ν(α)` with (17.3), every output is a majorized form as in Definition 17.5 with bound
at most `Θ²² y` or a saturated `W` of rank `g` with `2 m deg W ≥ log y`, whatever the oracles answer. Every execution
has at most `2 + max {0, Ω_in - Ω_sum}` improvement steps and calls the rank-two oracle on the inputs above. -/
def DescentHolds : Prop :=
  ∀ x U (c : Triple E ν₀) forms (y : ℚ), IsEncodingOf θ x U → IsMajorized θ U (writeForm θ c) → (∃ i : ℤ, y = 2 ^ i) →
    AreSmallForms θ U w forms y → ∀ l o, descent θ x U (.called N) Θ a₀ w forms c y l o →
    (∀ output ∈ o, output.elim (fun c' => IsMajorized θ U (writeForm θ c') ∧ IsNormalized θ x U c' ∧ c'.s ≤ Θ ^ 22 * y)
      fun W => moduleRank W.1 = g ∧ log y ≤ 2 * (2 * j) * U.metric.degree W.1) ∧
    l.count .descentStep ≤ 2 + max 0 (log c.s - log y) ∧ ∀ q, .plane q ∈ l → IsDescentQuery θ Θ q

/-- The program, which is also given `told`, carries out the improvement procedure. It returns the outputs above and
calls the rank-two oracle on the inputs above. The bounds for the output, the dimensions, the lengths of the calls and
the number of steps are from Lemma 17.4 and the proof of Proposition D.4. -/
def Descends {τ : Type} [Enc τ] (program : OracleProgram) (told : τ) (c C C₂ D : ℕ) (Θ a₀ : ℚ)
    (w : EvenPartition δ g j → ℝ) : Prop :=
  ∀ (x : WrittenLattice N δ) (U : HermitianLattice E (Fin δ)) (form : WrittenTriple N ν₀)
    (forms : ∀ α : EvenPartition δ g j, WrittenTriple N α.shape) (y : ℚ) (β : ℕ),
    IsEncodingOf θ x U → IsMajorized θ U form → (∀ α, IsMajorized θ U (forms α)) → (∃ i : ℤ, y = 2 ^ i) →
    ∑ α, w α * √(forms α).2.2 ≤ y → bitSize ((x, told, g, j), form, forms, y) ≤ β →
    let size := (1 + 2 * j) ^ δ ^ 2 * ⌈Θ⌉₊ * β
    CarriesOut program ((x, told, g, j), form, forms, y) (twoOracles θ (samplingOracles c) (IsPlaneAnswer θ))
      (writtenDescent θ x U Θ a₀ w form forms y) ∧
    WithTwoOracles θ program c a₀ ((x, told, g, j), form, forms, y)
      (fun output : WrittenTriple N ν₀ ⊕ List (List ℤ) => bitSize output ≤ size ^ C₂ ∧ output.elim
        (fun f => IsMajorized θ U f ∧ (∃ i : ℤ, f.2.2 = 2 ^ i) ∧ f.2.2 ≤ Θ ^ 22 * y)
        fun rows => IsHNFBasis θ x U rows ∧ moduleRank (submoduleOfRows θ x U rows).1 = g ∧
          log y ≤ 2 * (2 * j) * U.metric.degree (submoduleOfRows θ x U rows).1)
      (IsDescentQuery θ Θ) (N * (1 + 2 * D) ^ (δ * (δ - 1) / 2)) (size ^ C) (size ^ C)

end QL.P01
