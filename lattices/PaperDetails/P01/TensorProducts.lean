/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import Mathlib.RingTheory.DedekindDomain.Different
public import PaperDetails.P01.FlagVectors
public import PaperDetails.Common.Tensors
public import PaperDetails.Common.Forms

/-! # Paper 1, Part 3: tensor products of Weyl modules (Sections 20 and 21) -/

@[expose] public section

namespace QL.P01

open Matrix Real

/-! ### The tensor product of two Weyl modules (Section 20)

Spaces and maps are defined over `ℚ`; `action γ` is the matrix by which `γ ∈ GL_δ(ℚ)` acts on a tensor product of spaces
`𝒯_μ`. -/

section TensorProducts

open Finset
open scoped Kronecker

variable {δ : ℕ} {ι : Type} [Fintype ι] (action : Matrix (Fin δ) (Fin δ) ℚ → Matrix ι ι ℚ)
  (X : Submodule ℚ (ι → ℚ))

/-- Definition 16.1 (b): the dominance order `x ≤ x'`. -/
def IsDominatedBy (x x' : Fin δ → ℕ) : Prop :=
  (∀ g : ℕ, ∑ a : Fin δ with a.val < g, x a ≤ ∑ a : Fin δ with a.val < g, x' a) ∧ ∑ a, x a = ∑ a, x' a

/-- `A` is an equivariant map `X → V_λ`, continued by zero on the orthogonal complement of `X`; the columns of `λ` have
the lengths `columns i`. -/
def IsMapTo {κ : Type} [Fintype κ] [DecidableEq κ] (columns : κ → ℕ) (A : Matrix (TensorIndex δ columns) ι ℚ) : Prop :=
  (∀ γ, IsUnit γ → A * action γ = tensorPower columns γ * A) ∧ (∀ x, A *ᵥ x ∈ flagSpan δ columns ℚ) ∧ ∀ y, Aᵀ *ᵥ y ∈ X

/-- Definition 20.4: the elementary natural maps `⨂_i ∧^(d i) → ⨂_j ∧^(d' j)` arise from exterior products,
comultiplications and permutations of factors (factors `∧^0` are scalars) by tensor products, composition and signs. -/
inductive IsElementary (δ : ℕ) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℕ) (d' : κ → ℕ), Matrix (TensorIndex δ d') (TensorIndex δ d) ℤ → Prop
  | product (a b : ℕ) : IsElementary δ (Sum.elim (fun _ : Unit => a) fun _ : Unit => b) (fun _ : Unit => a + b)
      (of fun W D => shuffle (D (.inl ())).1 (D (.inr ())).1 (W ()).1)
  | comultiplication (a b : ℕ) : IsElementary δ (fun _ : Unit => a + b) (Sum.elim (fun _ : Unit => a) fun _ : Unit => b)
      (of fun D W => shuffle (D (.inl ())).1 (D (.inr ())).1 (W ()).1)
  | permutation {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ι → ℕ} {d' : κ → ℕ}
      (σ : {i // d i ≠ 0} ≃ {j // d' j ≠ 0}) : (∀ i, d' (σ i) = d i) →
      IsElementary δ d d' (of fun B A => if ∀ i, (B (σ i)).1 = (A i).1 then 1 else 0)
  | tensor {ι κ ι' κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']
      [Fintype κ'] [DecidableEq κ'] {d₁ : ι → ℕ} {d₁' : ι' → ℕ} {d₂ : κ → ℕ} {d₂' : κ' → ℕ} {M₁ M₂} :
      IsElementary δ d₁ d₁' M₁ → IsElementary δ d₂ d₂' M₂ → IsElementary δ (Sum.elim d₁ d₂) (Sum.elim d₁' d₂')
        (of fun B A => M₁ (fun j => B (.inl j)) (fun i => A (.inl i)) * M₂ (fun j => B (.inr j)) fun i => A (.inr i))
  | composition {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
      {d : ι → ℕ} {d' : κ → ℕ} {d'' : τ → ℕ} {M M'} :
      IsElementary δ d' d'' M' → IsElementary δ d d' M → IsElementary δ d d'' (M' * M)
  | sign {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ι → ℕ} {d' : κ → ℕ} {M} :
      IsElementary δ d d' M → IsElementary δ d d' (-M)

/-- Definition 20.5: a weak Weyl filtration of `X`, with the total order `before`, the shapes `λ(α)` given by the
lengths of their columns, and the elementary natural maps `π_α = naturalMap α`; the bijection `basis` identifies the
basis of the whole space with that of `⨂_i ∧^(d i)`. -/
structure IsWeakWeylFiltration {τ 𝒜 : Type} [Fintype τ] [DecidableEq τ] {d : τ → ℕ} (basis : TensorIndex δ d ≃ ι)
    (before : 𝒜 → 𝒜 → Prop) {κ : 𝒜 → Type} [∀ α, Fintype (κ α)] [∀ α, DecidableEq (κ α)] (columns : ∀ α, κ α → ℕ)
    (R naturalMap : ∀ α, Matrix (TensorIndex δ (columns α)) ι ℚ) : Prop where
  finite : Finite 𝒜
  order : IsStrictTotalOrder 𝒜 before
  maps : ∀ α, IsMapTo action X (columns α) (R α)
  elementary : ∀ α, ∃ A, IsElementary δ d (columns α) A ∧ (naturalMap α).submatrix id basis = A.map (↑)
  decomposition : ∀ y : ∀ α, TensorIndex δ (columns α) → ℚ, (∀ α, y α ∈ flagSpan δ (columns α) ℚ) →
    ∃! x, x ∈ X ∧ ∀ α, R α *ᵥ x = y α
  integrality : ∀ α, ∀ x ∈ X, (∀ α', before α α' → R α' *ᵥ x = 0) → naturalMap α *ᵥ x = R α *ᵥ x

/-- The operator norm of `A` on the real space `Y`, for the standard inner products. -/
noncomputable def operatorNormOn {κ : Type} [Fintype κ] (Y : Submodule ℝ (ι → ℝ)) (A : Matrix κ ι ℚ) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ x ∈ Y, √((A.map (↑) *ᵥ x) ⬝ᵥ A.map (↑) *ᵥ x) ≤ c * √(x ⬝ᵥ x)}

variable (ν ν' : Fin δ → ℕ)

/-- The action on `𝒯_ν ⊗ 𝒯_ν'`. -/
def pairAction (γ : Matrix (Fin δ) (Fin δ) ℚ) : Matrix (Tableau ν × Tableau ν') (Tableau ν × Tableau ν') ℚ :=
  tensorMatrix ν γ ⊗ₖ tensorMatrix ν' γ

/-- `V_ν(F) ⊗ V_ν'(F)`. -/
def pairSpace (F : Type) [Field F] : Submodule F (Tableau ν × Tableau ν' → F) :=
  tensorSpan (flagSpan δ (columnLength ν) F) (flagSpan δ (columnLength ν') F)

variable {ν'}

/-- `ν^(i)`: the sum of `ν` and the weight of the first `i` columns of `P`, which are counted from the right. -/
def shapeAfter (P : Tableau ν') (i : ℕ) : Fin δ → ℕ := ν + ∑ j with j.1 < i, indicatorVector (P j).1

/-- Lemma 20.13: `Π(P) = ∏_i Π_(P_i)(ν^(i-1))`, where `Π_S(μ)` is the product of the `𝖽_ab(μ) / (𝖽_ab(μ) - 1)` over
`a < b` with `a ∉ S`, `b ∈ S`, and `𝖽_ab(μ) = μ_a - μ_b + b - a`. -/
def pathProduct (P : Tableau ν') : ℚ :=
  ∏ i, ∏ a ∈ (P i).1ᶜ, ∏ b ∈ (P i).1 with a < b,
    let d : ℤ := shapeAfter ν P i a - shapeAfter ν P i b + b - a
    (d : ℚ) / (d - 1)

variable (ν') in
/-- Definition 20.14: `𝒜(ν,ν')`, the semistandard tableaux `P` of shape `ν'` for which all `ν^(i)` are shapes. -/
def DominantTableau : Type :=
  {P : Tableau ν' // IsSemistandard P ∧ ∀ i ≤ extendByZero ν' 0, Antitone (shapeAfter ν P i)}

/-- `λ(α)`, the sum of `ν` and the weight of `α`. -/
def DominantTableau.shape {ν : Fin δ → ℕ} (α : DominantTableau ν ν') : Fin δ → ℕ := ν + ∑ j, indicatorVector (α.1 j).1

/-- Definition 20.7 (b): `A ⊏ B`, the lexicographic order of the sequences of the vectors `ε_(A_i)`. -/
def Precedes (A B : Tableau ν') : Prop :=
  (toLex fun i => toLex (indicatorVector (A i).1) : Lex (_ → Lex (Fin δ → ℕ))) <
    toLex fun i => toLex (indicatorVector (B i).1)

variable {ν} in
/-- The `k`-th column from the left (from 0), empty for `k ≥ ν₁`. -/
def column (A : Tableau ν) (k : ℕ) : Finset (Fin δ) := if h : k < extendByZero ν 0 then (A (Fin.rev ⟨k, h⟩)).1 else ∅

/-- The tableau with the columns `{1, …, c_i}`; it indexes the vector `𝗉_ν`. -/
def highest : Tableau ν := fun _ => head ((card_filter_le ..).trans_eq (Finset.card_fin δ))

/-- Definition 20.11: `π_(μ,S) : 𝒯_μ ⊗ ∧^c → 𝒯_μ'` for `μ' = μ + ε_S`: the comultiplication `∧^c → ⨂_k ∧^(s_k)`, where
`s_k` is the number of `a ∈ S` with `μ_a = k`, followed by the exterior products with the columns of `μ`, with the sign
for which `𝗉_μ ⊗ e_S` is mapped to `𝗉_μ'`. -/
def pieriMap (μ μ' : Fin δ → ℕ) {c : ℕ} (S : IndexSubset δ c) : Matrix (Tableau μ') (Tableau μ × IndexSubset δ c) ℤ :=
  let unsigned : Matrix (Tableau μ') (Tableau μ × IndexSubset δ c) ℤ := of fun B p =>
    ∑ D : TensorIndex δ fun k : Fin (extendByZero μ 0 + 1) => #{a ∈ S.1 | μ a = k},
      (∏ k : Fin (extendByZero μ 0 + 1), shuffle (column p.1 k) (D k).1 (column B k)) *
        shuffleList (List.ofFn fun k => (D k).1) p.2.1
  unsigned (highest μ') (highest μ, S) • unsigned

open Classical in
/-- Definition 20.14: `π_P`, the composition of the maps `π_(ν^(i-1),P_i) ⊗ 1`, with values in `𝒯_λ`, `λ = ν^(l)`. -/
noncomputable def pathMap (shape : Fin δ → ℕ) : ∀ {l : ℕ} {c : Fin l → ℕ} (μ : Fin δ → ℕ) (_ : TensorIndex δ c),
    Matrix (Tableau shape) (Tableau μ × TensorIndex δ c) ℤ
  | 0, _, _, _ => of fun B p => if column B = column p.1 then 1 else 0
  | _ + 1, c, μ, P => of fun B p => ∑ M : Tableau (μ + indicatorVector (P 0).1),
      pathMap shape (c := Fin.tail c) (μ + indicatorVector (P 0).1) (fun j => P j.succ) B (M, fun j => p.2 j.succ) *
        pieriMap μ _ (P 0) M (p.1, p.2 0)

variable (ν') in
/-- Definition 20.14, by Lemma 20.15 (a): `R_α` is the component of `R̃_α` orthogonal to the `R̃_P` with `P ⊏ α` and
`λ(P) = λ(α)`, where `R̃_P = pr_λ ∘ π_P` on `V_ν ⊗ V_ν'`. -/
def ArePathComponents (R : ∀ α : DominantTableau ν ν', Matrix (Tableau α.shape) (Tableau ν × Tableau ν') ℚ) : Prop :=
  ∃ projection : ∀ μ : Fin δ → ℕ, Matrix (Tableau μ) (Tableau μ) ℚ,
    (∀ μ, IsProj (flagSpan δ (columnLength μ) ℚ) (projection μ)) ∧ ∀ α,
    let projected (P : Tableau ν') :=
      projection α.shape * (pathMap α.shape ν P).map (↑) * (projection ν ⊗ₖ projection ν')
    let earlier := Submodule.span ℚ
      {A | ∃ P : DominantTableau ν ν', P.shape = α.shape ∧ Precedes P.1 α.1 ∧ A = projected P.1}
    projected α.1 - R α ∈ earlier ∧ ∀ A ∈ earlier, R α * Aᵀ = 0

end TensorProducts

section TensorSquare

/-! ### The tensor square of `L_(m,g)` (Section 21)

Tensors are written in the bases `e_S`. Products of the same exterior powers in another order are identified, so
`𝒯_ν` and `V_ν` are taken for any list `d` of the lengths of the columns of `ν`. -/

open scoped Kronecker

/-- The set `𝒜_m` (Definition 16.3): a partition `α` is given by the lengths `c_1 ≥ … ≥ c_m ≥ 0` of its columns. -/
abbrev SquareIndex (δ g m : ℕ) : Type := {c : Fin m → Fin (min g (δ - g) + 1) // ∀ i j, i ≤ j → c j ≤ c i}

variable {δ g m : ℕ}

/-- The empty partition. -/
def SquareIndex.empty : SquareIndex δ g m := ⟨0, fun _ _ _ => le_rfl⟩

/-- The number `|α|` of boxes. -/
def SquareIndex.size (α : SquareIndex δ g m) : ℕ := ∑ i, (α.1 i : ℕ)

/-- The lengths `g - c_i` and `g + c_i` of the columns of `ν(α)`. -/
def SquareIndex.columns (α : SquareIndex δ g m) : Fin m ⊕ Fin m → ℕ := Sum.elim (g - α.1 ·) (g + α.1 ·)

/-- The parts of the shape `ν(α)`. -/
def SquareIndex.shape (α : SquareIndex δ g m) (a : Fin δ) : ℕ := Finset.card {i | a < α.columns i}

/-- The order of `𝒜_m`: by increasing `|α|`, then by the decreasing lexicographic order of the `ν(α)`. -/
def SquareIndex.Before (α β : SquareIndex δ g m) : Prop :=
  α.size < β.size ∨ α.size = β.size ∧ toLex β.shape < toLex α.shape

/-- The indices of the basis of `𝒯_(m ω_g) ⊗ 𝒯_(m ω_g)`. -/
abbrev PairIndex (δ g m : ℕ) : Type := (Fin m → IndexSubset δ g) × (Fin m → IndexSubset δ g)

/-- `π_α = ⨂_i π_(c_i)` with `π_c (ξ ⊗ ξ') = (-1)^(c (g - c)) ∑ ξ₁ ⊗ (ξ₂ ∧ ξ')`, where `∑ ξ₁ ⊗ ξ₂` is the
comultiplication `∧^g → ∧^(g-c) ⊗ ∧^c` (Definition 21.1). -/
def SquareIndex.exchange (α : SquareIndex δ g m) : Matrix (TensorIndex δ α.columns) (PairIndex δ g m) ℚ :=
  of fun B p => ((∏ i, (-1) ^ (α.1 i * (g - α.1 i) : ℕ) *
    ∑ C : IndexSubset δ (α.1 i), shuffle (B (.inl i)).1 C.1 (p.1 i).1 * shuffle C.1 (p.2 i).1 (B (.inr i)).1 : ℤ) : ℚ)

variable (δ g m) in
/-- `V_m ⊗ V_m`, with `V_m = V_(m ω_g)`. -/
abbrev squareSpace (F : Type) [Field F] : Submodule F (PairIndex δ g m → F) :=
  tensorSpan (flagSpan δ (fun _ : Fin m => g) F) (flagSpan δ (fun _ : Fin m => g) F)

variable (δ g m) in
/-- `V_(2m)` as a subspace of `𝒯_(m ω_g) ⊗ 𝒯_(m ω_g)`. -/
def cartanSpace (F : Type) [Field F] : Set (PairIndex δ g m → F) :=
  {x | (fun A => x (A ∘ .inl, A ∘ .inr)) ∈ flagSpan δ (fun _ : Fin m ⊕ Fin m => g) F}

variable (R : ∀ α : SquareIndex δ g m, Matrix (TensorIndex δ α.columns) (PairIndex δ g m) ℚ)

/-- `R_α` is the restriction of `pr_ν(α) ∘ π_α` to `V_m ⊗ V_m` (Definition 21.1), extended by zero on the orthogonal
complement; so its adjoint `R_α*` is the transpose. -/
def AreSquareMaps : Prop :=
  ∃ P, IsProj (flagSpan δ (fun _ : Fin m => g) ℚ) P ∧
    ∀ α, ∃ Q, IsProj (flagSpan δ α.columns ℚ) Q ∧ R α = Q * α.exchange * (P ⊗ₖ P)

/-- `I_α = R_α* V_ν(α)` over the field `F`. -/
def squarePiece (F : Type) [Field F] (α : SquareIndex δ g m) : Submodule F (PairIndex δ g m → F) :=
  (flagSpan δ α.columns F).map ((R α)ᵀ.map (Rat.cast : ℚ → F)).mulVecLin

end TensorSquare

end QL.P01
