/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Sums
public import QLStatement.P01.Three.Weyl

/-! TRUSTED; no machine here. The notions of Section 20 of paper 1: weights, elementary natural maps, weak Weyl
filtrations, Pieri maps (Definitions 20.1, 20.4, 20.5, 20.7, 20.11, 20.14). A map `X → Y` between subrepresentations
is a matrix that vanishes on the orthogonal complement of `X`; over `ℚ` its adjoint is the transpose. -/

public section

namespace QL

open Matrix
open scoped Kronecker

variable {δ : ℕ} {R : Type*} [CommRing R] {F : Type*} [Field F] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-! ## Weights (Definition 20.1) -/

/-- Lower triangular with ones on the diagonal. -/
@[expose] def LowerUni {n : ℕ} (a : Matrix (Fin n) (Fin n) R) : Prop := (∀ i, a i i = 1) ∧ ∀ i j, i < j → a i j = 0

/-- Upper triangular with ones on the diagonal. -/
@[expose] def UpperUni {n : ℕ} (a : Matrix (Fin n) (Fin n) R) : Prop := LowerUni aᵀ

/-- A set of lower unitriangular matrices is Zariski dense if every polynomial that vanishes on it vanishes on all
lower unitriangular matrices. -/
@[expose] def DenseInLower (Γ : Set (Matrix (Fin δ) (Fin δ) F)) : Prop :=
  (∀ γ ∈ Γ, LowerUni γ) ∧ ∀ P : MvPolynomial (Fin δ × Fin δ) F,
    (∀ γ ∈ Γ, MvPolynomial.eval (fun p => γ p.1 p.2) P = 0) →
      ∀ γ : Matrix (Fin δ) (Fin δ) F, LowerUni γ → MvPolynomial.eval (fun p => γ p.1 p.2) P = 0

namespace Rep

variable (ρ : Rep δ ι) (ρ' : Rep δ κ)

variable (F) in
/-- `X[σ]` for the whole space: the vectors supported on the basis vectors of weight `σ`. -/
@[expose] def weightSpace (σ : Fin δ → ℕ) : Submodule F (ι → F) where
  carrier := {x | ∀ i, ρ.wt i ≠ σ → x i = 0}
  add_mem' hx hy i hi := by simp [hx i hi, hy i hi]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx i hi := by simp [hx i hi]

/-- An irreducible subrepresentation. -/
structure IrreducibleOn (W : Submodule F (ι → F)) : Prop where
  invariant : ρ.Invariant W
  ne_bot : W ≠ ⊥
  eq_bot_or_eq : ∀ X ≤ W, ρ.Invariant X → X = ⊥ ∨ X = W

/-- Definition 20.1: a highest weight vector, of weight `σ`. -/
structure IsHighest (σ : Fin δ → ℕ) (x : ι → F) : Prop where
  ne_zero : x ≠ 0
  mem : x ∈ ρ.weightSpace F σ
  fix : ∀ n : Matrix (Fin δ) (Fin δ) F, UpperUni n → ρ.mat n *ᵥ x = x

/-- `e` identifies the bases of `ρ` and `ρ'` (a permutation of tensor factors, for example). -/
structure Reindex (e : ι ≃ κ) : Prop where
  coef : ∀ i j, ρ'.coef (e i) (e j) = ρ.coef i j
  wt : ∀ i, ρ'.wt (e i) = ρ.wt i

end Rep

open Polynomial in
/-- The action of the matrix unit `ε_ab`: the derivative at `t = 0` of the action of `1 + t ε_ab`. It acts as a
derivation (`deriv_colRep_mulVec`, `deriv_pi_mulVec`, `deriv_kron`, `deriv_sigma`). -/
@[expose] noncomputable def Rep.deriv (ρ : Rep δ ι) (a b : Fin δ) : Matrix ι ι ℤ :=
  (ρ.mat (1 + single a b (X : ℤ[X]))).map (·.coeff 1)

/-- `∧^c`, the `c`-th exterior power of the standard representation. -/
@[expose] noncomputable def colRep (δ c : ℕ) : Rep δ (IndexSubset δ c) where
  coef := compound c (genMat δ ℤ)
  wt S := indicatorVector S.1
  map_mul γ γ' := by simp only [← compound_map, genMat_map_evalAt, compound_mul]
  map_diagonal z := by simp [← compound_map, genMat_map_evalAt, compound_diagonal, indicatorVector]
  map_transpose γ := by simp only [← compound_map, genMat_map_evalAt, compound_transpose]

/-! ## Elementary natural maps (Definition 20.4)

A tensor product of exterior powers is `Word δ d → ℤ` for a family `d` of degrees. -/

/-- The exterior product `∧^a ⊗ ∧^b → ∧^c` (zero unless `c = a + b`); its transpose is the comultiplication. -/
@[expose] def wedgeMat (δ a b c : ℕ) : Matrix (IndexSubset δ c) (IndexSubset δ a × IndexSubset δ b) ℤ :=
  of fun W p => shuffle p.1.1 p.2.1 W.1

/-- The degree of the tensor product with the one factor `∧^c`. -/
abbrev oneDeg (c : ℕ) : Unit → ℕ := fun _ => c

/-- The exterior product `∧^a ⊗ ∧^b → ∧^(a+b)`; its transpose is the comultiplication. -/
@[expose] def wedgeWord (δ a b : ℕ) : Matrix (Word δ (oneDeg (a + b))) (Word δ (Sum.elim (oneDeg a) (oneDeg b))) ℤ :=
  of fun W D => wedgeMat δ a b (a + b) (W ()) (D (.inl ()), D (.inr ()))

/-- The permutation of factors that a matching defines (factors `∧^0` are the scalars). -/
@[expose] def Matching.mat {d : ι → ℕ} {d' : κ → ℕ} (σ : Matching d d') (δ : ℕ) : Matrix (Word δ d') (Word δ d) ℤ :=
  (1 : Matrix (Word δ d') (Word δ d') ℤ).submatrix id (σ.word δ)

/-- The tensor product of two maps between tensor products of exterior powers. -/
@[expose] def tensorWord {ι κ ι' κ' : Type} {d₁ : ι → ℕ} {d₁' : ι' → ℕ} {d₂ : κ → ℕ} {d₂' : κ' → ℕ}
    (A : Matrix (Word δ d₁') (Word δ d₁) ℤ) (B : Matrix (Word δ d₂') (Word δ d₂) ℤ) :
    Matrix (Word δ (Sum.elim d₁' d₂')) (Word δ (Sum.elim d₁ d₂)) ℤ :=
  (A ⊗ₖ B).submatrix (Word.sumEquiv d₁' d₂') (Word.sumEquiv d₁ d₂)

/-- The tensor products of comultiplications, exterior products and permutations of factors. -/
inductive IsLayer (δ : ℕ) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℕ) (d' : κ → ℕ), Matrix (Word δ d') (Word δ d) ℤ → Prop
  | comul (a b : ℕ) : IsLayer δ (oneDeg (a + b)) (Sum.elim (oneDeg a) (oneDeg b)) (wedgeWord δ a b)ᵀ
  | wedge (a b : ℕ) : IsLayer δ (Sum.elim (oneDeg a) (oneDeg b)) (oneDeg (a + b)) (wedgeWord δ a b)
  | perm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ι → ℕ} {d' : κ → ℕ}
      (σ : Matching d d') : IsLayer δ d d' (σ.mat δ)
  | tensor {ι κ ι' κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι']
      [Fintype κ'] [DecidableEq κ'] {d₁ : ι → ℕ} {d₁' : ι' → ℕ} {d₂ : κ → ℕ} {d₂' : κ' → ℕ} {A B} :
      IsLayer δ d₁ d₁' A → IsLayer δ d₂ d₂' B → IsLayer δ (Sum.elim d₁ d₂) (Sum.elim d₁' d₂') (tensorWord A B)

/-- The compositions of such tensor products. -/
inductive IsComposite (δ : ℕ) : ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (d : ι → ℕ) (d' : κ → ℕ), Matrix (Word δ d') (Word δ d) ℤ → Prop
  | layer {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : ι → ℕ} {d' : κ → ℕ} {A} :
      IsLayer δ d d' A → IsComposite δ d d' A
  | mul {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
      {d : ι → ℕ} {d' : κ → ℕ} {d'' : τ → ℕ} {A B} :
      IsComposite δ d' d'' B → IsComposite δ d d' A → IsComposite δ d d'' (B * A)

/-- Definition 20.4: an elementary natural map is, up to sign, a composition of tensor products of comultiplications,
exterior products and permutations of factors. -/
@[expose] def IsElementary (δ : ℕ) (d : ι → ℕ) (d' : κ → ℕ) (A : Matrix (Word δ d') (Word δ d) ℤ) : Prop :=
  IsComposite δ d d' A ∨ IsComposite δ d d' (-A)

/-! ## Weak Weyl filtrations (Definition 20.5, Proposition 20.6) -/

/-- `⨂_(j, i) = ⨂_j ⨂_i`. -/
@[expose] def Word.sigmaEquiv {J : Type} {ι' : J → Type} (d : ∀ j, ι' j → ℕ) :
    Word δ (fun p : Σ j, ι' j => d p.1 p.2) ≃ ∀ j, Word δ (d j) :=
  Equiv.piCurry fun j i => IndexSubset δ (d j i)

section

variable {𝒜 : Type} [LinearOrder 𝒜] {lam : 𝒜 → Shape δ}

/-- Definition 20.5: `X_(≤ α)`, the vectors of `X` that the `R_α'` with `α' > α` annihilate. -/
@[expose] def filLE (X : Submodule F (ι → F)) (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜) : Submodule F (ι → F) :=
  X ⊓ ⨅ α' > α, LinearMap.ker ((R α').map (Rat.cast : ℚ → F)).mulVecLin

/-- `X_(< α) = X_(≤ α) ∩ ker R_α`. -/
@[expose] def filLT (X : Submodule F (ι → F)) (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜) : Submodule F (ι → F) :=
  filLE X R α ⊓ LinearMap.ker ((R α).map (Rat.cast : ℚ → F)).mulVecLin

/-- Definition 20.5: a weak Weyl filtration of a tensor representation `X ⊆ 𝒯`. The space `𝒯` is the tensor product
`⨂_i ∧^(d i)` (a tensor product of spaces `𝒯_μ`: `d` lists the columns of all the `μ`), with its basis indexed by `ι`
through `e`: `Equiv.refl`, `Word.sumEquiv` for `𝒯_ν ⊗ 𝒯_ν'`, `Word.sigmaEquiv` for `⨂_j 𝒯_(μ j)`. The index set is
finite (`Tensor.finite_of_isWeylFil`). -/
structure IsWeylFil {τ : Type} [Fintype τ] [DecidableEq τ] {d : τ → ℕ} (ρ : Rep δ ι) (e : Word δ d ≃ ι)
    (X : Submodule ℚ (ι → ℚ)) (lam : 𝒜 → Shape δ) (R : ∀ α, Matrix (Tab (lam α)) ι ℚ)
    (π : ∀ α, Matrix (Tab (lam α)) ι ℤ) : Prop where
  reindex : (wordRep δ d).Reindex ρ e
  invariant : ρ.Invariant X
  hom : ∀ α, R α ∈ HomTo ρ X (lam α)
  elementary : ∀ α, IsElementary δ d (lam α).len ((π α).submatrix id e)
  /-- (Decomposition) -/
  existsUnique : ∀ y : ∀ α, Tab (lam α) → ℚ, (∀ α, y α ∈ V (lam α) ℚ) → ∃! x, x ∈ X ∧ ∀ α, R α *ᵥ x = y α
  /-- (Integrality) -/
  agree : ∀ α, ∀ x ∈ filLE X R α, (π α).map Int.cast *ᵥ x = R α *ᵥ x

/-- Proposition 20.6: the hypotheses. The index set is finite (`Tensor.finite_of_decompHyp`). -/
structure DecompHyp (ν ν' : Shape δ) (lam : 𝒜 → Shape δ) (R : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℚ)
    (π : ∀ α, Matrix (Tab (lam α)) (Tab ν × Tab ν') ℤ) : Prop where
  hom : ∀ α, R α ∈ HomTo (pairRep ν ν') (VV ν ν' ℚ) (lam α)
  ne_zero : ∀ α, R α ≠ 0
  elementary : ∀ α, IsElementary δ (Sum.elim ν.len ν'.len) (lam α).len ((π α).submatrix id (Word.sumEquiv _ _))
  /-- (i), first part -/
  orth : ∀ α α', α ≠ α' → R α * (R α')ᵀ = 0
  /-- (i), second part -/
  eq_zero : ∀ x ∈ VV ν ν' ℚ, (∀ α, R α *ᵥ x = 0) → x = 0
  /-- (ii) -/
  lt_of_lt : ∀ α α', lam α' < lam α → α < α'
  /-- (iii) -/
  triangular : ∀ α, restrictProj ν ν' (π α) - R α ∈ Submodule.span ℚ
    {A | ∃ α'' > α, ∃ h : lam α = lam α'', A = (R α'').submatrix (Tab.cast h) id}

/-- Proposition 20.6: `Π_α`, the rational number with `R_α R_α* = Π_α`. -/
@[expose] def pieceNorm (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜) : ℚ := homInner (R α) (R α)

variable (F) in
/-- Proposition 20.6: `I_α = R_α* V_λ(α)`. -/
@[expose] def piece (R : ∀ α, Matrix (Tab (lam α)) ι ℚ) (α : 𝒜) : Submodule F (ι → F) :=
  (V (lam α) F).map ((R α)ᵀ.map (Rat.cast : ℚ → F)).mulVecLin

end

/-- The operator norm of a rational matrix on `X ⊗ ℝ` for the standard inner products. -/
@[expose] noncomputable def stdNorm (X : Submodule ℚ (ι → ℚ)) (R : Matrix κ ι ℚ) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ x ∈ extQ ℝ X, √((R.map Rat.cast *ᵥ x) ⬝ᵥ R.map Rat.cast *ᵥ x) ≤ c * √(x ⬝ᵥ x)}

/-! ## Tableaux, Pieri maps and the maps of a path (Definitions 20.7, 20.11, 20.14) -/

/-- Definition 20.7 (b): `A ⪯ B`. -/
@[expose] def Word.Prec {l : ℕ} {c : Fin l → ℕ} (A B : Word δ c) : Prop :=
  A.wt = B.wt ∧ ∀ i, Dom (A.pwt i) (B.pwt i)

variable {c : ℕ} {ν ν' : Shape δ}

/-- The representation `𝒯_μ ⊗ ∧^c`. -/
noncomputable abbrev colPairRep (μ : Shape δ) (c : ℕ) : Rep δ (Tab μ × IndexSubset δ c) := (tabRep μ).kron (colRep δ c)

/-- `V_μ ⊗ ∧^c`. -/
@[expose]
def VCol (μ : Shape δ) (c : ℕ) (F : Type*) [Field F] : Submodule F (Tab μ × IndexSubset δ c → F) := tensorSpan (V μ F) ⊤

/-- Definition 20.11: the Pieri map `W_(μ,S)`, the restriction of `pr_μ' ∘ π_(μ,S)` to `V_μ ⊗ ∧^c`. -/
@[expose] noncomputable def pieriW (μ μ' : Shape δ) (S : IndexSubset δ c) :
    Matrix (Tab μ') (Tab μ × IndexSubset δ c) ℚ :=
  pr μ' * (pieriMap μ μ' S).map Int.cast * (pr μ ⊗ₖ 1)

/-- Definition 20.14: `π_α`. -/
@[expose] def Path.π (α : Path ν ν') : Matrix (Tab α.shape) (Tab ν × Tab ν') ℤ := pathMap ν α.shape α.tab

end QL
