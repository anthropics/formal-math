/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Filtration
public import QLStatement.P01.Text.Three.Maps

/-! TRUSTED; no machine here. Section 21 of paper 1: the notions of Definition 21.3 and Sections 21.2, 21.3, for the
theorems that carry the mark `PAPER` (`QL/P01/Square`). The minors `D_c`, `D_λ` are in `Text/Three/Maps`, the tensors
`σ_α` in `Lemmas/Descent/Square`.

A partition is a shape `lam : Shape D` for some `D`. The space `V_λ(ℂ^n)` is `VW n lam.len ℂ`, which is
zero if `λ` has more than `n` parts. Where the chart occurs, `δ = g + l`, and `u` has `l` rows and `g` columns. -/

public section

namespace QL.Square

open Matrix Module Shape

/-! ## The affine chart -/

section

variable {R : Type*} [CommRing R] {g l : ℕ}

/-- Definition 21.3: `γ_u = 1 + ∑ u_ba ε_ba`, the block matrix `(1 0; u 1)`. -/
@[expose] def gam (u : Matrix (Fin l) (Fin g) R) : Matrix (Fin (g + l)) (Fin (g + l)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 0 u 1)

/-- Definition 21.3: `ξ(u) = γ_u e_[g]`. -/
@[expose] def xi (u : Matrix (Fin l) (Fin g) R) : IndexSubset (g + l) g → R :=
  fun S => compound g (gam u) S (head (Nat.le_add_right g l))

/-- Definition 21.3: `ξ(u)^m`. -/
@[expose] noncomputable def xiPow (hg : g ∈ Set.Ioo 0 (g + l)) (m : ℕ) (u : Matrix (Fin l) (Fin g) R) :
    Tab (m • ω (g + l) g) → R := fun A => ∏ i, xi u ((powEquiv hg m).symm A i)

open Polynomial in
/-- After Theorem 21.2: the value of the form `f ∘ R_α` at `ξ(u)^m ⊗ ξ(u + t w)^m`, a polynomial in `t`. -/
@[expose] noncomputable def alongLine {F : Type} [Field F] {m : ℕ} {hg : g ∈ Set.Ioo 0 (g + l)} (α : Alpha hg m)
    (f : Tab α.nu → F) (u w : Matrix (Fin l) (Fin g) F) : F[X] :=
  (fun B => C (f B)) ⬝ᵥ (α.R.map fun x => C (x : F)) *ᵥ
    tensorOfTwo (xiPow hg m (u.map C)) (xiPow hg m (u.map C + (X : F[X]) • w.map C))

end

/-! ## Norms of tensors; the spaces `𝖷_λ` -/

section

variable {ι : Type} [Fintype ι] {D g l : ℕ}

/-- Section 21.2: the length `|x|` for the standard Hermitian inner product; for a tensor, the Frobenius norm. -/
@[expose] noncomputable def len (x : ι → ℂ) : ℝ := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖

/-- Section 21.2: the standard Hermitian inner product `⟨x, y⟩`, linear in the first argument. -/
@[expose] def inn (x y : ι → ℂ) : ℂ := x ⬝ᵥ star y

/-- An orthonormal family. -/
@[expose] def Orthon {P : Type} [DecidableEq P] (a : P → ι → ℂ) : Prop :=
  ∀ i j, inn (a i) (a j) = if i = j then 1 else 0

/-- Section 21.2: a singular value decomposition `σ = ∑ s_i a_i ⊗ b_i`, with `s_i > 0` and orthonormal families `a`,
`b`. -/
structure IsSVD {κ P : Type} [Fintype κ] [DecidableEq P] [Fintype P] (σ : ι × κ → ℂ) (s : P → ℝ) (a : P → ι → ℂ)
    (b : P → κ → ℂ) : Prop where
  pos : ∀ i, 0 < s i
  left : Orthon a
  right : Orthon b
  eq : σ = ∑ i, (s i : ℂ) • tensorOfTwo (a i) (b i)

/-- Section 21.2: the operator norm `‖σ‖_∞`, the largest singular value. -/
@[expose] noncomputable def opNorm {κ : Type} [Fintype κ] [DecidableEq κ] (σ : ι × κ → ℂ) : ℝ := sing σ 0

/-- The orthogonal projection onto `V_λ(ℂ^n)`. -/
@[expose] noncomputable def prAt (n : ℕ) (lam : Shape D) : Matrix (Word n lam.len) (Word n lam.len) ℂ :=
  (projOf (VW n lam.len ℚ)).map Rat.cast

/-- After Fact 21.5: `N_λ(m) = dim V_λ'(ℂ^m)`. The column lengths of the conjugate partition are the rows of `λ`. -/
@[expose] noncomputable def Ndim (lam : Shape D) (m : ℕ) : ℕ := Module.finrank ℚ (VW m lam ℚ)

/-- Fact 21.5: the hook length of the box in row `r` and column `j` (from 0) counts the box, those to its right and
those below it. -/
@[expose] def hook (lam : Shape D) (r j : ℕ) : ℕ := 1 + (lam.row r - (j + 1)) + (lam.colLen j - (r + 1))

/-- After Fact 21.5: `𝖷_λ = Hom(V_λ(ℂ^g), V_λ(ℂ^l))`. An element is a matrix that vanishes on the orthogonal complement
of `V_λ(ℂ^g)`, written as the vector of its entries; then `⟨Z, Z'⟩ = Tr (Z'* Z)` is `inn Z Z'`. -/
@[expose] noncomputable def Xsp (g l : ℕ) (lam : Shape D) : Submodule ℂ (Word l lam.len × Word g lam.len → ℂ) :=
  tensorSpan (VW l lam.len ℂ) (VW g lam.len ℂ)

/-- After Fact 21.5: the element `V_λ(u)` of `𝖷_λ` that a matrix `u : ℂ^g → ℂ^l` induces. -/
@[expose] noncomputable def Vmap (lam : Shape D) (u : Matrix (Fin l) (Fin g) ℂ) : Word l lam.len × Word g lam.len → ℂ :=
  fun p => (wordMat lam.len u * prAt g lam) p.1 p.2

end

/-! ## Finite subsets of an orbit -/

/-- Lemma 21.8: `X` is an irreducible unitary representation of `G`. -/
structure IsIrredUnitary {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι ℂ) (X : Submodule ℂ (ι → ℂ)) : Prop extends IsIrred ρ X where
  unitary : ∀ γ, ρ γ ∈ unitaryGroup ι ℂ

end QL.Square
