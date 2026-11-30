/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Sums
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! TRUSTED; no machine here. Weighted flags, the Hilbert–Mumford weight and isotypic components of tensor powers
(paper 1, 25.7 to 25.14). Nothing is assumed. The space `U_ℂ` is `ℂ^δ`, and a basis is given by the invertible matrix
whose columns are its vectors. -/

public section

namespace QL

open Matrix Module Finset Submodule Filter Topology

variable {δ : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## Weighted flags -/

/-- The vector `e_a` of the basis `B`. -/
abbrev basisVec {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] (B : GL ι F) (a : ι) : ι → F := B.1.col a

/-- Definition 25.7, first item: a weighted flag `(X_k, x_k)_(k ≤ ℓ)`. The data are extended by `X_k = U_ℂ` for `k ≥ ℓ`
and `x_k = 0` for `k ∉ {1, …, ℓ}`. -/
@[ext] structure WFlag (δ : ℕ) where
  /-- the length `ℓ` -/
  len : ℕ
  /-- the subspaces `X_k` -/
  X : ℕ → Submodule ℂ (Fin δ → ℂ)
  /-- the numbers `x_k` -/
  x : ℕ → ℝ
  X_zero : X 0 = ⊥
  X_top : ∀ k, len ≤ k → X k = ⊤
  X_lt : ∀ k < len, X k < X (k + 1)
  x_lt : ∀ k, 1 ≤ k → k < len → x (k + 1) < x k
  x_out : ∀ k, k = 0 ∨ len < k → x k = 0

namespace WFlag

variable (ξ ρ : WFlag δ)

/-- `g_k = dim X_k`. -/
@[expose] noncomputable def dim (k : ℕ) : ℕ := finrank ℂ (ξ.X k)

/-- The index `k` with `g_(k-1) ≤ a < g_k`. -/
@[expose] noncomputable def block (a : ℕ) : ℕ := sInf {k | a < ξ.dim k}

/-- `ξ⁺`: the nonincreasing vector in which `x_k` occurs `g_k - g_(k-1)` times; with indices from 0, its coordinate at
`a` is `x_k` for `g_(k-1) ≤ a < g_k`. -/
@[expose] noncomputable def plus (a : Fin δ) : ℝ := ξ.x (ξ.block a)

/-- Definition 25.7, first item: `‖ξ‖`, the Euclidean norm of `ξ⁺`. -/
@[expose] noncomputable def norm : ℝ := √(ξ.plus ⬝ᵥ ξ.plus)

/-- Definition 25.7, second item: the basis `B` is compatible with `ξ`, that is, every `X_k` is spanned by a subset of
it. -/
@[expose] def Compatible (B : GL (Fin δ) ℂ) : Prop := ∀ k, ∃ s : Set (Fin δ), ξ.X k = span ℂ (basisVec B '' s)

/-- The index `k` with `e_a ∈ X_k ∖ X_(k-1)`. -/
@[expose] noncomputable def index (B : GL (Fin δ) ℂ) (a : Fin δ) : ℕ := sInf {k | basisVec B a ∈ ξ.X k}

/-- `x_B(ξ)`: the coordinate `x_k` at the indices `a` with `e_a ∈ X_k ∖ X_(k-1)`. -/
@[expose] noncomputable def coord (B : GL (Fin δ) ℂ) (a : Fin δ) : ℝ := ξ.x (ξ.index B a)

/-- Definition 25.7, third item: the scalar product `⟨ξ, ρ⟩` of two weighted flags. -/
@[expose] noncomputable def inner : ℝ :=
  ∑ k ∈ Icc 1 ξ.len, ∑ j ∈ Icc 1 ρ.len, ξ.x k * ρ.x j * finrank ℂ (↥(ξ.X k ⊓ ρ.X j) ⧸
    (ξ.X (k - 1) ⊓ ρ.X j ⊔ ξ.X k ⊓ ρ.X (j - 1)).submoduleOf (ξ.X k ⊓ ρ.X j))

/-- The column lengths of `μ` are among the numbers `g_k`. -/
@[expose] def Fits (μ : Shape δ) : Prop := ∀ i, ∃ k ∈ Icc 1 ξ.len, ξ.dim k = μ.len i

/-- Definition 25.8, first item: `p` is a tensor `𝗉_μ(ξ) = ⨂_i w_i`, where `w_i` spans `∧^(c_i) X_k` for the `k` with
`g_k = c_i`. -/
@[expose] def IsTensor (μ : Shape δ) (p : Tab μ → ℂ) : Prop :=
  ∃ w : ∀ i, IndexSubset δ (μ.len i) → ℂ,
    (∀ i, ∃ k ∈ Icc 1 ξ.len, ξ.dim k = μ.len i ∧ span ℂ {w i} = wedgeSpan (μ.len i) (ξ.X k)) ∧ p = tensorOfFamily w

/-- After Definition 25.7: the span of the tensors `⨂_i (u_i1 ∧ … ∧ u_ic_i)` with `u_ij ∈ X_k(i,j)` and
`∑ x_k(i,j) ≥ t`; the numbers `c_i` are `d i`. -/
@[expose] def wordFil (d : ι → ℕ) (t : ℝ) : Submodule ℂ (Word δ d → ℂ) :=
  span ℂ {y | ∃ (k : ∀ i, Fin (d i) → ℕ) (u : ∀ i, Fin (d i) → Fin δ → ℂ),
    (∀ i j, k i j ∈ Icc 1 ξ.len ∧ u i j ∈ ξ.X (k i j)) ∧ t ≤ ∑ i, ∑ j, ξ.x (k i j) ∧
      y = tensorOfFamily fun i => wedge (u i)}

end WFlag

/-! ## The Hilbert–Mumford weight -/

/-- The real number `⟨σ, x⟩`. -/
@[expose] def wtDot (σ : Fin δ → ℕ) (x : Fin δ → ℝ) : ℝ := (fun a => (σ a : ℝ)) ⬝ᵥ x

namespace Rep

variable (τ : Rep δ ι)

/-- The coordinates of `z` in the basis `τ(B) e_i` of weight vectors for the diagonal torus of the basis `B`. -/
noncomputable abbrev coords {F : Type*} [Field F] (B : GL (Fin δ) F) (z : ι → F) : ι → F := τ.mat (B⁻¹).1 *ᵥ z

/-- Definition 25.7, last item: `Σ_B(z)`, the weights of the nonzero weight components of `z` for the diagonal torus of
the basis `B`. -/
@[expose] def weights (B : GL (Fin δ) ℂ) (z : ι → ℂ) : Set (Fin δ → ℕ) := {σ | τ.part σ (τ.coords B z) ≠ 0}

/-- `min {⟨σ, x⟩ : σ ∈ Σ_B(z)}`. -/
@[expose] noncomputable def minWt (B : GL (Fin δ) ℂ) (x : Fin δ → ℝ) (z : ι → ℂ) : ℝ :=
  sInf ((wtDot · x) '' τ.weights B z)

/-- Definition 25.7, last item: the Hilbert–Mumford weight `w(z, ξ)`, taken for a chosen compatible basis. -/
@[expose] noncomputable def hmWeight (z : ι → ℂ) (ξ : WFlag δ) : ℝ :=
  τ.minWt (Classical.epsilon ξ.Compatible) (ξ.coord (Classical.epsilon ξ.Compatible)) z

end Rep

/-- Definition 25.10: `ξ` is optimal for `y`. -/
structure WFlag.Optimal {ν : Shape δ} (ξ : WFlag δ) (y : Tab ν → ℂ) : Prop where
  self : (tabRep ν).hmWeight y ξ = ξ.norm ^ 2
  le : ∀ ρ : WFlag δ, (tabRep ν).hmWeight y ρ ≤ ξ.inner ρ

/-! ## Rational representations, one-parameter subgroups -/

/-- The regular functions on `GL_δ(ℂ)`: the polynomials in the entries of `g` and in `1 / det g`. -/
@[expose] noncomputable def regularFun (δ : ℕ) : Subalgebra ℂ (GL (Fin δ) ℂ → ℂ) :=
  Algebra.adjoin ℂ (insert (fun g => g.1.det⁻¹) (Set.range fun (p : Fin δ × Fin δ) g => g.1 p.1 p.2))

theorem regularFun.entry_mem (a b : Fin δ) : (fun g => g.1 a b) ∈ regularFun δ :=
  Algebra.subset_adjoin (.inr ⟨(a, b), rfl⟩)

/-- A finite-dimensional rational representation of `GL_δ(ℂ)`, in a basis: the entries of the action are regular
functions. -/
structure RatRep (δ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- the action -/
  act : GL (Fin δ) ℂ →* Matrix ι ι ℂ
  regular (i j : ι) : (act · i j) ∈ regularFun δ

/-- A polynomial representation as a rational representation. -/
@[expose] noncomputable def Rep.toRat (ρ : Rep δ ι) : RatRep δ ι where
  act :=
    { toFun g := ρ.mat g.1
      map_one' := ρ.mat_one
      map_mul' g g' := ρ.mat_mul g.1 g'.1 }
  regular i j := by
    change (fun g : GL (Fin δ) ℂ => evalAt g.1 (ρ.coef i j)) ∈ _
    induction ρ.coef i j using MvPolynomial.induction_on with
    | C a => simpa only [evalAt, MvPolynomial.eval₂Hom_C] using! intCast_mem (regularFun δ) a
    | add p q hp hq => simpa using! add_mem hp hq
    | mul_X p a hp => simpa [evalAt] using! mul_mem hp (regularFun.entry_mem a.1 a.2)

/-- A one-parameter subgroup `ℂˣ → GL_δ(ℂ)`: a homomorphism whose entries are Laurent polynomials. -/
structure OnePS (δ : ℕ) where
  /-- the homomorphism -/
  hom : ℂˣ →* GL (Fin δ) ℂ
  laurent : ∃ (k : ℕ) (P : Matrix (Fin δ) (Fin δ) (Polynomial ℂ)), ∀ t : ℂˣ,
    (hom t).1 = ((t : ℂ) ^ k)⁻¹ • P.map (Polynomial.eval (t : ℂ))

/-- `θ` is diagonal in the basis `B` with the exponents `x`. -/
@[expose] def OnePS.DiagIn (θ : OnePS δ) (B : GL (Fin δ) ℂ) (x : Fin δ → ℤ) : Prop :=
  ∀ (t : ℂˣ) (a : Fin δ), (θ.hom t).1 *ᵥ basisVec B a = (t : ℂ) ^ x a • basisVec B a

/-- Definition 25.8, second item: `ξ` is the weighted flag `[θ]`. -/
@[expose] def OnePS.HasFlag (θ : OnePS δ) (ξ : WFlag δ) : Prop :=
  ∃ B x, θ.DiagIn B x ∧ ξ.Compatible B ∧ ξ.coord B = fun a => (x a : ℝ)

/-- `t → 0` in `ℂˣ`. -/
@[expose] noncomputable def unitsZero : Filter ℂˣ := comap Units.val (𝓝 0)

namespace RatRep

variable (ρ : RatRep δ ι)

/-- `θ(t) x → 0` as `t → 0`. -/
@[expose] def Contracts (θ : OnePS δ) (x : ι → ℂ) : Prop := Tendsto (fun t => ρ.act (θ.hom t) *ᵥ x) unitsZero (𝓝 0)

/-- Definition 25.12: `0` does not lie in the closure of the orbit of `x` under the special linear group. -/
@[expose] def SLSemistable (x : ι → ℂ) : Prop :=
  0 ∉ closure {y | ∃ g : GL (Fin δ) ℂ, g.1.det = 1 ∧ y = ρ.act g *ᵥ x}

/-- A polynomial function on the space of `ρ` is invariant. -/
@[expose] def IsInvariant (I : MvPolynomial ι ℂ) : Prop :=
  ∀ (g : GL (Fin δ) ℂ) (x : ι → ℂ), MvPolynomial.eval (ρ.act g *ᵥ x) I = MvPolynomial.eval x I

end RatRep

/-- The `λ`-isotypic component of `y^(⊗ j) ∈ V_ν^(⊗ j)`. -/
noncomputable abbrev powPart {ν : Shape δ} (y : Tab ν → ℂ) (j : ℕ) (lam : Shape δ) : (Fin j → Tab ν) → ℂ :=
  isoPart ((tabRep ν).pow j) (tensorPowerSpan (V ν ℚ) j) lam (tensorPowerVector y j)

/-- After Proposition 25.14: the moment polytope of `y`, the closure of the set of all `λ' / j` such that the
`λ'`-isotypic component of `y^(⊗ j)` is not zero. -/
@[expose] def momentPolytope {ν : Shape δ} (y : Tab ν → ℂ) : Set (EuclideanSpace ℝ (Fin δ)) :=
  closure {x | ∃ j : ℕ, 1 ≤ j ∧ ∃ lam : Shape δ, powPart y j lam ≠ 0 ∧ ∀ a, x a = lam a / j}

/-! ## The instability flag of Kempf (text after Definition 25.12) -/

/-- `θ` is a one-parameter subgroup of the special linear group, not the trivial one, and `ρ = [θ]`. -/
structure OnePS.IsSpecial (θ : OnePS δ) (ρ : WFlag δ) : Prop where
  det : ∀ t, (θ.hom t).1.det = 1
  hasFlag : θ.HasFlag ρ
  norm_pos : 0 < ρ.norm

/-- `θ` contracts `y`, and it maximizes `w(y, [θ]) / ‖[θ]‖` among the one-parameter subgroups of the special linear
group: `ρ = [θ]` is the instability flag of Kempf. -/
structure OnePS.IsKempf {ν : Shape δ} (θ : OnePS δ) (ρ : WFlag δ) (y : Tab ν → ℂ) : Prop extends θ.IsSpecial ρ where
  contracts : (tabRep ν).toRat.Contracts θ y
  le : ∀ (θ' : OnePS δ) (ρ' : WFlag δ), θ'.IsSpecial ρ' →
    (tabRep ν).hmWeight y ρ' / ρ'.norm ≤ (tabRep ν).hmWeight y ρ / ρ.norm

end QL
