/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.Two.Sivp

/-! TRUSTED; no machine here. Paper 3, Sections 17.2 and 18.1: the parameters of Peel; Peel and the algorithm
`ℛ` as they are printed, with real numbers, exact samples and exact signs. -/

public section

namespace QL.P03

open P02 Euclid Real
open QL.Common (Ask query)

variable {F V : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {S : Interface}

/-! ## Parameters -/

/-- P03 (17.2): the number `ω`. -/
@[expose] noncomputable def omega (nb : ℕ) : ℝ := √(log (2 * nb + 4) / π)

/-- The number `c₀`. -/
@[expose] noncomputable def cZero : ℝ := 1 / 2 * logb 2 (8 * π)

namespace PeelPar

variable (P : PeelPar n)

/-- P03 Convention 17.7, without `𝒜`. For `n` only `r_* < n` is needed. -/
structure Valid : Prop where
  le : n ≤ P.nb
  one_le : 1 ≤ P.γ
  rstar_le : rstar P.nb ≤ P.r₁
  lt : P.r₁ < n
  pow : 8.3 * omega P.nb * P.r₁ * P.γ ≤ 2 ^ P.w
  seven : 7 ≤ P.w

/-- The number `w' = w (1 + 1/(r_* - 1))`. -/
@[expose] noncomputable def w' : ℝ := P.w * (1 + 1 / (rstar P.nb - 1))

/-- The number `j₁ = n - r₁` of iterations of step 1. -/
@[expose] def j₁ : ℕ := n - P.r₁

end PeelPar

/-- `o` is a solution of SIVP within `γ` for the lattice with the basis `C`. -/
@[expose] def IsSivp (φ : V → F) (γ : ℝ) (C : List V) (o : Option (List V)) : Prop :=
  ∃ v ∈ o, IsFull (spannedLattice (φ ∘ C.get)) (φ ∘ v.get) ∧
    ∀ x ∈ v, ‖φ x‖ ≤ γ * successiveMinimum (spannedLattice (φ ∘ C.get)) C.length

/-- `𝒜` solves SIVP within `γ` in every rank `r ≤ r₁`, except with probability `2^(-r)`. -/
@[expose] def SolvesSivp (𝒜 : List (QVec n) → PMF (Option (List (QVec n)))) (γ : ℝ) (r₁ : ℕ) : Prop :=
  ∀ C, Indep C → C ≠ [] → C.length ≤ r₁ → (𝒜 C).toOuterMeasure {o | ¬IsSivp toSpace γ C o} ≤ 2⁻¹ ^ C.length

/-! ## Algorithm 17.9 -/

/-- P03 Definition 17.8: the number `U(M)`. -/
@[expose] noncomputable def relU (X M : Submodule ℤ F) : ℝ := logb 2 (normalizedDet M / normalizedDet X)

/-- The numbers of Algorithm 17.9 for `t = t₊`. Here `C` is a basis of the block `M` or, for the width of a dual step,
of `M^*`, and `nd(M^*) = 1/nd(M)`. -/
@[expose] noncomputable def Rules.ideal (P : PeelPar n) (t : ℝ) (X : Submodule ℤ F) (φ : V → F) : Rules V ℝ where
  val := id
  om2 := omega P.nb ^ 2
  first h := (2 ^ t * normalizedDet X / √(n - h.length : ℕ)) ^ 2
  width h _ C := (2 ^ P.w * normalizedDet (spannedLattice (φ ∘ C.get)) / √(n - h.length : ℕ)) ^ 2
  prob _ C := min 1 (2 ^ n * max (t - P.w' - relU X (spannedLattice (φ ∘ C.get))) 0)
  last _ C := (2 ^ P.w * normalizedDet (spannedLattice (φ ∘ C.get))) ^ 2

/-- The sign `-` with probability `p`. -/
@[expose] noncomputable def sign (p : ℝ) : PMF Bool :=
  .ofFintype (fun b => bif b then 1 - min 1 (.ofReal p) else min 1 (.ofReal p))
    (by simp [tsub_add_cancel_of_le])

/-- The queries: a basis and a squared width; a probability; an input of `𝒜`. -/
abbrev idealSig (n : ℕ) : Interface :=
  ⟨(List (QVec n) × ℝ) ⊕ ℝ ⊕ List (QVec n),
    Sum.elim (fun _ => QVec n) (Sum.elim (fun _ => Bool) fun _ => Option (List (QVec n)))⟩

/-- Exact discrete Gaussian samples, exact signs, and the algorithm `𝒜`. -/
@[expose] noncomputable def idealAnswers (𝒜 : List (QVec n) → PMF (Option (List (QVec n)))) :
    ∀ q, PMF ((idealSig n).Answer q) :=
  Sum.rec (fun q => (cosetLaw (latL q.1) √q.2 0).map (β := QVec n) (Function.invFun toSpace)) (Sum.rec sign 𝒜)

/-- The subroutines of Peel are calls. -/
@[expose] def idealSubs (S : Interface) (n : ℕ) : Subs (S ⊞ idealSig n) (QVec n) ℝ where
  draw C s := .ask (S := S ⊞ idealSig n) (.inr (.inl (C, s)))
  flip p := .ask (S := S ⊞ idealSig n) (.inr (.inr (.inl p)))
  sivp C := .ask (S := S ⊞ idealSig n) (.inr (.inr (.inr C)))

/-- The calls of `𝒜`. -/
@[expose] def isSivpCall : (S ⊞ idealSig n).Query → Bool :=
  Sum.elim (fun _ => false) (Sum.elim (fun _ => false) Sum.isRight)

/-- The computations of Peel on `t₊ = t` and the basis `B` of the lattice `X` with the basis `Θ`. -/
@[expose] noncomputable def idealDesk [∀ h k, (smithTask h k).Method] (P : PeelPar n) (t : ℝ) (Θ B : List (QVec n)) :
    Desk (Vec (Fin n)) (QVec n) ℝ := .rat (.ideal P t (latL Θ) toSpace) Θ B

/-! ## Algorithm 18.2 -/

/-- The algorithm `ℛ` is run on the matrix with the columns `B`. -/
@[expose] def transDirect (B : List (QVec n)) (T : ℚ) : Alg (Ask TransQ TransA) (Option (TransOut n)) := do
  let o ← query (O := TransA) ⟨n, .of fun i j => B.getD j 0 i, T⟩
  pure (o.map (Sum.map List.ofFn id))

/-- P03 Convention 18.1: `T i = 2^t nd(X)` with `a - h - 1.01 ≤ t ≤ a - h - 1`, in the round with `a = a_* + i`. -/
@[expose] def IdealLevels (g g' : ℚ) (X : Submodule ℤ F) (T : ℕ → ℚ) : Prop := ∀ i : ℕ, 1 ≤ i → (T i : ℝ) ∈
  Set.Icc (2 ^ (astar g g' + i - logb 2 g - 1.01) * normalizedDet X)
    (2 ^ (astar g g' + i - logb 2 g - 1) * normalizedDet X)

end QL.P03
