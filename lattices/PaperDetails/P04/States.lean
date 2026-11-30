/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Alg.Basic
public import PaperDetails.Common.Blocks
public import PaperDetails.Common.Gram
public import PaperDetails.P04.Numbers
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import PaperDetails.Common.Enumeration

/-! Paper 4, Sections 4, 5.2 and 7.2: states, the operations on them and the operators of Algorithm 7.11, in the
coordinates of Appendix A.2. Bases are written as rows, and operators as Gram matrices. The entries lie in a subfield
`𝕜` of `ℝ`: in `ℝ` for the algorithms as printed, in `ℚ` for the machines. The dictionary between these coordinates and
the printed lattices and operators is `Printed.Coords` (`QLStatement/P04/Lemmas/Coords.lean`); it is proved in
`QL/P04/Printed/State.lean` and, for restriction and descent, in `QL/P04/State/State.lean`. -/

@[expose] public section

namespace QL.P04

open Matrix Real
open scoped MatrixOrder

/-! ## Matrices -/

section
variable {ι κ : Type}

/-- The real matrix of a matrix over a subfield of `ℝ`. -/
def re {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] (A : Matrix ι κ 𝕜) : Matrix ι κ ℝ := A.map (algebraMap 𝕜 ℝ)

/-- A matrix as the vector of its entries, listed row by row. -/
def vec {R : Type} (x : Matrix ι κ R) : ι × κ → R := fun p => x p.1 p.2

variable [Fintype ι] [Fintype κ]

/-- The Frobenius inner product. -/
def frobIp {R : Type} [CommRing R] (x y : Matrix ι κ R) : R := vec x ⬝ᵥ vec y

variable [DecidableEq ι]

/-- The normalized determinant of the lattice with the Gram matrix `G`. -/
noncomputable def ndG (G : Matrix ι ι ℝ) : ℝ := G.det ^ (1 / (2 * Fintype.card ι : ℝ))

end

/-! ## Families of sublattices -/

/-- Bases of the sublattices `Λ_i`: the basis vector `a` lies in block `lev a`, at the position `pos a` in the basis of
this block, and has the coordinates `u a` with respect to the fixed basis of `Λ`. In block `k`, where `Λ_k = ℤ`, the
basis vector is `1` and `u a` plays no role. A block without basis vectors is uniform. -/
structure Fam (n : ℕ) (ι : Type) : Type where
  lev : ι → ℕ
  pos : ι → ℕ
  u : ι → Fin n → ℤ

namespace Fam

variable {n : ℕ} {ι κ : Type}

/-- The family of the basis vectors `e a`. -/
def comap (F : Fam n ι) (e : κ → ι) : Fam n κ := ⟨F.lev ∘ e, F.pos ∘ e, F.u ∘ e⟩

/-- A block `l` with the basis `u` is adjoined. -/
def cons {f : ℕ} (l : ℕ) (u : Fin f → Fin n → ℤ) (F : Fam n ι) : Fam n (Fin f ⊕ ι) :=
  ⟨Sum.elim (fun _ => l) F.lev, Sum.elim Fin.val F.pos, Sum.elim u F.u⟩

/-- The Gram matrix of the basis of `𝒱_(≥j)` for the Euclidean norm; the rows of `B` are the basis of `Λ`. -/
noncomputable def gram (k : ℕ) (F : Fam n ι) (B : Matrix (Fin n) (Fin n) ℝ) : Matrix ι ι ℝ := .of fun a b =>
  if F.lev a = F.lev b then if F.lev a = k then 1
    else ((fun r => (F.u a r : ℝ)) ᵥ* B) ⬝ᵥ ((fun r => (F.u b r : ℝ)) ᵥ* B)
  else 0

end Fam

/-- The columns of the matrices `U_i` that restrictions have removed from the bases (Appendix A.2), each with its
index `i`. The algorithms only hand them on; the machines read them when they draw samples. -/
abbrev Removed (n : ℕ) : Type := List (ℕ × (Fin n → ℤ))

/-- A family of bases with the removed columns of the matrices `U_i`, and the operator `H`. -/
structure Scale (𝕜 : Type) (n : ℕ) : Type where
  r : ℕ
  F : Fam n (Fin r)
  out : Removed n
  H : Matrix (Fin r) (Fin r) 𝕜

/-- The procedure that estimates `a_j(𝚲, H)`, as an oracle. -/
@[reducible] def estSig (𝕜 : Type) (n : ℕ) : Interface := ⟨Scale 𝕜 n, fun _ => ℚ⟩

/-- Estimate `a_j(𝚲, H)`; `e` numbers the basis vectors. -/
def estimate {𝕜 ι : Type} {n r : ℕ} (e : Fin r ≃ ι) (F : Fam n ι) (out : Removed n) (H : Matrix ι ι 𝕜) :
    Alg (estSig 𝕜 n) ℚ :=
  .ask (S := estSig 𝕜 n) ⟨r, F.comap e, out, H.submatrix e e⟩

/-! ## States -/

/-- The data of a state, over a subfield `𝕜` of `ℝ` (Appendix A.2): the index `l`; the matrices `U_i`, given by a basis
`u` of `Λ_l`, the bases `up` of the higher blocks and the removed columns `out`; the Gram matrix `H` of the operator
`H`; and the matrix `S = 𝐁_lᵀ Φ` of the approximate square root. -/
structure State (𝕜 : Type) (n : ℕ) : Type where
  (l f r : ℕ)
  u : Fin f → Fin n → ℤ
  up : Fam n (Fin r)
  out : Removed n
  H : Matrix (Fin f ⊕ Fin r) (Fin f ⊕ Fin r) 𝕜
  S : Matrix (Fin f) (Fin f) 𝕜

/-- `0.99 N ⪯ S Sᵀ ⪯ N` -/
def IsRoot {f : ℕ} (N S : Matrix (Fin f) (Fin f) ℝ) : Prop := (0.99 : ℝ) • N ≤ S * Sᵀ ∧ S * Sᵀ ≤ N

/-- The bound `2^(-n/4-1) e_i γ` of Definition 5.1. -/
noncomputable def Par.low (P : Par) (i : ℕ) : ℝ := 2 ^ (-(P.n : ℝ) / 4 - 1) * P.e i * P.γ

namespace State

section
variable {𝕜 : Type} [Field 𝕜] {n : ℕ} (s : State 𝕜 n)

/-- The family `𝚲`. -/
def fam : Fam n (Fin s.f ⊕ Fin s.r) := s.up.cons s.l s.u

/-- `N = Sch_l(H)` -/
noncomputable def N : Matrix (Fin s.f) (Fin s.f) 𝕜 := sch Sum.inl s.H

/-- `H + Φ Δ Φᵀ` -/
def raised (Δ : Matrix (Fin s.f) (Fin s.f) 𝕜) : Matrix (Fin s.f ⊕ Fin s.r) (Fin s.f ⊕ Fin s.r) 𝕜 :=
  s.H + fromBlocks (s.S * Δ * s.Sᵀ) 0 0 0

/-- The same state over `ℝ`. -/
@[reducible] def real [Algebra 𝕜 ℝ] : State ℝ n := ⟨s.l, s.f, s.r, s.u, s.up, s.out, re s.H, re s.S⟩

/-- `Λ_l` is given by another basis, with the coordinates in the rows of `T`. -/
def rebase (T : Matrix (Fin s.f) (Fin s.f) ℤ) : State 𝕜 n :=
  { s with u := T * Matrix.of s.u, H := fromBlocks (T.map (↑)) 0 0 1 * s.H * (fromBlocks (T.map (↑)) 0 0 1)ᵀ,
           S := T.map (↑) * s.S }

/-- Definition 5.4, noise addition, before the new square root is chosen. -/
def noise (Δ : Matrix (Fin s.f) (Fin s.f) 𝕜) : State 𝕜 n := { s with H := s.raised Δ }

/-- Definition 5.4, restriction to the sublattice generated by the first `j` basis vectors. -/
def restrict {j : ℕ} (h : j ≤ s.f) : State 𝕜 n :=
  ⟨s.l, j, s.r, s.u ∘ Fin.castLE h, s.up, (((List.finRange s.f).map s.u).drop j).map (s.l, ·) ++ s.out,
    s.H.submatrix (Sum.map (Fin.castLE h) id) (Sum.map (Fin.castLE h) id), 0⟩

end

section
variable {𝕜 : Type} [Field 𝕜] {P : Par} (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n)

/-- `x̂ = σ⁻¹ x Φᵀ`, extended by zero. -/
noncomputable def hat (x : Matrix (Fin P.n) (Fin s.f) 𝕜) : Matrix (Fin P.n) (Fin s.f ⊕ Fin s.r) 𝕜 :=
  fromCols ((((P.σ (s.l - 1))⁻¹ : ℚ) : 𝕜) • (x * s.Sᵀ)) 0

/-- `H[x] = S_x̂ (e² I ⊕ H) S_x̂ᵀ`, with the standard basis of `ℝ^n`. -/
noncomputable def ext₀ (x : Matrix (Fin P.n) (Fin s.f) 𝕜) :
    Matrix (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) 𝕜 :=
  shear (s.hat x) * fromBlocks (((P.e (s.l - 1) ^ 2 : ℚ) : 𝕜) • 1) 0 0 s.H * (shear (s.hat x))ᵀ

/-- `H[x]`, with the basis `B` of `Λ`. -/
noncomputable def ext (x : Matrix (Fin P.n) (Fin s.f) 𝕜) :
    Matrix (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) 𝕜 :=
  fromBlocks B 0 0 1 * s.ext₀ x * (fromBlocks B 0 0 1)ᵀ

/-- The family `(Λ, 𝚲)`. -/
def famExt : Fam P.n (Fin P.n ⊕ (Fin s.f ⊕ Fin s.r)) := s.fam.cons (s.l - 1) (1 : Matrix (Fin P.n) (Fin P.n) ℤ)

/-- Definition 5.4, descent at `x`, before the new square root is chosen. -/
noncomputable def descend (x : Matrix (Fin P.n) (Fin s.f) 𝕜) : State 𝕜 P.n :=
  ⟨s.l - 1, P.n, s.f + s.r, (1 : Matrix (Fin P.n) (Fin P.n) ℤ), s.fam.comap finSumFinEquiv.symm, s.out,
    (s.ext B x).submatrix (Sum.map id finSumFinEquiv.symm) (Sum.map id finSumFinEquiv.symm), 0⟩

variable (P) in
/-- The state `l = k`, `H = (e_k²)`, before the square root is chosen. -/
noncomputable def top : State 𝕜 P.n :=
  ⟨P.k, 1, 0, 0, ⟨Fin.elim0, Fin.elim0, Fin.elim0⟩, [], ((P.e P.k ^ 2 : ℚ) : 𝕜) • 1, 0⟩

end

variable {P : Par} (B : Matrix (Fin P.n) (Fin P.n) ℝ) (s : State ℝ P.n)

/-- The Gram matrix of the basis of `Λ_l`. -/
noncomputable def gram : Matrix (Fin s.f) (Fin s.f) ℝ := (s.fam.gram P.k B).toBlocks₁₁

/-- `nd(Λ_l)` -/
noncomputable def ndl : ℝ := ndG (s.gram B)

end State

/-! ## How the data are written -/

section
variable {n : ℕ} {ι 𝕜 : Type} [Enumeration ι] [Enc ι] [Enc 𝕜]

instance : Enc (Fam n ι) := ⟨fun F => enc (F.lev, F.pos, F.u)⟩
instance : Enc (State 𝕜 n) := ⟨fun s => enc (s.l, s.f, s.r, s.u, s.up, s.out, s.H, s.S)⟩

end

/-! ## The numbers and operators of Section 7.2 -/

open scoped Matrix.Norms.L2Operator Kronecker

variable {n f : ℕ}

/-- `t`; this number and the next four are those of (7.2). -/
def tt (h : ℕ) : ℕ := 16 * h
/-- `d₁` -/
def d₁ (f h : ℕ) : ℕ := ⌈(f / h : ℚ)⌉₊
/-- `d₂` -/
def d₂ (f h : ℕ) : ℕ := ⌈(d₁ f h / 2 : ℚ)⌉₊
/-- `b_*` -/
def bst (f h : ℕ) : ℚ := d₂ f h / tt h ^ 2
/-- `Ψ` -/
def Ψ (f h : ℕ) : ℚ := f * d₁ f h / (200 * h * tt h ^ 2)

/-- Operators on `𝒳 = ℝ^n ⊗ ℝ^f`. -/
abbrev Op (n f : ℕ) (R : Type) : Type := Matrix (Fin n × Fin f) (Fin n × Fin f) R

/-- The partial trace over `ℝ^n`. -/
def tr₁ {R : Type} [AddCommMonoid R] (S : Op n f R) : Matrix (Fin f) (Fin f) R := .of fun a b => ∑ i, S (i, a) (i, b)

/-- The partial trace over `ℝ^f`. -/
def tr₂ {R : Type} [AddCommMonoid R] (S : Op n f R) : Matrix (Fin n) (Fin n) R := .of fun i j => ∑ a, S (i, a) (j, a)

/-- `I - Q - I ⊗ Z` -/
def slack {R : Type} [CommRing R] (Q : Op n f R) (Z : Matrix (Fin f) (Fin f) R) : Op n f R :=
  1 - Q - (1 : Matrix (Fin n) (Fin n) R) ⊗ₖ Z

/-- (7.4) is the case `a = 1/2`, `b = 24`, `c = 40` (`GoodV`). -/
def GoodBy (a b c : ℝ) (h : ℕ) (Q S : Op n f ℝ) (v : Matrix (Fin n) (Fin f) ℝ) : Prop :=
  a * S.trace ≤ frobIp v v ∧ quad Q (vec v) ≤ b * S.trace ∧ ‖v‖ ^ 2 ≤ c * f * h

@[inherit_doc GoodBy] abbrev GoodV (h : ℕ) (Q S : Op n f ℝ) (v : Matrix (Fin n) (Fin f) ℝ) : Prop :=
  GoodBy (1 / 2) 24 40 h Q S v

end QL.P04
