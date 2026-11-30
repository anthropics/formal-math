/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.MV13.Voronoi
public import PaperDetails.P04.States

/-! TRUSTED; no machine here. Paper 4, Appendices A.1 to A.3: how the machines make the choices of the algorithms, with
precision `ν`. In the marks, Appendix A is Section 9. -/

public section

namespace QL.P04

open Matrix

variable {S : Interface} {n f : ℕ}

/-! ## Appendix A.1: rational linear algebra -/

/-- The matrix `E = Uᵀ diag(r_l)`. -/
@[expose] def ldlRoot (ν : ℕ) (A : Matrix (Fin f) (Fin f) ℚ) : Matrix (Fin f) (Fin f) ℚ := (cholBelow ν A)ᵀ

section
variable {ι κ : Type}

/-- The entries are rounded to multiples of `2^(-ν)`. -/
@[expose] def roundMat (ν : ℕ) (A : Matrix ι κ ℚ) : Matrix ι κ ℚ := A.map fun y => round (2 ^ ν * y) / 2 ^ ν

variable [Fintype ι] [DecidableEq ι]

/-- The rotation in the plane of the coordinates `p` and `q` with cosine `c` and sine `s`. -/
@[expose] def rot {R : Type} [Ring R] (p q : ι) (c s : R) : Matrix ι ι R :=
  ((1 : Matrix ι ι R).updateCol p (Pi.single p c - Pi.single q s)).updateCol q (Pi.single p s + Pi.single q c)

/-- The cosine of the double angle of the rotation, from `d = M_qq - M_pp` and `m = 2 M_pq`. -/
@[expose] def cosTwo (μ : ℕ) (d m : ℚ) : ℚ := (if d < 0 then -1 else 1) * sqrtBelow (2 * μ) (d ^ 2 / (d ^ 2 + m ^ 2))

/-- The Jacobi rotation that annihilates the entry `(p, q)`, up to errors of the order `2^(-μ)`. -/
@[expose] def rotApx (μ : ℕ) (M : Matrix ι ι ℚ) (p q : ι) : Matrix ι ι ℚ :=
  rot p q (sqrtBelow μ ((1 + cosTwo μ (M q q - M p p) (2 * M p q)) / 2))
    ((if M p q < 0 then -1 else 1) * sqrtBelow μ ((1 - cosTwo μ (M q q - M p p) (2 * M p q)) / 2))

/-- The place of an off-diagonal entry of largest absolute value. -/
@[expose] def pivot [Enumeration ι] (M : Matrix ι ι ℚ) : Option (ι × ι) :=
  ((Enumeration.list : List (ι × ι)).filter fun x => x.1 ≠ x.2).argmax fun x => |M x.1 x.2|

/-- A number `b` with `‖A‖_F ≤ 2^b`. -/
@[expose] def normExp (A : Matrix ι ι ℚ) : ℕ := ⌈(Aᵀ * A).trace⌉₊.size

/-- The number of rotations. -/
@[expose] def rotations (ν : ℕ) (A : Matrix ι ι ℚ) : ℕ := Fintype.card ι ^ 2 * (ν + normExp A + 1)

/-- The product `V` of the rotations and the matrix `M` that they have made nearly diagonal. -/
abbrev Eigen (ι : Type) : Type := Matrix ι ι ℚ × Matrix ι ι ℚ

/-- The approximate eigenvalues. -/
@[expose] def Eigen.values (E : Eigen ι) : ι → ℚ := E.2.diag

/-- The rotation `R` is applied, and the matrices are rounded to multiples of `2^(-μ)`. -/
@[expose]
def Eigen.turn (μ : ℕ) (E : Eigen ι) (R : Matrix ι ι ℚ) : Eigen ι := (roundMat μ (E.1 * R), roundMat μ (Rᵀ * E.2 * R))

/-- The function `φ` is applied to the approximate eigenvalues. -/
@[expose] def Eigen.apply (E : Eigen ι) (φ : ℚ → ℚ) : Matrix ι ι ℚ := E.1 * diagonal (fun i => φ (E.values i)) * E.1ᵀ

/-- An approximation of the positive part. -/
@[expose] def Eigen.pos (E : Eigen ι) : Matrix ι ι ℚ := E.apply (max · 0)

/-- An approximation of the positive semidefinite square root. -/
@[expose] def Eigen.sqrt (ν : ℕ) (E : Eigen ι) : Matrix ι ι ℚ := E.apply fun x => sqrtBelow ν (max x 0)

/-- An approximation from below of the projection onto the eigenvectors with positive eigenvalues. -/
@[expose] def Eigen.proj (ν : ℕ) (E : Eigen ι) : Matrix ι ι ℚ := E.apply fun x => if 0 < x then 1 - 3 / 2 ^ ν else 0

/-- An approximation of the operator norm. -/
@[expose] def Eigen.norm (E : Eigen ι) : ℚ := Finset.univ.fold max 0 fun i => |E.values i|

/-- The Jacobi rotation that annihilates an off-diagonal entry of largest absolute value. -/
@[expose] def rotate [Enumeration ι] [Enc ι] (μ : ℕ) (E : Eigen ι) : Alg S (Eigen ι) := do
  let E ← Alg.step [9, 1, 1] E
  match ← Alg.step [9, 1, 2] (pivot E.2) with
  | none => return E
  | some x => return E.turn μ (← Alg.step [9, 1, 3] (roundMat μ (rotApx μ E.2 x.1 x.2)))

/-- Appendix A.1, Jacobi's method; rotations and matrices are rounded to multiples of `2^(-2ν)`. -/
@[expose] def diagonalize [Enumeration ι] [Enc ι] (ν : ℕ) (A : Matrix ι ι ℚ) : Alg S (Eigen ι) :=
  .forEach (List.range (rotations ν A)) (1, roundMat (2 * ν) A) fun _ => rotate (2 * ν)

end

/-! ## Appendix A.1: the proof of Lemma 2.5 -/

/-- `β₁²` -/
@[expose] def first (G : Matrix (Fin n) (Fin n) ℚ) : ℚ := ∑ i, if i.1 = 0 then G i i else 0

/-- The largest index `l` with `β_l ≤ β₁`. -/
@[expose] def lastSmall (G : Matrix (Fin n) (Fin n) ℚ) : ℕ :=
  (Finset.univ.filter fun i => gsSq G i ≤ first G).sup fun i => i.1 + 1

theorem lastSmall_le (G : Matrix (Fin n) (Fin n) ℚ) : lastSmall G ≤ n := Finset.sup_le fun i _ => i.2

/-- The Gram matrix of `b_1, …, b_l`, divided by `β₁²`. -/
@[expose] def leadGram (G : Matrix (Fin n) (Fin n) ℚ) {l : ℕ} (h : l ≤ n) : Matrix (Fin l) (Fin l) ℚ :=
  (first G)⁻¹ • lead G h

/-- The proof of Lemma 2.5 (Appendix A.1), from the matrix `G` on: the coefficients of `u` in `b_1, …, b_l`. The
lattice that the columns of `E₀` generate is given to [MV13] by its Gram matrix. -/
@[expose] noncomputable def shortLead (n : ℕ) {l : ℕ} (G : Matrix (Fin l) (Fin l) ℚ) : Alg S (Fin l → ℤ) := do
  let E ← Alg.step [2, 5, 5] (ldlRoot 14 G)
  let E₀ ← Alg.step [2, 5, 6] (roundMat (5 * n ^ 2 + 10) Eᵀ)
  let Q ← Alg.step [2, 5, 7] (E₀ᵀ * E₀)
  MV13.svp Q (MV13.fastCell Q)

/-- The same from the Gram matrix `Γ` of the reduced basis `b_1, …, b_n` on. -/
@[expose] noncomputable def shortReduced (Γ : Matrix (Fin n) (Fin n) ℚ) : Alg S (Fin n → ℤ) := do
  let l : Fin (n + 1) ← Alg.step [2, 5, 3] ⟨lastSmall Γ, Nat.lt_succ_of_le (lastSmall_le Γ)⟩
  let c ← shortLead n (← Alg.step [2, 5, 4] (leadGram Γ l.is_le))
  return resizeVec n c

/-- The algorithm of Lemma 2.5: the coordinates of `u`; the rows of `B` are the basis. -/
@[expose] noncomputable def shortVector (B : Matrix (Fin n) (Fin n) ℚ) : Alg S (Fin n → ℤ) := do
  let Γ ← Alg.step [2, 5, 1] (B * Bᵀ)
  let T ← lllText Γ
  let c ← shortReduced (← Alg.step [2, 5, 2] (rowsGram Γ T))
  Alg.step [2, 5, 8] (c ᵥ* T)

/-! ## Appendices A.2 and A.3: the choices -/

/-- Appendix A.2: the matrix `S`, from a matrix `E = Uᵀ diag(r_l)`, with entries in `2^(-ν) ℤ`. -/
@[expose] def chooseRoot (ν : ℕ) (N : Matrix (Fin f) (Fin f) ℚ) : Alg S (Matrix (Fin f) (Fin f) ℚ) := do
  let E ← Alg.step [9, 2, 1] (ldlRoot ν ((199 / 200 : ℚ) • N))
  Alg.step [9, 2, 2] (roundMat ν E)

/-- The coordinates, for the approximate eigenvalues `d`, of an eigenvector with a small eigenvalue, or else of a linear
combination of two eigenvectors with eigenvalues of different signs. -/
@[expose] def flatCoords (ν : ℕ) (τ : ℚ) (d : Fin f → ℚ) : Fin f → ℚ :=
  match (List.finRange f).find? fun i => |d i| ≤ 101 / 100 * τ with
  | some i => Pi.single i 1
  | none => ((List.finRange f).find? (d · < 0)).elim 0 fun a => ((List.finRange f).find? (0 < d ·)).elim 0 fun b =>
      Pi.single a (sqrtBelow ν (d b / (d b - d a))) + Pi.single b (sqrtBelow ν (-d a / (d b - d a)))

/-- Appendix A.3: the vector `z`, from an approximate diagonalization of `Θ̂`, with entries in `2^(-ν) ℤ`. -/
@[expose] def chooseFlat (ν : ℕ) (Θ : Matrix (Fin f) (Fin f) ℚ) (τ : ℚ) : Alg S (Fin f → ℚ) := do
  let E ← diagonalize ν Θ
  let c ← Alg.step [9, 3, 1] (flatCoords ν τ E.values)
  Alg.step [9, 3, 2] (roundVec ν (E.1 *ᵥ c))

/-- The least integer `j'` such that `l = f j'²` is at least `4 (8 n² √f / Ψ)²`. -/
@[expose] def dichJ (n f h : ℕ) : ℕ := ⌈(16 * n ^ 2 / Ψ f h : ℚ)⌉₊

/-- `Z₊`, given as `W`, divided by `max {1, ‖Z₊‖_F/(2n)}` and rounded such that it is positive semidefinite. -/
@[expose] def closest (n ν : ℕ) (W : Matrix (Fin f) (Fin f) ℚ) : Matrix (Fin f) (Fin f) ℚ :=
  roundMat ν ((max 1 (sqrtBelow (ν + 1) (frobIp W W) / (2 * n)))⁻¹ • W) + (f / 2 ^ ν : ℚ) • 1

/-- An iteration, from `Z_i` and `P_1 + ⋯ + P_(i-1)`: it returns `Z_i` (`inr`), or it computes `P_i` and `Z_(i+1)`. -/
@[expose] def dichRound (h ν : ℕ) (Q : Op n f ℚ) (p : Matrix (Fin f) (Fin f) ℚ × Op n f ℚ) :
    Alg S ((Matrix (Fin f) (Fin f) ℚ × Op n f ℚ) ⊕ Matrix (Fin f) (Fin f) ℚ) := do
  let p ← Alg.step [9, 3, 3] p
  let Y ← diagonalize ν (slack Q p.1)
  let value ← Alg.step [9, 3, 4] (f * p.1.trace + Y.pos.trace)
  if value ≤ 99 / 100 * Ψ f h then return .inr p.1
  let P ← Alg.step [9, 3, 5] (Y.proj ν)
  let next ← diagonalize ν (p.1 - (2 / (f * dichJ n f h) : ℚ) • ((f : ℚ) • 1 - tr₁ P))
  let W ← Alg.step [9, 3, 5, 1] next.pos
  return .inl (closest n ν W, p.2 + P)

/-- Appendix A.3, Dichotomy: `Z_i` (`inl`), or `Σ = (1/l) ∑ P_i` after `l = f j'²` iterations. -/
@[expose] def dichotomy (h ν : ℕ) (Q : Op n f ℚ) : Alg S (Matrix (Fin f) (Fin f) ℚ ⊕ Op n f ℚ) := do
  match ← Alg.forEachUntil (List.range (f * dichJ n f h ^ 2)) (0, 0) fun _ => dichRound h ν Q with
  | .inl p => return .inr (← Alg.step [9, 3, 6] (((f * dichJ n f h ^ 2 : ℕ) : ℚ)⁻¹ • p.2))
  | .inr Z => return .inl Z

/-- Appendix A.3, the case (Dual): NO (`none`) or RESTART(`P̂`). -/
@[expose] def dualCase (h : ℕ) (ε : ℚ) (ν : ℕ) (Q : Op n f ℚ) (Z : Matrix (Fin f) (Fin f) ℚ) :
    Alg S (Option (Matrix (Fin n) (Fin n) ℚ)) := do
  let Y ← diagonalize ν (slack Q Z)
  let Υ ← Alg.step [9, 3, 10] (tr₂ Y.pos)
  let norm ← Alg.step [9, 3, 11] (← diagonalize ν Υ).norm
  if norm < 9 / 10 * bst f h then return none
  let gap ← diagonalize ν (1 - (bst f h)⁻¹ • Υ)
  return some (← Alg.step [9, 3, 12] (roundMat ν (1 + gap.pos + (ε / 2) • 1)))

/-- Appendix A.3, sampling of `x`: a number `c ∈ 2^(-⌊ν/4⌋) ℤ` with `s/9 ≤ ‖c v‖ ≤ s/8`. -/
@[expose] def chooseScale (s ν : ℕ) (v : Matrix (Fin n) (Fin f) ℚ) : Alg S ℚ := do
  let norm ← Alg.step [9, 3, 8] (← diagonalize ν (vᵀ * v)).norm
  Alg.step [9, 3, 9] (round (2 ^ (ν / 4) * sqrtBelow ν ((2 * s / 17) ^ 2 / norm)) / 2 ^ (ν / 4))

end QL.P04
