/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Text.Five.Pairs
public import QLStatement.P01.Text.One.Layer
public import QLStatement.Base.Tie.Circuit.Inputs

/-! TRUSTED; no machine here. Paper 1, Sections 35 to 37: the classical computations in the circuits of Theorems 36.3
and 37.14 and in the decomposition circuit. -/

public section

namespace QL.Pair

open Matrix Adjoint
open F2 (V)
open scoped Pointwise

/-! ## Bases and strings (Definitions 35.4 and 37.1) -/

variable {M : Type} [AddCommGroup M] {D : ℕ}

/-- The places of the bits: the pair `(t, i)` stands for the binary digit `i` of `a_t`, where `0 ≤ a_t < 2^κ/ε_t`. -/
@[expose] def places (κ : ℕ) (ε : Fin D → ℕ) : List (Fin D × ℕ) :=
  (List.finRange D).flatMap fun t => (List.range (κ + 1 - ε t)).map (t, ·)

/-- The element `∑ t, a_t ε_t x_t` for the numbers `a_t` in the string `b`. -/
@[expose] def ofBits (κ : ℕ) (x : Fin D → M) (ε : Fin D → ℕ) {n : ℕ} (b : V n) : M :=
  ∑ k : Fin n, (places κ ε)[k.1]?.elim 0 fun p => ((b k).val * 2 ^ p.2 * ε p.1) • x p.1

/-- The string of the element of `𝔮` with the coordinates `z` in the basis `(x_t)`. -/
@[expose] def coordBits (κ : ℕ) (ε : Fin D → ℕ) (n : ℕ) (z : Fin D → ℤ) : V n :=
  fun k => (places κ ε)[k.1]?.elim 0 fun p => (z p.1 / (ε p.1 * 2 ^ p.2 : ℕ) : ℤ)

/-- The string of an element of `𝔮`. -/
@[expose] noncomputable def toBits (κ : ℕ) (x : Fin D → M) (ε : Fin D → ℕ) (n : ℕ) (X : M) : V n :=
  coordBits κ ε n (intSolve x X)

variable [ZGen M]

/-- The matrix of the canonical basis of `𝔮` with respect to that of `𝔯`. -/
@[expose] noncomputable def relMat (D : ℕ) (r q : Submodule ℤ M) : Matrix (Fin D) (Fin D) ℤ :=
  of fun t => intSolve (rankBasis D r) (rankBasis D q t)

/-- `μ` elements of `𝔯`, possibly zero, whose classes span `𝔯/𝔮`: the members of the basis of `𝔯` for which the diagonal
entry of the Hermite normal form of this matrix is not `1`. -/
@[expose] noncomputable def spanGens (D μ : ℕ) (r q : Submodule ℤ M) (t : Fin μ) : M :=
  (((List.finRange D).filter fun s => hnf (relMat D r q) s s ≠ 1).map (rankBasis D r)).getD t 0

/-- The Smith normal form of this matrix, with the two unimodular factors. -/
@[expose] noncomputable def smithOf [∀ r ν, (smithTask r ν).Method] (D : ℕ) (r q : Submodule ℤ M) : Smith.Triple D D :=
  (smithTask D D).run (relMat D r q)

/-- The elements `x_t`, from the Smith normal form `s`. -/
@[expose] noncomputable def basisFrom (r : Submodule ℤ M) (s : Smith.Triple D D) (t : Fin D) : M :=
  latticePoint (rankBasis D r) (s.2.2 t)

/-- The numbers `ε_t`, from the Smith normal form `s`. -/
@[expose] def epsFrom (s : Smith.Triple D D) (t : Fin D) : ℕ := (s.2.1 t t).toNat

end QL.Pair

namespace QL.Four

open Pair
open scoped Pointwise

section
variable {A : Type} [Ring A]

/-- Definition 37.1: `(x_t)_(t ≤ μ_c)` and `(x'_t)_(t ≤ μ_b)` form a basis of the ring `𝔯`, with `x_t ∈ 𝔠̃`; here
`c = μ_c`, `b = μ_b`, `1 ≤ μ_b < D = μ_c + μ_b`. The inequality `dim 𝔯/𝔠̃ ≤ μ_b` follows (`IsCore.dimTwo_le`), and it
gives such a basis (`exists_isCore`). In the paper `𝔯` is `rr L N Ω`. -/
structure IsCore {c b : ℕ} (r : Submodule ℤ A) (x : Fin c → A) (x' : Fin b → A) : Prop where
  mul_le : r * r ≤ r
  one_le_b : 1 ≤ b
  one_le_c : 1 ≤ c
  indep : LinearIndependent ℤ (Fin.append x x')
  span : Submodule.span ℤ (Set.range (Fin.append x x')) = r
  mem : ∀ t, x t ∈ ctilde r

end

open Adjoint

/-- The constant `C₄` of Theorem 37.14. -/
@[expose] def C₄ : ℕ := 237

/-- The second circuit of the proof of Theorem 37.14 is used if `D > 2 k r` and the second argument of the minimum is
less than the first; the test is `C₄² k r λ² < (r² + 1 - C₄ k r)²`, where a negative difference counts as `0`. -/
@[expose] def UseSecond (k r D : ℕ) (Rsq : ℚ) : Prop :=
  2 * k * r < D ∧ C₄ ^ 2 * (k * r) * lam r Rsq ^ 2 < (r ^ 2 + 1 - C₄ * (k * r)) ^ 2

instance (k r D : ℕ) (Rsq : ℚ) : Decidable (UseSecond k r D Rsq) := inferInstanceAs (Decidable (_ ∧ _))

/-- `𝖲_k(r, R) = min(r² + 1, C₄ (k r + (k r)^(1/2) λ))^(κ + C₄)` -/
@[expose] noncomputable def szK (k r : ℕ) (Rsq : ℚ) : ℝ :=
  min ((r : ℝ) ^ 2 + 1) (C₄ * (k * r + √(k * r) * lam r Rsq)) ^ (kap Rsq + C₄)

end QL.Four

namespace QL.Pair

open Matrix Adjoint

section

open F2 (V)
open scoped Pointwise

variable {ι : Type} {D r : ℕ}

/-- The elements `X_(j,t)`: the given `Y j t` for `j < j₀`, and `2^(i+1) x_t` for `j = j₀ + i`. -/
@[expose] def chainGen (x : Fin D → Matrix ι ι ℚ) (Y : ℕ → ℕ → Matrix ι ι ℚ) (j₀ j t : ℕ) : Matrix ι ι ℚ :=
  if j < j₀ then Y j t else (2 : ℤ) ^ (j - j₀ + 1) • (List.ofFn x).getD t 0

/-- `∑ t, z_t X_(j,t)` -/
@[expose]
def chainSum (x : Fin D → Matrix ι ι ℚ) (Y : ℕ → ℕ → Matrix ι ι ℚ) (j₀ j : ℕ) {m : ℕ} (z : V m) : Matrix ι ι ℚ :=
  ∑ t : Fin m, (z t).val • chainGen x Y j₀ j t

variable [Fintype ι]

/-- Products and inverses in `Γ(𝔮)`: `(1 + X)(1 + Y)`, and the sum of the `(-X)^i`, `i < (r + 1) κ`. -/
@[expose] noncomputable def strings [DecidableEq ι] (κ : ℕ) (x : Fin D → Matrix ι ι ℚ) (ε : Fin D → ℕ) (n : ℕ) :
    Stab.Strings n where
  one := toBits κ x ε n 0
  mul a b := toBits κ x ε n (ofBits κ x ε a + ofBits κ x ε b + ofBits κ x ε a * ofBits κ x ε b)
  inv a := toBits κ x ε n (∑ i ∈ Finset.range ((Fintype.card ι + 1) * κ), (-ofBits κ x ε a) ^ i - 1)

/-! ## Part 2 of the circuit of Theorem 36.3 -/

section
variable (S : Matrix ι ι ℚ)

/-- The Gram-Schmidt coefficients `𝗆_ij` of `(e_i)`. -/
@[expose] def gsCoeffs (e : Fin r → ι → ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  of fun i j => S.bilin (e i) (S.bilin.gramSchmidt e j) / quad S (S.bilin.gramSchmidt e j)

/-- `c_i = ∑ j < i, 𝗆_ij ỹ_j`, for the family `g = (ỹ_j)`. -/
@[expose] def centerBy (m : Matrix (Fin r) (Fin r) ℚ) (g : Fin r → ι → ℚ) (i : Fin r) : ι → ℚ :=
  ∑ j ∈ Finset.Iio i, m i j • g j

/-- The component of `y` that is orthogonal to the mutually orthogonal vectors `g j`, `j < i`. -/
@[expose] def orthogonalTo (g : Fin r → ι → ℚ) (i : Fin r) (y : ι → ℚ) : ι → ℚ :=
  y - ∑ j ∈ Finset.Iio i, (S.bilin y (g j) / quad S (g j)) • g j

/-- In the places of `c_i` with the rounds of the nearest plane algorithm, `ỹ_i` and `y_i`. -/
abbrev Image (ι : Type) : Type := (((ι → ℚ) × List (ι → ℚ)) × (ι → ℚ)) × (ι → ℚ)

/-- The round `i`, which reads the `ỹ_j`, `j < i`, from `g`; `a` is a member of the class `γ(e_i + M)`. -/
@[expose] def imageAt (m : Matrix (Fin r) (Fin r) ℚ) (p : Planes ι r) (g : Fin r → ι → ℚ) (i : Fin r) (a : ι → ℚ) :
    Image ι :=
  let c := centerBy m g i
  let rounds := planeRounds S p c a
  let y := rounds.getLastD 0
  (((c, rounds), orthogonalTo S g i y), y)

/-- The vectors `c_i`, `ỹ_i`, `y_i`, in turn. The earlier states of the loop are parts of the last one. -/
@[expose] def imageRounds (m : Matrix (Fin r) (Fin r) ℚ) (p : Planes ι r) (a : Fin r → ι → ℚ) : Fin r → Image ι :=
  (List.finRange r).foldl (init := fun _ => (((0, []), 0), 0)) fun s i =>
    Function.update s i (imageAt S m p (fun j => (s j).1.2) i (a i))

omit [Fintype ι] in
/-- The linear map `h` with `h e_i = y_i`, from the matrix `C` that takes a vector to its coordinates. -/
@[expose] def mapOf (C : Matrix (Fin r) ι ℚ) (y : Fin r → ι → ℚ) : Matrix ι ι ℚ := ∑ i, vecMulVec (y i) (C i)

/-- `h` is an isometry of `L` that respects `Ω`, and `h - 1 ∈ 𝔮`. -/
@[expose] def Retains [DecidableEq ι] (L : Submodule ℤ (ι → ℚ)) (Ω : EndStr ι) (q : Submodule ℤ (Matrix ι ι ℚ))
    (h : Matrix ι ι ℚ) : Prop :=
  IsIsometry S L S L h ∧ Respects h Ω Ω ∧ h - 1 ∈ q

end

/-! ## The data of the circuit of Theorem 36.3 -/

/-- A bound for the bits of the input of `Prep`. -/
@[expose] def prepBits (β : ℕ) (Rsq : ℚ) : ℕ := 100 * (β + kap Rsq) ^ 2

namespace GenQuery

variable (q : GenQuery r ι)

/-- `M = 2^κ N` -/
abbrev M : Submodule ℤ (ι → ℚ) := (2 : ℤ) ^ kap q.Rsq • q.N

/-- The input of `Prep`: the lattices `L` and `M`, with `(v_i)` and `(2^(-κ) v'_i)`. -/
@[expose] def toInput : Input ι r := ⟨q.S, q.L, q.M, Pair.endStr q.Ω, q.v, fun i => (2 ^ kap q.Rsq : ℚ)⁻¹ • q.v' i, q.b,
  fun i => (2 ^ kap q.Rsq : ℚ) • q.b' i⟩

/-- The length `κ D - D₂` of the strings. -/
@[expose] def n : ℕ := kap q.Rsq * q.D - q.D₂

variable [Enumeration ι]

/-- The elements `X_(j,t)`, `j < j₀`. The list for `j` is filled up with zeros; its first `μ_j` entries are read. -/
@[expose] noncomputable def spans : List (List (Matrix ι ι ℚ)) :=
  (List.range q.μ.length).map fun j => List.ofFn (spanGens q.D q.D (q.term j) (q.term (j + 1)))

end GenQuery

/-! ## The decomposition circuit -/

/-- The sorted list of the sublattices `p L`. -/
@[expose] noncomputable def sortedImages [Enumeration ι] [Enc ι] (L : Submodule ℤ (ι → ℚ)) (l : List (Matrix ι ι ℚ)) :
    List (Submodule ℤ (ι → ℚ)) :=
  (l.map (act · L)).insertionSort fun P P' => (enc P).prefixCode ≤ (enc P').prefixCode

end

/-! ## Inputs of the calls -/

/-- The query consists of parameters that `β` bounds and of an input for them. The circuit `R` for these parameters,
which are given as `p`, is run on this input. -/
@[expose]
def GenCall.executions (q : GenCall) (β : ℕ) {α : Type} [Enc α] (p : α) (ok : GenQuery q.rank q.ix.T → Prop) {Y : Type}
    (R : GenQuery q.rank q.ix.T → Trial Y) : Set (InputTrial Y) :=
  {T | q.query.par.Within q.rank β ∧ ∃ x : GenData q.ix q.rank β q.query.par ok, x.1.query q.query.par = q.query ∧
    T = .of (UnaryNumber.mk q.rank, UnaryNumber.mk β, p) (fun y => R (y.1.query q.query.par)) x}

end QL.Pair
