/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Lattice
public import QLStatement.P01.Text.One.Class
public import QLStatement.Base.Routines.Klein
public import QLStatement.P01.Text.One.Layer

/-! TRUSTED; no machine here. Paper 1, Section 3: the circuit `Prep` of Proposition 3.8 and the action of `Γ` on its
register. A class modulo `2^κ J` is written as a row of coordinates in the dual basis; the third entry of a string,
which Section 33 uses, is empty. -/

public section

namespace QL.Sieve

open F2 Matrix Staged Stab Pair

variable {r ν k : ℕ} (G W V : Matrix (Fin r) (Fin r) ℤ)

/-! ## The register of the class state (after Definition 3.4) -/

/-- The Hermite normal form of `2^κ G`, with the diagonal entries `τ_i`. -/
noncomputable abbrev levelForm (κ : ℕ) : Matrix (Fin r) (Fin r) ℤ := hnf ((2 : ℤ) ^ κ • G)

/-- The element `(c_i)` with `0 ≤ c_i < τ_i` in the class of `y` modulo `2^κ J`. -/
@[expose] noncomputable def classRep (κ : ℕ) (y : Fin r → ℤ) : Fin r → ℤ := reduceByRows (levelForm G κ) y

/-- The map `1 + 2X` on the first entry of a string, whose members are reduced by the rows of `M`. -/
@[expose] noncomputable def moveStr (M : Matrix (Fin r) (Fin r) ℤ) (x : Gamma G k) :
    Option (Str r ν) → Option (Str r ν) := Option.map fun s =>
  if ∀ i, reduceByRows M (s.1 i) = s.1 i then (fun i => reduceByRows M ((1 + 2 • (G * x.lift)) *ᵥ s.1 i), s.2) else s

/-- `Δ(x)` on the strings and `⋆ = none`; a string whose first entry represents no element of `(J^♯/2^κ J)^r` is
fixed. -/
@[expose] noncomputable def onStr (x : Gamma G k) : Option (Str r ν) → Option (Str r ν) :=
  moveStr G (levelForm G (k + 1)) x

/-- The action on the register of the class state and further qubits `A`. -/
@[expose] noncomputable def classAction (k : ℕ) (A : Type) : Action (Gamma G k) (Option (Str r ν) × A) :=
  .beside (fun x => tidy (given (levelForm G (k + 1)) fun M => writes (moveStr G M x) id)) A

/-! ## The maps `F` and `F'`; `I` is `G⁻¹`, whose columns are the dual basis, the rows of `V` are the basis `(v_i)` of
`J^♯`, `z j` the coordinates of `y_j` in it, and `D` is `W⁻¹` -/

variable (I D : Matrix (Fin r) (Fin r) ℚ)

open Classical in
/-- The pair `(T_Y, B_Y)` of Lemma 3.3 for `Y ∈ 𝒴`, where `s_*² = q`. As in its proof, `Y = E M` for the dual basis `E`,
`T = U⁻¹ M` and `B = E U`. -/
@[expose] noncomputable def tupleParts (q : ℚ) (z : Fin ν → Fin r → ℤ) :
    Option (Matrix (Fin r) (Fin ν) ℤ × (Fin r → Fin r → ℚ)) :=
  let M := (of z * V)ᵀ
  if LinearIndependent ℤ M.row ∧ ∀ j, quad I (ratV (M.col j)) ≤ q then
    some (hnf M, (I * ratM (hnfTransform M)).col) else none

/-- The string of the three entries in (3.1); `M` is the Hermite normal form of `2^κ G`. -/
@[expose] def threeEntries (M : Matrix (Fin r) (Fin r) ℤ) (p : Matrix (Fin r) (Fin ν) ℤ × (Fin r → Fin r → ℚ)) :
    Str r ν :=
  (fun i => reduceByRows M fun j => ((ratM G *ᵥ p.2 i) j).num, gramOn (ratM G).bilin p.2, [], p.1)

/-- `F(Y)` is computed into fresh qubits. -/
@[expose] noncomputable def toStr {w : ℕ} {A : Type} [Enc A] (M : Matrix (Fin r) (Fin r) ℤ) (q : ℚ) :
    Staged (Samples ν r w A) (Option (Str r ν) × Samples ν r w A) :=
  computing (fun s => tupleParts V I q s.coords) (fun b => tupleParts V I q b.2.coords) fun p =>
    writes (fun s => (p.map (threeEntries G M), s)) (·.1)

/-- The number in `(-M/2, M/2]` that is congruent to `t` modulo `M`. -/
@[expose] def centered (M t : ℚ) : ℚ := t - M * ⌈t / M - 1 / 2⌉

/-- Step 1 of the proof of Proposition 3.8, on a string other than `⋆`: the numbers `α_ij` and the vectors `y'_j` with
`b(y'_j, χ_i) = α_ij`. The rows of `W` are the `χ_i`, so that `b(y, χ_i)` is the entry `i` of `W y`. -/
@[expose] noncomputable def readings (κ : ℕ) (s : Str r ν) : (Fin ν → Fin r → ℚ) × (Fin ν → Fin r → ℚ) :=
  let α j i := centered (2 ^ κ) ((ratM W *ᵥ I *ᵥ ratV (∑ l, s.2.2.2 l j • s.1 l)) i)
  (α, fun j => D *ᵥ α j)

open Classical in
/-- These intermediate results and `F'`, in coordinates; `F'(⋆) = 0`. -/
@[expose] noncomputable def ofStr (κ : ℕ) (l : Option (Str r ν)) :
    ((Fin ν → Fin r → ℚ) × (Fin ν → Fin r → ℚ)) × (Fin ν → Fin r → ℤ) :=
  let y := l.elim 0 (readings W I D κ)
  (y, fun j => intSolve (fun i => I *ᵥ ratV (V i)) ((if ∀ j, y.2 j ∈ dualLat G then y.2 else 0) j))

/-! ## The circuit -/

/-- A bound for the bits of the Gram matrix of `(v_i)`, of `s²` and of `a² = d`, for data of at most `β` bits. -/
@[expose] def dataBits (β d : ℕ) : ℕ := 21 * β ^ 2 + 10 * d + 44

/-- A number of bits that holds the coordinates of the vectors of norm at most `s_*`. -/
@[expose] def coordWidth (β d : ℕ) : ℕ := 2 * β ^ 2 + β + 2 * d + 2

/-- The number of bits for a coordinate of `y_j`: enough for Lemma A.11 and for all vectors of norm `≤ s_*`. -/
@[expose] def columnWidth (r β d : ℕ) (ε : ℚ) : ℕ :=
  max (kleinReg r d (ε / (4 * r * d)) (kleinBits (dataBits β d))) (coordWidth β d)

variable [Means]

/-- The further qubits of Lemma A.11. -/
abbrev ColumnAnc (r β d : ℕ) (ε : ℚ) : Type := KleinAnc r d (ε / (4 * r * d)) (kleinBits (dataBits β d))

/-- The register of `Prep`. -/
abbrev ClassReg (r β d : ℕ) (ε : ℚ) : Type :=
  Option (Str r (4 * r * d)) × Samples (4 * r * d) r (columnWidth r β d ε) (ColumnAnc r β d ε)

/-- The circuit of Proposition 3.8, with `ν = 4 r d`, `s² = d R`, `s_*² = s² (r + 2d) / 3`: from the Gram matrix `G⁻¹`
of the dual basis, the basis `(v_i)` is computed as in Lemma A.1 (a first basis, its Gram-Schmidt coefficients, the
size reduction, the reduced basis), then its Gram matrix, the Hermite normal form of `2^κ G` and `W⁻¹`; the circuit of
Lemma A.11 with `a² = d` and the error bound `ε / ν` gives the samples. -/
@[expose] noncomputable def prepCircuit (β : ℕ) (R : ℚ) (d κ : ℕ) (ε : ℚ) (G W : Matrix (Fin r) (Fin r) ℤ) :
    Staged Unit (ClassReg r β d ε) :=
  given (ratM G)⁻¹ fun I => given (flagBasis W) fun F => given (of (gsMu (rowsGram I F))) fun μ =>
    given (reducingRows μ) fun N => given (N * F) fun V => given (rowsGram I V) fun H =>
    given (levelForm G κ) fun M => given (ratM W)⁻¹ fun D => classStagesBy
      (map (fun _ => 0) ⨾ superposition d (ε / (4 * r * d)) (kleinBits (dataBits β d)) _ H (d * R))
      (toStr G V I M (d * R * (r + 2 * d) / 3)) (ofStr G W V I D κ)

end QL.Sieve
