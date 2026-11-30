/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Gram
public import QLStatement.Base.Tie.Text.Loops
public import PaperDetails.Common.Reduce

/-! TRUSTED. Beyond `PaperDetails/Common/Reduce`: the algorithm of [LLL82], the output of the nearest plane algorithm,
size reduction as a text. `QL/Algo/Readings` states these notions for vectors, in textbook form. Marks: `[82, x]` with
`x ≥ 15` belongs to (1.x) of [LLL82]; `[82, 3]` and `[82, 2]` are the two lines of the initialization in its Figure 1
(`μ_ij` with the update of `b_i^*`, and `B_i`); `[86, 3]` and `[86, 4]` are the coefficients and a round of size
reduction. -/

public section

namespace QL

open Matrix

section
variable {K : Type*} [Field K] [LinearOrder K]

/-- The lattice point of the nearest plane algorithm for the target `t`: the last coordinate first
(`Consistency.nearestPlane_eq_iff`). -/
@[expose] def nearestPlane [FloorRing K] : {n : ℕ} → Matrix (Fin n) (Fin n) K → (Fin n → K) → Fin n → ℤ
  | 0, _, _ => Fin.elim0
  | _ + 1, G, t =>
    let v := nearestPlane (schur G) (Fin.tail t)
    Fin.cons ⌈t 0 + ∑ j, gsMu G j.succ 0 * (t j.succ - v j) - 1 / 2⌉ v

end

/-! ## The steps of [LLL82, (1.15)]; subscripts are counted from zero -/

namespace LLL

variable {d : ℕ} {K : Type} [Field K] [LinearOrder K] [FloorRing K]

/-- What the algorithm keeps: the vectors `b_i` (rows, in the coordinates of the given basis), the numbers `μ_ij` (with
`μ_ii = 1` and `μ_ij = 0` for `j > i`) and `B_i = ‖b_i^*‖²`. -/
structure Data (d : ℕ) (K : Type) where
  b : Matrix (Fin d) (Fin d) ℤ
  μ : Matrix (Fin d) (Fin d) K
  B : Fin d → K

instance [Enc K] : Enc (Data d K) := ⟨fun s => enc (s.b, s.μ, s.B)⟩

namespace Data

variable (s : Data d K)

/-- Step (*) of Fig. 1. -/
@[expose] def reduce (k l : Fin d) : Data d K :=
  if 1 / 2 < |s.μ k l| then
    let r := round (s.μ k l)
    ⟨s.b.updateRow k (s.b k - r • s.b l), s.μ.updateRow k (s.μ k - (r : K) • s.μ l), s.B⟩
  else s

/-- The test (1.19), for `p = k - 1`. -/
@[expose] def Short (p k : Fin d) : Prop := s.B k < (3 / 4 - s.μ k p ^ 2) * s.B p

instance (p k : Fin d) : Decidable (s.Short p k) := inferInstanceAs (Decidable (_ < _))

/-- Step (2) of Fig. 1, the formulas (1.22), for `p = k - 1`. -/
@[expose] def exchange (p k : Fin d) : Data d K :=
  let μ := s.μ k p
  let B := s.B k + μ ^ 2 * s.B p
  let ν := μ * s.B p / B
  let A := s.μ.submatrix (Equiv.swap p k) id
  ⟨s.b.submatrix (Equiv.swap p k) id,
    of fun i j => if j = p then A i k + ν * (A i p - μ * A i k) else if j = k then A i p - μ * A i k else A i j,
    fun j => if j = p then B else if j = k then s.B p * s.B k / B else s.B j⟩

end Data

open Alg (loop forEach)

/-- During the initialization, the vectors `b_i^*` (rows, in the coordinates of the given basis) are kept as well. -/
abbrev Initial (d : ℕ) (K : Type) : Type := Matrix (Fin d) (Fin d) K × Data d K

/-- `μ_ij := (b_i, b_j^*) / B_j; b_i^* := b_i^* - μ_ij b_j^*`, for the Gram matrix `Γ` of the given basis. -/
@[expose] def project (Γ : Matrix (Fin d) (Fin d) K) (i : Fin d) (s : Initial d K) (j : Fin d) : Initial d K :=
  let μ := Γ.bilin (Pi.single i 1) (s.1 j) / s.2.B j
  (s.1.updateRow i (s.1 i - μ • s.1 j), ⟨s.2.b, s.2.μ.updateRow i (Function.update (s.2.μ i) j μ), s.2.B⟩)

/-- `B_i := (b_i^*, b_i^*)` -/
@[expose] def measure (Γ : Matrix (Fin d) (Fin d) K) (i : Fin d) (s : Initial d K) : Initial d K :=
  (s.1, ⟨s.2.b, s.2.μ, Function.update s.2.B i (quad Γ (s.1 i))⟩)

variable [Enc K] {S : Interface}

/-- The round `i` of the initialization in Fig. 1. -/
@[expose] def orthogonalize (Γ : Matrix (Fin d) (Fin d) K) (i : Fin d) (s : Initial d K) : Alg S (Initial d K) := do
  let s ← forEach ((List.finRange d).take i) s fun j t => Alg.step [82, 3] (project Γ i t j)
  Alg.step [82, 2] (measure Γ i s)

/-- The initialization in Fig. 1, from `b_i^* := b_i`. -/
@[expose] def initial (Γ : Matrix (Fin d) (Fin d) K) : Alg S (Data d K) := do
  let s ← forEach (List.finRange d) (1, ⟨1, 1, 0⟩) (orthogonalize Γ)
  pure s.2

/-- (1.18), then case 1 or case 2, for `p = k - 1`; the output holds the new subscript. -/
@[expose] def cases (s : Data d K) (p k : Fin d) : Alg S (Data d K × ℕ) := do
  let s ← Alg.step [82, 18] (s.reduce k p)
  if ← Alg.step [82, 19] (decide (s.Short p k)) then
    pure (← Alg.step [82, 22] (s.exchange p k), p)
  else
    pure (← forEach (below d p) s fun l t => Alg.step [82, 21] (t.reduce k l), k + 1)

/-- From one situation (1.16), (1.17) to the next; the subscript `k` is counted from zero. -/
@[expose] def pass (x : Data d K × ℕ) : Alg S ((Data d K × ℕ) ⊕ Data d K) := do
  let x ← Alg.step [82, 15] x
  if h : x.2 < d then
    if x.2 = 0 then pure (.inl (x.1, 1)) else do
      pure (.inl (← cases x.1 ⟨x.2 - 1, (Nat.sub_le ..).trans_lt h⟩ ⟨x.2, h⟩))
  else pure (.inr x.1)

/-- [LLL82, (1.15)], for the basis with the Gram matrix `Γ`; the output is what the algorithm keeps at the end. -/
@[expose] def run (Γ : Matrix (Fin d) (Fin d) K) : Alg S (Data d K) := do
  loop pass (← initial Γ, 1)

/-- The same, with the reduced basis as output. -/
@[expose] def text (Γ : Matrix (Fin d) (Fin d) K) : Alg S (Matrix (Fin d) (Fin d) ℤ) := do
  pure (← run Γ).b

end LLL

/-! ## The routines -/

open Alg (forEach)

variable {d n : ℕ} {S : Interface}

/-- The algorithm of [LLL82] for an integral Gram matrix. -/
@[expose]
def lllTextInt (G : Matrix (Fin d) (Fin d) ℤ) : Alg S (Matrix (Fin d) (Fin d) ℤ) := LLL.text (G.map (Int.cast : ℤ → ℚ))

/-- [LLL82, (1.38)]: for a rational Gram matrix, the denominators are cleared first (`Consistency.lllText_spec`). -/
@[expose] def lllText (Q : Matrix (Fin d) (Fin d) ℚ) : Alg S (Matrix (Fin d) (Fin d) ℤ) := do
  lllTextInt (← Alg.step [82, 38] Q.num)

/-- The output of `lllTextInt`. -/
@[expose] noncomputable def lllBasis (G : Matrix (Fin d) (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ :=
  (lllTextInt G).val

/-- The output of `lllText`. -/
@[expose] noncomputable def lllRat (Q : Matrix (Fin d) (Fin d) ℚ) : Matrix (Fin d) (Fin d) ℤ := lllBasis Q.num

variable {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K]

/-- Size reduction of the vector `k`: for `i = k - 1, …, 0`, the nearest integer multiple of the vector `i` is
subtracted. -/
@[expose] def sizeRedRow (μ : Matrix (Fin n) (Fin n) K) (k : Fin n) : Alg S (Fin n → ℤ) :=
  forEach (LLL.below n k) (Pi.single k 1) fun i x => Alg.step [86, 4] (Function.update x i (-round (∑ j, μ j i * x j)))

/-- Size reduction of a basis, one vector after the other. -/
@[expose] def sizeRedText (G : Matrix (Fin n) (Fin n) K) : Alg S (Matrix (Fin n) (Fin n) ℤ) := do
  let μ ← Alg.step [86, 3] (of (gsMu G))
  forEach (List.finRange n) 1 fun k N => do pure (N.updateRow k (← sizeRedRow μ k))

end QL
