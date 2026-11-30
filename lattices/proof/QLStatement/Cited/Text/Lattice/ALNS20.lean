/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.MV13.Slide
public import QLStatement.Base.Tasks.Quick
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! TRUSTED; no machine here. The DBKZ algorithm of Micciancio and Walter [MW16, Algorithm 1], as printed in [ALNS20,
Algorithm 1] and, with an oracle for Hermite-SVP, in [ALS21, Section 2.9].

Bases are the columns of integer matrices; the block size is `k = κ + 1`. The mark `[2020, l]` is line `l`, and
`[2020, l, j]` are the values on the way: the block, its dual basis, its Gram matrix, the coordinates of the answer, and
the basis before size reduction (`j = 1, …, 5`). Inside a block, `[808, a, l]` is line `l` of [GN08, Algorithm `a`],
`[2020, 0]` is the result of the LLL reduction in a DSVP-reduction, `[82, 38]` is [LLL82, (1.38)], and the other marks
`[82, ·]` and `[86, ·]` are those of the LLL algorithm and of size reduction in `Base/Routines/Reduce`. -/

public section

namespace QL.DBKZ

open Matrix Slide Common Real
open Alg (ask forEach step)

variable {m n k : ℕ}

/-! ## SVP-reduction and DSVP-reduction of a projected block [ALNS20, Section 2.3] -/

/-- The projected block `B_[a+1, a+k]`. -/
@[expose] noncomputable def blockVec (B : RatMatrix m n) (a k : ℕ) : RatMatrix m k :=
  let H : RatMatrix m a := B * ((shift n a 0).map (↑) : RatMatrix n a)
  let X : RatMatrix m k := B * ((shift n k a).map (↑) : RatMatrix n k)
  X - H * ((colGram H)⁻¹ * (Hᵀ * X))

/-- The Gram matrix of the columns. -/
@[expose] def gram (C : Matrix (Fin m) (Fin n) ℤ) : RatMatrix n n := colGram (C.map (↑))

section
variable {S : Interface} {κ : ℕ}

/-- [MW16, Section 2.1] by [GN08, Algorithm 2, lines 3 to 5], for a block with the Gram matrix `P`: if the vector with
the coordinates `z` is shorter than the first basis vector, it is prepended, and ProjectedLLL turns the generating
system into a basis (rows). The denominators are cleared as in [LLL82, (1.38)]. -/
@[expose] noncomputable def insertText (P : RatMatrix (κ + 1) (κ + 1)) (z : Fin (κ + 1) → ℤ) :
    Alg S (Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ) := do
  if ← step [808, 2, 3] (decide (quadZ P z < P 0 0)) then
    let G ← step [82, 38] P.num
    let l ← projectedLLL (G.map (↑)) [] (z :: List.ofFn (1 : Matrix (Fin (κ + 1)) (Fin (κ + 1)) ℤ).row)
    step [808, 2, 5] (of fun i => l.getD i 0)
  else pure 1

/-- [MW16, Section 7] by [GN08, Algorithm 3, lines 7 to 17]: the vector with the coordinates `α` in the reversed dual
basis is moved to the first place there; then the block is LLL-reduced. -/
@[expose] noncomputable def dualInsertText (P : RatMatrix k k) (α : Fin k → ℤ) : Alg S (Matrix (Fin k) (Fin k) ℤ) := do
  let s ← forEach (mergeOrder k) (α, 1) merge
  let M ← step [808, 3, 17] (s.2.submatrix Fin.rev Fin.rev)
  let U ← lllText (rowsGram P M)
  step [2020, 0] (U * M)

/-- The change of basis `W` is applied to the basis vectors `a + 1, …, a + k`; then size reduction. -/
@[expose] def updateText (line : ℕ) (C : Matrix (Fin m) (Fin n) ℤ) (a : ℕ) (W : Matrix (Fin k) (Fin k) ℤ) :
    Alg S (Matrix (Fin m) (Fin n) ℤ) := do
  let D ← step [2020, line, 5] (C * (emb n a W)ᵀ)
  let N ← sizeRedText (gram D)
  step [2020, line] (D * Nᵀ)

end

/-- Calls on bases of lattices of rank `k` in `ℚ^m`, answered by vectors. -/
@[expose, reducible] def hsvpSig (m k : ℕ) : Interface := ⟨RatMatrix m k, fun _ => RatVector m⟩

section
variable (line κ : ℕ)

/-- SVP-reduce `B_[a+1, a+k]`. -/
@[expose] noncomputable def svpReduce (a : ℕ) (C : Matrix (Fin m) (Fin n) ℤ) :
    Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ) := do
  let Q ← step [2020, line, 1] (blockVec (C.map (↑)) a (κ + 1))
  let v ← ask (S := hsvpSig m (κ + 1)) Q
  let P ← step [2020, line, 3] (colGram Q)
  let z ← step [2020, line, 4] (Rat.num ∘ (P⁻¹ *ᵥ (Qᵀ *ᵥ v)))
  updateText line C a (← insertText P z)

/-- DSVP-reduce `B_[a+1, a+k]`. The coordinates in the dual basis are the inner products with the vectors of the
block. -/
@[expose] noncomputable def dsvpReduce (a : ℕ) (C : Matrix (Fin m) (Fin n) ℤ) :
    Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ) := do
  let Q ← step [2020, line, 1] (blockVec (C.map (↑)) a (κ + 1))
  let P ← step [2020, line, 3] (colGram Q)
  let D ← step [2020, line, 2] (Q * P⁻¹)
  let v ← ask (S := hsvpSig m (κ + 1)) D
  let α ← step [2020, line, 4] ((Rat.num ∘ (Qᵀ *ᵥ v)) ∘ Fin.rev)
  updateText line C a (← dualInsertText P α)

/-! ## The algorithm -/

/-- Lines 2 to 7. -/
@[expose]
noncomputable def tour (C : Matrix (Fin m) (Fin n) ℤ) : Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ) := do
  let C ← forEach (List.range (n - (κ + 1))) C (svpReduce 3 κ)
  forEach (List.range (n - κ)).reverse C (dsvpReduce 6 κ)

/-- Lines 1 to 8: the tour `t` of `N`. -/
@[expose] noncomputable def tourAt (N t : ℕ) (C : Matrix (Fin m) (Fin n) ℤ) :
    Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ) := do
  let _ ← .step [2020, 1] (t, N)
  tour κ C

/-- Algorithm 1 with `N` tours. -/
@[expose]
noncomputable def dbkz (N : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) : Alg (hsvpSig m (κ + 1)) (Matrix (Fin m) (Fin n) ℤ) := do
  let C ← forEach (List.range N) B (tourAt κ N)
  svpReduce 9 κ 0 C

end

/-- `‖B‖²`, the largest squared norm of a column. -/
@[expose] def normSq (B : Matrix (Fin m) (Fin n) ℤ) : ℕ := Finset.univ.sup fun j => ((Bᵀ * B) j j).natAbs

/-- The number whose ceiling is `N` in [ALNS20, Theorem 2.3]. -/
@[expose] noncomputable def enough (κ : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (ε : ℚ) : ℝ :=
  2 * n ^ 2 / κ ^ 2 * logb 2 (n * logb 2 (5 * √(normSq B)) / ε)

/-- The number `N` or `N + 1`: the ceiling is taken of an upper bound that is computed from an approximation within
`1/2`. -/
@[expose] noncomputable def tours (κ : ℕ) (B : Matrix (Fin m) (Fin n) ℤ) (ε : ℚ) [HasApp (enough κ B ε)] : ℕ :=
  ⌈app (enough κ B ε) 1 + 1 / 2⌉₊

end QL.DBKZ
