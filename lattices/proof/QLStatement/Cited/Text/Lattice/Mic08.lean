/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.LM09

/-! TRUSTED; no machine here. The reductions of [GMSS99] and [Mic08] to the closest vector problem, and the algorithm of
[DH11] for it; Euclidean norm, rank `n` in dimension `d`. Marks: `[1999, i]` for [GMSS99], `[2008, k, i]` for the
statement `k` of [Mic08], `[2011, l, ..]` for line `l` of Algorithm 1 of [DH11] (`[2011, 9]` for lines 8 and 9), which
also shows the marks of [Mic08, Lemma 1], `[82, ..]` of the LLL algorithm, `[86, ..]` of Babai's algorithm and
`[909, ..]` of [LM09]. -/

public section

namespace QL.Common

open Matrix

variable {d n : ℕ} {S : Interface}

/-! ## [GMSS99, Theorem 6] -/

namespace GMSS99

/-- The oracle for CVP. -/
abbrev Cvp (d n : ℕ) : Interface := askSig (RatMatrix d n × RatVector d) fun _ => RatVector d

open Classical in
/-- The answer `v` is discarded unless it lies in the lattice of the query (printed in paper 2, for oracles that err).
-/
@[expose] noncomputable def keep (C : RatMatrix d n) (v w : RatVector d) : Option (RatVector d) :=
  if v ∈ qlat C then some w else none

/-- The reduction: the queries `(B^(j), b_j)`, and the shortest of the differences `v_j - b_j`. -/
@[expose] noncomputable def svp (B : RatMatrix d n) : Alg (Cvp d n) (Option (RatVector d)) := do
  let Q ← .step [1999, 0] ((List.finRange n).map fun j => (scaleCol B j 2, B.col j))
  let l ← cands Q id fun q v => keep q.1 v (v - q.2)
  let l ← .step [1999, 1] l
  .step [1999, 2] (shortest l)

end GMSS99

/-! ## [Mic08] -/

namespace Mic08

export GMSS99 (Cvp)

/-- The oracle for SVP' (Definition 5): a basis and an index. -/
abbrev Svp' (d n : ℕ) : Interface := askSig (RatMatrix d n × Fin n) fun _ => RatVector d

/-- The basis `B^(j)`: the `i`-th vector is multiplied by `2^(j+1)`. -/
@[expose] def powBasis (B : RatMatrix d n) (i : Fin n) (j : ℕ) : RatMatrix d n := GMSS99.scaleCol B i (2 ^ (j + 1))

/-- The vector `2^j b_i`. -/
@[expose] def powCol (B : RatMatrix d n) (i : Fin n) (j : ℕ) : RatVector d := (2 : ℚ) ^ j • B.col i

/-- The numbers `0, …, ⌊log₂ A⌋`; `sq` is `A²`. -/
@[expose] def exps (sq : ℚ) : List ℕ := List.range (Nat.log 4 ⌊sq⌋₊ + 1)

/-- The number `α²`, where `α` is the distance from `b_i` to the span of the other columns. -/
@[expose] noncomputable def gapSq (B : RatMatrix d n) (i : Fin n) : ℚ :=
  let w := projAlong (listSpan ℚ (((List.finRange n).filter (· ≠ i)).map B.col)) *ᵥ B.col i
  w ⬝ᵥ w

/-- Theorem 3, from SVP' to CVP; `A = ‖b_i‖ / α`. -/
@[expose] noncomputable def svp' (x : RatMatrix d n × Fin n) : Alg (Cvp d n) (Option (RatVector d)) := do
  let J ← .step [2008, 3, 0] (exps (x.1.col x.2 ⬝ᵥ x.1.col x.2 / gapSq x.1 x.2))
  let Q ← .step [2008, 3, 1] (J.map fun j => (powBasis x.1 x.2 j, powCol x.1 x.2 j))
  let l ← cands Q id fun q v => some (v - q.2)
  .step [2008, 3, 2] (shortest l)

/-- The indices of the columns that are not in the kernel of `H`. -/
@[expose] def outside (B : RatMatrix d n) (H : RatMatrix d d) : List (Fin n) :=
  (List.finRange n).filter (H *ᵥ B.col · ≠ 0)

variable [∀ r ν, (smithTask r ν).Method]

/-- Lemma 1: a basis whose first members generate the intersection of the lattice with the kernel of `H`; the matrix
`U` brings `M = H B` into Smith normal form. -/
@[expose] noncomputable def adaptFrom (B M : RatMatrix d n) : Alg S (RatMatrix d n) := do
  let U ← .step [2008, 1, 2] (RatLat.kerFirst M)
  .step [2008, 1, 3] (B * U.map (↑))

/-- Lemma 1, given `H`. -/
@[expose] noncomputable def adaptKer (B : RatMatrix d n) (H : RatMatrix d d) : Alg S (RatMatrix d n) := do
  let M ← .step [2008, 1, 1] (H * B)
  adaptFrom B M

/-- Corollary 5, from SAP to SVP'; also one round of Theorem 2, with these marks. The subspace is the kernel of `H`. -/
@[expose] noncomputable def sap (x : RatMatrix d n × List (RatVector d)) : Alg (Svp' d n) (Option (RatVector d)) := do
  let H ← .step [2008, 5, 0] (projAlong (listSpan ℚ x.2))
  let C ← adaptKer x.1 H
  let I ← .step [2008, 5, 1] (outside C H)
  let l ← cands I (C, ·) fun _ v => some v
  .step [2008, 5, 2] (shortest l)

/-- One round of Theorem 2: the vector `s_(k+1)` is appended. -/
@[expose] noncomputable def smpRound (B : RatMatrix d n) (G : List (RatVector d)) :
    Alg (Svp' d n) (List (RatVector d)) := do
  let o ← sap (B, G)
  .step [2008, 2, 1] (G ++ o.toList)

/-- Theorem 2, from SMP to SVP'. -/
@[expose] noncomputable def smp (B : RatMatrix d n) : Alg (Svp' d n) (Option (Fin n → RatVector d)) := do
  let G ← .forEach (List.range n) [] fun _ => smpRound B
  return some fun i => G.getD i 0

/-- Corollary 4, from SMP and SIVP to CVP. -/
@[expose] noncomputable def smpCvp (B : RatMatrix d n) : Alg (Cvp d n) (Option (Fin n → RatVector d)) :=
  (smp B).subst svp'

/-- Corollary 5 and Theorem 3, from SAP to CVP. -/
@[expose] noncomputable def sapCvp (x : RatMatrix d n × List (RatVector d)) : Alg (Cvp d n) (Option (RatVector d)) :=
  (sap x).subst svp'

/-- `v` is a lattice vector that uses `b_i` a nonzero number of times. -/
@[expose] def Uses (B : RatMatrix d n) (i : Fin n) (v : RatVector d) : Prop :=
  ∃ z : Fin n → ℤ, z i ≠ 0 ∧ v = B *ᵥ ratV z

/-- `SVP'_γ` ([Mic08], Definition 5): a short vector `B z` among those with `z_i ≠ 0`. -/
@[expose] def SVP' (n : ℕ) (γ : ℝ) (d := n) : Search (RatMatrix d n × Fin n) fun _ => RatVector d :=
  ⟨fun x => HasIndependentColumns x.1,
    fun x v => Uses x.1 x.2 v ∧ ∀ w, Uses x.1 x.2 w → ‖toSpace v‖ ≤ γ * ‖toSpace w‖⟩

end Mic08

/-! ## [DH11, Algorithm 1 and Theorem 2]

In this form line 7 reduces the PROJECTIONS of `b₂, …, b_n`, as in the proof of Lemma 5 and as paper 2 prints it; an
oracle that returns nothing in line 6 or 11 ends the run; all queries lie in `ℚ^(d+1)`, as in paper 2 (`pad`). -/

namespace DH11

open Alg Mic08

/-- The two oracles: a basis without a target asks for a short vector, a basis with a target for a close vector. -/
abbrev BothSig (d : ℕ) : Interface := askSig (Bases d × Option (RatVector d)) fun _ => RatVector d

/-- `y + a v` for the integer `a` that makes it closest to `t`. -/
@[expose] def along (v t y : RatVector d) : RatVector d := y + (round (((t - y) ⬝ᵥ v) / (v ⬝ᵥ v)) : ℚ) • v

variable [∀ r ν, (smithTask r ν).Method]

/-- Lines 6 to 14 in rank `n + 1`, for the answers `z₁` and `u` to the calls in lines 5 and 6; the recursive call in
line 11 is a call of the second oracle. -/
@[expose] noncomputable def descend (x : RatMatrix d (n + 1) × RatVector d) (z₁ : Option (RatVector d))
    (u : RatVector d) :
    Alg (BothSig d ⊞ Cvp d n) (Option (RatVector d)) := do
  let v ← .step [2011, 6] (LM09.primitive x.1 u)
  let H ← .step [2011, 7, 0] (projAlong (.span ℚ {v}))
  let A ← adaptKer x.1 H
  let X : RatMatrix d n := A.submatrix id Fin.succ
  let Y ← .step [2011, 7, 1] (H * X)
  let U ← lllText (colGram Y)
  let C : RatMatrix d n ← .step [2011, 7, 2] (X * (Uᵀ.map (↑) : RatMatrix n n))
  let C' ← .step [2011, 9] (H * C)
  let t' ← .step [2011, 10] (H *ᵥ x.2)
  let some z ← (ask (S := Cvp d n) (C', t')).inr | .pure none
  let a ← .step [2011, 12] (icoords C' z)
  let z₂ ← .step [2011, 13] (along v x.2 (C *ᵥ ratV a))
  .step [2011, 14] (closest x.2 (z₂ :: z₁.toList))

/-- Algorithm 1 in rank `n + 1`. -/
@[expose] noncomputable def level (x : RatMatrix d (n + 1) × RatVector d) :
    Alg (BothSig d ⊞ Cvp d n) (Option (RatVector d)) :=
  if n = 0 then .step [2011, 3] (some (along (x.1.col 0) x.2 0)) else do
    let z₁ ← (ask (S := BothSig d) (⟨_, x.1⟩, some x.2)).inl
    let some u ← (ask (S := BothSig d) (⟨_, x.1⟩, none)).inl | .pure none
    descend x z₁ u

/-- Algorithm 1; rank `0` does not occur. -/
@[expose] noncomputable def cvp : ∀ {n}, RatMatrix d n × RatVector d → Alg (BothSig d) (Option (RatVector d))
  | 0, _ => .pure none
  | _ + 1, x => (level x).answer cvp

/-- The oracle of Theorem 2, for bases of any rank. -/
abbrev SvpSig (d : ℕ) : Interface := askSig (Bases d) fun _ => RatVector d

/-- The same lattice in `ℚ^(d+1)`. -/
@[expose] def pad (B : RatMatrix d n) : RatMatrix (d + 1) n := .of (Fin.snoc (α := fun _ => Fin n → ℚ) B.row 0)

/-- The calls of Algorithm 1, answered with the oracle for `SVP_γ`; line 5 by [LM09, Theorem 1] (4.1 of the full
version). -/
@[expose] noncomputable def answer (q : Bases d × Option (RatVector d)) : Alg (SvpSig (d + 1)) (Option (RatVector d)) :=
  q.2.elim ((ask (S := SvpSig (d + 1)) ⟨_, pad q.1.2⟩).bind fun o => .pure (o.map Fin.init))
    fun t => (LM09.bddVia (q.1.2, t)).subst fun C => ask (S := SvpSig (d + 1)) ⟨_, C⟩

/-- The reduction of Theorem 2. -/
@[expose] noncomputable def cvpSvp (x : RatMatrix d n × RatVector d) : Alg (SvpSig (d + 1)) (Option (RatVector d)) :=
  (cvp x).subst answer

/-- `SVP_γ` for lattices in `ℚ^d` of rank between `1` and `n`. -/
abbrev SVPle (d n : ℕ) (γ : ℝ) : Search (Bases d) fun _ => RatVector d :=
  .all (fun k => 1 ≤ k ∧ k ≤ n) fun k => SVPIn k γ d

end DH11

end QL.Common
