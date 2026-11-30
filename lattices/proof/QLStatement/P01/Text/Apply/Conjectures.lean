/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Apply.Twostep

/-! TRUSTED; no machine here, except in `compareScales`, `matchBases`. The algorithms of Section 31.4 of paper 1
and of the text after Theorem 31.7. -/

public section

namespace QL.Iso

open Matrix Alg Pair

/-- Two Gram matrices of the same rank, and `ε`. -/
structure FormsQuery extends GramQuery where
  G' : Matrix (Fin m) (Fin m) ℚ

/-- The call to the algorithm of Theorem 31.1 for the first form. -/
@[expose, reducible] def FormsQuery.first (x : FormsQuery) : GramQuery := ⟨x.m, x.G, x.ε / 2⟩

/-- The call for the second form. -/
@[expose, reducible] def FormsQuery.second (x : FormsQuery) : GramQuery := ⟨x.m, x.G', x.ε / 2⟩

/-! ## Search LIP for `ℤ^n` -/

/-- The answer is an integer matrix. -/
@[expose, reducible] def rotationSig : Interface := ⟨FormsQuery, fun x => Matrix (Fin x.m) (Fin x.m) ℤ⟩

/-- One orthonormal basis is mapped to the other. -/
@[expose] noncomputable def matchBases (x : FormsQuery) : Alg blocksSig (rotationSig.Answer x) := do
  let U : Blocks x.m ← ask (S := blocksSig) x.first
  let U' : Blocks x.m ← ask (S := blocksSig) x.second
  .step [31, 0, 1] (U.1 * U'.1⁻¹)

/-! ## ΔLIP by the least scale of a summand -/

/-- The greatest common divisor of the entries of `A`. -/
@[expose] def entryGcd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℚ := content (fun i => content (A.num i)) / A.den

/-- The block of `Uᵀ G U` that contains the column `i`, with zeros elsewhere. -/
@[expose] def gramBlock {m : ℕ} (G : Matrix (Fin m) (Fin m) ℚ) (U : Blocks m) (i : Fin m) : Matrix (Fin m) (Fin m) ℚ :=
  of fun j k => if U.2 j = U.2 i ∧ U.2 k = U.2 i then ((ratM U.1)ᵀ * G * ratM U.1) j k else 0

/-- The first column of each block. -/
@[expose] def firstColumns {m : ℕ} (U : Blocks m) : List (Fin m) :=
  (List.finRange m).filter fun i => ∀ j, j < i → U.2 j ≠ U.2 i

/-- P01 Section 31.4: the numbers `s(P)` for the summands `P` that the algorithm of Theorem 31.1 returns, and the least
of them. -/
@[expose] def leastScale (q : GramQuery) : Alg blocksSig ℚ := do
  let U : Blocks q.m ← ask (S := blocksSig) q
  let s ← .step [31, 0, 2] ((firstColumns U).map fun i => entryGcd (gramBlock q.G U i))
  .step [31, 0, 3] ((s.argmin id).getD 0)

/-- The answer is a truth value. -/
@[expose, reducible] def scaleSig : Interface := ⟨FormsQuery, fun _ => Bool⟩

/-- The two values are compared. -/
@[expose] noncomputable def compareScales (x : FormsQuery) : Alg blocksSig (scaleSig.Answer x) := do
  let s ← leastScale x.first
  let s' ← leastScale x.second
  .step [31, 0, 4] (decide (s = s'))

/-! ## Search LIP for Barnes-Wall lattices in any scaling -/

variable {n n' : ℕ} (G : Matrix (Fin n) (Fin n) ℚ) (G' : Matrix (Fin n') (Fin n') ℚ)

/-- The number `a > 0` with `a^n det G = 2^(n/2)`, if it is rational. -/
@[expose] def barnesWallScale : ℚ := n.nthRoot (2 ^ (n / 2) / G.det).num.toNat / n.nthRoot (2 ^ (n / 2) / G.det).den

/-- The two matrices are multiplied by `a` (after Theorem 31.7); then the algorithm of Theorem 31.7 (b) is executed. -/
@[expose] def matchScaled (ε : ℚ) : Alg oshIsomSig (List (Matrix (Fin n) (Fin n) ℚ)) := do
  let a ← .step [31, 0, 5] (barnesWallScale G)
  let H ← .step [31, 0, 6] (a • G, a • G')
  ask (S := oshIsomSig) ⟨⟨n, H.1.map Rat.num, ε⟩, n', H.2⟩

end QL.Iso

namespace QL.Five.Calls

open Alg Iso

variable [Lagrange.Program] {S : Interface} (𝒞 : Calls S)

/-- Search LIP for `ℤ^n`. -/
@[expose]
noncomputable def matchBases : ∀ x, Alg S (rotationSig.Answer x) :=
  answeredBy (S₂ := rotationSig) Iso.matchBases 𝒞.decompose

/-- The comparison of the least scales. -/
@[expose] noncomputable def compareScales : ∀ x, Alg S (scaleSig.Answer x) :=
  answeredBy (S₂ := scaleSig) Iso.compareScales 𝒞.decompose

end QL.Five.Calls
