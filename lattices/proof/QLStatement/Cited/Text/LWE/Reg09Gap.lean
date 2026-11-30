/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.Reg09

/-! TRUSTED; no machine here. [Reg09], Section 3.3: the reduction of `GapSVP` to `DGS` (Lemma 3.20), with the verifier
of Aharonov and Regev, «Lattice problems in NP ∩ coNP» [AR05], Section 6 (lines `[2005, 6, j]`). -/

public section

namespace QL

namespace AR05

open Common Reg09 Matrix Real

variable {n : ℕ} [Cosines]

/-- `N f_W(t)`; every cosine is computed within `2^-5`. -/
@[expose] noncomputable def sumCos (t : RatVector n) (W : List (RatVector n)) : ℚ :=
  (W.map fun w => cosTurn (t ⬝ᵥ w) 5).sum

/-- The matrix `W Wᵀ` of a list `W` of vectors. -/
@[expose] def outer (W : List (RatVector n)) : RatMatrix n n := (W.map fun w => vecMulVec w w).sum

/-- The number `N` of vectors (printed: «some `N = poly(n)`»). -/
@[expose] def witnesses (n : ℕ) : ℕ := 256 * n ^ 4

open Classical Cryptography Process in
/-- The verifier, for lattice and target scaled by `1/(100 d)`; `D` is a basis of the dual lattice. It checks that
`f_W(t) < 1/2`, that the vectors are in the dual lattice, and that the eigenvalues of `W Wᵀ` are at most `3 N`. -/
@[expose] noncomputable def verifier {S : Interface} (D : RatMatrix n n) (t : RatVector n) (d : ℚ)
    (W : List (RatVector n)) : Text S Bool := do
  let a ← step [2005, 6, 1] (decide (sumCos t W < W.length / 2))
  let b ← step [2005, 6, 2] (decide (∀ w ∈ W, toSpace w ∈ latticeOf D))
  let c ← step [2005, 6, 3] (decide ((3 * W.length : ℚ) • (1 : RatMatrix n n) - (100 * d) ^ 2 • outer W).PosSemidef)
  pure (a && b && c)

end AR05

namespace Reg09

open Common Cryptography Process Matrix AR05 GMSS99

variable {n : ℕ}

/-- An oracle for `DGS`: the query is a lattice and the square of the width. -/
abbrev anySig (n : ℕ) : Interface := functionInterface (RatMatrix n n × ℚ) (Coef n)

/-- An oracle for `GapCVP'` (Definition 3.19): the query is a lattice, a target and a distance. -/
abbrev gapSig (n : ℕ) : Interface := functionInterface (RatMatrix n n × RatVector n × ℚ) Bool

/-- Lemma 3.20; the answer «yes» means that the target is close. -/
@[expose] noncomputable def gapCvpText [Cosines] (x : RatMatrix n n × RatVector n × ℚ) : Text (anySig n) Bool := do
  let D ← step [2009, 3, 20, 0] (dualB x.1)
  let l ← times (witnesses n) (put (S := anySig n) (D, 1 / (100 * x.2.2) ^ 2))
  let W ← step [2009, 3, 20, 1] (l.map (point D))
  let accepted ← verifier D x.2.1 x.2.2 W
  step [2009, 3, 20, 2] (!accepted)

/-- The reduction of `GapSVP_γ` to `GapCVP'_γ` that is quoted after Definition 3.19 [GMSS99; AR05, Appendix A]. -/
@[expose] def viaCvpText (B : RatMatrix n n) (d : ℚ) : Text (gapSig n) Bool := do
  let l ← (List.finRange n).mapM fun i => put (S := gapSig n) (scaleCol B i 2, B.col i, d)
  step [2009, 3, 19, 1] (l.any id)

/-- The reduction of `GapSVP` to `DGS`. -/
@[expose] noncomputable def gapSvpText [Cosines] (B : RatMatrix n n) (d : ℚ) : Text (anySig n) Bool :=
  (viaCvpText B d).answered (S := gapSig n) gapCvpText

end Reg09

end QL
