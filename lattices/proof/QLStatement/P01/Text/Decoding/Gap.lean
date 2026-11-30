/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Basic
public import QLStatement.Base.Lattice.Coordinates

/-! TRUSTED; no machine here. GapSVP with a filtration oracle (paper 1, text after Theorem B). -/

public section

namespace QL.Text

open Classical in
/-- The test `nd(X₁) ≤ d` of Lemma 11.6 (a), for `D = d²` and the first term `X₁` of the canonical filtration. -/
@[expose] noncomputable def gapSVP {r : ℕ} (n : ℕ) (q : Given r) (D : ℚ) : Alg filtSig Bool :=
  (Alg.ask (S := filtSig) ⟨n, r, q⟩).bind fun Y => Alg.step [11, 6, 2] (decide (StepLe q.G 1 D ⊥ (Y.getD 1 ⊥)))

end QL.Text
