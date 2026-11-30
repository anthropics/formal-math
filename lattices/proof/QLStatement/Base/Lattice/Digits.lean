/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.LWE
public import QLStatement.Base.Lattice.Problems

/-! TRUSTED; no machine here. The binary digits of elements of `ℝ/ℤ`, and samples as a test reads them. -/

public section

namespace QL.Common

variable {k m q : ℕ}

/-- The representative in `[0, 1)`. -/
@[expose] noncomputable def _root_.UnitAddCircle.rep (b : UnitAddCircle) : ℝ := AddCircle.equivIco 1 0 b

/-- `⌊N b + c⌋` modulo `N` -/
@[expose] noncomputable def cell (N : ℕ) (c : ℝ) (b : UnitAddCircle) : ZMod N := (⌊N * b.rep + c⌋ : ℤ)

/-- The first `p` binary digits of the representative in `[0, 1)`. -/
@[expose] noncomputable def trunc (p : ℕ) : UnitAddCircle → ZMod (2 ^ p) := cell (2 ^ p) 0

/-- The multiple of `1/q` nearest to `b`. -/
noncomputable abbrev roundTo (q : ℕ) : UnitAddCircle → ZMod q := cell q (1 / 2)

/-- The second components are replaced by their images under `g`. -/
@[expose] def readAll {T : Type} (g : UnitAddCircle → T) (y : Fin m → Pair k q) : Samples (ZMod q) T m k :=
  (.of fun i => (y i).1, fun i => g (y i).2)

/-- What a test that reads `p` digits is given. -/
noncomputable abbrev truncAll (p : ℕ) : (Fin m → Pair k q) → Samples (ZMod q) (ZMod (2 ^ p)) m k := readAll (trunc p)

end QL.Common
