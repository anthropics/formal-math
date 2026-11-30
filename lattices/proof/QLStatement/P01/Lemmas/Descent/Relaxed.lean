/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Slack
public import QLStatement.Base.Tie.Text.Log

/-! TRUSTED. No machine here. The output of a square-root step; the loops of Approx that Theorem 17.16 counts. -/

public section

namespace QL

open Matrix NumberField Shape Alg

namespace Square

variable [WeylFacts] [FlagFacts] {E : Type} [Field E] [NumberField E] {δ : ℕ} (U : LatData E (Fin δ)) {ν : Shape δ}

/-- (17.2): the output `(F, s T, s)` of (Square root) for forms with logarithms of the bounds at most `Ω`. -/
structure IsRoot (N : ℕ) (Ω : ℝ) (c : MForm E (SST ν)) : Prop where
  majorized : (U.weylN ν).IsMajorized c
  G_eq : c.G = (c.s : E) • ssForm ν U.T
  lower : TotLe (((3 / 10 * c.s : ℚ) : E) • ssForm ν U.T) ((dimV ν : E) • c.φ)
  upper : TotLe ((dimV ν : E) • c.φ) ((c.s : E) • ssForm ν U.T)
  log_le : c.logBound ≤ Ω / 2 + theta0 N + Boot.zErr Const.Cz δ ν.cols

end Square

namespace Approx

/-- The position in `cycles` of the loop that repeats the first stage while it returns a saturated submodule: the
statement after the test in the body of the outer loop. -/
abbrev stagesInCycles : List Dir := [.body, .rest, .first]

/-- The position of the loop of the first stages in `approx`. In a log, the entries `(stagesAt, .enter)` are the outer
iterations, the entries `(stagesAt, .again)` the first stages that return a saturated submodule
(`Approx.part_stagesAt`). -/
abbrev stagesAt : List Dir := [.rest, .rest, .rest, .rest, .rest, .first] ++ stagesInCycles

end Approx

end QL
