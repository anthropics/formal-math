/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.Assembly.Endgame

/-!
# §4 "The counting inequalities" and §6 "Proofs of Theorems A, B, C" — assembly barrel

Reference: the paper, labels `prop:zeroside-rank`, `eq:zeroside-rank`,
`prop:zeroside`, `eq:zeroside`, `eq:zeroside2`, and `sec:proofs` (proofs of `thm:A`, `thm:B`, `thm:C`).

This barrel module re-exports the four submodules of `Zeta23.Assembly`:
* `Zeta23.Assembly.Matrix` — Parts A–D (matrix counting inequalities, Frobenius perturbation,
  `H`/`F` vs `λ₁`, fixed-`T` explicit inequalities, hat/tilde unit conversions, trace inputs).
* `Zeta23.Assembly.Growth` — Parts E, F2, F5 (`EpsLowerBound`/`DyadicLowerBound`, asymptotic
  wrappers, growth lemmas, and `calE_tendsto_zero`).
* `Zeta23.Assembly.Windows` — Parts F0–F1 (window additivity and concrete fixed-`T` seams).
* `Zeta23.Assembly.Endgame` — Parts F3–F4 (`thmA_abstract`, `thmB_abstract`, `thmC_abstract`).
-/
