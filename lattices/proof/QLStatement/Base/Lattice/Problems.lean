/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Problem
public import QLStatement.Base.Lattice.Given
public import PaperDefs.Common.Programs
public import PaperDetails.Common.LatticeProblems

/-! TRUSTED; no machine here. Hermite-SVP in all ranks up to `n`. The other problems are in
`PaperDefs/Common/Lattices` and `PaperDetails/Common/LatticeProblems`. -/

public section

namespace QL.Common

/-- Bases of lattices in `ℚ^d`. -/
abbrev Bases (d : ℕ) : Type := Σ m, RatMatrix d m

/-- Hermite-SVP in all ranks up to `n`. -/
@[expose] def Hsvp (d n : ℕ) (K : ℝ) : Search (Bases d) fun _ => RatVector d :=
  .all (fun m => 1 ≤ m ∧ m ≤ n) (HSVPIn · K d)

end QL.Common
