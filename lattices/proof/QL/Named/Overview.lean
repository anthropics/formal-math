/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartOne
import QL.Named.PartTwo
import QL.Named.PartFive
import QL.P01.Overview
import QL.Quantum.Texts.Basic
import QL.Quantum.Uniform.Calls.CallsLaw
import QL.Quantum.Uniform.Template.Calls

/-! # Paper 1, Overview: the sentences that join several statements, of named programs. Nothing is assumed. -/

namespace QL.Text

open ModuleLattices in
/-- P01 Overview, «Results»: the certificates for bounded rank; Table 2, third row: the factors `O(kn)`. -/
theorem modules_named : CertifiesBoundedRank solvers.filtration.V solvers.filtration.C ∧
    LinearFactors solvers.sivp.P solvers.sivp.C solvers.cvp.P solvers.cvp.C :=
  have ⟨_, _, _, _, _, all⟩ := all_named
  ⟨@certificate_of_bounded_rank _ _ Settings.apps all.filtration.1, linearFactors all.sivp.1 all.cvp.1⟩

open Iso in
/-- Table 1, third and last row. -/
theorem lattices_named : DecodesGivenShort ballLister.1.prog ballLister.2 ∧
    MatchesBarnesWall matcher.1.prog matcher.2 :=
  ⟨decodes_of_short (named.decoder _ le_rfl),
    isometries_of_barnesWall (named.isometries _ le_rfl)⟩

end QL.Text

#named
