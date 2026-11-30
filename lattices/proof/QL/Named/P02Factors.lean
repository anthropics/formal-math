/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P02
import QL.Named.PartTwo
import QL.P02.Side.Shortest

/-! # Paper 2: approximation factors at particular parameters, of named programs. Nothing is assumed. -/

namespace QL.P02

open Common End

/-- P02 Remark 10.3, last clause. -/
theorem bothSolved_named : let x := ModuleLattices.solvers
    BothSolved x.sivp.P x.sis.P x.sis.N x.sivp.C x.sis.C :=
  smallRanks_named.bothSolved

/-- P02, after Corollary 11.2. -/
theorem ajtaiFactor_named : AjtaiFactor cSmall progCollisions.1.oalg progCollisions.2.oalg :=
  progCollisions_spec.ajtaiFactor

end QL.P02

#named
