/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartThreePrograms
import QL.Named.PartThreeDescent
import QL.Papers.P01.Descent
import QL.Papers.P01.Shapes

/-! # Paper 1, Proposition 21.14 and Theorem 22.4 in the words of `PaperDetails` -/

namespace QL.P01

theorem proposition_21_14 : Proposition_21_14 := proposition_21_14_of Part3.runBy_named.root

theorem theorem_22_4 : Theorem_22_4 := theorem_22_4_of Part3.descentToldBy_named Part3.descentBy_named.1

end QL.P01
