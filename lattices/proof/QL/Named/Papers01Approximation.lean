/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartThree
import QL.Papers.P01.Approximation
import QL.Papers.P01.Relaxation
import QL.Papers.P01.Rings

/-! # Paper 1, Theorems 14.1 and 17.16, Proposition 23.5 and Remark 24.10 in their minimal forms -/

namespace QL.P01

theorem theorem_14_1 : Theorem_14_1 := theorem_14_1_of Part3.theoremR_named

theorem theorem_17_16 : Theorem_17_16 := theorem_17_16_of Part3.bitsAndSteps_named

theorem proposition_23_5 : Proposition_23_5 := proposition_23_5_of Part3.rankTwo_named

theorem remark_24_10a : Remark_24_10a := remark_24_10a_of Part3.theoremAOver_named

end QL.P01
