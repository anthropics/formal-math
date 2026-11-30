/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartThreeLemmas
import QL.Extract.Same
import QL.P01.Lemmas.Trusted.Machine.Programs

/-! # Paper 1: the data of 19.3, 19.5, 19.6, 22.18, 22.19 and 22.6, which the other algorithms of Part 3 call -/

open QL.Part3

extract within_rounding within_orders within_squareRoot within_sketch within_lowRank within_quadric

same within_rounding within_orders within_squareRoot within_lowRank within_quadric
