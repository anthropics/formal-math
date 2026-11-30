/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Part1.Intro.Programs
import QL.P01.Claims.Classical
import QL.Extract.Closed
import QL.Named.Library.Quantum

/-! # Paper 1, Sections 1 and 26: claims of the running text on programs, of named programs. Nothing is assumed. -/

namespace QL

open IntLat Part1

/-- The program of one round in the proof of Proposition 7.5, with its constant. -/
def roundRunner : Long.Source × ℕ from exists_round
/-- Section 1.4, the analogue of Regev's iterative step. -/
theorem round_named : OneRound roundRunner.1.prog roundRunner.2 := by named

/-- Klein's sampler on the dual lattice (Remark 1.6 (b)). -/
def kleinSampler : Common.Made from exists_kleinProgram
/-- Remark 1.6 (b), second sentence. -/
theorem klein_named : KleinProgram kleinSampler.oalg := by named

/-- The sampler for sublattices of `ℤ^m'` (Remark 1.6 (c)). -/
def projectionSampler : Common.MadeAfter from exists_sublatticeProgram
/-- Remark 1.6 (c), fourth sentence. -/
theorem sublattice_named : SublatticeProgram projectionSampler.oalg := by named

/-- The list decoder for sublattices of `ℤ^m'` (Section 26.3). -/
def roundingLister : Machine.Source × ℕ from exists_sublatticeLists
/-- Section 26.3, the list of all points within distance one. -/
theorem sublatticeLists_named : Ball.SublatticeLists roundingLister.1.plain roundingLister.2 := by named

#named

end QL
