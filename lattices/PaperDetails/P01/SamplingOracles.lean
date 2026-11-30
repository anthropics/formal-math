/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Notions

/-! Paper 1, details: sampling oracles as a class of laws. -/

@[expose] public section

namespace QL.P01

open Common

/-- The laws of the answers of sampling oracles: an instance of `β` bits gets an answer of at most `β^c` bits. -/
def samplingOracles (c : ℕ) : OracleClass SamplingInstance fun I => Fin I.rank → ℤ :=
  fun I => PMF.map some '' {μ | I.IsValid → ∀ y ∈ μ.support, bitSize y ≤ bitSize I ^ c}

end QL.P01
