/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.P03Front
import QL.Papers.P03ThmA

/-! # Paper 3: Theorem A and Corollary 5.2 of `PaperDefs/P03`, from the named programs -/

namespace QL.P03

theorem theorem_A : Theorem_A := theorem_A_of fun 𝒢 standard =>
  have ⟨_, named⟩ := thmA_spec.1 𝒢 standard
  ⟨_, _, _, _, named⟩

theorem corollary_5_2 : Corollary_5_2 := corollary_5_2_of fun 𝒢 standard =>
  have ⟨_, named⟩ := fixed_spec.1 𝒢 standard
  ⟨_, _, _, _, named⟩

end QL.P03
