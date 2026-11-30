/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.LiftCircuits
import QL.Papers.P01.Sieve

/-! # Paper 1, Theorem 4.11 in its minimal form -/

namespace QL.P01

theorem theorem_4_11 : Theorem_4_11 :=
  theorem_4_11_of fun 𝒢 elementary => have ⟨_, lifts⟩ := Sieve.liftBoxed_named.1 𝒢 elementary; ⟨_, _, lifts⟩

end QL.P01
