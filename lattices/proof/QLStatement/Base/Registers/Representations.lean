/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Hiding

/-! TRUSTED; no machine here. A representation composed with a homomorphism. -/

public section

namespace QL.Sieve.Representation

variable {Γ Γ' Y : Type} [Fintype Y] [DecidableEq Y]

/-- The representation `Δ ∘ ι` of Lemma 32.4 (a). -/
@[expose] def comp [Group Γ] [Group Γ'] (Δ : Representation Γ Y) (ι : Γ' →* Γ) : Representation Γ' Y where
  act g := Δ.act (ι g)
  act_one := by rw [map_one, Δ.act_one]
  act_mul g h := by rw [map_mul, Δ.act_mul]
  unitary g := Δ.unitary _

end QL.Sieve.Representation
