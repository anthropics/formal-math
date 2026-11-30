/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Basic
public import CryptoDefs.Problem

/-! # Adjoined oracles -/

namespace Crypto

variable {Ω Ξ : Type} {ar : Arity Ω Ξ} {r : OracleSpec}

/-- A solver's coin. -/
@[match_pattern] public abbrev Adjoin.coin : Adjoin Ω := none

/-- The names of `ar` among those with a further one. -/
public abbrev Arity.toAdjoin (ar : Arity Ω Ξ) (r : OracleSpec) : ar.qsig.Hom (ar.adjoin r).qsig :=
  { call := some, qcall := id }

namespace Transcript

variable (t : Transcript (ar.adjoin r))

@[simp] public theorem log_nil : log (ar := ar) (r := r) (no_index []) = [] := rfl
@[simp] public theorem log_cons_none (q a) : log (no_index (⟨none, q, a⟩ :: t)) = (q, a) :: t.log := rfl
@[simp] public theorem base_nil : base (ar := ar) (r := r) (no_index []) = [] := rfl
@[simp] public theorem base_cons_some (o q a) : base (no_index (⟨some o, q, a⟩ :: t)) = ⟨o, q, a⟩ :: t.base := rfl

end Transcript

end Crypto
