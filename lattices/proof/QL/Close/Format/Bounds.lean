/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Carries

/-! # Quantum programs: the trusted bounds for one input -/

public section

namespace QL.Machine

open Crypto

variable {P : Prog Empty Empty} {ps : List ℕ} {input : List Word} {T m : ℕ}
  {N s : ℕ} (h : Keeps .empty P ps input N s)
include h

theorem Keeps.qubitsOn : QubitsOn P ps input s := fun f r hr =>
  h.qubits _ f r (mem_exec_empty hr)

theorem Keeps.haltsOn (hT : N ≤ T) : HaltsOn P ps input T := fun r hr =>
  h.halts T hT nofun r (runsWith_empty _ ▸ hr)

theorem Keeps.within {N' s' : ℝ} (hN : N ≤ N') (hs : s ≤ s') {Φ : ((BitVec m → Prop) → ℝ) → Prop}
    (hΦ : Φ (outputWeight P ps N input)) : Within P ps input N' s' Φ :=
  ⟨fun f r hr => (h.qubitsOn f r hr).trans hs, N, hN, h.haltsOn le_rfl, hΦ⟩

end QL.Machine
