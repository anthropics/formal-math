/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Prefaces
public import QL.Host.Stacks.Given
import Crypto.Machine.Paths

/-! # A quantum program whose start is prepared, in the trusted format -/

public section

namespace QL.Machine.Prefaces

open Crypto Crypto.Comp ITree Tape

variable {F : Prog (Adjoin Empty) Empty} {l : List Word} {T : ℕ}

/-- A quantum program: the steps add, the qubits and the law of the output are the same. -/
theorem within {A : Prog Empty Empty} {ps ps' input input' S} (h : Prefaces F ps input l ps' input' T S) {N s : ℝ}
    {m : ℕ} {Φ : ((BitVec m → Prop) → ℝ) → Prop} (run : Within A ps' input' N s Φ) :
    Within (F.before A) ps input (N + T) s Φ := by
  obtain ⟨qubits, N₀, le, halts, law⟩ := run
  have ends := haltsOn_iff_ceases.1 halts
  have ends' := haltsOn_iff_ceases.2 (h.ceases ends le_rfl)
  refine ⟨(qubitsOn_iff.2 (h.qubitsWithin ends.steps (qubitsOn_iff.1 qubits.floor.1 _))).mono qubits.floor.2,
    N₀ + T, by push_cast; gcongr, ends', ?_⟩
  rwa [funext ends'.outputWeight_eq_worth, h.output_before ends.steps (by omega), ← funext halts.outputWeight_eq_worth]

end QL.Machine.Prefaces
