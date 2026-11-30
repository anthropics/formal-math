/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Stg
public import QL.Quantum.Listing.Trusted.Block

/-! # Sockets in long circuits -/

public section

namespace QL

open Ins Common

variable [Extra] [Sockets] {Q : QCtx} (hQ : Q.Fine)
include hQ

/-- `𝒞°` on the input `u j`, gate by gate; the gates may be sockets. -/
theorem LStg.circuit {G : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] [Enc G] {good : G → Prop}
    {D : Q.par.ι → QuantumCircuit G} (hD : Poly Q.par D) (wf : ∀ i, (D i).WellFormed)
    {u : ∀ j, Fin (D (Q.π j)).inputQubits → Bool} (hu : Poly Q.all u)
    (native : Gates.Native (al := Sockets.allowed) good)
    (uses : ∀ i, ∀ p ∈ (D i).gates, good p.gate) :
    LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) ⊤ (fun _ => .cell) ⊤
      fun j => (D (Q.π j)).staged (u j) :=
  have ⟨_, write, run⟩ := QStg.circuit_parts hQ.ok hD wf hu native uses
  (LStgX.small hQ write.oneWay).seq ((LStgX.socket hQ (run.oneWay (rev := False))).seq (.small hQ write.adj.oneWay))

end QL
