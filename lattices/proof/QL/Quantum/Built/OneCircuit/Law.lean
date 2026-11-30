/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Single
public import QL.Host.Device.Formats
import QL.Quantum.Built.OneCircuit.Program
import QL.Quantum.Listing.Trusted.Given
import QL.Machine.Runs.Halting
import Batteries.Data.BitVec.Lemmas

/-! # The law of the single circuit that simulates a program -/

public section

namespace QL

open Crypto Common Machine

variable {P : Prog Empty Empty} {ps : List ℕ} {β T m : ℕ}

/-- The law of the output, for events. -/
theorem Simulates.pr_law {D : CircuitSizes → Common.QuantumCircuit} (h : Simulates P D) {C : Common.QuantumCircuit}
    (hC : C = D (ps.map .mk, ⟨β⟩, ⟨T⟩, ⟨m⟩)) {x : BitVec β} (ends : EndsWithin P ps (toWords x) T)
    (good : List Bool → Prop) :
    (C.law (x.getLsbD ·)).prob {v | good (.ofFn v)} =
      outputWeight P ps T (toWords x) fun r : BitVec m => good (.ofFn fun i : Fin m => r.getLsbD i) := by
  classical
  have simulates := h ps β T m
  rw [← hC] at simulates
  obtain ⟨wf, -, output, law⟩ := simulates
  clear hC
  subst output
  rw [PMF.pr_eq_sum (s := Finset.univ) (by simp), outputWeight_eq_sum]
  refine (Fintype.sum_bijective (fun (r : BitVec C.outputQubits) (i : Fin C.outputQubits) => r.getLsbD i) ?_
    _ _ fun r => ?_).symm
  · refine ⟨fun r r' e => BitVec.eq_of_getLsbD_eq fun i hi => congrFun e ⟨i, hi⟩, fun v => ⟨.ofFnLE v, ?_⟩⟩
    exact funext fun i => by simp [BitVec.getElem_ofFnLE]
  · rw [Common.QuantumCircuit.law_real wf, law x ends r]
    rfl

end QL
