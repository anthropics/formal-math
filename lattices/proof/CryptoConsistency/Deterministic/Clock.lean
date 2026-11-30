/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
public import CryptoConsistency.Strings.Outputs
import CryptoConsistency.Deterministic.P
import CryptoConsistency.MachineToTuring.Programs
import CryptoConsistency.TuringToMachine.InTime

/-! # A classical program stopped after polynomial time

The machine has no timer. A program that may fail to halt in time is simulated by a Turing machine, which is run for a
fixed number of steps. -/

namespace Crypto.Complexity

open Prog
open scoped PolyBd

/-- A language in P agrees with classical `P` wherever `P` puts out a bit in polynomially many steps. -/
public theorem exists_clocked_language {P : Prog Empty Empty} (cl : P.Classical) {B : ℕ → ℕ} (hB : PolyBd B) :
    ∃ K ∈ Machine.P, ∀ (x : List Bool) y,
      P.Tracks .steps noOracle 0 0 (.start [x.length] (inputWords x)) (.done y) Puts (B x.length) →
        verdictBit K x = y := by
  obtain ⟨A, c, prints⟩ := MachineToTuring.exists_printing cl (T := fun n => 1 + (P.length + wt n + B n)) (by poly_bd)
  obtain ⟨f, ⟨Q, e, clQ, uses, out⟩, same⟩ := TuringToMachine.exists_stopped A c
  let bit x := Q.result .empty (fun o => nomatch o) [x.length] (inputWords x) 1 (poly e x.length)
  refine ⟨_, mem_P_iff.2 ⟨Q, e, clQ, fun n => (uses n).time, fun x => (verdictBit_setOf bit x).symm⟩, fun x y run => ?_⟩
  obtain ⟨steps⟩ := prints x _ (outputs_of_tracks run le_rfl)
  have printed : f x = bitList y := same x _ (TM2.run_of_outputs steps le_rfl)
  exact (verdictBit_setOf bit x).trans ((printed ▸ out x).result_eq clQ)

end Crypto.Complexity
