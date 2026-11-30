/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Deterministic.Verdicts
public import ConsistencyDefs.Turing
import CryptoConsistency.Languages.Deciding
import CryptoConsistency.TuringToMachine.InSpace

/-! # PSPACE on the machine: to string functions, and from Turing machines -/

namespace Crypto.Complexity

open ITree Prog Hosting
open scoped PolyBd

variable {K : Language Bool}

open Classical in
/-- The verdict is an output string; the steps of the one path are its time. -/
public theorem PutsVerdict.polySpaceStr : PutsVerdict .space K → Machine.PolySpaceStr fun x => [decide (x ∈ K)]
  | ⟨P, c, cl, h⟩ => by
    obtain ⟨e, he⟩ : ∃ e, ∀ n, P.length + poly c n + 1 ≤ poly e n := PolyBd.le_poly (by poly_bd)
    refine ⟨P, e, cl, fun x => ⟨le_of_add_le_right (he _), ?_⟩⟩
    obtain ⟨T, steps⟩ := (h x).exists_steps
    exact ⟨_, (bitList_verdictBit x ▸ outputs_of_tracks steps le_rfl).inSpace (spaceWithin_of_tracks
      (fun _ _ => .done trivial) (fun l hl => hl ▸ h x) (le_of_add_le_left (he _)))⟩

/-- The program that runs a Turing machine keeps to its space on every list of words. -/
public theorem mem_PSPACE_of_turing (h : K ∈ TM2.PSPACE) : K ∈ Machine.PSPACE := by
  obtain ⟨C, c, cl, bounds, out⟩ := TuringToMachine.polySpaceExpTimeStr h
  simp only [← bitList_verdictBit] at out
  refine ⟨C.withCoin, c, fun n => 2 ^ poly c n, (classical_mapNames ..).2 cl, fun n => uses_space_iff.2
    ⟨within_withCoin.2 (bounds n).1, spaceWithin_mapNames Arity.empty.toWithCoin (bounds n).2⟩,
    forall_strings.2 fun x => ge_of_eq ?_⟩
  rw [successProb_compute (bounds _).1 cl]
  exact ite_eq_left ((out x).2.result_eq cl)

end Crypto.Complexity
