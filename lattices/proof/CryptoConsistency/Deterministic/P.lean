/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Deciding
import CryptoConsistency.Deterministic.Typed
import CryptoConsistency.Strings.Outputs
import Crypto.Words.Memory

/-! # P on the machine: by the string function of the verdict, and by the result bit -/

namespace Crypto.Complexity

open Prog

variable {K : Language Bool}

/-- The verdict is a typed function computed in polynomial time. -/
theorem mem_P_iff_typed :
    K ∈ Machine.P ↔ PolyComputable (.const 1) fun _ x => verdictBit K (bitList x) := by
  have same {K P T} (x : List Bool) : (Problem.compute toWords fun y => verdictBit K (bitList y)).successProb P
      [x.length] T (.ofBoolListLE x) = (decision K x.length).successProb P [x.length] T ⟨x, rfl⟩ := by
    rw [successProb_eq_chance, bitList_ofBoolListLE, successProb_decision, inputWords]
  exact exists₂_congr fun P c => and_congr_right fun _ =>
    ⟨fun h => ⟨poly_pos c, h.uses, forall_bitVec fun x => (h.success ..).trans_eq (same x).symm⟩,
      fun ⟨_, h⟩ => ⟨h.uses, forall_strings.2 fun x => (h.success ..).trans_eq (same x)⟩⟩

/-- The bits of the verdict are put out in polynomial time. -/
public theorem mem_P_iff_bitList : K ∈ Machine.P ↔ Machine.PolyTimeStr fun x => bitList (verdictBit K x) :=
  (mem_P_iff_typed.trans polyComputable_iff_str).trans
    (iff_of_eq (congrArg _ (funext fun x => congrArg (bitList <| verdictBit K ·) (bitList_ofBoolListLE x))))

/-- The verdict is the result bit of a classical program without the coin. -/
public theorem mem_P_iff : K ∈ Machine.P ↔ ∃ (C : Prog Empty Empty) (c : ℕ), C.Classical ∧
    (∀ n, C.Within .empty [n] 0 (poly c n)) ∧ ∀ x : List Bool,
      C.result .empty (fun o => nomatch o) [x.length] (inputWords x) 1 (poly c x.length) = verdictBit K x := by
  refine ⟨fun h => ?_, fun ⟨C, c, cl, time, result⟩ => mem_P_iff_typed.2 (.of_result (c := c) cl fun n =>
    ⟨poly_pos c n, time n, ?_⟩)⟩
  · obtain ⟨C, c, cl, time, out⟩ := mem_P_iff_bitList.1 h
    exact ⟨C, c, cl, fun n => (time n).time, fun x => (out x).result_eq cl⟩
  · revert n
    exact forall_bitVec fun x => (result x).trans (by rw [bitList_ofBoolListLE])

/-! ## The first bit -/

/-- The program whose only instruction jumps to its end. -/
public abbrev stop : Prog Empty Empty := .cons (.jmp 1) .nil

theorem runs_stop (n : ℕ) (l : List Word) :
    stop.Runs noOracle 0 0 (.start [n] l) (.done ()) fun _ D κ => D = .start [n] l ∧ κ.steps = 1 :=
  .halt rfl rfl ⟨rfl, rfl⟩

/-- It takes polynomial time. -/
public theorem exists_within_stop : ∃ c, ∀ n, stop.Within .empty [n] 0 (poly c n) :=
  ((PolyBd.const 2).add PolyBd.var.wt).le_poly.imp fun _ hc n => within_of_runs (fun l _ => runs_stop n l)
    (by rintro _ _ _ _ _ _ ⟨⟩ ⟨-, one⟩; have := hc n; simp [length, one]; omega)

/-- It points at its input, so its result says whether the first bit is 1. -/
public theorem result_stop {x : List Bool} {T O} (within : stop.Within .empty [x.length] 0 T) :
    stop.result .empty O [x.length] (inputWords x) 1 T = verdictBit {x | x.head? = some true} x := by
  obtain ⟨_, final, -⟩ := within.final_of_runs rfl trivial (runs_stop _ (inputWords x))
  rw [within.result_eq_final rfl trivial, final, Store.result, readBits_one]
  refine (congrArg BitVec.ofBool (getLsbD_input x 0)).trans ?_
  unfold verdictBit
  rcases x with _ | ⟨_ | _, _⟩
  exacts [(ite_eq_right nofun).symm, (ite_eq_right nofun).symm, (ite_eq_left rfl).symm]

end Crypto.Complexity
