/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
public import Crypto.Machine.ClassicalRun
public import Crypto.Machine.Metered
import Crypto.Probability.Uniform

/-! # A classical program that never errs wins when the coin always shows 0 -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ]

/-- Its run halts and scores. -/
public theorem run_of_sure {A : Problem Ω Ξ} {P : Prog (Adjoin Ω) Ξ} (cl : P.Classical) {ps T x}
    (sure : 1 ≤ A.successProb P ps T x) (R) :
    ∀ r ∈ P.run A.ar.withCoin ((A.oracle x).adjoin fun _ _ => 0) R ps T (A.input x) A.outLen,
      r.halted ∧ A.score x r.side.base r.out = 1 := by
  have zero (t : OracleSpec.Log ⟨0, wordBits, 1⟩) : (freshAt (fun _ : Fin T => (0 : Word)) t).getD 0 = 0 := by
    unfold freshAt; split <;> rfl
  intro r hr
  by_contra lose
  refine sure.not_gt (Ex_uniform_lt (a := fun _ => 0) (fun c => ?_) ?_)
  · refine cl.exists_mem_run.elim fun r hr => (cl.haltedPayoff_eq (R := R) hr _ _).trans_le ?_
    simp only [winScore]; split_ifs <;> norm_num
  · simp only [zero, cl.haltedPayoff_eq hr, winScore]; split_ifs <;> simp_all

/-- With the coin at 0 and true answers, a classical program halts with a solution, within a polynomial bound on the
meter. -/
@[expose] public def WonAtZero (μ : Meter) (A : ℕ → Problem Ω Ξ) : Prop :=
  ∃ (P : Prog (Adjoin Ω) Ξ) (c : ℕ), P.Classical ∧ ∀ n x, ∃ T R,
    ∀ r ∈ P.run (A n).ar.withCoin (((A n).oracle x).adjoin fun _ _ => 0) R [n] T ((A n).input x) (A n).outLen,
      r.halted ∧ μ.read ⟨r.cost, r.space⟩ ≤ poly c n ∧ (A n).score x r.side.base r.out = 1

variable {A : ℕ → Problem Ω Ξ}

/-- A run that halts in time costs no more. -/
public theorem WonBy.atZero : WonBy .classical (fun _ => 1) A → WonAtZero .steps A
  | ⟨P, c, cl, sure⟩ => ⟨P, c, cl, fun n x => ⟨_, fun _ _ => 0, fun r hr =>
    have ⟨halted, win⟩ := run_of_sure cl (sure n x) _ r hr
    ⟨halted, (exists_path_of_halted hr halted).1, win⟩⟩⟩

/-- The space does not depend on the number of bits that are read off. -/
public theorem WonInSpace.atZero : WonInSpace .classical (fun _ => 1) A → WonAtZero .space A
  | ⟨P, c, cl, h⟩ => ⟨P, c, cl, fun n x => have ⟨T, sure, space⟩ := h n x; ⟨T, _, fun r hr => by
    obtain ⟨halted, win⟩ := run_of_sure cl sure _ r hr
    obtain ⟨_, mem, rfl⟩ := List.mem_map.1 hr
    exact ⟨halted, space _ _ (List.mem_map_of_mem mem), win⟩⟩⟩

end Crypto.Complexity
