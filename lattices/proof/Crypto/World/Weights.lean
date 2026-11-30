/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Payoff
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic

/-! # The weights of the outcomes of a run form a subprobability -/

namespace Crypto

open Matrix Quantum ITree Crypto.Comp Prog
open scoped ComplexOrder

variable {Ω Ξ α : Type} {ar : Arity Ω Ξ}

public theorem Comp.posSemidef_branches {O : Oracle ar} {R : QOracle ar} (t : Comp ar.qsig α) {K : QBank}
    (x : Transcript ar) (h : K.qs.PosSemidef) : ∀ b ∈ branches O R t K x, b.2.1.qs.PosSemidef := by
  induction t generalizing K x with
  | done => simpa [branches]
  | ask e q k ih =>
    cases e <;> simp only [branches, List.mem_flatMap]
    case call | idle => exact ih _ _ h
    case qcall => exact ih _ _ (by rw [QBank.oracle_eq_conj]; exact h.mul_mul_conjTranspose_same _)
    case gate => exact ih _ _ (by unfold QBank.applyGate; split; exacts [h.mul_mul_conjTranspose_same _, h])
    case measure =>
      rintro b ⟨r, hr, hb⟩
      refine ih _ _ ?_ b hb
      unfold QBank.measure at hr; split at hr
      · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hr
        exact measured_eq_conj .. ▸ h.mul_mul_conjTranspose_same _
      · exact List.mem_singleton.1 hr ▸ h
    case alloc => exact ih _ _ (by rw [QBank.extend, extend_eq_conj]; exact h.mul_mul_conjTranspose_same _)
    case free =>
      refine ih _ _ ?_
      rw [QBank.free, traceTo_eq_sum_conj]
      exact posSemidef_sum _ fun _ _ => h.mul_mul_conjTranspose_same _
    case abort => nofun

public theorem haltedPayoff_nonneg {χ : Type} {m : ℕ} {pay : Outcome Ω Ξ χ m → ℝ} {os : List (Outcome Ω Ξ χ m)}
    (hpay : ∀ o, 0 ≤ pay o) (hw : ∀ o ∈ os, 0 ≤ o.weight) : 0 ≤ haltedPayoff pay os :=
  List.sum_nonneg (List.forall_mem_map.2 fun o ho => mul_nonneg (hw o ho) (hpay o))

variable [DecidableEq Ω] [DecidableEq Ξ] (ar) (O : Oracle ar) (R : QOracle ar) (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ)
  (input : List Word) (m : ℕ)

public theorem Prog.run_weight_nonneg : ∀ r ∈ P.run ar O R ps T input m, 0 ≤ r.weight := by
  simp only [run, List.forall_mem_map]
  intro r hr; split
  · next halted =>
    have runs := Prog.runTo_eq (O := O) (R := R) T P id 0 (.start ps input) ⟨0, .basis 0⟩ []
    obtain ⟨b, hb, e⟩ := List.mem_map.1 ((congrArg (_ ∈ ·) runs).mp
      (List.mem_map_of_mem (List.mem_filter.2 ⟨hr, decide_eq_true (of_decide_eq_true halted).1⟩)))
    have start : (QState.basis 0#0).PosSemidef := proj_single (0 : BitVec 0) ▸ posSemidef_vecMulVec_self_star _
    have last := posSemidef_branches _ _ (K := ⟨0, _⟩) start b hb
    rw [show b.2 = _ from (Prod.ext_iff.1 e).2] at last
    exact (Complex.nonneg_iff.1 last.trace_nonneg).1
  · rfl

theorem Prog.sum_weight_run : ((P.run ar O R ps T input m).map (·.weight)).sum =
    val ((simulate (O.handler R) 0 (P.timed ar ps 0 T input m) []).map fun _ => 1) (Ket.zero 0) := by
  simpa [haltedPayoff] using haltedPayoff_run_eq O R P ps T input m fun _ => 1

public theorem Prog.run_weight_le_one : ((P.run ar O R ps T input m).map (·.weight)).sum ≤ 1 :=
  (sum_weight_run ..).trans_le ((val_one_le ..).trans_eq (nsq_pi_single ..))

variable {ar m} in
public theorem haltedPayoff_run_le_one {pay : Outcome Ω Ξ (Transcript ar) m → ℝ} (h1 : ∀ o, pay o ≤ 1) :
    haltedPayoff pay (P.run ar O R ps T input m) ≤ 1 :=
  (List.sum_le_sum fun o ho => mul_le_of_le_one_right (run_weight_nonneg ar O R P ps T input m o ho) (h1 o)).trans
    (run_weight_le_one ..)

end Crypto
