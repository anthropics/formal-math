/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Certificates
public import Crypto.World.Density
public import Crypto.World.Labeled
import Crypto.Util.List

/-! # The payoff of a run

It is the value of the program's computation under the handler that answers as the oracles do. -/

namespace Crypto

open Matrix Quantum ITree Crypto.Comp Prog

variable {Ω Ξ α : Type} {ar : Arity Ω Ξ} (O : Oracle ar) (R : QOracle ar)

/-- The branches of a computation are worth its simulation. -/
public theorem Comp.sum_branches {w top : ℕ} {t : Comp ar.qsig α} (ht : ScopedFrom w top t) {K : QBank} (hK : K.W = top)
    (x : Transcript ar) (k : α × Transcript ar → Comp world ℝ) :
    ((branches O R t K x).map fun r => valOn (k (r.1, r.2.2)) r.2.1).sum =
      valOn ((simulate (O.handler R) top t x).bind k) K := by
  induction t generalizing top K x with
  | done => simp [branches]
  | ask e q κ ih =>
    have own : (O.handler R).own = 0 := rfl
    subst hK
    cases e <;> simp only [branches, simulate, sum_map_flatMap, ITree.bind_assoc, ask_bind, own, Nat.add_zero]
    case call o => simpa [Labeled.handler, Labeled.of, Transcript.next] using ih _ (ht _) rfl _
    case qcall o =>
      rw [ih _ ht.2.2 (QBank.oracle_W ..) x]
      rw [show (O.handler R).qcall o x = (query (R o)).map fun _ => x from rfl]
      have := valOn_place_query (R o) q 0 x (fun y => (simulate (O.handler R) K.W (κ ()) y).bind k) K
      simp only [Nat.add_zero] at this
      rw [← this]
    case idle => exact ih _ ht rfl x
    case gate => rw [valOn_gate _ _ ht.1]; exact ih _ ht.2.2 (QBank.applyGate_W ..) x
    case measure =>
      rw [valOn_measure _ ht.1]
      exact congrArg _ (List.map_congr_left fun r hr => ih _ (ht.2 _) (QBank.measure_W hr) x)
    case alloc => rw [valOn_alloc]; exact ih _ ht rfl x
    case free => rw [valOn_free]; exact ih _ ht.2 rfl x
    case abort => simp [valOn, obs]

/-- The payoff of a run is the value of the program's output under the handler. -/
theorem Prog.haltedPayoff_runOn_eq [DecidableEq Ω] [DecidableEq Ξ] (P : Prog Ω Ξ) (ps : List ℕ) (w T : ℕ)
    (input : List Word) (m : ℕ) (pay : BitVec m × Transcript ar → ℝ) :
    haltedPayoff (fun o => pay (o.out, o.side)) (P.runOn ar O R ps w T input m) =
      val ((simulate (O.handler R) w (P.timed ar ps w T input m) []).map pay) (Ket.zero w) := by
  rw [haltedPayoff_run_eq_sum (pay := fun a x => pay (a, x)), ← valOn_proj, ← bind_done_comp,
    ← sum_branches O R (K := ⟨w, _⟩) (P.scoped_timed ..) rfl, proj_single]
  simp

/-- The same for a run of the definitions. -/
public theorem Prog.haltedPayoff_run_eq [DecidableEq Ω] [DecidableEq Ξ] (P : Prog Ω Ξ) (ps : List ℕ)
    (T : ℕ) (input : List Word) (m : ℕ) (pay : BitVec m × Transcript ar → ℝ) :
    haltedPayoff (fun o => pay (o.out, o.side)) (P.run ar O R ps T input m) =
      val ((simulate (O.handler R) 0 (P.timed ar ps 0 T input m) []).map pay) (Ket.zero 0) :=
  P.run_eq_runOn ps T input m ▸ haltedPayoff_runOn_eq ..

end Crypto
