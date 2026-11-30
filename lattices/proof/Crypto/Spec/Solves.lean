/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Comp.Cases
import Crypto.World.Tape
public import Crypto.Machine.Computes
public import CryptoDefs.Notions
public import Crypto.Machine.Adjoin
public import Crypto.Machine.MapNames
public import Crypto.World.Value

/-! # Solving a problem, in terms of the computation of a program -/

namespace Crypto

open ITree Crypto.Comp Quantum

variable {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] {A : Problem Ω Ξ}

public theorem winScore_eq_one {p : Prop} [Decidable p] : winScore p = 1 ↔ p := by unfold winScore; split <;> simp [*]

/-- The oracle `O`, asked coherently as at the start; coins are drawn afresh. -/
@[expose] public noncomputable def Oracle.withCoin {ar : Arity Ω Ξ} (O : Oracle ar) :
    Handler ar.withCoin.qsig world (Transcript ar) where
  call
    | .coin, _, t => (sample (uniform Word)).map (·, t)
    | some o, q, t => .done (O o t q, ⟨o, q, O o t q⟩ :: t)
  qcall o t := (query (O (ar.emb o) [])).map fun _ => t

namespace Problem

open Classical in
/-- The probability that a computation on `w` qubits returns an output that scores 1. -/
@[expose] public noncomputable def prob (x : A.Inst) (w : ℕ) (t : Comp A.ar.withCoin.qsig (BitVec A.outLen)) : ℝ :=
  val ((simulate (A.oracle x).withCoin w t []).map fun r => if A.score x r.2 r.1 = 1 then 1 else 0) (Ket.zero w)

public theorem value_eq (P : Prog (Adjoin Ω) Ξ) (ps : List ℕ) (T : ℕ) (x : A.Inst) : A.value P ps T x =
    val ((simulate (A.oracle x).withCoin 0 (P.timed _ ps 0 T (A.input x) A.outLen) []).map fun r => A.score x r.2 r.1)
      (Ket.zero 0) := by
  simp only [value, Prog.haltedPayoff_run_eq (pay := fun r => A.score x r.2.base r.1)]
  exact (deferred_tape Eq rfl (fun _ _ => rfl) (by rintro _ _ _ _ rfl; exact ⟨_, rfl, rfl⟩) (fun _ _ => rfl)
    (P.scoped_timed ..) (P.within_timed ..) rfl).Ex_val_eq (fun _ _ _ h => by rw [Ex_const, h.1, h.2]) _

public theorem successProb_eq (P : Prog (Adjoin Ω) Ξ) (ps : List ℕ) (T : ℕ) (x : A.Inst) :
    A.successProb P ps T x = prob x 0 (P.timed _ ps 0 T (A.input x) A.outLen) :=
  (value_eq (A := { A with score x t y := winScore (A.score x t y = 1) }) P ps T x).trans
    (congrArg (val · _) (congrArg (ITree.map · _) (funext fun _ => if_congr .rfl rfl rfl)))

end Problem

/-- The names of `ar` among those of a solver. -/
public abbrev Arity.toWithCoin (ar : Arity Ω Ξ) : ar.qsig.Hom ar.withCoin.qsig := ar.toAdjoin _

namespace Prog

variable {ps : List ℕ} {m : ℕ}

/-! ## Programs that do not use the coin -/

/-- The same text among the names of a solver. -/
public abbrev withCoin (P : Prog Ω Ξ) : Prog (Adjoin Ω) Ξ := P.mapNames some id

variable {P : Prog Ω Ξ} {ar : Arity Ω Ξ} {T : ℕ}

public theorem within_withCoin {w : ℕ} : P.withCoin.Within ar.withCoin ps w T ↔ P.Within ar ps w T :=
  within_mapNames ar.toWithCoin fun | .inl _ | .inr _ => rfl

omit [DecidableEq Ω] [DecidableEq Ξ] in
public theorem timed_withCoin {w : ℕ} (l : List Word) (b : ℕ) :
    P.withCoin.timed ar.withCoin ps w T l b = mapNames ar.toWithCoin (P.timed ar ps w T l b) :=
  timed_mapNames ar.toWithCoin (fun | .inl _ | .inr _ => rfl) l b

omit [DecidableEq Ω] [DecidableEq Ξ] in
theorem output_withCoin {w : ℕ} (l : List Word) (b : ℕ) :
    P.withCoin.output ar.withCoin.qsig ps w T l b = mapNames ar.toWithCoin (P.output ar.qsig ps w T l b) := by
  rw [output, tree_mapNames ar.toWithCoin, output, mapNames_map]

/-- A classical program without oracles succeeds if its result is the value. -/
public theorem successProb_compute {α : Type} {enc : α → List Word} {f : α → BitVec m} {P : Prog Empty Empty}
    (h : P.Within .empty ps 0 T) (hP : P.Classical) (x : α) :
    (Problem.compute enc f).successProb P.withCoin ps T x =
      winScore (P.result .empty (fun o => nomatch o) ps (enc x) m T = f x) := by
  obtain ⟨y, ends⟩ := (hP.output noOracle ps 0 T (enc x) m).eq_done (h.total_output trivial m)
  rw [Problem.successProb_eq, (within_withCoin.2 h).timed_eq trivial le_rfl, output_withCoin,
    result_eq (F := nofun) nofun hP, h.timed_eq trivial le_rfl, Problem.prob, ends]
  simp only [mapNames_done, simulate_done, map_done, val_done, nsq_pi_single, winScore_eq_one, mul_one]; rfl

end Prog

/-- What a program without coins computes in polynomial time is `PolyComputable`. -/
public theorem PolyComputable.of_result {m : LenExpr} {f : (n : ℕ) → BitVec n → BitVec (m.eval n)}
    {C : Prog Empty Empty} (hC : C.Classical) {c : ℕ}
    (h : ∀ n, m.eval n ≤ poly c n ∧ C.Within .empty [n] 0 (poly c n) ∧
      ∀ x, C.result .empty (fun o => nomatch o) [n] (toWords x) (m.eval n) (poly c n) = f n x) : PolyComputable m f :=
  ⟨C.withCoin, c, (Prog.classical_mapNames ..).2 hC, fun n => (h n).1,
    fun n => Prog.uses_time_iff.2 (Prog.within_withCoin.2 (h n).2.1),
    fun n x => ((Prog.successProb_compute (h n).2.1 hC x).trans (ite_eq_left ((h n).2.2 x))).ge⟩

end Crypto
