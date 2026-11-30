/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Oracle.OnSpelled
public import Crypto.World.Approx
import CryptoConsistency.BoundedError.BQP
import CryptoConsistency.CircuitToMachine.Describer
import CryptoConsistency.Oracle.Uncompute
import Crypto.Lang.Program.Surface

/-! # Coherent queries answered by the circuit of a decider

The code writes the description of the circuit for strings longer than the query by `n` zeros, so that the error is
small in terms of `n`, and answers by compute, copy, uncompute. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Asm Lang Quantum CircuitToMachine
open Prog hiding Runs

namespace Oracles

/-- The size at which queries are decided: above their width `poly d n`. -/
@[expose] public def aboveWidth (d : ℕ) : LenExpr := .add (.poly d) .var

/-- The code `c` answers a coherent query of `w` bits at size `n` as `u` does, in `B` steps. -/
public abbrev AnswersAs (c : Code Empty Empty) (n w B : ℕ) (u : Comp noOracle Unit) : Prop :=
  ∀ D : Store, D.aregs 1 = n →
    c.Runs noOracle 0 (inMemory .univ ⊤) (w + 1) D u fun _ F k => F.aregs 1 = n ∧ k ≤ B

/-! ## The program -/

/-- Write the description, then compute, copy and uncompute. -/
proc describeAndAnswer {m a B : ℕ} (describe : Filling m B) (h : a ≤ B) (size m a B)
    (var description : vec B) (wire z : vec a × vec 1) using noOracle :=
  describe description
  answerCoherently (w := B) h description z

theorem den_describeAndAnswer {m a B : ℕ} {describe : Filling m B} (h : a ≤ B) {y : Fin B → Word}
    (den : ∀ old, ⟦describe⟧ {} (old, ()) = .done (y, ())) (s) :
    (⟦describeAndAnswer describe h⟧ {} s).map (fun _ => ()) = ⟦answerCoherently h⟧ ((), (), (), y, ()) () := by
  obtain ⟨old, ⟨⟩⟩ := s
  run_proc [describeAndAnswer, den]
  exact ITree.map_id' _

variable {C : ℕ → QCirc} (D : Describer C) (d : ℕ)

/-- A number of words that hold the description, and of wires that hold the query and the circuit. -/
def answerRoom : LenExpr := .add (.poly d) ((LenExpr.poly D.c).subst (aboveWidth d))

/-- The program that answers on the wires of a query. -/
def answerer : PolyProgram (fun _ => noOracle) (fun n => [.block (poly d n) 1]) fun _ => 0 where
  main n :=
    { layout := layout% [LenExpr.eval_poly n d]
      body := describeAndAnswer (a := poly d n) (D.stmt ((aboveWidth d).eval n) ((answerRoom D d).eval n))
        (Nat.le_add_right ..)
      result := place% (var description) => description[0 ..+ 0] }
  poly := by
    have := D.polyTime (aboveWidth d).polyBd (answerRoom D d).polyBd
    have := poly_answerCoherently (Θ := fun _ => noOracle) (a := poly d) (w := (answerRoom D d).eval)
      (fun _ => Nat.le_add_right ..) (answerRoom D d).polyBd (answerRoom D d).polyBd
    have := (aboveWidth d).polyBd; have := (answerRoom D d).polyBd; have := PolyBd.poly d
    poly_stmt
  sizes := by
    have := (aboveWidth d).polyBd; have := (answerRoom D d).polyBd; have := PolyBd.poly d
    poly_static

/-- Its code answers as `answerCoherently` does on the description of the circuit. -/
theorem answersAs_answerer (n : ℕ) : ∃ (y : Fin ((answerRoom D d).eval n) → Word) (rest : List Word),
    List.ofFn y = (C (poly d n + n)).words ++ rest ∧
      AnswersAs (answerer D d).program.code n (poly d n) (((answerer D d).main n).cost 0)
        (⟦answerCoherently (a := poly d n) (w := (answerRoom D d).eval n) (Nat.le_add_right ..)⟧
          ((), (), (), y, ()) ()) := by
  obtain ⟨y, rest, hy, den⟩ := D.den (n := (aboveWidth d).eval n) (B := (answerRoom D d).eval n)
    (by simp [answerRoom, LenExpr.eval])
  refine ⟨y, rest, hy, fun E hE => ?_⟩
  have run := ((answerer D d).main n).runs hE (by simp) le_rfl 0
  rw [place, placement_id, rename_id, show Lang.numQubits [.block (poly d n) 1] = poly d n + 1 by simp] at run
  rw [← (answerer D d).program.uniform n]
  exact (congrArg (Code.Runs _ _ _ _ _ _ · _) ((ITree.map_map ..).trans (den_describeAndAnswer _ den _))).mp
    ((run.enlarge (le_inMemory le_top le_top)).map' (f := fun _ => ())
      fun _ _ k h => ⟨k, le_rfl, h.2, h.1.2⟩)

end Oracles

open Oracles in
/-- From a decider of the queries with error `η²`, polynomial code that answers them up to `4η`. -/
public theorem WonBy.answersCoherently {k : Model} {L : Language Bool} (d : ℕ) {η : ℕ → ℝ} (hη : ∀ m, 0 ≤ η m)
    (h : WonBy k (fun m => 1 - η m ^ 2) (decision (spellings L))) :
    ∃ (c : Code Empty Empty) (B : ℕ → ℕ), PolyBd B ∧ ∀ n, ∃ u, AnswersAs c n (poly d n) (B n) u ∧
      Scoped (poly d n + 1) u ∧ Approx (4 * η (poly d n + n)) (poly d n + 1) (fun _ _ => True) (close nofun u)
        (query fun q : BitVec (poly d n) => verdictBit L (spelled q)) := by
  obtain ⟨C, uniform, wire, good⟩ := h.exists_family
  obtain ⟨D⟩ := exists_describer uniform
  refine ⟨(answerer D d).program.code, _, (answerer D d).polyBd_cost (p := 0) ((answerer D d).polyBd_calls.of_le
    fun _ => (congrArg (Stmt.calls · _) (Subsingleton.elim ..)).le), fun n => ?_⟩
  obtain ⟨y, rest, hy, run⟩ := answersAs_answerer D d n
  refine ⟨_, run, by simpa using Stmt.isScoped (Q := [.block (poly d n) 1]) ..,
    near_answerCoherently (a := poly d n) (width_le_of_words hy) (Nat.le_add_right ..) (wire _) (hη _) (fun x => ?_) hy⟩
  obtain ⟨z, len, same⟩ := exists_padded (toBV x) (Nat.le_add_right _ n)
  have input m : QCirc.inputWord m (.ofFn x) = QCirc.inputWord m z := congrArg BitVec.ofFnLE (funext fun i => by
    rw [← BitVec.getLsbD_ofBoolListLE (bs := z), ← BitVec.testBit_toNat, same, BitVec.testBit_toNat]
    by_cases h : i < poly d n <;> simp [h])
  rw [QCirc.prob, QCirc.outProb, QCirc.final, input, ← len, spelled, ← same, verdictBit_eq, BitVec.getLsbD_ofBool]
  exact (good z).trans_eq (congrArg _ (verdictBit_eq z))

end Crypto.Complexity
