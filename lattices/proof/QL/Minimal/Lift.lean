/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases
public import QLStatement.Base.Machine.Program
public import Crypto.Spec.Solves
import Crypto.Words.Pack
import Crypto.Machine.Width
import Crypto.World.Payoff

/-! # From programs without oracle to solvers of a problem of `CryptoDefs.Problem`

A program `P` without oracle is a solver `P.withCoin` that never asks for a coin: its value on a problem without
oracle is its payoff, and it halts as `P` does. The words `write` and `read` are those of `MatrixInMemory`. -/

public section

namespace QL.Minimal

open Crypto ITree Crypto.Comp Quantum

/-! ## Runs -/

variable (P : Prog Empty Empty) {Inst : Type} {input : Inst → List Word} {oracle : Inst → Oracle Arity.empty}
  {outLen : ℕ} (ps : List ℕ) (T : ℕ) (x : Inst)

/-- The value of `P` as a solver is its payoff. -/
theorem value_withCoin {score : Inst → Transcript Arity.empty → BitVec outLen → ℝ} :
    Problem.value ⟨.empty, Inst, input, oracle, outLen, score⟩ P.withCoin ps T x =
      Prog.haltedPayoff (fun r => score x [] r.out) (runs P ps T (input x) outLen) := by
  have silent (t : Transcript Arity.empty) : t = [] := by
    rcases t with _ | ⟨⟨⟨⟩, _⟩, _⟩
    rfl
  have same : (oracle x).withCoin.comap Arity.empty.toWithCoin = Oracle.handler (ar := .empty) nofun nofun := by
    unfold Handler.comap Oracle.handler
    congr 1 <;> exact funext nofun
  rw [Problem.value_eq, Prog.timed_withCoin, simulate_mapNames, same, runs,
    Prog.haltedPayoff_run_eq (pay := fun r => score x [] r.1)]
  exact congrArg (val · _) (congrArg (ITree.map · _) (funext fun r => by rw [silent r.2]))

/-- The probability of success of `P` as a solver is that of an output with score 1. -/
theorem successProb_withCoin {score : Inst → Transcript Arity.empty → BitVec outLen → ℝ} :
    Problem.successProb ⟨.empty, Inst, input, oracle, outLen, score⟩ P.withCoin ps T x =
      outputWeight P ps T (input x) fun y => score x [] y = 1 :=
  value_withCoin P ps T x

/-- In a search problem the value is the probability of a winning output. -/
theorem value_winScore {win : Inst → BitVec outLen → Prop} [∀ x y, Decidable (win x y)] :
    Problem.value ⟨.empty, Inst, input, oracle, outLen, fun x _ y => winScore (win x y)⟩ P.withCoin ps T x =
      outputWeight P ps T (input x) (win x) := by
  rw [value_withCoin, outputWeight]
  exact congrArg (Prog.haltedPayoff · _) (funext fun r => by by_cases h : win x r.out <;> simp [winScore, h])

/-- In a search problem success is a winning output. -/
theorem successProb_winScore {win : Inst → BitVec outLen → Prop} [∀ x y, Decidable (win x y)] :
    Problem.successProb ⟨.empty, Inst, input, oracle, outLen, fun x _ y => winScore (win x y)⟩ P.withCoin ps T x =
      outputWeight P ps T (input x) (win x) := by
  simp only [successProb_withCoin, winScore_eq_one]

variable {P ps T} in
/-- The solver halts in the time of `P`, on every input and whatever the coins. -/
theorem _root_.QL.HaltsWithin.uses_withCoin {N : ℕ} (h : HaltsWithin P ps N T) (counted : Adjoin Empty → Bool) :
    P.withCoin.Uses Arity.empty.withCoin ps { time := T } counted :=
  Prog.uses_time_iff.2 (Prog.within_withCoin.2 h.time)

variable {P ps T} in
/-- The same with a bound `Q` for the qubits of `P`. -/
theorem _root_.QL.HaltsWithin.uses_withCoin_qubits {N Q : ℕ} (h : HaltsWithin P ps N T) (le : N ≤ Q)
    (counted : Adjoin Empty → Bool) :
    P.withCoin.Uses Arity.empty.withCoin ps { time := T, qubits := Q } counted where
  qubits O _ input := Prog.width_le_iff.2 (fun fuel => by
    have fits := Prog.width_le_iff.1 (fun O => h.qubits O nofun input) fuel
    rw [Prog.tree_mapNames Arity.empty.toWithCoin]
    exact (fits.mono (Nat.cast_le.2 le)).mapNames _) O
  halts := (h.uses_withCoin counted).halts

/-! ## Words -/

variable {κ r c : ℕ}

/-- The bit word of a matrix. -/
@[expose] def spell (κ : ℕ) (M : Fin r → Fin c → ℤ) : MatrixInMemory κ r c :=
  pack fun i : Fin (r * c) => BitVec.ofInt (wordBits * κ) (M i.divNat i.modNat)

theorem read_eq (x : MatrixInMemory κ r c) : read κ x = x.mat := rfl

/-- Entries that fit are read back. -/
theorem mat_spell {M : Fin r → Fin c → ℤ} (hκ : 1 ≤ κ)
    (fits : ∀ i j, -2 ^ (64 * κ - 1) ≤ M i j ∧ M i j < 2 ^ (64 * κ - 1)) : (spell κ M).mat = Matrix.of M := by
  ext i j
  have entry : blocks (spell κ M) (finProdFinEquiv (i, j)) = BitVec.ofInt (wordBits * κ) (M i j) := by
    have position := finProdFinEquiv.symm_apply_apply (i, j)
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at position
    simp only [spell, blocks_pack, position]
  rw [MatrixInMemory.mat, Matrix.of_apply, Matrix.of_apply, entry]
  exact BitVec.toInt_ofInt_eq_self (by unfold wordBits; omega) (fits i j).1 (fits i j).2

/-- Entries in `[0, 2^(64 κ - 1))` are read back. -/
theorem mat_spell_of_nonneg {M : Fin r → Fin c → ℤ} (hκ : 1 ≤ κ)
    (fits : ∀ i j, 0 ≤ M i j ∧ M i j < 2 ^ (64 * κ - 1)) : (spell κ M).mat = Matrix.of M :=
  mat_spell hκ fun i j => ⟨(neg_nonpos.2 (by positivity)).trans (fits i j).1, (fits i j).2⟩

end QL.Minimal
