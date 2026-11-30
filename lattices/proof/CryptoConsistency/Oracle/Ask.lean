/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Chance
public import CryptoConsistency.Oracle.Spelled
import Crypto.Lang.Program.Poly
import CryptoConsistency.Strings.Input
import Crypto.Circuit.Register
import Crypto.Lang.Program.Surface
import Crypto.Machine.ClassicalRun
import Crypto.Machine.Space
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! # The oracle is of use: one call decides its language, classically or coherently -/

namespace Crypto.Complexity.Oracles

open Matrix ITree Crypto.Comp Prog Lang Lang.Circ Quantum
open scoped PolyBd

/-! ## The query -/

/-- The bits of the input `x`, and a 1 after the first `n`. -/
proc mark {n w k : ℕ} (hn : n < w) (hk : w ≤ k * 64) (size n w k) (in x : vec k) (var m : vec w) :=
  unpackBits hk x m
  m[n] := 1

theorem den_mark {Ω Ξ : Type} {Θ : QSig Ω Ξ} (x : List Bool) {w : ℕ} (hn : x.length < w) (hk) {y : Fin (words w) → Word}
    (input : y = fun j => memOf (inputWords x) j.1) (m) :
    ⟦mark (Θ := Θ) hn hk⟧ { x := y } { m } = .done { m := fun i => bitW ((marked w x).getLsbD i) } := by
  run_proc [mark, den_unpackBits, input, testBit_natOfWords_input x (words_mono hn.le)]
  refine congrArg (fun m => ITree.done (m, ())) (funext fun i => ?_)
  simp only [marked, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE, Function.update_apply, Fin.ext_iff]
  grind [bitW]

variable {L : Language Bool}

/-- The oracle tells the verdict on the string that is marked. -/
public theorem member_marked (x : List Bool) (t) :
    member L () t (marked (poly 1 x.length) x) = verdictBit L x :=
  congrArg (verdictBit L) (spelled_marked (w := poly 1 x.length) (by simp))

/-! ## One call -/

/-- The program that asks about its input. -/
def askInput : PolyProgram (fun n => (askArity (poly 1 n)).qsig) (fun _ => []) fun _ => 1 where
  main n := main% (size n (poly 1 n) (words (poly 1 n))) (var z : vec (words (poly 1 n)) × vec 1)
      (var m : vec (poly 1 n)) =>
    mark (n := n) (by simp) (le_words_mul _) z.1 m
    packBits (le_words_mul _) m z.1
    ask () z
    return z.2

theorem den_askInput (x : List Bool) : ((askInput.main x.length).den (memOf (inputWords x))).map (bitsOfWords 1) =
    .ask (.call ()) (marked _ x) .done := by
  run_proc [askInput, Main.den]
  rw [den_mark x _ _ (funext fun j => by simp [Layout.readW, Homes.read, Home.read, memFrom, Home.cells, Homes.cells])]
  run_proc [den_packBits, bitsOfWords_words]
  congr 1
  exacts [BitVec.eq_of_getLsbD_eq fun i hi => by rw [BitVec.getLsbD_ofFnLE, dite_eq_left hi],
    funext fun r => congrArg _ (bitsOfWords_words r)]

/-- A classical program asks once, about its marked input, and returns the answer. -/
public theorem exists_timed_eq_ask : ∃ (P : Prog Unit Unit) (c : ℕ), P.Classical ∧
    (∀ n, P.Uses (askArity (poly 1 n)) [n] { time := poly c n, space := poly c n, queries := 1 }) ∧
      ∀ x : List Bool, P.timed (askArity (poly 1 x.length)) [x.length] 0 (poly c x.length) (inputWords x) 1 =
        .ask (.call ()) (marked _ x) .done := by
  obtain ⟨c, timed⟩ := askInput.exists_uses (ar := fun n => askArity (poly 1 n)) (fun _ => rfl)
    (fun _ => prices_ask) (q := fun _ => 1) (counted := fun _ => true) fun n => by simp [static, Arity.counting]
  refine ⟨_, c, askInput.program.classical rfl, fun n => ?_, fun x => ((timed _).2 _ 1 le_rfl).trans (den_askInput x)⟩
  have uses := (timed n).1
  exact .intro uses.time uses.qubits (AtHalt.imp uses.time.spaceWithin fun _ => Nat.cast_le.2) uses.queries uses.depth

section
variable {w n T : ℕ} {P : Prog Unit Unit} {l : List Word} {q : BitVec w}
  (asks : P.timed (askArity w) [n] 0 T l 1 = .ask (.call ()) q .done)
include asks

/-- The run of such a program ends with the answer of the oracle. -/
public theorem out_eq_of_asks (cl : P.Classical) (O : Oracle (askArity w)) (R) :
    ∀ r ∈ P.run (askArity w) O R [n] T l 1, r.out = O () [] q := fun r hr => by
  have sure : haltedPayoff (fun r => if r.out = O () [] q then 1 else 0) (P.run (askArity w) O R [n] T l 1) = 1 := by
    rw [haltedPayoff_run_eq (pay := fun r => if r.1 = O () [] q then 1 else 0), asks]
    exact (val_done ..).trans ((congrArg₂ _ (ite_eq_left rfl) (nsq_pi_single ..)).trans (one_mul 1))
  rw [cl.haltedPayoff_eq hr] at sure
  exact by_contra fun other => by simp [other] at sure

/-- So does its run as a solver, which leaves the coin alone. -/
public theorem meanUnder_withCoin_of_asks (f : BitVec 1 → ℝ) : meanUnder (Oracle.withCoin (member L)) []
    (P.withCoin.timed (guestArity w) [n] 0 T l 1) f = f (member L () [] q) := by
  rw [timed_withCoin, asks]
  simp [meanUnder, mapNames, simulate, Oracle.withCoin, place, nsq_pi_single]

end

/-! ## One coherent call -/

/-- Write the bits `m` on the wires and ask. -/
circuit askWires {w : ℕ} (size w) (in m : vec w) (wire q : vec w × vec 1) using (askArity w).qsig :=
  flipBits m q.1
  qask () q

/-- Ask and read the answer. -/
proc askMeasure {w : ℕ} (size w) (in m : vec w) (var y : vec 1) (wire q : vec w × vec 1)
    using (askArity w).qsig :=
  askWires m q
  y[0] ← measure q.2[0]

/-- The marked input is asked on new qubits. -/
proc askFresh {n w k : ℕ} (hn : n < w) (hk : w ≤ k * 64) (size n w k) (in x : vec k) (var m : vec w) (var y : vec 1)
    (wire idle : vec 0) using (askArity w).qsig :=
  mark hn hk x m
  fresh q : vec w × vec 1 do askMeasure m y q

/-- The program that asks coherently about its input. -/
def askCoherently : PolyProgram (fun n => (askArity (poly 1 n)).qsig) (fun _ => [.vec 0 .one]) fun _ => 1 where
  main n :=
    { layout := layout%
      body := askFresh (n := n) (w := poly 1 n) (k := words (poly 1 n)) (by simp) (le_words_mul _)
      result := place% (var m y) => y }

section
variable {w : ℕ} (F : (askArity w).qsig.QOracle) (m : Fin w → Word)

/-- The wires are permuted, then the answer is measured. -/
theorem actsOn_askMeasure (y : Fin 1 → Word) : ActsOn F [.block w 1] (⟦askMeasure⟧ { m } { y })
    (fun b => (diagonal fun u : Basis [.block w 1] => if u.1.2 0 = b then 1 else 0) *
      funMatrix (askWires.perm F ((), m, ())))
    fun b => (Function.update y 0 (bitW b), ()) :=
  AppliesOn.bind (Circ.Reversible.of_plain F _ (C := askWires) rfl).appliesOn_invoke (.measure _ _ _ _)

/-- On zero wires the query is written and the answer added. -/
theorem perm_askWires (q : BitVec w) : askWires.perm F ((), fun i => bitW (q.getLsbD i), ()) (Basis.zero _) =
    ((ofBV _ q, fun _ => (F () q).getLsbD 0), ()) := by
  have set (b : Bool) : decide (bitW b ≠ 0) = b := by cases b <;> rfl
  run_proc [askWires, Basis.zero, Shape.zero, set, Bool.false_xor, Fin.val_eq_zero]
  exact congrArg (fun z => ((ofBV _ q, fun _ => (F () z).getLsbD 0), ())) (toBV_ofBV q)

theorem val_askMeasure (q : BitVec w) (y) (pay : BitVec 1 → ℝ) :
    val ((close F (⟦askMeasure⟧ { m := fun i => bitW (q.getLsbD i) } { y })).map fun r => pay (bitsOfWords 1 r.1))
      (Ket.zero (w + 1)) = pay (F () q) := by
  rw [(actsOn_askMeasure F _ y).val_zero _]
  refine (Fintype.sum_bool _).trans ?_
  simp only [← mulVec_mulVec, funMatrix_mulVec_single, perm_askWires, bitsOfWords_bitW]
  rcases (F () q).eq_zero_or_eq_one with e | e <;> simp [e, nsq, Pi.single_apply, apply_ite]

end

theorem val_askCoherently (x : List Bool) (F) (pay : BitVec 1 → ℝ) :
    val ((close F (((askCoherently.main x.length).den (memOf (inputWords x))).map (bitsOfWords 1))).map pay)
      (Ket.zero 0) = pay (F () (marked (poly 1 x.length) x)) := by
  run_proc [askCoherently, Main.den, askFresh]
  rw [den_mark x _ _ (funext fun j => by simp [Homes.read, Home.read]), done_bind, close_map, ITree.map_map,
    val_close_withFresh, close_map, ITree.map_map]
  exact val_askMeasure ..

/-- A program that makes no classical call is worth what its computation is worth under the coherent answers. -/
theorem haltedPayoff_eq_val {w n T : ℕ} {P : Prog Unit Unit} {l} (O : Oracle (askArity w)) (F : BitVec w → BitVec 1)
    (quiet : (P.timed (askArity w) [n] 0 T l 1).CallsLe (Sum.elim 1 0) 0) (pay : BitVec 1 → ℝ) :
    haltedPayoff (fun r => pay r.out) (P.run (askArity w) O (fun _ => F) [n] T l 1) =
      val ((close (fun _ => F) (P.timed (askArity w) [n] 0 T l 1)).map pay) (Ket.zero 0) := by
  have answers : (O.handler fun _ => F).Answers [] fun _ => F := .of_query fun _ => rfl
  rw [haltedPayoff_run_eq (pay := fun r => pay r.1), ← rename_id (close ..)]
  exact (answers.simulate_coupled (P.scoped_timed ..) quiet).val_eq (fun _ _ e => by rw [e]) _

/-- A program asks once, coherently, about its marked input, and returns the answer of the coherent oracle. -/
public theorem exists_run_eq_answer : ∃ (P : Prog Unit Unit) (c : ℕ),
    (∀ n, P.Uses (askArity (poly 1 n)) [n] { time := poly c n, queries := 1 }) ∧
      ∀ (x : List Bool) O (F : BitVec _ → BitVec 1) (pay : BitVec 1 → ℝ), haltedPayoff (fun r => pay r.out)
        (P.run (askArity (poly 1 x.length)) O (fun _ => F) [x.length] (poly c x.length) (inputWords x) 1) =
          pay (F (marked _ x)) := by
  obtain ⟨c, timed⟩ := askCoherently.exists_uses (ar := fun n => askArity (poly 1 n)) (fun _ => rfl)
    (fun _ => prices_ask) (q := fun _ => 1) (counted := fun _ => true) fun n => by simp [static, Arity.counting]
  refine ⟨_, c, fun n => (timed n).1, fun x O F pay => ?_⟩
  have den := (timed x.length).2 (inputWords x) 1 le_rfl
  rw [haltedPayoff_eq_val O F (den ▸ all_map.2 (all_map.2 ((Stmt.calls_le ..).mono (by simp [static])))), den]
  exact val_askCoherently ..

end Crypto.Complexity.Oracles
