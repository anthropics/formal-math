/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Chance
public import ConsistencyDefs.Circuits
import CryptoConsistency.CircuitToMachine.Describer
import CryptoConsistency.CircuitToMachine.Gates
import CryptoConsistency.Strings.Input
import Crypto.Lang.Program.Surface
import Crypto.Words.Memory

/-! # A program that runs the circuits of a uniform family

It writes the description of the circuit for the length of its input, loads the input on new wires, applies the gates
and measures wire 0 (`TM2.Uniform.exists_decider`). -/

namespace Crypto.Complexity

open Crypto.Lang ITree Crypto.Comp Matrix Quantum

namespace CircuitToMachine

variable {n B : ℕ} {F : noOracle.QOracle} {d : Fin B → Word} {C : QCirc} {rest : List Word}

/-- Load the bits, apply the gates of `d`, measure wire 0. -/
proc applyAndMeasure {n B : ℕ} (h : n ≤ B) (size n B) (in d : vec B) (in bits : vec n) (var out : vec 1)
    (wire q : vec (B + 3)) using noOracle :=
  flipBits bits q[0 ..+ n]
  applyGates d q
  out[0] ← measure q[0]

/-- Write the description, read the input `x` and run the circuit on new wires. A circuit without wires, whose
description starts with 0, gives 0. -/
proc describeAndRun {n B : ℕ} (describe : Filling n B) (h : n < B) (size n B) (in x : vec (words n))
    (var out : vec 1) (wire idle : vec 0) using noOracle :=
  var bits : vec n
  var d : vec B
  describe d
  unpackBits (le_words_mul n) x bits
  if d[0] = 0 then out[0] := 0 else
    fresh q : vec (B + 3) do applyAndMeasure h.le d bits out q

/-- The bits are added to the first wires. -/
def load (x : List Bool) (q : Basis [.bits (B + 3)]) : Basis [.bits (B + 3)] := (fun i => q.1 i ^^ x.getD i false, ())

theorem actsOn_applyAndMeasure (hd : List.ofFn d = C.words ++ rest) (h : n ≤ B) {x : List Bool} (hx : x.length = n)
    (out : Fin 1 → Word) : ActsOn F [.bits (B + 3)]
      (⟦applyAndMeasure h⟧ { d, bits := fun i => bitW (x.getD i false) } { out })
      (fun z => (diagonal fun q : Basis [.bits (B + 3)] => if q.1 0 = z then 1 else 0) *
        register C (width_le_of_words hd) * funMatrix (load x))
      fun z => (Function.update out 0 (bitW z), ()) := by
  refine ActsOn.congr (AppliesOn.bind (.invoke (Circ.Reversible.of_plain F _ (C := flipBits (n := n)) rfl).appliesOn) <|
    AppliesOn.bind (.invoke (appliesOn_applyGates hd (width_le_of_words hd))) (.measure _ _ _ _)) (fun z => ?_)
    fun _ => rfl
  rw [Args.Distinct.lift_var, Lens.lift_funMatrix]
  congr 2
  refine funext fun q => Prod.ext (funext fun j => ?_) rfl
  have past (h : ¬j < n) : x[j.1]? = none := List.getElem?_eq_none (by omega)
  have set := @bitW_eq_zero
  by_cases j < n <;> simp [load, Lens.modify, splice, slice, *]

theorem val_applyAndMeasure (hd : List.ofFn d = C.words ++ rest) (pos : 0 < C.width) (h : n ≤ B) {x : List Bool}
    (hx : x.length = n) (out : Fin 1 → Word) (b : Bool) :
    val ((close F (⟦applyAndMeasure h⟧ { d, bits := fun i => bitW (x.getD i false) } { out })).map
      fun s => if bitsOfWords 1 s.1 = .ofBool b then 1 else 0) (Ket.zero (B + 3)) = C.prob x b := by
  have loaded : load x (Basis.zero [.bits (B + 3)]) = (fun i : Fin _ => x.getD i false, ()) :=
    Prod.ext (funext fun _ => Bool.false_xor _) rfl
  rw [(actsOn_applyAndMeasure hd h hx out).val_zero _, ← sum_register (width_le_of_words hd) pos (fun _ => rfl) b]
  simp only [bitsOfWords_bitW, BitVec.ofBool_eq_iff_eq, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq',
    ← mulVec_mulVec, funMatrix_mulVec_single, loaded, nsq, mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ => by split <;> simp

theorem val_describeAndRun (hd : List.ofFn d = C.words ++ rest) {describe : Filling n B}
    (den : ∀ old, ⟦describe⟧ {} (old, ()) = .done (d, ())) (h : n < B) {x : List Bool} (hx : x.length = n)
    {y : Fin (words n) → Word} (input : ∀ i, (natOfWords y).testBit i = x.getD i false) (out : Fin 1 → Word)
    (b : Bool) : val ((close F (⟦describeAndRun describe h⟧ { x := y } { out })).map
      fun s => if bitsOfWords 1 s.1 = .ofBool b then 1 else 0) (Ket.zero 0) = C.prob x b := by
  have first : d ⟨0, by omega⟩ = 0 ↔ C.width = 0 := by
    have : some (d ⟨0, by omega⟩) = (C.words ++ rest)[0]? := by simp [← hd, show 0 < B by omega]
    cases e : C.width <;> simp [QCirc.words, QCirc.unary, List.replicate_succ, e] at this <;> simp [this]
  run_proc [describeAndRun, den, den_unpackBits, input, first]
  split
  · next empty =>
    have zero : C.prob x true = 0 := by
      simp [QCirc.prob_eq, show ∀ z : BitVec C.width, z.getLsbD 0 = false from fun z => z.getLsbD_of_ge 0 empty.le]
    have one : C.prob x false = 1 := by simpa [zero] using C.prob_not x true
    have : bitsOfWords 1 (Function.update out 0 0#wordBits) = 0#1 := bitsOfWords_bitW out false
    cases b <;> simp [*, nsq_pi_single]
  · next wire =>
    rw [close_map, ITree.map_map, val_close_withFresh, close_map, ITree.map_map]
    exact val_applyAndMeasure hd (Nat.pos_of_ne_zero wire) h.le hx out b

/-- The words set aside for the description. -/
def descWords {C : ℕ → QCirc} (D : Describer C) : LenExpr := .add (.poly D.c) (.add .var (.const 1))

/-- The program. -/
def decider {C : ℕ → QCirc} (D : Describer C) :
    PolyProgram (fun _ => noOracle) (fun _ => [.vec 0 .one]) fun _ => 1 where
  main n :=
    { layout := layout%
      body := describeAndRun (D.stmt n ((descWords D).eval n)) (Nat.le_add_left ..)
      result := place% (var out) => out }
  poly := by
    have room := (descWords D).polyBd
    have := D.polyTime .var room
    have := poly_applyGates (Θ := fun _ => noOracle) room room
    poly_stmt

end CircuitToMachine

open CircuitToMachine in
/-- A polynomial-time program gives each result as often as the circuits of a uniform family do. -/
public theorem TM2.Uniform.exists_decider {C : ℕ → QCirc} (h : TM2.Uniform C) :
    ∃ (P : Prog Empty Empty) (c : ℕ), (∀ n, P.Within .empty [n] 0 (poly c n)) ∧
      ∀ (x : List Bool) (y : BitVec 1), Machine.outProb P (poly c x.length) x y = (C x.length).outProb x y := by
  obtain ⟨D⟩ := exists_describer h
  obtain ⟨c, timed⟩ := (decider D).exists_timed (ar := fun _ => .empty) (fun _ => rfl) fun _ => Subsingleton.elim ..
  refine ⟨_, c, fun n => (timed n).1, fun x y => ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = .ofBool b := y.eq_zero_or_eq_one.elim (⟨false, ·⟩) (⟨true, ·⟩)
  obtain ⟨d, rest, hd, den⟩ := D.den (n := x.length) (B := (descWords D).eval x.length)
    (by simp [descWords, LenExpr.eval])
  rw [outProb_eq_mean, (timed _).2 _ 1 le_rfl, meanUnder_map, meanUnder_noAnswers nofun, Main.den, close_map,
    ITree.map_map]
  simp only [decider, Layout.readR, Homes.read, Home.read, Home.cells, memFrom_zero]
  refine val_describeAndRun hd den _ rfl (fun i => ?_) _ b
  simpa using testBit_natOfWords_input x le_rfl i

end Crypto.Complexity
