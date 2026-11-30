/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
import CryptoConsistency.Hosting.Declare
import CryptoConsistency.Languages.Chance
import CryptoConsistency.MachineToCircuit.Tableau.Circuit
import CryptoConsistency.Simulation.Interpreter.Main
import Crypto.Machine.Footprint
import Crypto.Machine.Space

/-! # A quantum program, stopped after a given time, as a uniform family of circuits

A host calls the program and declares the length of its result. The stack machine of the host follows every path that
halts in time, and its circuits, having a fixed number of rounds, are a clock. -/

namespace Crypto.Complexity.MachineToCircuit

open ITree Crypto.Comp Prog Hosting Stacks
open scoped PolyBd

variable (P : Prog Empty Empty) (len bound m : LenExpr)

/-- In polynomially many rounds, at polynomial heights, a stack machine follows the paths that halt in time. -/
theorem exists_refines_rounds : ∃ (M : StackMachine) (e : ℕ), ∀ {N T} {x : List Bool}, x.length = len.eval N →
    T ≤ bound.eval N → m.eval x.length ≤ poly e N ∧
      Refines Eq (P.timed .empty [x.length] 0 T (inputWords x) (m.eval x.length))
        ((StackMachine.rounds (poly e N) (poly e N) (M.start x) 0).map (Tableau.outWord _)) := by
  obtain ⟨M, c, follows⟩ := Interpreter.exists_stackMachine (declaring { bits := m } P).assemble
  -- `B` bounds the steps of the host, `Z` also its space and the lengths
  obtain ⟨B, hB, hosted⟩ := tracks_declaring { bits := m } P len.polyBd bound.polyBd
  let Z N := len.eval N + (len.eval N + 1 + B N) + m.eval (len.eval N) + 1
  obtain ⟨e, room⟩ : ∃ e, ∀ N, c * (Z N * Z N ^ 3) + c * Z N ^ 2 + Z N ≤ poly e N := PolyBd.le_poly <| by
    have := len.polyBd; have := m.polyBd.comp len.polyBd
    simp only [Z]; poly_bd
  refine ⟨M, e, fun {N T x} hx hT => ?_⟩
  replace room := room N
  replace hosted := hx ▸ hosted N (inputWords x) hT
  simp only [Z, ← hx] at room
  refine ⟨by omega, fun es r timed => ?_⟩
  obtain ⟨f, l, path, κ, hκ, ⟨rfl, declared⟩, steps⟩ := hosted.path ((readWords_input x).symm ▸ timed :)
  have time : l.2.steps ≤ B N := hκ.1.trans steps
  have start := (fp_start_level x.length (inputWords x)).trans (wt_le_succ _)
  have out := follows path (time.trans (Nat.le_add_left _ (x.length + 1)))
    ((space_le_of_path_tree path).trans (Nat.add_le_add start time)) (.of_result declared)
  rw [length_bitList] at out
  exact ⟨_, path_map.2 ⟨_, out _ _ (le_of_add_le_left (le_of_add_le_left room))
    (le_of_add_le_right (le_of_add_le_left room)), (Tableau.outWord_final _).symm⟩, rfl⟩

/-- A uniform family gives each result at least as often as `P` halts with it in time. Circuit `N` is for inputs `x` of
`len.eval N` bits, times up to `bound.eval N` and results of `m.eval |x|` bits. -/
public theorem exists_family : ∃ C, TM2.Uniform C ∧ (∀ N, 0 < (C N).width) ∧ ∀ {N T} {x : List Bool},
    x.length = len.eval N → T ≤ bound.eval N →
      ∀ y : BitVec (m.eval x.length), Machine.outProb P T x y ≤ (C N).outProb x y := by
  obtain ⟨M, e, follows⟩ := exists_refines_rounds P len bound m
  obtain ⟨C, uniform, wide, le⟩ := Tableau.exists_circuits M len (.poly e)
  refine ⟨C, uniform, wide, fun hx hT y => ?_⟩
  obtain ⟨short, refines⟩ := follows hx hT
  rw [outProb_eq_mean]
  refine (meanUnder_le_of_refines _ _ refines).trans (le_of_eq_of_le ?_ (le hx short y))
  rw [meanUnder_map, meanUnder_noAnswers (Empty.rec _), close_map]
  rfl

end Crypto.Complexity.MachineToCircuit
