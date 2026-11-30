/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
public import Crypto.Lang.Proc
public import Crypto.Lang.Program.Poly
public import Crypto.Machine.ClassicalRun
import CryptoConsistency.Models.Circuits
import CryptoConsistency.Strings.Outputs
import CryptoConsistency.UniformFamilies
import Crypto.Lang.Lib.BitArray
import Crypto.Lang.Program.Run
import Crypto.Words.Memory

/-! # A statement that writes the description of a circuit of a uniform family -/

namespace Crypto.Complexity.CircuitToMachine

open Crypto.Lang
open scoped PolyBd

/-- Statements that know `n` and fill `B` words. -/
public abbrev Filling (n B : ℕ) : Type 1 := Stmt noOracle [.nat n, .nat B] [.vec B] []

/-- Polynomial statements that write the description of `C n` into a buffer of at least `poly c n` words. -/
public structure Describer (C : ℕ → QCirc) : Type 1 where
  c : ℕ
  stmt : ∀ n B, Filling n B
  polyTime : ∀ {n B : ℕ → ℕ}, PolyBd n → PolyBd B → Stmt.Poly fun k => stmt (n k) (B k)
  den : ∀ {n B}, poly c n ≤ B → ∃ d rest, List.ofFn d = (C n).words ++ rest ∧
    ∀ old, ⟦stmt n B⟧ {} (old, ()) = .done (d, ())

/-- Write `n` ones, run `G` on them, and copy its result. -/
proc onOnes {n B : ℕ} (G : Stmt noOracle (RunR (words n) B n) (RunW (words n) B) []) (size n B) (var d : vec B)
    using noOracle :=
  var ones : vec n
  var areas : vec (words n) × vec B
  fill 1 ones
  packBits (le_words_mul n) ones areas.1
  G areas
  copy areas.2 d

/-- The words of a store that holds a description as its output. -/
theorem ofFn_words_eq {C : QCirc} {D : Prog.Store} {B : ℕ} (out : HoldsString C.descBits D)
    (room : C.descBits.length ≤ B) : ∃ rest, List.ofFn (D.words B) = C.words ++ rest := by
  have bits := C.length_descBits
  refine Exists.imp (fun _ => Eq.symm) (List.prefix_iff_getElem.2 ⟨by simp; omega, fun i hi => ?_⟩)
  refine BitVec.eq_of_getLsbD_eq fun j (hj : j < 64) => ?_
  have bit := (out.2 (64 * i + j) (by omega)).trans (C.descBits_getElem ..)
  simpa [Nat.mul_add_div, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Prog.Store.words, wordBits] using bit.symm

/-- A uniform family has a describer. -/
public theorem exists_describer {C : ℕ → QCirc} (h : TM2.Uniform C) : Nonempty (Describer C) := by
  obtain ⟨f, ⟨G, c, cl, time, run⟩, desc⟩ := h.exists_printer
  have within (n) := Prog.uses_time_iff.1 (time n)
  refine ⟨c, fun n B => onOnes (.runTotal _ B cl (within n)), fun _ _ => by poly_stmt, fun {n B} room => ?_⟩
  have out := And.intro ((run (.replicate n true)).final cl) (run (.replicate n true)).short
  rw [List.length_replicate, desc] at out
  obtain ⟨rest, prefixed⟩ := ofFn_words_eq out.1 (out.2.trans room)
  refine ⟨_, rest, prefixed, fun old => ?_⟩
  have ones : toWords (BitVec.ofFnLE fun _ : Fin n => true) = inputWords (.replicate n true) := by
    simpa using toWords_ofFnLE (.replicate n true) List.length_replicate
  run_proc [onOnes, den_packBits_of _ (fun _ => true) (m := fun _ => 1) fun _ => rfl, ofFn_wordsOfBits, ones]

end Crypto.Complexity.CircuitToMachine
