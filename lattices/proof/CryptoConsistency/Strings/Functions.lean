/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Strings.Outputs
public import Crypto.Lang.Program.Strings
import Crypto.Asm.LongRuns
import Crypto.Asm.Sound
import Crypto.Comp.Cases

/-! # Programs of the language compute string functions

What a run of code establishes about the string it returns gives `Machine.Outputs`, and with a bound on the steps
polynomial time or polynomial space. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Asm Lang
open Prog hiding Runs
open scoped PolyBd

/-- On the input `x` the program returns the bits of `y` and their number. -/
@[expose] public def _root_.Crypto.Lang.StrAlg.Returns {m space N} (P : StrAlg m space N) (x y : List Bool) : Prop :=
  ∃ out, P.den x.length (inputWords x) = .done out ∧ (List.range out.1).map (natOfWords out.2).testBit = y

/-- Code that leaves the string in place puts it out. -/
public theorem Machine.Outputs.of_code {G : Code Empty Empty} {x y : List Bool} {p M T}
    (run : G.Runs noOracle p M 0 (.start [x.length] (inputWords x)) (.done ()) fun _ D _ => HoldsString y D)
    (within : G.assemble.Within .empty [x.length] 0 T (· = inputWords x)) (short : y.length ≤ T) :
    Machine.Outputs G.assemble x y T :=
  .of_runs within ((decode_start (ps := [x.length]) (by simp) _).symm ▸ run).assemble_steps
    (fun _ _ ⟨_, holds, _⟩ => holds) short

variable {m N : ℕ → ℕ} {space : ℕ∞} (P : StrAlg m space N) {f : List Bool → List Bool}

/-- It returns exactly one string. -/
public theorem _root_.Crypto.Lang.StrAlg.existsUnique_returns (x : List Bool) : ∃! y, P.Returns x y := by
  obtain ⟨_, ends⟩ := (Stmt.classical_den ..).eq_done ((P.body x.length).total ..)
  have den : P.den x.length (inputWords x) = .done _ := congrArg (ITree.map _) ends
  refine ⟨_, ⟨_, den, rfl⟩, ?_⟩
  rintro _ ⟨_, den', rfl⟩
  rw [ITree.done.inj (den'.symm.trans den)]

/-- A program that keeps to its time puts out what it returns. -/
theorem outputs_of_returns {x y : List Bool} {T : ℕ} (h : P.Returns x y)
    (within : P.code.assemble.Within .empty [x.length] 0 T) (room : P.bound x.length ≤ T) :
    y.length ≤ P.bound x.length ∧ Machine.Outputs P.code.assemble x y T := by
  obtain ⟨out, den, rfl⟩ := h
  obtain ⟨_, -, run⟩ := P.runs 0
  have short := Nat.le_of_lt_succ out.1.2
  refine ⟨by simpa, .of_code ((den ▸ run x.length (inputWords x)).at_result.mono fun _ D _ ⟨h, _⟩ =>
    ⟨by simpa using h.length, fun i hi => ?_⟩) within.on (by simpa using short.trans room)⟩
  have : i < out.1 := by simpa using hi
  have := P.fits x.length
  rw [List.getElem_map, List.getElem_range, testBit_natOfWords, dite_eq_left (by omega), ← h.words, h.address,
    Nat.zero_add]

/-! ## Polynomial time -/

/-- A program that takes polynomial time computes what it returns. -/
public theorem _root_.Crypto.Lang.StrAlg.polyTimeStr (hN : PolyBd N) (h : ∀ x, P.Returns x (f x)) :
    Machine.PolyTimeStr f := by
  obtain ⟨B, hB, run⟩ := P.runs Arity.empty.prices
  have := P.polyBd_bound
  obtain ⟨c, hc⟩ : ∃ c, ∀ n, P.code.overhead + wt n + (N n + 1) * B n + P.bound n ≤ poly c n :=
    PolyBd.le_poly (by poly_bd)
  have within n := Within.mono (Code.within_assemble (ar := .empty) (ps := [n]) (Inp := fun _ => True) (by simp)
    fun l _ => (run n l).mono fun _ _ _ h => h.2) (le_of_add_le_left (hc n))
  exact ⟨P.code.assemble, c, P.classical_code.assemble, fun n => uses_time_iff.2 (within n),
    fun x => (outputs_of_returns P (h x) (within _) (le_of_add_le_right (hc _))).2⟩

/-! ## Polynomial space -/

/-- One classical program halts on every list of words in polynomial space and in time `2 ^ poly`, and puts out `f x` on
the words of `x`. -/
@[expose] public def PolySpaceExpTimeStr (f : List Bool → List Bool) : Prop :=
  ∃ (C : Prog Empty Empty) (c : ℕ), C.classical ∧
    (∀ n, C.Within .empty [n] 0 (2 ^ poly c n) ∧ C.SpaceWithin .empty [n] 0 (poly c n)) ∧
      ∀ x : List Bool, (f x).length ≤ poly c x.length ∧ Machine.Outputs C x (f x) (2 ^ poly c x.length)

/-- The bound on time may be forgotten. -/
public theorem PolySpaceExpTimeStr.polySpaceStr {f : List Bool → List Bool} (h : PolySpaceExpTimeStr f) :
    Machine.PolySpaceStr f :=
  have ⟨C, c, cl, bounds, out⟩ := h
  ⟨C, c, cl, fun x => ⟨(out x).1, _, (out x).2.inSpace (bounds _).2.on⟩⟩

/-- A program that hosts nothing and takes `2 ^ poly` times polynomial time. -/
public theorem _root_.Crypto.Lang.StrAlg.polySpaceExpTimeStr (P : StrAlg m 0 N) {b : ℕ → ℕ} (hb : PolyBd b)
    (few : ∀ n, N n + 1 ≤ 2 ^ b n) (h : ∀ x, P.Returns x (f x)) : PolySpaceExpTimeStr f := by
  obtain ⟨B, hB, run⟩ := P.runs Arity.empty.prices
  obtain ⟨c, hc⟩ := ((P.code.polyBd_longBound .var (hb.add hB)).add P.polyBd_bound).le_poly
  have bounds n := Code.within_of_long (ar := .empty) (Inp := fun _ => True) (B := b n + B n) le_rfl fun l _ =>
    (run n l).use (le_inMemory (Set.Iio_subset_Iio (Nat.le_add_left ..)) zero_le)
      fun _ _ _ h _ => h.2.trans (pow_add 2 _ _ ▸ Nat.mul_le_mul (few n) Nat.lt_two_pow_self.le)
  have time n := (bounds n).1.mono (Nat.pow_le_pow_right two_pos (le_of_add_le_left (hc n)))
  refine ⟨_, c, P.classical_code.assemble,
    fun n => ⟨time n, AtHalt.imp (bounds n).2 fun _ h => h.trans (le_of_add_le_left (hc n))⟩, fun x => ?_⟩
  have room := le_of_add_le_right (hc x.length)
  exact (outputs_of_returns P (h x) (time _) (room.trans Nat.lt_two_pow_self.le)).imp_left (·.trans room)

end Crypto.Complexity
