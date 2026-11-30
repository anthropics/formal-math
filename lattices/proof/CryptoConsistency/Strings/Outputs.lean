/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Strings.Input
public import Crypto.Machine.ClassicalRun
public import Crypto.Machine.Metered
public import Crypto.Words.PolyBd
import Crypto.Machine.Space
import Crypto.Words.Memory

/-! # Strings put out by a run, in terms of the certificates of the library -/

namespace Crypto.Complexity

open Prog
open scoped PolyBd

/-- A result of any length begins with the string held. -/
public theorem HoldsString.getLsbD_result {y : List Bool} {D : Store} (h : HoldsString y D) {m i : ℕ}
    (hi : i < y.length) (hm : i < m) : (D.result m).getLsbD i = y[i] :=
  (getLsbD_readBits _ _ _ _ hm).trans (h.2 i hi)

/-- A store holds its result, if the length is declared. -/
public theorem HoldsString.of_result {m : ℕ} {D : Store} (len : D.aregs 2 = m) : HoldsString (bitList (D.result m)) D :=
  ⟨len.trans (length_bitList _).symm, fun i hi =>
    ((getElem_bitList _ i hi).trans (getLsbD_readBits _ _ _ _ (length_bitList (D.result m) ▸ hi))).symm⟩

namespace Machine.Outputs

variable {P : Prog Empty Empty} {x y : List Bool} {T s : ℕ} {S : ℕ∞}

theorem onRuns (h : Outputs P x y T S) :
    P.OnRuns .empty [x.length] 0 T (fun r => r.halted ∧ r.cost ≤ T ∧ r.space ≤ S) (· = inputWords x) := by
  rintro O R _ rfl r hr
  obtain ⟨rfl, rfl⟩ : O = nofun ∧ R = nofun := ⟨funext nofun, funext nofun⟩
  obtain ⟨halted, space⟩ := h.halts r hr
  exact ⟨halted, (exists_path_of_halted hr halted).1, space⟩

/-- The run keeps to the time. -/
public theorem within (h : Outputs P x y T S) : P.Within .empty [x.length] 0 T (· = inputWords x) :=
  fun O R l hl r hr => (h.onRuns O R l hl r hr).imp_right And.left

/-- The run keeps to the space. -/
public theorem spaceWithin (h : Outputs P x y T s) : P.SpaceWithin .empty [x.length] 0 s (· = inputWords x) :=
  atHalt_of_onRuns (fun _ _ => id) fun O R l hl r hr => (h.onRuns O R l hl r hr).imp_right fun e => Nat.cast_le.1 e.2

/-- A bound on the space may be added. -/
public theorem inSpace (h : Outputs P x y T S) (space : P.SpaceWithin .empty [x.length] 0 s (· = inputWords x)) :
    Outputs P x y T s :=
  { h with halts r hr := have halted := (h.halts r hr).1; ⟨halted, Nat.cast_le.2 (space T _ _ _ rfl r hr halted)⟩ }

/-- The time bounds the space. -/
public theorem inTime (h : Outputs P x y T S) : Outputs P x y T T := h.inSpace h.within.spaceWithin

/-- The final store of a classical program holds the output. -/
public theorem final (h : Outputs P x y T S) (cl : P.Classical) : HoldsString y (P.final [x.length] T (inputWords x)) :=
  store_branch ▸ h.holds _ cl.branch_mem

/-- A result of any length begins with the output. -/
public theorem getLsbD_result (h : Outputs P x y T S) (cl : P.Classical) {O m i} (hi : i < y.length) (hm : i < m) :
    (P.result .empty O [x.length] (inputWords x) m T).getLsbD i = y[i] :=
  h.within.result_eq_final cl rfl ▸ (h.final cl).getLsbD_result hi hm

/-- An output of `m` bits is the result. -/
public theorem result_eq {m O} {y : BitVec m} (h : Outputs P x (bitList y) T S) (cl : P.Classical) :
    P.result .empty O [x.length] (inputWords x) m T = y :=
  BitVec.eq_of_getLsbD_eq fun _ hi =>
    (h.getLsbD_result cl (hi.trans_eq (length_bitList y).symm) hi).trans (getElem_bitList ..)

/-- A run that keeps to the time and ends in a store that holds `y`. -/
public theorem of_runs {α : Type} {a : α} {Φ} (time : P.Within .empty [x.length] 0 T (· = inputWords x))
    (run : P.Runs noOracle 0 0 (.start [x.length] (inputWords x)) (.done a) Φ)
    (holds : ∀ D κ, Φ a D κ → HoldsString y D) (short : y.length ≤ T) : Outputs P x y T where
  halts r hr := ⟨(time _ _ _ rfl r hr).1, le_top⟩
  short := short
  holds _ hr := by
    obtain ⟨_, _, _, ⟨⟩, h⟩ := time.path_of_runs rfl run hr
    exact holds _ _ h

end Machine.Outputs

/-! ## Runs on a meter -/

/-- The result is `y`, and register 2 holds its length, as `HoldsString` reads it. -/
public abbrev Puts {m : ℕ} (y : BitVec m) (D : Store) : Prop := y = D.result m ∧ D.aregs 2 = m

variable {P : Prog Empty Empty}

/-- What a program puts out in few steps is its output string. -/
public theorem outputs_of_tracks {x : List Bool} {m B T : ℕ} {y : BitVec m}
    (run : P.Tracks .steps noOracle 0 0 (.start [x.length] (inputWords x)) (.done y) Puts B)
    (hT : m + (P.length + wt x.length + B) ≤ T) : Machine.Outputs P x (bitList y) T :=
  .of_runs (within_of_tracks (c := 0) (fun _ _ => .done trivial) (fun _ hl => hl ▸ run) nofun (by omega))
    (runs_iff_partly.2 ⟨.done trivial, run⟩) (fun _ _ ⟨⟨out, len⟩, _⟩ => out ▸ .of_result len)
    ((length_bitList y).trans_le (le_of_add_le_left hT))

/-- A program that follows total computations in polynomially many steps takes polynomial time, and its output strings
are what they return. -/
public theorem exists_outputs_of_tracks {m B : ℕ → ℕ} (hm : PolyBd m) (hB : PolyBd B)
    {t : ∀ n, List Word → Comp noOracle (BitVec (m n))} (total : ∀ n l, (t n l).Total)
    (run : ∀ n l, P.Tracks .steps noOracle 0 0 (.start [n] l) (t n l) Puts (B n)) :
    ∃ d, (∀ n, P.Within .empty [n] 0 (poly d n)) ∧ ∀ (x : List Bool) y, t x.length (inputWords x) = .done y →
      Machine.Outputs P x (bitList y) (poly d x.length) := by
  obtain ⟨d, hd⟩ : ∃ d, ∀ n, m n + (P.length + wt n + B n) ≤ poly d n := PolyBd.le_poly (by poly_bd)
  exact ⟨d, fun n => within_of_tracks (c := 0) (fun l _ => total n l) (fun l _ => run n l) nofun
    (by have := hd n; omega), fun x y e => outputs_of_tracks (e ▸ run _ _) (hd _)⟩

end Crypto.Complexity
