/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Poly
import Crypto.Asm.Lift

/-! # The address registers of a host

One table serves all hosts. In memory the guest's input lies at address 0; it is followed by its result, then by the
query that it asks, then by the answer. Register 1 holds the level of the host. -/

namespace Crypto.Complexity.Hosting

open Asm Lang
open Prog (Store)

namespace Reg

/-- The address of an answer; at the end, of the result. The machine reads both from register 0. -/
public abbrev answer : ℕ := 0
/-- The bits of the result, where `HoldsString` reads them. -/
public abbrev bits : ℕ := 2
/-- The bits of a query. -/
public abbrev width : ℕ := 3
/-- The level of the guest. -/
public abbrev level : ℕ := 4
/-- The words of the guest's input, which is the address of the result. -/
public abbrev result : ℕ := 5
/-- The words of the result. -/
public abbrev resultWords : ℕ := 6
/-- The address of a query. -/
public abbrev query : ℕ := 7
/-- The words of a query. -/
public abbrev queryWords : ℕ := 8
/-- The level of the programs that answer queries. -/
public abbrev server : ℕ := 9

end Reg

/-- The lengths of a host, as expressions in its level. -/
public structure Lengths : Type where
  /-- the words of the guest's input -/
  input : LenExpr := .words .var
  /-- the level of the guest -/
  level : LenExpr := .var
  /-- the bits of the result -/
  bits : LenExpr := .const 1
  /-- the bits of a query -/
  width : LenExpr := .const 0
  /-- the level of the programs that answer queries -/
  server : LenExpr := .const 0

namespace Lengths

variable (X : Lengths) (n : ℕ)

/-- The address of a query. -/
public abbrev query : ℕ := X.input.eval n + words (X.bits.eval n)
/-- The address of an answer. -/
public abbrev answer : ℕ := X.query n + words (X.width.eval n)
/-- A bound on all addresses, lengths and levels. -/
public abbrev size : ℕ := X.answer n + X.level.eval n + X.width.eval n + X.server.eval n

/-- The registers that are read after the guest has returned. -/
public structure Ending (D : Store) : Prop where
  result : D.aregs Reg.result = X.input.eval n
  bits : D.aregs Reg.bits = X.bits.eval n

/-- All registers, at level `n`. -/
public structure Loaded (D : Store) : Prop extends X.Ending n D where
  width : D.aregs Reg.width = X.width.eval n
  level : D.aregs Reg.level = X.level.eval n
  resultWords : D.aregs Reg.resultWords = words (X.bits.eval n)
  answer : D.aregs Reg.answer = X.answer n
  query : D.aregs Reg.query = X.query n
  queryWords : D.aregs Reg.queryWords = words (X.width.eval n)
  server : D.aregs Reg.server = X.server.eval n
  host : D.aregs 1 = n

/-- The numbers are polynomial. -/
public theorem polyBd_size : PolyBd X.size :=
  (((X.input.polyBd.add X.bits.polyBd.words).add X.width.polyBd.words).add X.level.polyBd).add X.width.polyBd |>.add
    X.server.polyBd

/-- Load each register with its length. -/
def loads (l : List (ℕ × LenExpr)) : Block := l.flatMap fun x => (x.2.arith (.areg 1)).assignA x.1 0 10

theorem exec_loads {l : List (ℕ × LenExpr)} (keys : (l.map (·.1)).Nodup) (low : ∀ x ∈ l, x.1 ≠ 1 ∧ x.1 < 10) {n T : ℕ}
    (hT : (l.map (·.2.peak n)).sum ≤ T) {C : Store} (hn : C.aregs 1 = n) : ∃ D, (loads l).Exec (inMemory ∅ 0) T C D ∧
      (∀ x ∈ l, D.aregs x.1 = x.2.eval n) ∧ ∀ a < 10, a ∉ l.map (·.1) → D.aregs a = C.aregs a := by
  induction l generalizing C with
  | nil => exact ⟨C, .nil, nofun, fun _ _ _ => rfl⟩
  | cons x l ih =>
    obtain ⟨⟨ne, lt⟩, low⟩ := List.forall_mem_cons.1 low
    obtain ⟨fresh, keys⟩ := List.nodup_cons.1 keys
    simp only [List.map_cons, List.sum_cons] at hT
    obtain ⟨D, e, hD⟩ := (x.2.evaluates_level (td := 0) hn (by decide)
      ((x.2.reach_le_peak n).trans (le_of_add_le_left hT))).exec_assignA lt
    have keep a (ha : a < 10) (ne : a ≠ x.1) : D.aregs a = C.aregs a := e.agree.aregs a (by simp [ne, ha])
    obtain ⟨F, e', hF, rest⟩ := ih keys low (le_of_add_le_right hT) ((keep 1 (by decide) ne.symm).trans hn)
    refine ⟨F, .append (e.atPeak.mono (le_inMemory (fun _ => by simp) le_rfl) le_rfl (min_le_left ..)) e',
      List.forall_mem_cons.2 ⟨(rest _ lt fresh).trans hD, hF⟩, fun a ha out => ?_⟩
    rw [List.map_cons, List.mem_cons, not_or] at out
    exact (rest a ha out.2).trans (keep a ha out.1)

/-- The registers with their values. -/
def regs : List (ℕ × LenExpr) :=
  let query : LenExpr := .add X.input X.bits.words
  [(Reg.result, X.input), (Reg.bits, X.bits), (Reg.width, X.width), (Reg.level, X.level),
    (Reg.resultWords, X.bits.words), (Reg.answer, .add query X.width.words), (Reg.query, query),
    (Reg.queryWords, X.width.words), (Reg.server, X.server)]

/-- The code that loads them. -/
public def load : Code Empty Empty := (loads X.regs).code

/-- It is classical. -/
public theorem classical_load : X.load.Classical := by simp [load]

/-- A bound on its steps and on the numbers. -/
public def loadCost : ℕ := (loads X.regs).cost (X.regs.map (·.2.peak n)).sum + X.size n

/-- The bound is polynomial. -/
public theorem polyBd_loadCost : PolyBd X.loadCost :=
  (PolyBd.blockCost (b := fun _ => loads X.regs) (fun _ => rfl) (.sum _ fun x _ => x.2.polyBd_peak)).add X.polyBd_size

/-- The bound covers the numbers. -/
public theorem size_le : X.size n ≤ X.loadCost n := Nat.le_add_left ..

/-- From any store with the level in register 1, the registers are loaded. -/
public theorem runs_load {Θ : QSig Empty Empty} {p M w n} {C : Store} (level : C.aregs 1 = n) (hM : inMemory ∅ 0 ≤ M) :
    X.load.Runs Θ p M w C (.done ()) fun _ D j => (X.Loaded n D ∧ D.mem = C.mem) ∧ j ≤ X.loadCost n := by
  obtain ⟨D, x, regs, kept⟩ := exec_loads (l := X.regs) (by simp [regs]) (by simp +decide [regs]) le_rfl level
  simp only [Lengths.regs, List.forall_mem_cons] at regs
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆, r₇, r₈, r₉, -⟩ := regs
  exact x.runs hM fun j hj => .skip ⟨⟨⟨⟨r₁, r₂⟩, r₃, r₄, r₅, r₆, r₇, r₈, r₉,
    (kept 1 (by decide) (by simp [Lengths.regs])).trans level⟩, funext fun a => x.agree.mem a id⟩, le_add_right hj⟩

end Lengths

end Crypto.Complexity.Hosting
