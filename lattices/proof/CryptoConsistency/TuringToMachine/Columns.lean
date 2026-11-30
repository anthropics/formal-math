/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Models.TuringRun
public import Crypto.Lang.Lib.Shift
public import Crypto.Lang.Program.Poly

/-! # The stacks of a Turing machine as columns of bits

The alphabets of the stacks may be infinite, so the symbols that can occur are listed first. For each of them one
column of bits marks the depths at which it lies on its stack; pushing and popping shift the columns of the stack. -/

namespace Crypto.Complexity.TuringToMachine

open Turing Function Lang TM2
open scoped PolyBd Classical

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {H : ℕ}

/-- `f i` on column `i`, for each column. -/
@[expose] public proc forColumns {N H : ℕ} (f : ℕ → Stmt Θ [.nat H] [.vec (H + 1)] []) (size H)
    (var m : vec N (vec (H + 1))) using Θ :=
  unroll i in range N do (f i) m[i]

theorem den_forColumns {N : ℕ} {f : ℕ → Stmt Θ [.nat H] [.vec (H + 1)] []} {x y : Fin N → Fin (H + 1) → Word}
    (h : ∀ i : Fin N, ⟦f i⟧ {} (x i, ()) = .done (y i, ())) :
    ⟦forColumns f⟧ {} { m := x } = .done { m := y } := by
  run_proc [forColumns]
  exact forM_pass (fun z _ => (z, ())) rfl fun i z e => by run_proc [e, h]

/-! ## The symbols that can occur -/

variable (A : TM2ComputableAux Bool Bool)

/-- The contents of the stacks. -/
public abbrev Contents : Type := ∀ k, List (A.tm.Γ k)

/-- A symbol of some stack. -/
public abbrev Symbol : Type := Σ k, A.tm.Γ k

/-- What a statement may push, as functions of the state. -/
@[expose] public def pushes : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ → List (A.tm.σ → Symbol A)
  | .push k g q => (fun v => ⟨k, g v⟩) :: pushes q
  | .peek _ _ q | .pop _ _ q | .load _ q => pushes q
  | .branch _ q₁ q₂ => pushes q₁ ++ pushes q₂
  | .goto _ | .halt => []

/-- All that the machine may push. -/
public noncomputable def pushed : List (Symbol A) :=
  Finset.univ.toList.flatMap fun l => (pushes A (A.tm.m l)).flatMap fun g => Finset.univ.toList.map g

/-- The symbols that can occur: those of the output, of the input, and those pushed. -/
@[expose] public noncomputable def symbols : List (Symbol A) :=
  ⟨_, A.outputAlphabet.symm true⟩ :: ⟨_, A.outputAlphabet.symm false⟩ :: ⟨_, A.inputAlphabet.symm true⟩ ::
    ⟨_, A.inputAlphabet.symm false⟩ :: pushed A

/-- The number of columns: the length of that list, repeats included. -/
public noncomputable abbrev width : ℕ := (pushed A).length + 4

/-- The symbol of a column. -/
@[expose] public noncomputable def symbol (i : ℕ) : Symbol A := (symbols A).getD i ⟨_, A.inputAlphabet.symm true⟩

variable {A} in
/-- What a statement pushes is listed. -/
public theorem pushes_mem_symbols (l : A.tm.Λ) : ∀ g ∈ pushes A (A.tm.m l), ∀ v, g v ∈ symbols A := fun g hg v => by
  simp only [symbols, pushed, List.mem_cons, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and]
  exact .inr (.inr (.inr (.inr ⟨l, g, hg, v, rfl⟩)))

variable {A} in
/-- A listed symbol has a column. -/
public theorem exists_symbol_eq {s : Symbol A} (h : s ∈ symbols A) : ∃ i : Fin (width A), symbol A i = s :=
  have ⟨i, hi, e⟩ := List.getElem_of_mem h
  ⟨⟨i, hi⟩, (List.getD_eq_getElem _ _ hi).trans e⟩

/-! ## The columns -/

/-- Whether the symbol `s` is at depth `h` of its stack. -/
@[expose] public noncomputable def mark (S : Contents A) (s : Symbol A) (h : ℕ) : Word := bitW ((S s.1)[h]? = some s.2)

/-- The shape of the columns, for stacks of height up to `H + 1`. -/
public noncomputable abbrev Columns (H : ℕ) : Shape := .vec (width A) (.vec (H + 1) .one)

/-- The columns of the stacks `S`. -/
@[expose] public noncomputable def columns (H : ℕ) (S : Contents A) : Fin (width A) → Fin (H + 1) → Word :=
  fun i h => mark A S (symbol A i) h

/-- Push `s` on its stack. -/
@[expose] public noncomputable def push (s : Symbol A) : Stmt Θ [.nat H] [.data (Columns A H)] [] :=
  forColumns fun i => if (symbol A i).1 = s.1 then shiftIn (bitW (symbol A i = s)) else .skip

/-- Pop stack `k`. -/
@[expose] public noncomputable def pop (k : A.tm.K) : Stmt Θ [.nat H] [.data (Columns A H)] [] :=
  forColumns fun i => if (symbol A i).1 = k then shiftOut else .skip

variable {A} {S S' : Contents A} {b b' : ℕ}

/-- The columns follow a push. -/
public theorem den_push (k) (s : A.tm.Γ k) : ⟦(push A ⟨k, s⟩ : Stmt Θ _ _ _)⟧ {} (columns A H S, ()) =
    .done (columns A H (update S k (s :: S k)), ()) := den_forColumns fun i => by
  unfold columns
  generalize symbol A i = t
  obtain ⟨k', t⟩ := t
  split
  · next h =>
    obtain rfl : k' = k := h
    rw [den_shiftIn]
    exact congrArg (fun x => ITree.done (x, ())) (funext fun ⟨h, _⟩ => by cases h <;> simp [mark, eq_comm])
  · next h => simp [mark, update_of_ne h]

/-- The columns follow a pop. -/
public theorem den_pop (k) (h : (S k).length ≤ H + 1) : ⟦(pop A k : Stmt Θ _ _ _)⟧ {} (columns A H S, ()) =
    .done (columns A H (update S k (S k).tail), ()) := den_forColumns fun i => by
  unfold columns
  generalize symbol A i = t
  obtain ⟨k', t⟩ := t
  split
  · next e =>
    obtain rfl : k' = k := e
    rw [den_shiftOut _ (by simp [mark, h])]
    simp [mark]
  · next h => simp [mark, update_of_ne h]

/-- Columns 0 and 1 mark the ones and the zeros on the output stack. -/
public theorem columns_output {z : List Bool} (h : S A.tm.k₁ = z.map A.outputAlphabet.symm) (b : Bool) (hb) :
    columns A H S ⟨(!b).toNat, hb⟩ = fun j => bitW (z[j.1]? = some b) := by
  funext j
  rw [columns, show symbol A (!b).toNat = ⟨_, A.outputAlphabet.symm b⟩ by cases b <;> rfl]
  simp [mark, h]

section Poly

variable {Θ : ℕ → QSig Ω Ξ} {H : ℕ → ℕ} (hH : PolyBd H)
include hH

/-- A push takes polynomial time. -/
public theorem poly_push (s : Symbol A) : Stmt.Poly (fun n => (push A s : Stmt (Θ n) [.nat (H n)] _ _)) 0 := by
  poly_stmt

/-- So does a pop. -/
public theorem poly_pop (k : A.tm.K) : Stmt.Poly (fun n => (pop A k : Stmt (Θ n) [.nat (H n)] _ _)) 0 := by
  poly_stmt

end Poly

/-! ## Stacks that columns can hold -/

/-- The stacks hold listed symbols only, at most `b` each. -/
@[expose] public def InColumns (S : Contents A) (b : ℕ) : Prop := ∀ k, (S k).length ≤ b ∧ ∀ s ∈ S k, ⟨k, s⟩ ∈ symbols A

/-- The bound may be raised. -/
public theorem InColumns.mono (h : InColumns S b) (hb : b ≤ b') : InColumns S b' := fun k => ⟨(h k).1.trans hb, (h k).2⟩

/-- A stack is replaced by a low one of listed symbols. -/
public theorem InColumns.update (h : InColumns S b) {k} {l : List (A.tm.Γ k)} (hl : l.length ≤ b)
    (hs : ∀ s ∈ l, ⟨k, s⟩ ∈ symbols A) : InColumns (update S k l) b := fun k' => by
  by_cases e : k' = k
  · subst e; simpa using ⟨hl, hs⟩
  · simpa [update_of_ne e] using h k'

end Crypto.Complexity.TuringToMachine
