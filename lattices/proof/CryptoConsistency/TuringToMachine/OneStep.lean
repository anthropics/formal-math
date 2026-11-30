/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.TuringToMachine.Columns

/-! # One step of a Turing machine on the word RAM

The label and the state of the machine are one index; the code has a branch for each of its values. -/

namespace Crypto.Complexity.TuringToMachine

open Turing Function Lang TM2
open scoped PolyBd Classical

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {H : ℕ}

variable (A : TM2ComputableAux Bool Bool)

/-- The number of pairs of a label and a state, written as a successor, as a counter needs it. -/
public noncomputable abbrev controls : ℕ := Fintype.card (Option A.tm.Λ × A.tm.σ) - 1 + 1

/-- Their numbering. -/
public noncomputable def numbering : Option A.tm.Λ × A.tm.σ ≃ Fin (controls A) :=
  Fintype.equivFinOfCardEq (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨none, A.tm.initialState⟩)).symm

/-- A label and a state as an index. -/
public noncomputable abbrev control (l : Option A.tm.Λ) (v : A.tm.σ) : Fin (controls A) := numbering A (l, v)

/-- A statement on a configuration: its label and state, its columns. -/
abbrev Action (Θ : QSig Ω Ξ) (H : ℕ) : Type 1 :=
  Stmt Θ [.nat H] [.idx (controls A), .data (Columns A H)] []

/-- A statement on the columns alone. -/
noncomputable proc onColumns {H : ℕ} (f : Stmt Θ [.nat H] [.data (Columns A H)] []) (size H)
    (var q : idx (controls A)) (var m : Columns A H) using Θ :=
  f m

/-- Set the label and the state. -/
@[expose] public noncomputable proc goto (c : Fin (controls A)) {H : ℕ} (size H) (var q : idx (controls A))
    (var m : Columns A H) :=
  q := c.1

/-- Continue according to the top of stack `k`, which is looked for in the listed columns. -/
noncomputable def onTop (k : A.tm.K) (K : Option (A.tm.Γ k) → Action A Θ H) : List (Fin (width A)) → Action A Θ H
  | [] => K none
  | i :: l => if h : (symbol A i).1 = k then
      .ite (.zero (.get (.w (place% (size H) (var q : idx (controls A)) (var m : Columns A H) => m[i.1][0]))))
        (onTop k K l) (K (some (h ▸ (symbol A i).2)))
    else onTop k K l

/-- A statement of the machine, entered in the state `v`. -/
noncomputable def action : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ → A.tm.σ → Action A Θ H
  | .halt, v => goto A (control A none v)
  | .goto f, v => goto A (control A (f v) v)
  | .load f q, v => action q (f v)
  | .branch f q₁ q₂, v => if f v then action q₁ v else action q₂ v
  | .push k f q, v => .seq (onColumns A (push A ⟨k, f v⟩)) (action q v)
  | .peek k f q, v => onTop A k (fun o => action q (f v o)) (.finRange _)
  | .pop k f q, v => onTop A k (fun o => .seq (onColumns A (pop A k)) (action q (f v o))) (.finRange _)

/-- One step of the machine. -/
public noncomputable proc step {H : ℕ} (size H) (var q : idx (controls A)) (var m : Columns A H) :=
  let c : idx (controls A) := q
  unroll i in range (controls A) do
    if c = i then
      (((numbering A).symm ⟨i, i_lt⟩).1.elim .skip fun l =>
        action A (A.tm.m l) ((numbering A).symm ⟨i, i_lt⟩).2 : Action A _ H) q m

/-- The most that one step pushes. -/
public noncomputable def growth : ℕ := Finset.univ.sup fun l => (pushes A (A.tm.m l)).length

/-! ## Meaning -/

variable {A} {S : Contents A} {b : ℕ}

/-- A configuration as the value of the variables. -/
public noncomputable abbrev encode (H : ℕ) (c : Config A) :
    Fin (controls A) × (Fin (width A) → Fin (H + 1) → Word) × Unit :=
  (control A c.l c.var, columns A H c.stk, ())

theorem den_onTop {k} (h : ∀ s ∈ S k, ⟨k, s⟩ ∈ symbols A) (K : Option (A.tm.Γ k) → Action A Θ H) (c) :
    ⟦onTop A k K (.finRange _)⟧ {} (c, columns A H S, ()) = ⟦K (S k).head?⟧ {} (c, columns A H S, ()) := by
  have known : ∀ s ∈ (S k).head?, ∃ i ∈ List.finRange (width A), symbol A i = ⟨k, s⟩ := fun s hs =>
    (exists_symbol_eq (h s (List.mem_of_mem_head? hs))).imp fun _ e => ⟨List.mem_finRange _, e⟩
  generalize List.finRange _ = l at known
  induction l with
  | nil => rw [Option.eq_none_iff_forall_not_mem.2 fun s hs => nomatch known s hs]; rfl
  | cons i l ih =>
    replace ih (other : ∀ s ∈ (S k).head?, symbol A i ≠ ⟨k, s⟩) := ih fun s hs =>
      ((List.exists_mem_cons_iff ..).1 (known s hs)).resolve_left (other s hs)
    rw [onTop]
    generalize e : symbol A i = t at ih
    obtain ⟨k', t⟩ := t
    split
    · obtain rfl : k' = k := ‹_›
      run_proc [columns, e]
      by_cases top : (S k').head? = some t
      · simp [mark, ← List.head?_eq_getElem?, top]
      · simpa [mark, ← List.head?_eq_getElem?, top] using ih fun s hs same => top (by cases same; exact hs)
    · exact ih fun s _ same => ‹¬_› (congrArg Sigma.fst same)

theorem den_action (q : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ) (hq : ∀ g ∈ pushes A q, ∀ v, g v ∈ symbols A) (v)
    (h : InColumns S b) (hb : b + (pushes A q).length ≤ H + 1) (c) :
    ⟦(action A q v : Action A Θ H)⟧ {} (c, columns A H S, ()) = .done (encode H (stepAux q v S)) ∧
      InColumns (stepAux q v S).stk (b + (pushes A q).length) := by
  induction q generalizing v S b with
  | halt | goto => exact ⟨rfl, h⟩
  | load f q ih => exact ih hq _ h hb
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [pushes, List.forall_mem_append, List.length_append] at *
    cases e : f v <;> simp only [action, stepAux, e, cond, reduceIte, Bool.false_eq_true]
    · exact (ih₂ hq.2 v h (by omega)).imp_right (·.mono (by omega))
    · exact (ih₁ hq.1 v h (by omega)).imp_right (·.mono (by omega))
  | push k f q ih =>
    simp only [pushes, List.forall_mem_cons, List.length_cons] at *
    have := ih hq.2 v ((h.mono b.le_succ).update (l := f v :: S k) (Nat.succ_le_succ (h k).1)
      (List.forall_mem_cons.2 ⟨hq.1 v, (h k).2⟩)) (by omega)
    exact ⟨by run_proc [action, onColumns, den_push, this.1, stepAux], this.2.mono (by omega)⟩
  | peek k f q ih => rw [action, den_onTop (h k).2]; exact ih hq _ h hb
  | pop k f q ih =>
    have := ih hq (f v (S k).head?) (h.update (l := (S k).tail) (by have := (h k).1; simp; omega)
      fun s hs => (h k).2 s (List.mem_of_mem_tail hs)) hb
    rw [action, den_onTop (h k).2]
    exact ⟨by run_proc [onColumns, den_pop k ((h k).1.trans (le_of_add_le_left hb)), this.1, stepAux], this.2⟩

/-- The statement at a label, if the columns have room for what it pushes. -/
theorem den_action_label (l v) (h : InColumns S b) (hb : b + growth A ≤ H + 1) (c) :
    ⟦(action A (A.tm.m l) v : Action A Θ H)⟧ {} (c, columns A H S, ()) = .done (encode H (stepAux (A.tm.m l) v S)) ∧
      InColumns (stepAux (A.tm.m l) v S).stk (b + growth A) :=
  have le : (pushes A (A.tm.m l)).length ≤ growth A :=
    Finset.le_sup (f := fun l => (pushes A (A.tm.m l)).length) (Finset.mem_univ l)
  (den_action _ (pushes_mem_symbols l) v h (by omega) c).imp_right (·.mono (by omega))

/-- The statement makes one step, if the columns have room for it. -/
public theorem den_step (c : Config A) (h : InColumns c.stk b) (hb : b + growth A ≤ H + 1) :
    ⟦step A⟧ {} (encode H c) = .done (encode H (next A c)) := by
  obtain ⟨l, v, S⟩ := c
  have act l := (den_action_label (Θ := Θ) l v h hb (control A l v)).1
  run_proc [step]
  refine forM_eq (fun i => encode H (if control A l v < i then next A ⟨l, v, S⟩ else ⟨l, v, S⟩)) (by simp)
    (fun i => ?_) (by rw [ite_eq_left (Fin.isLt _)])
  by_cases e : control A l v = i
  · subst e
    cases l <;> simp [rest, act]
  · simp only [Fin.val_inj, e, Nat.lt_succ_iff_lt_or_eq, or_false, ite_false]

/-! ## The height of the stacks along a run -/

theorem InColumns.next {c : Config A} (h : InColumns c.stk b) : InColumns (next A c).stk (b + growth A) := by
  obtain ⟨_ | l, v, S⟩ := c
  exacts [h.mono (Nat.le_add_right ..),
    (den_action_label (Θ := noOracle) l v h (Nat.le_succ _) (control A l v)).2]

theorem inColumns_startOn (x : List Bool) : InColumns (startOn A x).stk x.length := by
  rw [startOn, initList_eq]
  exact InColumns.update (fun _ => by simp) (by simp) (List.forall_mem_map.2 fun b _ => by cases b <;> simp [symbols])

/-- The stacks grow by at most `growth A` a step. -/
public theorem inColumns_run (x : List Bool) (t : ℕ) : InColumns (run A x t).stk (x.length + t * growth A) := by
  induction t with
  | zero => exact (inColumns_startOn x).mono (Nat.le_add_right ..)
  | succ t ih => rw [run_succ, Nat.succ_mul, ← Nat.add_assoc]; exact ih.next

/-! ## Measures -/

variable {Θ : ℕ → QSig Ω Ξ} {H : ℕ → ℕ} (hH : PolyBd H)
include hH

theorem poly_action (q : TM2.Stmt A.tm.Γ A.tm.Λ A.tm.σ) (v) :
    Stmt.Poly (fun n => (action A q v : Action A (Θ n) (H n))) 0 := by
  have top {k} {K : ∀ n, Option (A.tm.Γ k) → Action A (Θ n) (H n)} (h : ∀ o, Stmt.Poly (K · o) 0) (l) :
      Stmt.Poly (fun n => onTop A k (K n) l) 0 := by
    induction l with
    | nil => exact h _
    | cons i _ ih =>
      simp only [onTop]
      split
      · next e => have := h (some (e ▸ (symbol A i).2)); clear h; poly_stmt
      · exact ih
  induction q generalizing v with
  | halt | goto => simp only [action]; poly_stmt
  | load _ _ ih => exact ih _
  | branch _ _ _ ih ih' => simp only [action]; split; exacts [ih v, ih' v]
  | push k f _ ih =>
    have := poly_push (Θ := Θ) hH ⟨k, f v⟩
    simp only [action]; poly_stmt
  | peek _ _ _ ih => exact top (fun _ => ih _) _
  | pop k f _ ih =>
    have := poly_pop (Θ := Θ) hH k
    exact top (fun o => .seq (by poly_stmt) (ih (f v o))) _

/-- A step takes polynomial time and hosts nothing. -/
public theorem poly_step : Stmt.Poly (fun n => (step A (H := H n) : Stmt (Θ n) _ _ _)) 0 := by
  have act (c : Option A.tm.Λ × A.tm.σ) :
      Stmt.Poly (fun n => (c.1.elim .skip fun l => action A (A.tm.m l) c.2 : Action A (Θ n) (H n))) 0 := by
    obtain ⟨_ | l, v⟩ := c
    exacts [.skip, poly_action hH _ _]
  poly_stmt

end Crypto.Complexity.TuringToMachine
