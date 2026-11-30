/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Turing.Cmd
public import QLStatement.Base.Tie.Run.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import QLStatement.Base.Model.Turing
import QL.Given.Turing.Tape

/-! # A program on stacks as a Turing machine

The tape `i` holds the stack `e i`. At the end of the program the machine halts, calls its oracle or begins again, as
the tops of the stacks say. -/

namespace QL.Stacks

open Function Turing

variable {ι Q : Type} {k : ℕ}

/-- Nothing is written, no head moves. -/
def stay (r : Fin k → Option Bool) : Fin k → Option Bool × SignType := fun j => (r j, 0)

namespace Cmd

/-- The states of a program. -/
@[expose] public def Label : Cmd ι → Type
  | skip | pop _ => Unit
  | push .. => Bool
  | seq c d => c.Label ⊕ d.Label
  | ite _ _ c d => Unit ⊕ c.Label ⊕ d.Label
  | loop _ _ c => Unit ⊕ c.Label

public instance finite_label : ∀ c : Cmd ι, Finite c.Label
  | skip | pop _ => inferInstanceAs (Finite Unit)
  | push .. => inferInstanceAs (Finite Bool)
  | seq c d => have := finite_label c; have := finite_label d; inferInstanceAs (Finite (_ ⊕ _))
  | ite _ _ c d => have := finite_label c; have := finite_label d; inferInstanceAs (Finite (_ ⊕ _ ⊕ _))
  | loop _ _ c => have := finite_label c; inferInstanceAs (Finite (_ ⊕ _))

/-- The first state. -/
def entry : ∀ c : Cmd ι, c.Label
  | skip | pop _ => ()
  | push .. => false
  | seq c _ => .inl c.entry
  | ite .. | loop .. => .inl ()

/-- The transitions, the stack `i` lying on the tape `f i`; `none` stands for the state in which the program ends. -/
def table (f : ι → Fin k) :
    ∀ c : Cmd ι, c.Label → (Fin k → Option Bool) → Option c.Label × (Fin k → Option Bool × SignType)
  | skip, _, r => (none, stay r)
  | push i _, false, r => (some true, update (stay r) (f i) (r (f i), -1))
  | push i b, true, r => (none, update (stay r) (f i) (some b, 0))
  | pop i, _, r => (none, update (stay r) (f i) (none, 1))
  | seq c d, .inl l, r => (c.table f l r).map (fun o => some (o.elim (.inr d.entry) .inl)) id
  | seq _ d, .inr l, r => (d.table f l r).map (.map .inr) id
  | ite i test c d, .inl _, r => (some (.inr (if test (r (f i)) then .inl c.entry else .inr d.entry)), stay r)
  | ite _ _ c _, .inr (.inl l), r => (c.table f l r).map (.map fun l => .inr (.inl l)) id
  | ite _ _ _ d, .inr (.inr l), r => (d.table f l r).map (.map fun l => .inr (.inr l)) id
  | loop i test c, .inl _, r => (if test (r (f i)) then some (.inr c.entry) else none, stay r)
  | loop _ _ c, .inr l, r => (c.table f l r).map (fun o => some (o.elim (.inl ()) .inr)) id

/-- The program as a Turing machine. At its end the tops of the stacks give a verdict, or the program runs again. -/
public def turing (e : Fin k ≃ ι) (c : Cmd ι) (verdict : (ι → Option Bool) → Option Bool := fun _ => some true) :
    Turing k (Option c.Label) Bool where
  start := some c.entry
  next
    | some l, r => (c.table e.symm l r).map .inl id
    | none, r => ((verdict (r ∘ e.symm)).elim (.inl (some c.entry)) .inr, stay r)

/-- The same with an oracle; after a call the program runs again. -/
public def oracle (e : Fin (k + 3) ≃ ι) (c : Cmd ι) (verdict : (ι → Option Bool) → Option Bool) :
    OracleTuring k (Option c.Label) :=
  { c.turing e verdict with resume := some c.entry }

public theorem resume_oracle (e : Fin (k + 3) ≃ ι) (c : Cmd ι) (verdict) :
    (c.oracle e verdict).resume = (c.oracle e verdict).start := (rfl)

end Cmd

/-! ## Runs from strings to strings -/

section
variable (M : Turing k Q Bool) (ℓ : Fin k)

/-- The symbol that is printed on the tape `ℓ`. -/
def printedOn : Configuration k Q Bool → Option Bool
  | (.inl q, T) => (T ℓ 0).elim ((M.next q fun i => T i 0).2 ℓ).1 fun _ => none
  | _ => none

/-- The symbols that are printed in `n` steps. -/
def prints (n : ℕ) (c : Configuration k Q Bool) : List Bool :=
  (List.range n).filterMap fun m => printedOn M ℓ (M.step^[m] c)

theorem prints_add (m n : ℕ) (c) : prints M ℓ (m + n) c = prints M ℓ m c ++ prints M ℓ n (M.step^[m] c) := by
  rw [prints, List.range_add, List.filterMap_append, List.filterMap_map]
  simp only [prints, comp_def, add_comm m, iterate_add_apply]

/-- From the state `a` with the strings `W` to the state `b` with the strings `W'` in at most `t` steps; the string on
the tape `ℓ` grows by what is printed. -/
def Reach (a : Q) (W : Fin k → List Bool) (b : Q) (W' : Fin k → List Bool) (t : ℕ) : Prop :=
  ∃ n ≤ t, M.step^[n] (.inl a, fun i => tape (W i)) = (.inl b, fun i => tape (W' i)) ∧
    W' ℓ = (prints M ℓ n (.inl a, fun i => tape (W i))).reverse ++ W ℓ

variable {M ℓ} {a b d : Q} {W W' W'' : Fin k → List Bool} {m n : ℕ} {i : Fin k}

theorem Reach.trans (h : Reach M ℓ a W b W' m) (h' : Reach M ℓ b W' d W'' n) : Reach M ℓ a W d W'' (m + n) := by
  obtain ⟨p, hp, h, grows⟩ := h
  obtain ⟨q, hq, h', grows'⟩ := h'
  refine ⟨p + q, by omega, by rw [add_comm, iterate_add_apply, h, h'], ?_⟩
  rw [prints_add, h, grows', grows, List.reverse_append, List.append_assoc]

theorem Reach.mono (h : Reach M ℓ a W b W' m) (hm : m ≤ n) : Reach M ℓ a W b W' n :=
  h.imp fun _ h => ⟨h.1.trans hm, h.2⟩

/-- A step that leaves the symbol on the tape as it is prints nothing. -/
theorem prints_one {T : Fin k → ℤ → Option Bool} (h : ((M.next a fun i => T i 0).2 ℓ).1 = T ℓ 0) :
    prints M ℓ 1 (.inl a, T) = [] := by
  cases e : T ℓ 0 <;> simp [prints, printedOn, h, e]

theorem step_stay {T : Fin k → ℤ → Option Bool} {q} (h : (M.next a fun j => T j 0) = (q, stay fun j => T j 0)) :
    M.step (.inl a, T) = (q, T) := by
  simp [step, h, stay]

/-- A step that touches one tape only. -/
theorem step_update {T : Fin k → ℤ → Option Bool} {x : Option Bool} {v : SignType}
    (h : (M.next a fun j => T j 0) = (.inl b, update (stay fun j => T j 0) i (x, v))) :
    M.step (.inl a, T) = (.inl b, update T i fun z => update (T i) 0 x (z + v)) := by
  simp only [step, h]
  congr 1
  funext j z
  obtain rfl | ne := eq_or_ne j i
  · simp
  · simp [ne, stay]

theorem tapes_update (w : List Bool) : (fun j => tape (update W i w j)) = update (fun j => tape (W j)) i (tape w) :=
  funext (apply_update (fun _ => tape) W i w)

theorem reach_stay (h : ∀ r, r i = (W i).head? → M.next a r = (.inl b, stay r)) : Reach M ℓ a W b W 1 :=
  have now := h (fun j => tape (W j) 0) (tape_zero _)
  ⟨1, le_rfl, step_stay now, by rw [prints_one (by rw [now]; rfl)]; rfl⟩

theorem reach_pop (free : i ≠ ℓ) (h : ∀ r, M.next a r = (.inl b, update (stay r) i (none, 1))) :
    Reach M ℓ a W b (update W i (W i).tail) 1 := by
  refine ⟨1, le_rfl, ?_, ?_⟩
  · rw [iterate_one, step_update (h _), tapes_update, tape_tail]
    rfl
  · rw [prints_one (by simp [h, stay, free.symm]), update_of_ne free.symm]
    rfl

theorem reach_push {g : Bool} (left : ∀ r, M.next a r = (.inl b, update (stay r) i (r i, -1)))
    (write : ∀ r, M.next b r = (.inl d, update (stay r) i (some g, 0))) :
    Reach M ℓ a W d (update W i (g :: W i)) 2 := by
  refine ⟨2, le_rfl, ?_, ?_⟩
  · rw [iterate_succ_apply, iterate_one, step_update (left _), step_update (write _), tapes_update, update_idem,
      tape_cons]
    simp [sub_eq_add_neg]
  · rw [prints_add M ℓ 1 1, iterate_one, step_update (left _)]
    obtain rfl | ne := eq_or_ne ℓ i
    · rw [prints_one (by simp [left])]
      simp [prints, printedOn, write, tape]
    · rw [prints_one (by simp [left, ne, stay]), prints_one (by simp [write, ne, stay]), update_of_ne ne]
      rfl

end

variable [DecidableEq ι] [Logged ι] {e : Fin k ≃ ι} {c : Cmd ι} {s s' : ι → List Bool} {t : ℕ}

/-- A machine whose table contains the transitions of the program, the end being the state `z`, carries it out. -/
theorem Exec.reach {M : Turing k Q Bool} (h : Exec c s s' t) (f : c.Label → Q) (z : Q)
    (has : ∀ l r, M.next (f l) r = (c.table e.symm l r).map (fun o => .inl (o.elim z f)) id) :
    Reach M (e.symm log) (f c.entry) (s ∘ e) z (s' ∘ e) t := by
  have part {c : Cmd ι} {L : Type} {f : L → Q} {z : Q} {g : c.Label → L} {o : Option L} {l r} {φ : _ → Option L}
      (last : φ none = o) (inner : ∀ l, φ (some l) = some (g l)) :
      ((c.table e.symm l r).map φ id).map (fun o => (.inl (o.elim z f) : Q ⊕ Bool)) id =
        (c.table e.symm l r).map (fun o' => .inl (o'.elim (o.elim z f) (f ∘ g))) id := by
    rcases c.table e.symm l r with ⟨_ | _, _⟩ <;> simp [last, inner]
  have test {s : ι → List Bool} {i} {r : Fin k → Option Bool} (top : r (e.symm i) = ((s ∘ e) (e.symm i)).head?) :
      r (e.symm i) = (s i).head? := by simpa using top
  induction h generalizing z with
  | skip => exact reach_stay (i := e.symm log) fun r _ => has () r
  | @push i _ s => simpa [update_comp_equiv, Cmd.entry] using reach_push (W := s ∘ e) (has false) (has true)
  | @pop i s free =>
    simpa [update_comp_equiv, Cmd.entry] using reach_pop (W := s ∘ e) (e.symm.injective.ne free) (has ())
  | seq _ _ first second =>
    exact (first (f ∘ .inl) _ fun l r => (has (.inl l) r).trans (part rfl fun _ => rfl)).trans
      (second (f ∘ .inr) z fun l r => (has (.inr l) r).trans (part rfl fun _ => rfl))
  | @pos i _ _ _ _ _ _ top _ ih =>
    refine ((reach_stay (i := e.symm i) fun r now => (has _ r).trans ?_).trans
      (ih (fun l => f (.inr (.inl l))) z fun l r => (has (.inr (.inl l)) r).trans (part rfl fun _ => rfl))).mono
      (by omega)
    rw [Cmd.entry, Cmd.table, test now, top]
    rfl
  | @neg i _ _ _ _ _ _ top _ ih =>
    refine ((reach_stay (i := e.symm i) fun r now => (has _ r).trans ?_).trans
      (ih (fun l => f (.inr (.inr l))) z fun l r => (has (.inr (.inr l)) r).trans (part rfl fun _ => rfl))).mono
      (by omega)
    rw [Cmd.entry, Cmd.table, test now, top]
    rfl
  | @done i _ _ _ top =>
    exact reach_stay (i := e.symm i) fun r now => (has _ r).trans (by simp [Cmd.entry, Cmd.table, test now, top])
  | @again i _ _ _ _ _ _ _ top _ _ body rest =>
    refine (((reach_stay (i := e.symm i) fun r now => (has _ r).trans ?_).trans
      (body (f ∘ .inr) _ fun l r => (has (.inr l) r).trans (part rfl fun _ => rfl))).trans (rest f z has)).mono
      (by omega)
    rw [Cmd.entry, Cmd.table, test now, top]
    rfl
  | mono _ le ih => exact (ih f z has).mono le

/-- The machine comes to the end of the program, and its next step follows the verdict. -/
theorem Exec.round (h : Exec c s s' t) (verdict) :
    Reach (c.turing e verdict) (e.symm log) (some c.entry) (s ∘ e) none (s' ∘ e) t ∧
      (c.turing e verdict).step (.inl none, fun i => tape (s' (e i))) =
        ((verdict fun i => (s' i).head?).elim (.inl (some c.entry)) .inr, fun i => tape (s' (e i))) := by
  refine ⟨h.reach some none fun l r => ?_, step_stay (by simp [Cmd.turing, tape_zero, comp_def])⟩
  exact congrArg (Prod.map · id _) (funext fun o => by cases o <;> rfl)

/-- One round of the machine with an oracle. -/
public theorem Exec.play (e : Fin (k + 3) ≃ ι) (verdict) (h : Exec c s s' t) : ∃ m ≤ t + 1, ∀ n,
    (c.oracle e verdict).play (n + m) (.inl (c.oracle e verdict).start, fun i => tape (s (e i))) =
      (c.oracle e verdict).play n ((verdict fun i => (s' i).head?).elim (.inl (c.oracle e verdict).start) .inr,
        fun i => tape (s' (e i))) := by
  obtain ⟨⟨m, few, run, -⟩, last⟩ := h.round (e := e) verdict
  refine ⟨1 + m, by omega, fun n => ?_⟩
  rw [← add_assoc]
  exact (OracleTuring.play_add (M := c.oracle e verdict) run _).trans (congrArg ((c.oracle e verdict).play n) last)

end QL.Stacks
