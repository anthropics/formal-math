/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Turing.Unary
public import QL.Poly.Basic
public import QL.Tree.Heap.Basic
public import QL.Tree.Ex
import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Trees on a heap that is kept on stacks; pointers are numbers in unary -/

public section

namespace QL.Stacks

open Heap Function
open List (replicate)

/-- The stacks: strings `ι`, pointers in work, the pointer to the present tree, the number of cells, the two columns of
the heap, and three auxiliary stacks, which are empty between operations. -/
inductive Stack (ι : Type) : Type
  | tape (j : ι) | val | self | cnt | hd | tl | a | b | c
deriving @[expose] DecidableEq

instance {ι : Type} [Logged ι] : Logged (Stack ι) := ⟨.tape log⟩

@[simp] theorem log_eq {ι : Type} [Logged ι] : (log : Stack ι) = .tape log := rfl

/-- Of numbered strings the last is the log. -/
instance {n : ℕ} : Logged (Fin (n + 1)) := ⟨.last n⟩

/-- The numbers of the stacks: the strings first. -/
@[expose] def Stack.numbering (n : ℕ) : Fin (n + 8) ≃ Stack (Fin n) :=
  finSumFinEquiv.symm.trans
    { toFun := Sum.elim tape ![val, self, cnt, hd, tl, a, b, c]
      invFun | tape j => .inl j | val => .inr 0 | self => .inr 1 | cnt => .inr 2 | hd => .inr 3 | tl => .inr 4
             | a => .inr 5 | b => .inr 6 | c => .inr 7
      left_inv := by
        rintro (j | j)
        exacts [rfl, by fin_cases j <;> rfl]
      right_inv r := by cases r <;> rfl }

variable {ι : Type}

/-- Nothing but the strings `z`. -/
@[expose] def Stack.only (z : ι → List Bool) : Stack ι → List Bool
  | .tape j => z j
  | _ => []

/-- The pointers in work, the pointer to the present tree, and the heap. -/
structure Pointers : Type where
  val : List ℕ
  self : ℕ
  heap : Heap

/-- The stacks that hold the strings `z` and the pointers. -/
@[expose] def Pointers.stacks (s : Pointers) (z : ι → List Bool) : Stack ι → List Bool
  | .tape j => z j
  | .val => unary s.val
  | .self => unary [s.self]
  | .cnt => unary [s.heap.length]
  | .hd => unary (s.heap.map (·.1))
  | .tl => unary (s.heap.map (·.2))
  | _ => []

/-- The contents of the stacks, with trees in place of pointers. -/
structure View (ι : Type) : Type where
  tapes : ι → List Bool
  val : List BinaryTree
  self : BinaryTree

/-- The pointers are valid and lead to the trees `l` and `v`. -/
structure Pointers.Lead (s : Pointers) (l : List BinaryTree) (v : BinaryTree) : Prop where
  ordered : Ordered s.heap
  self_le : s.self ≤ s.heap.length
  val_le : ∀ p ∈ s.val, p ≤ s.heap.length
  self : tree s.heap s.self = v
  val : s.val.map (tree s.heap) = l

/-- The top of a stack. -/
@[expose] def View.Top (a : View ι) (r : Stack ι) (b : Option Bool) : Prop :=
  ∀ s : Pointers, s.Lead a.val a.self → (s.stacks a.tapes r).head? = b

section
variable {z : ι → List Bool} {l : List BinaryTree} {v w x y : BinaryTree} {s : Pointers}

theorem top_tape {a : View ι} {j : ι} : a.Top (.tape j) (a.tapes j).head? := fun _ _ => rfl

private theorem head_unary {h : Heap} {p : ℕ} (hp : p ≤ h.length) (u : List ℕ) :
    (unary (p :: u)).head? = some (decide (tree h p ≠ .nil)) := by
  simp only [ne_eq, tree_eq_nil hp]
  cases p <;> simp [unary, List.replicate_succ]

theorem top_self {a : View ι} : a.Top .self (some (decide (a.self ≠ .nil))) := fun _ h =>
  h.self ▸ head_unary h.self_le []

theorem top_val : View.Top ⟨z, w :: l, v⟩ .val (some (decide (w ≠ .nil))) := fun s h => by
  obtain ⟨p, u, e, rfl, -⟩ := List.map_eq_cons_iff.1 h.val
  simpa only [Pointers.stacks, e] using head_unary (h.val_le p (by simp [e])) u

namespace Pointers.Lead

private theorem pop (h : s.Lead (w :: l) v) :
    ∃ p u, s.val = p :: u ∧ p ≤ s.heap.length ∧ tree s.heap p = w ∧ Lead { s with val := u } l v := by
  obtain ⟨p, u, e, hp, hu⟩ := List.map_eq_cons_iff.1 h.val
  exact ⟨p, u, e, h.val_le p (by simp [e]), hp,
    { h with val_le := fun q hq => h.val_le q (by simp [e, show q ∈ u from hq]), val := hu }⟩

private theorem push (h : s.Lead l v) {p : ℕ} (hp : p ≤ s.heap.length) (e : tree s.heap p = w) :
    Lead { s with val := p :: s.val } (w :: l) v :=
  { h with val_le := List.forall_mem_cons.2 ⟨hp, h.val_le⟩, val := congrArg₂ _ e h.val }

private theorem grow (h : s.Lead l v) {p q : ℕ} (hp : p ≤ s.heap.length) (hq : q ≤ s.heap.length) :
    Lead { s with heap := (p, q) :: s.heap } l v where
  ordered := ⟨hp, hq, h.ordered⟩
  self_le := h.self_le.trans (Nat.le_succ _)
  val_le r hr := (h.val_le r hr).trans (Nat.le_succ _)
  self := (tree_cons h.self_le).trans h.self
  val := (List.map_congr_left fun r hr => tree_cons (h.val_le r hr)).trans h.val

end Pointers.Lead

end

/-! ## Programs on trees -/

/-- The steps that are allowed for `g` new cells on a heap of `n` cells. -/
@[expose] def allowance (n g : ℕ) : ℕ := g * (n + g) ^ 2

section
variable {n n' g g' : ℕ}

@[gcongr] theorem allowance_mono (hn : n ≤ n') (hg : g ≤ g') : allowance n g ≤ allowance n' g' := by
  unfold allowance
  gcongr

theorem le_allowance : g ≤ allowance n g := by
  cases g
  exacts [Nat.zero_le _, Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))]

theorem allowance_add (grown : n' ≤ n + g) : allowance n g + allowance n' g' ≤ allowance n (g + g') := by
  simp only [allowance, add_mul]
  gcongr _ * ?_ ^ 2 + _ * ?_ ^ 2 <;> omega

theorem allowance_add_le : allowance n g + g' ≤ allowance n (g + g') :=
  (Nat.add_le_add_left le_allowance _).trans (allowance_add le_rfl)

end

/-- Two families of stacks agree on every stack. -/
local macro "stackwise" : tactic =>
  `(tactic| (funext r; cases r <;>
    simp [Pointers.stacks, Stack.only, unary_cons, List.replicate_succ, update_apply]))

variable [DecidableEq ι] [Logged ι]

/-- The program leads from `a` to `b` and takes at most `g` new cells, within the steps allowed for them. -/
@[expose] def Does (c : Cmd (Stack ι)) (a b : View ι) (g : ℕ) : Prop :=
  ∀ s : Pointers, s.Lead a.val a.self → ∃ s' : Pointers, s'.Lead b.val b.self ∧ s'.heap.length ≤ s.heap.length + g ∧
    Exec c (s.stacks a.tapes) (s'.stacks b.tapes) (allowance s.heap.length g)

namespace Does

variable {c d : Cmd (Stack ι)} {a a' a'' : View ι} {g g' : ℕ} {r : Stack ι} {test : Option Bool → Bool}
  {b : Option Bool}

theorem mono (h : Does c a a' g) (le : g ≤ g') : Does c a a' g' := fun s hs =>
  have ⟨s', lead, cells, run⟩ := h s hs
  ⟨s', lead, by omega, run.mono (by gcongr)⟩

theorem skip : Does .skip a a 1 := fun s hs => ⟨s, hs, le_self_add, Exec.skip.mono le_allowance⟩

theorem seq (h : Does c a a' g) (h' : Does d a' a'' g') : Does (.seq c d) a a'' (g + g') := fun s hs =>
  have ⟨s', lead, cells, run⟩ := h s hs
  have ⟨s'', lead', cells', run'⟩ := h' s' lead
  ⟨s'', lead', by omega, (run.seq run').mono (allowance_add cells)⟩

theorem pos (top : a.Top r b) (holds : test b = true) (h : Does c a a' g) : Does (.ite r test c d) a a' (g + 1) :=
  fun s hs =>
  have ⟨s', lead, cells, run⟩ := h s hs
  ⟨s', lead, by omega, (Exec.pos (top s hs ▸ holds) run).mono allowance_add_le⟩

theorem neg (top : a.Top r b) (fails : test b = false) (h : Does d a a' g) : Does (.ite r test c d) a a' (g + 1) :=
  fun s hs =>
  have ⟨s', lead, cells, run⟩ := h s hs
  ⟨s', lead, by omega, (Exec.neg (top s hs ▸ fails) run).mono allowance_add_le⟩

theorem done (top : a.Top r b) (fails : test b = false) : Does (.loop r test c) a a 1 := fun s hs =>
  ⟨s, hs, le_self_add, (Exec.done (top s hs ▸ fails)).mono le_allowance⟩

theorem again (top : a.Top r b) (holds : test b = true) (h : Does c a a' g) (h' : Does (.loop r test c) a' a'' g') :
    Does (.loop r test c) a a'' (g + g' + 1) := fun s hs =>
  have ⟨s', lead, cells, run⟩ := h s hs
  have ⟨s'', lead', cells', run'⟩ := h' s' lead
  ⟨s'', lead', by omega, (Exec.again (top s hs ▸ holds) run run').mono
    ((Nat.add_le_add_right (allowance_add cells) 1).trans allowance_add_le)⟩

variable {z : ι → List Bool} {l : List BinaryTree} {v w x y : BinaryTree} {j : ι}

theorem push {bit : Bool} : Does (.push (.tape j) bit) ⟨z, l, v⟩ ⟨update z j (bit :: z j), l, v⟩ 2 :=
  fun s hs => ⟨s, hs, le_self_add, Exec.push.of_eq (by stackwise) le_allowance⟩

theorem pop (free : j ≠ log) : Does (.pop (.tape j)) ⟨z, l, v⟩ ⟨update z j (z j).tail, l, v⟩ 1 := fun s hs =>
  ⟨s, hs, le_self_add, (Exec.pop (mt Stack.tape.inj free)).of_eq (by stackwise) le_allowance⟩

end Does

variable {z : ι → List Bool} {l : List BinaryTree} {v w x y : BinaryTree}

/-- The pointer on top of `val` is replaced by its entry in the column `i` of the heap: the entries of the newer cells
are lifted off, the entry is copied, and they are put back. -/
private def Cmd.follow (i : Stack ι) : Cmd (Stack ι) :=
  .seq (.copy .cnt .b .c) (.seq (.subtract .val .b) (.seq (.lift i .a .b) (.seq (.copy i .val .c) (.pour .a i))))

private theorem Exec.follow {i : Stack ι} {L p n u v r} {s : Stack ι → List Bool} {l : List ℕ}
    (column : i = .hd ∨ i = .tl) (small : ∀ n ∈ l, n ≤ L) (newer : p + l.length = L) (short : n ≤ L)
    (cnt : s .cnt = replicate L true ++ false :: u) (val : s .val = replicate p true ++ false :: v) (a : s .a = [])
    (b : s .b = []) (c : s .c = []) (entries : s i = unary l ++ (replicate n true ++ false :: r)) :
    Exec (.follow i) s (update s .val (replicate n true ++ false :: v)) (40 * (L + 1) ^ 2) := by
  have bits := (length_unary_le small).trans (Nat.mul_le_mul_right (L + 1) (show l.length ≤ L by omega))
  have lifted : l.length * (4 * L + 6) ≤ L * (4 * L + 6) := Nat.mul_le_mul_right _ (by omega)
  rcases column with rfl | rfl
  all_goals
    refine ((Exec.copy cnt c).seq
      (.seq (.subtract (n := p) (r := false :: v) (w := replicate l.length true) (by simp [val]) (by simp [b, ← newer]))
      (.seq (.lift (r := replicate n true ++ false :: r) small (by simp [entries]) (by simp))
      (.seq (.copy (n := n) (r := false :: r) (by simp) (by simp [c]))
        (.pour (w := (unary l).reverse) (by simp [a])))))).of_eq (by funext k; cases k <;> simp [*]) ?_
    rw [List.length_reverse]
    nlinarith

/-- The cell at a pointer stands below the newer ones. -/
private theorem split_cell {h : Heap} {p} (pos : 0 < p) (hp : p ≤ h.length) :
    ∃ g k, h = g ++ cell h p :: k ∧ p + g.length = h.length :=
  have lt : h.length - p < h.length := by omega
  ⟨h.take (h.length - p), h.drop (h.length - p + 1), by simp [cell, lt], by simp; omega⟩

/-- The topmost tree is replaced by its left or its right subtree. -/
private theorem does_part (left : Bool) : Does (.ite .val isOne (.follow (bif left then .hd else .tl)) .skip)
    ⟨z, w :: l, v⟩ ⟨z, (bif left then w.hd else w.tl) :: l, v⟩ 41 := by
  rintro s (h : s.Lead (w :: l) v)
  obtain ⟨p, u, hv, hp, rfl, rest⟩ := h.pop
  obtain rfl | pos := p.eq_zero_or_pos
  · refine ⟨s, ?_, le_self_add, (Exec.neg (by simp [Pointers.stacks, hv, unary_cons, isOne]) .skip).mono
      (le_trans (by omega) le_allowance)⟩
    rw [tree_zero] at h ⊢
    cases left <;> exact h
  obtain ⟨g, k, e, hg⟩ := split_cell pos hp
  have join := (h.ordered.tree_cell pos hp).2.2
  generalize cell s.heap p = x at e join
  let part (x : ℕ × ℕ) := bif left then x.1 else x.2
  have le y (hy : y ∈ s.heap) : part y ≤ s.heap.length := by
    cases left
    exacts [(h.ordered.le y hy).2, (h.ordered.le y hy).1]
  have top : isOne (s.stacks z .val).head? = true := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 pos
    simp [Pointers.stacks, hv, unary_cons, isOne, List.replicate_succ]
  refine ⟨_, rest.push (le x (by simp [e])) (by rw [join]; cases left <;> rfl), le_self_add, (Exec.pos top
    (.follow (p := p) (u := []) (v := unary u) (r := unary (k.map part)) (l := g.map part) (by cases left <;> simp)
      (List.forall_mem_map.2 fun y hy => le y (by simp [e, hy])) (by simpa using hg) (le x (by simp [e]))
      (unary_cons ..) ((congrArg unary hv).trans (unary_cons ..)) rfl rfl rfl
      (by cases left <;> simp [Pointers.stacks, e, unary_cons, unary_append, part]))).of_eq (by stackwise) ?_⟩
  rw [allowance]
  nlinarith

/-- The two topmost pointers go into a new cell, to which the new topmost pointer leads. -/
def Cmd.join : Cmd (Stack ι) := .seq (.push .tl false) (.seq (.move .val .tl) (.seq (.pop .val)
  (.seq (.push .hd false) (.seq (.move .val .hd) (.seq (.push .cnt true) (.copy .cnt .val .c))))))

theorem does_join : Does .join ⟨z, y :: x :: l, v⟩ ⟨z, (x ⫶ y) :: l, v⟩ 40 := by
  rintro s (h : s.Lead (y :: x :: l) v)
  obtain ⟨q, _, hv, hq, rfl, rest⟩ := h.pop
  obtain ⟨p, u, rfl, hp, rfl, rest'⟩ := rest.pop
  refine ⟨_, (rest'.grow hp hq).push le_rfl tree_top, by simp, (Exec.seq .push
    (.seq (.move (n := q) (r := false :: unary (p :: u)) (by simp [Pointers.stacks, hv, unary_cons]))
    (.seq .pop (.seq .push (.seq (.move (n := p) (r := false :: unary u) (by simp [unary_cons]))
    (.seq .push (.copy (n := s.heap.length + 1) (r := [false])
      (by simp [Pointers.stacks, unary_cons, List.replicate_succ]) (by simp [Pointers.stacks])))))))).of_eq
    (by stackwise) ?_⟩
  rw [allowance]
  dsimp only at hp
  nlinarith

/-- The topmost pointer is removed. -/
def Cmd.discard : Cmd (Stack ι) := .seq (.clear .val) (.pop .val)

theorem does_discard : Does .discard ⟨z, w :: l, v⟩ ⟨z, l, v⟩ 2 := by
  rintro s (h : s.Lead (w :: l) v)
  obtain ⟨p, u, hv, hp, -, rest⟩ := h.pop
  refine ⟨_, rest, le_self_add,
    ((Exec.clear (n := p) (r := false :: unary u) (by simp [Pointers.stacks, hv, unary_cons])).seq .pop).of_eq
      (by stackwise) ?_⟩
  rw [allowance]
  nlinarith

/-- The topmost pointer becomes the pointer to the present tree. -/
def Cmd.adopt : Cmd (Stack ι) := .seq (.clear .self) (.seq (.move .val .self) (.pop .val))

theorem does_adopt : Does .adopt ⟨z, w :: l, v⟩ ⟨z, l, w⟩ 20 := by
  rintro s (h : s.Lead (w :: l) v)
  obtain ⟨p, u, hv, hp, e, rest⟩ := h.pop
  have := h.self_le
  refine ⟨{ s with val := u, self := p }, { rest with self_le := hp, self := e }, le_self_add,
    ((Exec.clear (n := s.self) (r := [false]) (unary_cons ..)).seq
      (.seq (.move (n := p) (r := false :: unary u) (by simp [Pointers.stacks, hv, unary_cons]))
        .pop)).of_eq (by stackwise) ?_⟩
  rw [allowance]
  nlinarith

/-- The program for an expression, and the bound for its cells. -/
private def Cmd.eval : TreeEx → Cmd (Stack ι) × ℕ
  | .self => (.seq (.push .val false) (.copy .self .val .c), 10)
  | .nil => (.push .val false, 2)
  | .hd e => ((eval e).1.seq (.ite .val isOne (.follow .hd) .skip), (eval e).2 + 41)
  | .tl e => ((eval e).1.seq (.ite .val isOne (.follow .tl) .skip), (eval e).2 + 41)
  | .cons a b => (((eval a).1.seq (eval b).1).seq .join, (eval a).2 + (eval b).2 + 40)
  | .ifNil t a b => ((eval t).1.seq (.ite .val isOne (discard.seq (eval b).1) (discard.seq (eval a).1)),
      (eval t).2 + (2 + ((eval a).2 + (eval b).2) + 1))

/-- The value of an expression at the present tree is put on the stack of trees. -/
theorem does_eval (e : TreeEx) :
    ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l v}, Does c ⟨z, l, v⟩ ⟨z, e.eval v :: l, v⟩ C := by
  refine ⟨(Cmd.eval e).1, (Cmd.eval (ι := ι) e).2, fun {z l v} => ?_⟩
  induction e generalizing l with
  | self =>
    rintro s (h : s.Lead l v)
    have := h.self_le
    refine ⟨_, h.push h.self_le h.self, le_self_add, (Exec.seq .push (.copy (n := s.self) (r := [false])
      (by simp [Pointers.stacks, unary_cons]) (by simp [Pointers.stacks]))).of_eq (by stackwise) ?_⟩
    rw [allowance, Cmd.eval]
    nlinarith
  | nil =>
    exact fun s h => ⟨_, h.push (Nat.zero_le _) tree_zero, le_self_add, Exec.push.of_eq (by stackwise) le_allowance⟩
  | hd e ih => exact ih.seq (does_part true)
  | tl e ih => exact ih.seq (does_part false)
  | cons a b iha ihb => exact (iha.seq ihb).seq does_join
  | ifNil t a b iht iha ihb =>
    refine iht.seq ?_
    rw [TreeEx.eval]
    split_ifs with empty
    · exact .neg top_val (by simp [empty, isOne]) (does_discard.seq (iha.mono le_self_add))
    · exact .pos top_val (by simp [empty, isOne]) (does_discard.seq (ihb.mono le_add_self))

/-- The value of an expression becomes the present tree. -/
theorem does_assign (e : TreeEx) : ∃ᵈ (c : Cmd (Stack ι)) (C : ℕ), ∀ {z l v}, Does c ⟨z, l, v⟩ ⟨z, l, e.eval v⟩ C :=
  have ⟨_, _, value⟩ := does_eval (ι := ι) e
  ⟨_, _, value.seq does_adopt⟩

/-- The program `c` is repeated until the value of `e` is `nil`; `g` bounds the cells and the rounds. -/
inductive Rounds (e : TreeEx) (c : Cmd (Stack ι)) : View ι → View ι → ℕ → Prop
  | done {a g} : e.eval a.self = .nil → Rounds e c a a g
  | again {a a' a'' g g' G} : e.eval a.self ≠ .nil → Does c a a' g → Rounds e c a' a'' g' → g + g' < G →
      Rounds e c a a'' G

theorem does_while (e : TreeEx) (c : Cmd (Stack ι)) :
    ∃ᵈ (d : Cmd (Stack ι)) (C : ℕ), ∀ {a b g}, Rounds e c a b g → Does d a b (C * (g + 1)) := by
  obtain ⟨t, T, test⟩ := does_eval (ι := ι) e
  have loop {a b g} (rounds : Rounds e c a b g) : Does (.loop .val isOne (.seq .discard (c.seq t)))
      ⟨a.tapes, e.eval a.self :: a.val, a.self⟩ ⟨b.tapes, .nil :: b.val, b.self⟩ ((T + 3) * g + 1) := by
    induction rounds with
    | done last => exact last ▸ .mono (.done top_val (by simp [last, isOne])) le_add_self
    | again more round _ _ ih =>
      exact .mono (.again top_val (by simp [more, isOne]) (does_discard.seq (round.seq test)) ih) (by nlinarith)
  exact ⟨t.seq (.seq (.loop .val isOne (.seq .discard (c.seq t))) .discard), 2 * T + 6,
    fun rounds => (test.seq ((loop rounds).seq does_discard)).mono (by nlinarith)⟩

/-- The program begins on empty stacks: the zeros for the present tree and the number of cells are written first. -/
def Cmd.begin (c : Cmd (Stack ι)) : Cmd (Stack ι) := .seq (.seq (.push .self false) (.push .cnt false)) c

theorem Does.exec {c : Cmd (Stack ι)} {a : View ι} {g : ℕ} (h : Does c ⟨z, [], .nil⟩ a g) :
    ∃ s : Pointers, s.Lead a.val a.self ∧ s.heap.length ≤ g ∧
      Exec c.begin (Stack.only z) (s.stacks a.tapes) (allowance 0 (g + 4)) :=
  have ⟨s, lead, cells, run⟩ := h ⟨[], 0, []⟩ ⟨trivial, le_rfl, nofun, rfl, rfl⟩
  ⟨s, lead, cells.trans_eq (zero_add g), (((Exec.push.seq .push).of_eq (by stackwise) le_rfl).seq run).mono
    ((add_comm ..).trans_le allowance_add_le)⟩

end QL.Stacks
