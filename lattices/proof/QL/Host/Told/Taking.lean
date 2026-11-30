/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Prefaces
public import QL.Machine.Compose.Busy
import QL.Machine.Compose.Sited
import QL.Host.Device.Input
import Crypto.Asm.Guest
import Crypto.Machine.Paths
import Crypto.Words.Memory

/-! # A guest hands over the new input

The guest reads the input and sends words to a port. They are kept behind the input, and take its place when the guest
has ended. The records of the guest are repeated. -/

public section

namespace QL.Machine

open Crypto Crypto.Asm Asm.Code Crypto.Comp ITree
open Prog (Store busy memOf awt)

/-- The port takes a word and gives nothing, as the recorder does. -/
abbrev port : Arity (Adjoin Empty) Empty := recording .empty

/-- The words `ws` are sent to the port. -/
@[expose] def hands : List Word → Comp (Rec port) Unit
  | [] => .done ()
  | x :: ws => .ask (.call (some none)) x fun _ => hands ws

theorem all_hands {ws} : (hands ws).All fun p _ =>
    Trace.exchanges (ar := recording port) p = ws.map (⟨some none, ·, (0 : BitVec 0)⟩) := by
  induction ws with
  | nil => exact .done rfl
  | cons _ _ ih =>
    exact .ask ⟨0⟩ fun r => ih.mono fun _ _ e => Subsingleton.elim (α := BitVec 0) 0 r ▸ congrArg (_ :: ·) e

theorem classical_hands {ws} : (hands ws).Classical := by
  induction ws with
  | nil => trivial
  | cons _ _ ih => exact fun _ => ih

/-- Given `input`, the classical guest `V` records `l` and hands over `ws`, within `N` steps and `S` words. -/
structure Hands (V : Prog (Adjoin (Adjoin Empty)) Empty) (input l ws : List Word) (N : ℕ) (S : ℕ∞) : Prop where
  classical : V.Classical
  text : V.length ≤ N
  runs : V.Runs (Rec port) 0 0 (Store.start [input.length] input).forget ((notes _ l).bind fun _ => hands ws)
    fun _ _ κ => κ.steps ≤ N ∧ κ.space ≤ S

/-- A classical computation is known by the exchanges of a path that shows records and then words for the port. -/
theorem eq_hands {α : Type} {t : Comp (Rec port) α} (classical : t.Classical) {p a} (path : t.Path p a)
    {l ws : List Word} (seen : Trace.exchanges (ar := recording port) p =
      l.map (⟨none, ·, (0 : BitVec 0)⟩) ++ ws.map (⟨some none, ·, (0 : BitVec 0)⟩)) :
    t = ((notes _ l).bind fun _ => hands ws).map fun _ => a := by
  induction t, classical, p, path using Classical.path_induction generalizing l ws with
  | done => cases l <;> cases ws <;> cases seen; rfl
  | call _ _ _ _ _ _ _ ih =>
    obtain _ | ⟨x, l⟩ := l
    · obtain _ | ⟨x, ws⟩ := ws
      · cases seen
      obtain ⟨⟨⟩, rest⟩ := List.cons.inj seen
      exact congrArg (ITree.ask _ _) (funext fun r => Subsingleton.elim (α := BitVec 0) 0 r ▸ ih (l := []) rest)
    · obtain ⟨⟨⟩, rest⟩ := List.cons.inj seen
      exact congrArg (ITree.ask _ _) (funext fun r => Subsingleton.elim (α := BitVec 0) 0 r ▸ ih rest)

/-- The words between the addresses in the registers 5 and 2 are moved to the address zero and counted; the other cells
below the second address and the registers are cleared. -/
@[expose] def lowerC : Code Empty Empty :=
  whileNot (.eq (.reg 5) (.reg 2)) (atom (.ld 1 (.reg 5)) ;; atom (.st (.reg 0) (.reg 1)) ;; atom (.aadd 5 (.reg 0)) ;;
    atom (.aadd 0 (.reg 0))) ;; atom (.acopy 1 (.reg 0)) ;; atom (.mov 1 (.lit 0)) ;;
  whileNot (.eq (.reg 0) (.reg 2)) (atom (.st (.reg 0) (.reg 1)) ;; atom (.aadd 0 (.reg 0))) ;;
  atom (.acopy 0 (.reg 3)) ;; atom (.acopy 2 (.reg 3)) ;; atom (.acopy 4 (.reg 3)) ;; atom (.acopy 5 (.reg 3)) ;;
  atom (.mov 0 (.lit 0))

theorem reaches_lowerC {s m a x n : ℕ} {y : Word} {μ : ℕ → Word} (room : s + m ≤ n) :
    lowerC.Reaches (inMemory (.Iio n) 0) (busy [1, y] [0, a, s + m, 0, x, s] μ fun _ => 0) fun D k =>
      D = busy [0, 0] [0, m, 0, 0, 0, 0] (fun v => if v < s + m then memOf (readWords μ s m) v else μ v) (fun _ => 0) ∧
        k ≤ 7 * (s + m + 2) := by
  let moved i v := if v < i then memOf (readWords μ s m) v else μ v
  have step i : writeAt (moved i) i [memOf (readWords μ s m) i] = moved (i + 1) := by
    funext v
    simp only [writeAt_single_ite, moved]
    grind
  refine .seq (.whileNot (fun i D k => ∃ y, D = busy [1, y] [i, a, s + m, 0, x, s + i] (moved i) (fun _ => 0) ∧ k = 6
      * i)
    m ⟨y, rfl, rfl⟩ ?_ ?_)
  · rintro i hi _ _ ⟨y, rfl, rfl⟩
    have word : moved i (s + i) = memOf (readWords μ s m) i := by simp [moved, memOf, readWords, hi]
    exact ⟨by simp; omega, .atom_seq trivial (.atom_seq (by simp; omega) (.atom_seq trivial (.atom trivial
      ⟨memOf (readWords μ s m) i, by simp [word, step, Nat.add_assoc], rfl⟩)))⟩
  rintro _ _ ⟨y, rfl, rfl⟩
  refine ⟨by simp, .atom_seq trivial (.atom_seq trivial (.seq (.whileNot (fun j D k =>
    D = busy [1, 0] [m + j, m, s + m, 0, x, s + m] (moved (m + j)) (fun _ => 0) ∧ k = 4 * j) s ⟨by simp, rfl⟩ ?_ ?_)))⟩
  · rintro j hj _ _ ⟨rfl, rfl⟩
    have zero : memOf (readWords μ s m) (m + j) = 0 := by simp [memOf, readWords]
    exact ⟨by simp; omega, .atom_seq (by simp; omega) (.atom trivial ⟨by simp [← zero, step, Nat.add_assoc], rfl⟩)⟩
  rintro _ _ ⟨rfl, rfl⟩
  have count := Prog.awt_le_self m
  exact ⟨by simp; omega, .atom_seq trivial (.atom_seq trivial (.atom_seq trivial (.atom_seq trivial (.atom trivial
    ⟨by simp [moved, Nat.add_comm], by simp; omega⟩))))⟩

/-- A record is repeated; a word for the port is put at the address in the register 2. -/
@[expose] def takeSite : Site (Adjoin Empty) Empty (Adjoin (Adjoin Empty)) Empty where
  wid _ := (.reg 4, .reg 3)
  emb := nofun
  h o := .code (o.elim (call none (.reg 1)) fun _ =>
    atom (.ld 1 (.reg 1)) ;; atom (.st (.reg 2) (.reg 1)) ;; atom (.aadd 2 (.reg 0)))
  hq := nofun
  frame := ⟨.reg 1, .reg 3, .lit 0, .reg 1⟩

/-- The guest `V` is run, and what it has handed over takes the place of the input. -/
@[expose] def takeC (V : Prog (Adjoin (Adjoin Empty)) Empty) : Code (Adjoin Empty) Empty :=
  (atom (.mov 0 (.lit 64)) ;; atom (.aset 4 (.reg 0)) ;; atom (.mov 0 (.lit 1)) ;; atom (.acopy 2 (.reg 1)) ;;
    atom (.aadd 2 (.reg 0)) ;; atom (.acopy 5 (.reg 2))) ;; takeSite.run V (.reg 3) ;; lowerC.lift

@[inherit_doc takeC]
abbrev taking (V : Prog (Adjoin (Adjoin Empty)) Empty) : Prog (Adjoin Empty) Empty := (takeC V).text

/-- At most `m` words are taken. -/
private def collecting (w m : ℕ) : Comp.Handler (Rec port) (Rec .empty) (List Word) where
  own := w
  call
    | none, x, s => (perform (Θ := Rec .empty) (.call none) x).map (·, s)
    | some none, x, s => if s.length < m then .done ((0 : BitVec 0), s ++ [x]) else abort
  qcall := nofun

private theorem simulate_collecting {w m : ℕ} (l ws s : List Word) (room : s.length + ws.length ≤ m) :
    simulate (collecting w m) 0 ((notes _ l).bind fun _ => hands ws) s = (notes _ l).map fun _ => ((), s ++ ws) := by
  induction l with
  | cons _ _ ih => exact (simulate_call ..).trans (congrArg (ITree.ask _ _) (funext fun _ => ih))
  | nil =>
    induction ws generalizing s with
    | nil => simp [notes, hands]
    | cons x ws ih =>
      have taken : (collecting w m).call (some none) x s = .done ((0 : BitVec 0), s ++ [x]) :=
        ite_eq_left (by simp at room; omega)
      refine (simulate_call ..).trans (taken ▸ ?_)
      simpa using! ih (s ++ [x]) (by simpa [Nat.add_assoc, Nat.add_comm 1] using room)

variable {V : Prog (Adjoin (Adjoin Empty)) Empty} {input l ws : List Word} {N : ℕ} {S : ℕ∞}

private theorem pool_takeC (V) : (takeC V).pool ⊆ ∅ := by
  simp [takeC, takeSite, lowerC, Option.forall, Code.pool, Atom.pool, AOp.pool, DOp.pool, Test.pool]

private theorem avoids_takeC {q n} (h : q → V.Classical) : (takeC V).Avoids q n := by
  refine ⟨avoids_of_hostFree rfl, ⟨(⟨rfl, h ·⟩), ?_, nofun⟩, avoids_lift.2 (avoids_of_hostFree rfl)⟩
  rintro (_ | _) <;> exact avoids_of_hostFree rfl

theorem classical_taking (h : V.Classical) : (taking V).Classical := Classical.emit (avoids_takeC fun _ => h) 0 rfl

instance : Withheld none (taking V) := .emit (avoids_takeC nofun) 0

theorem isHost_taking : IsHost taking := by
  have plain V : (takeC V).assemble = taking V := by
    rw [assemble, show (takeC V).pool = ∅ from rfl]
    rfl
  exact funext plain ▸ Sited.isHost (.seq .const (.seq (.run _) .const))

private theorem runs_takeC (h : Hands V input l ws N S) (w : ℕ) :
    (takeC V).Runs (Rec .empty) 0 (inMemory (.Iio (input.length + 1 + ws.length)) (S + (input.length + 9 : ℕ))) w
      (Store.start [input.length] input).forget (notes _ l) fun _ D k =>
        D = (Store.start [ws.length] ws).forget ∧ k ≤ 12 * (N + input.length + ws.length + 4) := by
  let held (s : List Word) (D : Store) := ∃ x y, D = busy [1, y]
    [0, input.length, input.length + 1 + s.length, 0, 64, input.length + 1] (memOf (input ++ x :: s)) fun _ => 0
  have asked x x' s : writeAt (memOf (input ++ x :: s)) input.length [x'] = memOf (input ++ x' :: s) := by
    funext v
    simp only [writeAt_single_ite, memOf]
    grind
  have number := And.intro (Prog.awt_le_self input.length) (Prog.awt_le_self (input.length + 1))
  have frame := Prog.wt_le_succ input.length
  have names : Prog.frameWords (Rec port).inW (Rec port).outW 0 input.length 0 = Prog.wt input.length + 6 := by
    simp only [Prog.frameWords, Fintype.sum_option, Finset.univ_eq_empty, Finset.sum_empty]
    change Prog.wt 0 + _ + Prog.wt 0 + (Prog.wt 64 + Prog.wt 0 + (Prog.wt 64 + Prog.wt 0 + 0)) = _
    rw [Prog.wt_eq_one (a := 64) (by decide), Prog.wt_eq_one (a := 0) (by decide)]
    omega
  rw [busy.forget_start _ _ 2 4, busy.forget_start [ws.length] _ 2 4]
  refine .seq_pure (.atom_seq trivial (.atom_seq trivial (.atom_seq trivial (.atom_seq trivial (.atom_seq trivial
    (.atom trivial (.seq_done ?_)))))))
  have taken := simulate_collecting (w := w) (m := ws.length) l ws [] (by simp)
  have meaning : (withQubits 0 (simulate (collecting w ws.length) 0 ((notes _ l).bind fun _ => hands ws) [])).map
      Prod.fst = notes _ l := by simp [withQubits, taken]
  refine meaning ▸ .map (.hostPriced (c := (4 * (Rec port).callSteps ·)) (I := held) (φ := 0)
    (N := inMemory (.Iio (input.length + 1 + ws.length)) 0) (v := 0) (ℓ := input.length) (n := 0) (lv := input.length)
    ⟨⟨by simp, by simp [takeSite], by simp [takeSite], rfl, by simp [takeSite]⟩, ?names⟩ rfl nofun
    (Prog.Runs.weigh_le (R := fun _ _ κ => κ.steps ≤ N ∧ κ.space ≤ S) ?guest fun _ => le_rfl).partly ⟨0, 0, ?first⟩
        ⟨le_rfl, zero_le⟩ ?space ?total ?call nofun ?back)
  case names => refine Callee.textArity_qsig ?_ ?_ <;> rintro (_ | _ | ⟨⟨⟩⟩) <;> simp [takeSite]
  case guest => simpa [Store.guest, readWords_memOf] using! h.runs
  case first =>
    have : memOf (input ++ [0#wordBits]) = memOf input := funext fun v => by simp only [memOf]; grind
    simp [this]
  case space =>
    rintro _ _ κ ⟨⟨-, space⟩, -⟩
    rw [Prog.hostCost_space, names, add_zero, Cost.zero_space]
    exact le_trans (by norm_cast; omega) (add_le_add_left space _)
  case total => exact taken ▸ all_map.2 all_notes.total
  case call =>
    rintro (_ | _ | ⟨⟨⟩⟩) x s _ ⟨x₀, y, rfl⟩
    · refine .code (fun i hi => by simp [words, wordBits] at hi ⊢; omega) (.map (.call_with (v := input.length)
        (by simp)
        (by simpa using readBits_writeAt ..) nofun fun r => ⟨Subsingleton.elim (α := BitVec 0) .., ⟨x, y, ?_⟩,
          show ((3 : ℕ) : ℤ) + 0 ≤ (8 : ℕ) + 0 by decide⟩))
      simp [toWords_single, asked]
    by_cases room : s.length < ws.length
    swap
    · exact .never (ite_eq_right room)
    refine .code (fun i hi => by simp [words, wordBits] at hi ⊢; omega) (.congr (.atom_seq trivial (.atom_seq
      (by simp; omega) (.atom trivial ⟨Subsingleton.elim (α := BitVec 0) .., ⟨x, x, ?_⟩,
        show ((4 : ℕ) : ℤ) + 0 ≤ (8 : ℕ) + 0 by decide⟩)))
      (ite_eq_left room).symm)
    have put : writeAt (memOf (input ++ x :: s)) (input.length + 1 + s.length) [x] =
        memOf (input ++ x :: (s ++ [x])) := by
      funext v
      simp only [writeAt_single_ite, memOf]
      grind
    simp [toWords_single, asked, put, ← Nat.add_assoc, memOf]
  case back =>
    rintro _ _ _ κ s _ m _ path ⟨⟨steps, -⟩, calls⟩ ⟨x, y, rfl⟩ time
    obtain ⟨_, -, ⟨⟩⟩ := path_map.1 (taken ▸ path)
    obtain ⟨_, k, run, rfl, short⟩ := reaches_lowerC (a := input.length) (x := 64) (y := y)
      (μ := memOf (input ++ x :: ws)) (le_refl (input.length + 1 + ws.length))
    rw [show readWords _ _ 0 = [] from rfl, busy.write, writeAt_nil, List.nil_append]
    refine run.runs (le_inMemory le_rfl zero_le) ?_
    refine ⟨congrArg (busy [0, 0] [0, ws.length, 0, 0, 0, 0] · _) (funext fun v => ?_), ?_⟩
    · simp only [memOf, readWords]
      grind
    · rw [Prog.hostCost_steps, names] at time
      simp at time ⊢
      omega

/-- Each word takes a step. -/
private theorem Hands.length_le (h : Hands V input l ws N S) : ws.length ≤ N := by
  obtain ⟨_, _, first⟩ := (all_notes (ar := port) (l := l)).exists_path
  obtain ⟨p, _, second⟩ := (all_hands (ws := ws)).exists_path
  obtain ⟨_, _, path, _, le, steps, -⟩ := h.runs.path (path_bind.2 ⟨_, _, _, first, second, rfl⟩)
  have events := Prog.Control.length_le_steps path
  have words : ws.length ≤ p.length := by
    rw [← List.length_map, ← all_hands.path second]
    exact List.length_filterMap_le ..
  have := le.1
  rw [List.length_append] at events
  omega

/-- The input is taken from the guest. -/
theorem Hands.prefaces (h : Hands V input l ws N S) : Prefaces (taking V) [input.length] input l [ws.length] ws
    (40 * (N + input.length + 5)) (S + (600 * (N + input.length + 4) : ℕ)) := by
  have few := h.length_le
  refine ⟨ends_text (Nat.succ_pos _), classical_taking h.classical, inferInstance, fun w => ?_⟩
  refine (Runs.text_start (next := fun _ => ([ws.length], ws)) (runs_takeC h w) (pool_takeC V) (by simp)
    (by simp) (by simp; omega)).mono fun _ _ _ ⟨store, time, space⟩ => ⟨store, ?_, space.trans ?_⟩
  · have size : (taking V).length = V.length + 28 := by
      rw [taking, Code.text, length_emit]
      simp [takeC, takeSite, lowerC, Code.length, Prog.length, Fintype.sum_option]
      omega
    have := Prog.wt_le_succ input.length
    have := h.text
    simp only [List.map, List.sum_cons, List.sum_nil]
    omega
  · have few : (takeC V).dests.card ≤ 7 := show (takeC .nil).dests.card ≤ 7 by decide
    rw [add_left_comm, ← Nat.cast_add]
    exact add_le_add_right (Nat.cast_le.2 (by nlinarith)) _

end QL.Machine
