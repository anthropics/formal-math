/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Opens
public import QL.Quantum.Ops.Streams
import QL.Close.Long.Hosted
import Crypto.Machine.Paths
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
public import QL.Close.Long.Raw
import QL.Run.Long.Rules.Cases
import Crypto.Machine.Sober
import QL.Machine.Text.Code
import QL.Machine.Runs.Halting

/-! # A deterministic program that is told numbers reads words and prints a long object

The words are framed so that they spell a tree; then a program with stacks runs on this tree. -/

public section

namespace QL.Long

open Crypto.Asm Machine Machine.Par Crypto.Asm.Code
open Crypto hiding Word
open Prog (Store awt)
open Tape (frameTree prefixCode_frameTree wrapped)

/-! ## The memory is framed -/

/-- The level `k` is computed, the first `k` words are framed, and `4 k + 1` becomes the first parameter. -/
private def frameCode (lv : Par) : Code Empty Empty :=
  codes [lv] 5 ;; atom (.acopy 1 (.reg 5)) ;; Tape.frameCode ;; atom (.acopy 1 (.reg 3))

/-- The steps of `frameCode`, its text aside. -/
private def frameTime (lv : Par) (T : ℕ) : ℕ := (lv.size + 10) * (200 * (T + 1) ^ 3)

private theorem reaches_frameCode {lv x ps input k} (h : Spans lv x ps input k) :
    Reaches ⊤ (frameCode lv) (.start ps input) fun D n => D.aregs 1 = 4 * k + 1 ∧
      D.mem = Prog.memOf (wordsOf (frameTree k input)) ∧ n ≤ frameTime lv (4 * k + x + 4) := by
  have values : Values (params ps) (4 * k + x + 4) [lv] [k] := .cons ⟨h.eval, h.below.mono (by omega)⟩ .nil
  refine .seq ((reaches_codes le_rfl (aregs_start ps input) values).use le_top ?_)
  rintro D n ⟨regs, steps⟩ same
  have level : D.aregs 5 = k := regs 0 (by simp)
  refine .atom_seq trivial (.seq ((Tape.reaches_frameCode (by simpa) (funext fun v => by exact same.mem v id)
    h.len).use le_top ?_))
  rintro E m ⟨framed, -, words, -, steps'⟩ -
  refine .atom trivial ⟨by simp [words], framed, ?_⟩
  have weights : awt k ≤ k ∧ awt (5 * k) ≤ 5 * k ∧ awt (4 * k + 1) ≤ 4 * k + 1 :=
    ⟨Prog.awt_le_self _, Prog.awt_le_self _, Prog.awt_le_self _⟩
  have linear : 4 * k + x + 4 + 1 ≤ (4 * k + x + 4 + 1) ^ 3 := Nat.le_self_pow (by omega) _
  simp only [List.map, List.sum_cons, List.sum_nil] at steps
  simp only [Atom.steps, Operand.eval_reg, level, words, frameTime]
  generalize (4 * k + x + 4 + 1) ^ 3 = cube at *
  nlinarith

/-! ## The registers are cleared -/

/-- The registers in `G` and the parameters are set to zero, but for the first parameter. -/
private def clearing (G : Finset (ℕ ⊕ ℕ)) : List Prog.Atom :=
  (insert 0 G.toLeft).sort.map (.const · 0) ++ ((G.toRight ∪ {0, 2, 3, 4}).erase 1).sort.map (.aset · 0)

/-- Each instruction takes one step. -/
private theorem steps_clearing (G : Finset (ℕ ⊕ ℕ)) (C : Store) :
    (execAtoms (clearing G) C).2 = (clearing G).length := by
  have unit : ∀ u ∈ clearing G, ∀ C, u.cost C = 1 :=
    List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun _ _ _ => rfl, List.forall_mem_map.2 fun _ _ _ => rfl⟩
  generalize clearing G = us at unit
  induction us generalizing C <;> simp_all [execAtoms, Nat.add_comm]

private theorem exec_consts (C : Store) (l : List ℕ) :
    (execAtoms (l.map (.const · 0)) C).1 = { C with regs := fun d => if d ∈ l then 0 else C.regs d } := by
  induction l generalizing C with
  | nil => simp [execAtoms]
  | cons d l ih =>
    rw [List.map_cons, execAtoms, ih]
    simp [Prog.Atom.act, writeAt_single_ite, funext_iff]
    grind

private theorem exec_asets {C : Store} (zero : C.regs 0 = 0) (l : List ℕ) :
    (execAtoms (l.map (.aset · 0)) C).1 = { C with aregs := fun a => if a ∈ l then 0 else C.aregs a } := by
  induction l generalizing C with
  | nil => simp [execAtoms]
  | cons a l ih =>
    rw [List.map_cons, execAtoms, ih (by exact zero)]
    simp [Prog.Atom.act, writeAt_single_ite, funext_iff, zero]
    grind

private theorem exec_clearing {G : Finset (ℕ ⊕ ℕ)} {ps : List ℕ} {input} {D : Store} (four : ps.length ≤ 4)
    (near : Asm.Near G .univ (.start ps input) ⊤ D) {ws} (mem : D.mem = Prog.memOf ws) :
    (execAtoms (clearing G) D).1.forget = (Store.start [D.aregs 1] ws).forget := by
  rw [clearing, execAtoms_append, exec_consts, exec_asets (by simp)]
  simp only [Store.forget, Store.mk.injEq, and_true]
  refine ⟨funext fun d => ?_, funext fun a => ?_, mem⟩
  · by_cases hd : .inl d ∈ G <;> simp [hd, near.regs, Store.start]
  · by_cases one : a = 1
    · simp [one, Store.start]
    · by_cases ha : .inr a ∈ G <;> simp [one, ha, near.aregs, Store.start]
      exact fun _ _ _ _ => writeAt_outside _ _ _ (by omega)

/-! ## The program -/

/-- Structured code in front of a given program. -/
private theorem behind_assemble (c : Code Empty Empty) (A : Prog Empty Empty) :
    c.assemble.toList.length = c.pool.length + c.size ∧
      A.behind c.assemble.toList = c.assembleWith c.pool (A.later c.assemble.toList.length) :=
  ⟨c.assemble.length_toList.trans c.size_assemble, (Prog.foldr_toList ..).trans (c.append_assemble _)⟩

/-- The input is framed, the registers are cleared, and `P` runs. -/
def onWords (lv : Par) (P : Prog Empty Empty) : Prog Empty Empty :=
  let c : Code Empty Empty := (frameCode lv).lift
  (P.behind ((clearing c.written).map .atom)).behind c.assemble.toList

private theorem classical_onWords (lv : Par) {P : Prog Empty Empty} (h : P.Classical) : (onWords lv P).Classical := by
  have atoms (l : List Prog.Atom) : Prog.Classical ((l.map .atom).foldr .cons .nil : Prog Empty Empty) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have frame : ((frameCode lv).lift : Code Empty Empty).Classical :=
    .mapNames _ _ ⟨Machine.avoids_codes .., Code.avoids_of_hostFree rfl⟩
  exact (h.behind _ (atoms _)).behind _ ((Prog.foldr_toList ..).trans (append_assemble ..) ▸ frame.assemble)

/-- The text and the steps that `onWords` adds, but for those that depend on the level. -/
private def frameConst (lv : Par) : ℕ :=
  let c : Code Empty Empty := (frameCode lv).lift
  c.overhead + 2 * (clearing c.written).length

private theorem length_onWords (lv : Par) (P : Prog Empty Empty) : (onWords lv P).length =
    ((frameCode lv).lift : Code Empty Empty).assemble.length +
      ((clearing ((frameCode lv).lift : Code Empty Empty).written).length + P.length) := by
  have atoms (l : List Prog.Atom) : ((l.map .atom).foldr .cons .nil : Prog Empty Empty).length = l.length := by
    induction l <;> simp [Prog.length, Nat.add_comm, *]
  rw [onWords, Prog.length_behind, Prog.length_behind _ P, (behind_assemble ..).2, ← atoms]
  rfl

section
variable {β : Type} [Enc β] {P : Prog Empty Empty} {ps : List ℕ} {input : List Crypto.Word} {y : β} {T N : ℕ}

private theorem prints_of_runs (plain : P.Classical) (h : P.Runs noOracle 0 0 (.start ps input) (.done ()) fun _ E κ =>
    Says (E.result N) y ∧ P.length + κ.steps ≤ T) (le : T + (ps.map Prog.wt).sum ≤ N) :
    HaltsWith .empty P ps N input ∧ Prints P ps input N y := by
  have run := h.rel_of_le (Q := fun _ E => Says (E.result N) y) (le_of_add_le_left le)
  have halts : HaltsWith .empty P ps N input := Tape.haltsWith_iff.2 ⟨plain, (run.all h.total).mono
    fun es _ ⟨_, ⟨_, steps⟩, _⟩ => by rw [Tape.weight_empty]; omega⟩
  rw [Prints, Prog.result_eq (F := nofun) nofun plain, Prog.timed_eq halts.timely, Prog.output]
  refine ⟨halts, plain, ?_⟩
  generalize P.tree _ 0 0 _ N = t at run ⊢
  cases run with | done ended => exact ended.1

private theorem Spans.prints {lv x k} {S : ℕ} (h : Spans lv x ps input k)
    (run : DeterministicTime P (frameTree k input) T (space := S) (· = y)) (short : bitSize y < N)
    (le : frameConst lv + frameTime lv (4 * k + x + 4) + 4 * (k + x + 1) + T ≤ N) :
    HaltsWith .empty (onWords lv P) ps N input ∧ Prints (onWords lv P) ps input N y := by
  refine prints_of_runs (classical_onWords lv run.1) (T := N - 4 * (k + x + 1)) ?_
    (by have := h.informed.words_le; omega)
  obtain ⟨D, n, framing, param, mem, time⟩ := reaches_frameCode h
  have framed : (frameCode lv).lift.Runs noOracle 0 ⊤ 0 (.start ps input) (.done ()) fun _ E m => E = D ∧ m = n :=
    framing.runs le_rfl ⟨rfl, rfl⟩
  rw [frameConst, Code.overhead_eq] at le
  rw [length_onWords, onWords]
  generalize ((frameCode lv).lift : Code Empty Empty) = c at framed le ⊢
  rw [(behind_assemble ..).2]
  refine Runs.assembleWith (k := fun _ => .done ()) ((decode_start h.four input).symm ▸ framed) ?_
  rintro _ _ E δ ⟨rfl, rfl⟩ near steps
  rw [← (behind_assemble ..).2, ← (behind_assemble _ .nil).1]
  let spent := c.assemble.length + ((clearing c.written).length + P.length) + δ.steps
  let R (_ : Unit) (F : Store) (m : ℕ) : Prop := Says (F.result N) y ∧ spent + m ≤ N - 4 * (k + x + 1)
  have mono a F m m' (le : m ≤ m') (h : R a F m') : R a F m := ⟨h.1, by have := h.2; omega⟩
  refine (Prog.Runs.behind _ (R := R) rfl ?_ mono).mono fun _ _ _ h => ⟨h.1, (add_assoc ..).ge.trans h.2⟩
  refine .block (R := fun a F => R a F.forget) (Prog.toList_behind .. ▸ List.prefix_append ..) ?_
  have cleared := exec_clearing h.four near mem
  rw [show E.aregs 1 = _ from param, ← Tape.length_wordsOf_frameTree (l := input)] at cleared
  rw [steps_clearing, zero_add, ← List.length_map (f := Instr.atom)]
  refine Prog.Runs.behind _ (C := .forget _) (R := fun a F m => R a F (_ + m)) cleared
    (run.runs_guest.mono fun _ _ _ ended => ⟨ended.1.says short, ?_⟩)
    fun a F m m' le => mono a F _ _ (Nat.add_le_add_left le _)
  simp only [spent, List.length_map]
  omega

end

/-! ## The closing -/

/-- What determines the program: the expression for the level and the program with stacks. -/
structure Printer : Type where
  level : Par
  source : Tape.Source

/-- The program of the trusted machine. -/
@[expose] def Printer.prog (W : Printer) : Prog Empty Empty := onWords W.level W.source.det

private theorem pbd_frameTree {ι : Type} {k : ι → ℕ} {input : ι → List Crypto.Word} {sz : ι → ℕ}
    (hk : PBd (Tape.bare sz) k) : PBd (Tape.bare sz) fun i => leafCount (frameTree (k i) (input i)) := by
  refine (((PBd.const 128).mul hk).add (.const 1)).of_le fun i => ?_
  have len := (frameTree (k i) (input i)).length_prefixCode
  simp only [prefixCode_frameTree, wrapped, List.length_append, List.length_replicate, List.length_map,
    length_inputBits] at len
  change (frameTree ..).size ≤ 128 * k i + 1
  omega

/-- The level and the words are read off the tree. -/
private theorem shown_le_top {ι : Type} {k : ι → ℕ} {input : ι → List Crypto.Word} {sz : ι → ℕ}
    (hk : PBd (Tape.bare sz) k) : (Tape.shown (fun i => frameTree (k i) (input i)) sz).Le (Machine.top k input) id := by
  let Γ := Tape.shown (fun i => frameTree (k i) (input i)) sz
  have tree : Poly Γ fun i => frameTree (k i) (input i) :=
    ⟨.inp, (pbd_frameTree hk).via (fun i => i) .sz⟩
  have string : Poly Γ fun i => wrapped (64 * k i) (inputBits (k i) (input i)) :=
    tree.val_prefixCode.congr fun _ => prefixCode_frameTree
  have level : PolyU Γ k := (string.un_length.un_div (.const 256)).congr fun i => by simp [wrapped]; omega
  have width : PolyU Γ fun i => 64 * k i := (Poly.un_const 64).un_mul level
  have words : Poly Γ fun i => inputBits (k i) (input i) :=
    (Poly.list_take_un width (Poly.list_drop_un width string)).congr fun i => by simp [wrapped]
  exact .of_sz (PolyT.congr (level.mk words) fun _ => congrArg (_ ⫶ ·) (enc_bits _)).1 level.bd

/-- One deterministic classical program prints an object that is computed on stacks in time `(N + 1) poly`. -/
theorem Opens.prints {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word} (o : Opens Γ ps input)
    {β : Γ.ι → Type} [∀ i, Enc (β i)] {y : ∀ i, β i} {N : Γ.ι → ℕ} {S : Γ.ι → ℝ}
    (h : Lng Γ (fun _ => []) N (fun _ => ⊤) y) (size : Gauge Γ (fun i => N i + 1) S) :
    ∃ᵈ (W : Printer) (C : ℕ), ∀ C' ≥ C, ∀ i, ∃ T : ℕ, T ≤ S i * Γ.sz i ^ C' ∧
      HaltsWith .empty W.prog (ps i) T (input i) ∧ Prints W.prog (ps i) (input i) T (y i) := by
  obtain ⟨lv, x, k, hk, up, -, spans⟩ := o.found
  have level : PBd (Tape.bare Γ.sz) k := hk.via (Γ := Tape.bare Γ.sz) (fun i => i) .sz
  have given : (Tape.shown (fun i => frameTree (k i) (input i)) Γ.sz).Le Γ id :=
    .of_sz (up.inp.le (shown_le_top level)) .sz
  obtain ⟨s, c, run⟩ := ((h.le given).of_shown (pbd_frameTree level)).exists_dtime
  obtain ⟨K, hK, short⟩ := h.size.exists_nat
  let L i := bitSize (frameTree (k i) (input i))
  have hL : PBd Γ L := ((PBd.const 2).mul ((pbd_frameTree level).via (Γ := Γ) (fun i => i) .sz)).of_le
    fun i => Nat.le_of_succ_le (length_bitsOf _).le
  let r i := (L i + 2) * roundsAt c (Γ.sz i)
  have hr : PBd Γ r := (hL.add (.const 2)).mul (PBd.sz.roundsAt c)
  let p i := frameConst lv + frameTime lv (4 * k i + x + 4) + 4 * (k i + x + 1) + r i + 2 * K i
  have hp : PBd Γ p := by poly [frameTime]
  obtain ⟨C, hC⟩ := o.exists_mul_le size hp
  have time i : (N i + L i + 2) * roundsAt c (Γ.sz i) ≤ (N i + 1) * r i :=
    (Nat.mul_le_mul_right _ (by nlinarith)).trans_eq (mul_assoc ..)
  refine ⟨⟨lv, s⟩, C, fun C' le i => ⟨(N i + 1) * p i, by exact_mod_cast hC C' le i,
    (spans i).prints ((run i _ (min_le_right ..)).mono (Nat.cast_le.2 (time i)) le_rfl fun _ => id) ?_ ?_⟩⟩
  · have len : bitSize (y i) + 1 = 2 * leafCount (y i) := length_bitsOf _
    calc bitSize (y i) < 2 * (K i * (N i + 1)) := by have := short i; omega
      _ = (N i + 1) * (2 * K i) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_left ..)
  · simp only [p, mul_add (N i + 1)]
    have once (a) : a ≤ (N i + 1) * a := Nat.le_mul_of_pos_left a (N i).succ_pos
    exact le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (once _) (once _)) (once _)) _)

end QL.Long

namespace QL

/-- A fixed program is run on a value that has been computed. -/
private theorem Poly.run {Γ : Ctx} {c : BinaryTree} {x y : Γ.ι → BinaryTree} {t : Γ.ι → ℕ} (hx : Poly Γ x)
    (ht : PBd Γ t) (h : ∀ i, Eval c (x i) (y i) (t i) ∧ (y i).size ≤ t i + 1) : Poly Γ y :=
  have ⟨c₀, _, ht₀, read⟩ := hx.computes
  ⟨⟨.comp c₀ c, _, (ht₀.add ht).add (.const 1), fun i => (read i).comp (h i).1⟩,
    (ht.add (.const 1)).of_le fun i => (h i).2⟩

/-- A streamed list is computed on stacks, in time linear in its length. -/
theorem Streams.lng {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {l : ∀ i, List (α i)} {V : Γ.ι → List BinaryTree}
    {T : Γ.ι → ℕ} {M : Γ.ι → ℕ∞} (h : Streams Γ l) (short : PBd Γ fun i => (Γ.inp i).size)
    (hT : Fit Γ (fun i => T i) fun i => (l i).length) (hM : Fit Γ M fun i => (l i).length) : Lng Γ V T M l := by
  obtain ⟨k, hk, members⟩ := h.small
  obtain ⟨c, t, ht, emits⟩ := h.emits
  choose m start step last using fun i => (emits i).exists_memories
  simp only [List.length_map, List.getElem_map] at step last
  let round i j : (BinaryTree × List (α i) × Alg.Orders) ⊕ Unit :=
    if h : j < (l i).length then .inl (m i (j + 1), [(l i)[j]], false, false, false) else .inr ()
  let reply i j : BinaryTree := if h : j < (l i).length then enc (l i)[j] ⫶ m i (j + 1) else .nil
  have runs i j (le : j ≤ (l i).length) : Eval c (m i j) (reply i j) (t i) ∧ (reply i j).size ≤ t i + 1 := by
    simp only [reply]
    split_ifs with lt
    · exact (step i j lt).imp_right le_add_right
    · exact ⟨le.antisymm (not_lt.1 lt) ▸ last i, Nat.le_add_left ..⟩
  let Δ := Γ.hid (fun _ => ℕ) fun i j => j ≤ (l i).length
  have memory : PBd Δ fun p => leafCount (m p.1 p.2.1.val) := by
    refine ((ht.add short).add (.const 1)).weaken.of_le ?_
    rintro ⟨i, ⟨_ | j⟩, le⟩
    · exact (congrArg BinaryTree.size (start i)).trans_le (by simp; omega)
    · exact le_add_right (le_add_right ((Nat.le_add_left ..).trans (step i j le).2))
  have asked : Poly (Δ.ext _ fun p x => x = m p.1 p.2.1.val) fun q => reply q.1.1 q.1.2.1.val :=
    Poly.var.run ht.weaken⁺ fun q => q.2.2 ▸ runs _ _ q.1.2.2
  have body : Poly (Δ.ext _ fun p x => x = m p.1 p.2.1.val) fun q => round q.1.1 q.1.2.1.val := by
    refine (asked.val_eq_nil.ite' (Poly.const ()).inr
      (asked.val_tl.mk ((asked.val_hd.cons .nil).mk (.const (false, false, false)))).inl).of_enc fun q => ?_
    simp only [reply, round]
    split_ifs <;> first | rfl | contradiction
  have first : Poly Γ fun i => m i 0 :=
    ((Poly.const BinaryTree.nil).val_cons ⟨.inp, short⟩).congr fun i => (start i).symm
  refine (Lng.scan (r := fun i => (l i, ())) (g := fun _ => 0)
    (fun i j => (([] : List Unit), ([] : List Unit), m i j, (l i).take j)) round (fun _ j _ => j + 1)
    (fun i j => j ≤ (l i).length) (fun _ _ => 0) (fun i j => (l i).length - j) .nil .nil (.small first)
    (fun _ => ⟨zero_le, rfl⟩) (fun i j z _ e => ?_) (fun i j y _ e => ?_)
    ((Lng.var (.of_bd memory) (.of_bd memory)).app (f := fun (p : Δ.ι) _ => round p.1 p.2.1.val) memory body).tail.tail
    hT (.of_fit (hM.mul_right hk).succ fun i _ ⟨j, _, e⟩ =>
      e ▸ (leafCount_le_of_sublist (List.take_sublist ..)).trans (leafCount_le_mul (members i)))).fst
  all_goals simp only [round] at e; split_ifs at e with lt; cases e
  exacts [⟨lt, by omega, by simp⟩, ⟨by rw [List.take_of_length_le (not_lt.1 lt)], zero_le⟩]

end QL
