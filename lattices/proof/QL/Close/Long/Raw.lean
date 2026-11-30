/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Long.Hosted
import Crypto.Machine.Footprint
import Crypto.Machine.Paths
import QL.Run.Long.Rules.Shared
public import QL.Close.Long.Basic
import QL.Run.Long.Library.Rulers
import QL.Run.Long.Library.Lists.Tables
import QL.Data.Basic.Prefix

/-! # A tape program on raw words

Any string, between ones before it and its complement and zeros after it, is the code of a tree. So a program that
reads and writes trees can be given any words, and can return any words. -/

public section

namespace QL

open QL.BinaryTree Crypto Crypto.Asm Asm.Code Crypto.Comp Machine Tape
open Prog (Store awt wt awt_le_awt)

/-! ## A string inside the code of a tree -/

/-- `k` ones, the string, its complement and `k + 1` zeros. -/
@[expose] def Tape.wrapped (k : ℕ) (d : List Bool) : List Bool :=
  .replicate k true ++ ((d ++ d.map not) ++ .replicate (k + 1) false)

/-- The string consists of the codes of `n` trees. -/
private def Forest (n : ℕ) (l : List Bool) : Prop := ∃ ts : List BinaryTree, ts.length = n ∧ l = ts.flatMap prefixCode

/-- A zero is one more tree, and a one joins the first two trees. -/
private theorem Forest.prepend {n : ℕ} {l : List Bool} (h : Forest n l) (d : List Bool) (few : d.count true < n) :
    ∃ m, m + d.count true = n + d.count false ∧ Forest m (d ++ l) := by
  induction d with
  | nil => exact ⟨n, rfl, h⟩
  | cons b d ih =>
    obtain ⟨m, count, ts, rfl, code⟩ := ih ((List.count_le_count_cons ..).trans_lt few)
    cases b
    · exact ⟨ts.length + 1, by simp; omega, nil :: ts, rfl, congrArg (false :: ·) code⟩
    · obtain _ | ⟨x, _ | ⟨y, ts⟩⟩ := ts <;> simp at count few
      any_goals omega
      exact ⟨ts.length + 1, by simp; omega, (x ⫶ y) :: ts, rfl, by simp [code, prefixCode]⟩

theorem Tape.prefixCode_parse_wrapped {k : ℕ} {d : List Bool} (h : d.length ≤ k) :
    (parse (wrapped k d)).prefixCode = wrapped k d := by
  have zeros : Forest (k + 1) (.replicate (k + 1) false) :=
    ⟨.replicate (k + 1) nil, by simp, by simp [List.flatMap_replicate, prefixCode]⟩
  have flip (b : Bool) : (d ++ d.map not).count b = d.length := by
    induction d with
    | nil => rfl
    | cons a d ih => cases a <;> cases b <;> simp at ih h ⊢ <;> omega
  obtain ⟨m, count, middle⟩ := zeros.prepend (d ++ d.map not) (by rw [flip]; omega)
  obtain rfl : m = k + 1 := by simpa only [flip, Nat.add_right_cancel_iff] using count
  obtain ⟨m, count, ts, rfl, code⟩ := middle.prepend (.replicate k true) (by simp)
  obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 (show ts.length = 1 by simp [List.count_replicate] at count; omega)
  rw [wrapped, code, List.flatMap_singleton, parse_prefixCode]

private theorem length_wrapped (k : ℕ) (d : List Bool) : (wrapped k d).length = 2 * (k + d.length) + 1 := by
  simp [wrapped]
  omega

/-! ## The frame -/

/-- The words of the input, each changed by `f · c`, are written from the address in register 6 on. -/
@[expose] def Tape.passCode (f : Op) (c : Word) : Code Empty Empty :=
  atom (.acopy 5 (.lit 0)) ;; moveWords (atom (.op f 0 (.reg 0) (.lit c))) 0 5 6 1

/-- In the place of the `L` words of the input: ones, the words, their complements, zeros. The registers 2, 3 and 4 get
`2 L + 1`, `4 L + 1` and `5 L + 2`. -/
@[expose] def Tape.frameCode : Code Empty Empty :=
  atom (.acopy 6 (.reg 1)) ;; passCode .xor 0 ;; atom (.acopy 2 (.reg 6)) ;; atom (.aadd 2 (.lit 1)) ;;
    passCode .xor (.allOnes _) ;; passCode .and 0 ;; atom (.acopy 3 (.reg 6)) ;; atom (.aadd 3 (.lit 1)) ;;
    passCode .and 0 ;; atom (.acopy 4 (.reg 6)) ;; atom (.aadd 4 (.lit 2)) ;;
    atom (.acopy 6 (.lit 0)) ;; passCode .or (.allOnes _)

/-- The frame is written, `A` is run on it, and its first `L + 1` words are skipped. -/
@[expose] def Tape.rawCode (A : Prog Empty Empty) : Code Empty Empty :=
  frameCode.lift ;; callClosed A ⟨.reg 3, .reg 2, .lit 0, .reg 3⟩ (.lit 0) ;; atom (.acopy 0 (.reg 4))

/-- The program that is told `L`, reads `L` words as bits, and returns bits. -/
@[expose] def Tape.Source.raw (s : Tape.Source) : Prog Empty Empty := (rawCode s.det).assemble

variable {L U : ℕ} {C : Store} {l : List Word}

private theorem reaches_pass (f : Op) (c : Word) {d : ℕ} (count : C.aregs 1 = L) (next : C.aregs 6 = d)
    (apart : d = 0 ∨ L ≤ d) : Reaches ⟨Asm.cells {0} {5, 6} (.Ico d (d + L)), 0⟩ (passCode f c) C fun D k =>
      D.aregs 6 = d + L ∧ D.mem = writeAt C.mem d ((readWords C.mem 0 L).map (f.eval · c)) ∧ k ≤ 7 * L + 2 :=
  .atom_seq (by simp) ((reaches_mapWords (s := 0) (by simp) (by simpa) (by simpa) (by omega)).mono
    fun _ _ h => ⟨h.1, h.2.1, by have := h.2.2; simp; omega⟩)

/-- The tree that is spelled by the frame around `L` words. -/
@[expose] def Tape.frameTree (L : ℕ) (l : List Word) : BinaryTree := parse (wrapped (64 * L) (inputBits L l))

theorem Tape.prefixCode_frameTree : (frameTree L l).prefixCode = wrapped (64 * L) (inputBits L l) :=
  prefixCode_parse_wrapped (by simp)

private theorem wordsOf_frameTree : let ws := readWords (Prog.memOf l) 0 L
    wordsOf (frameTree L l) = .replicate L (.allOnes _) ++ ((ws ++ ws.map (~~~·)) ++ .replicate (L + 1) 0) := by
  have flipBits {n : ℕ} (w : BitVec n) : bitList (~~~w) = (bitList w).map not := by
    simp [bitList, List.map_ofFn, Function.comp_def]
  have flip (ws : List Word) : unpack (ws.map (~~~·)) = (unpack ws).map not := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.map_cons, unpack_cons, unpack_cons, ih, flipBits, List.map_append]
  rw [wordsOf_eq, enc_val, prefixCode_frameTree, inputBits_eq]
  refine pack_eq (k := 63) ?_ (by decide)
  rw [unpack_append, unpack_append, unpack_append, flip, show (0 : Word) = .fill 64 false from rfl,
    show (.allOnes _ : Word) = .fill 64 true from rfl, unpack_replicate, unpack_replicate]
  simp only [wrapped, List.append_assoc, ← List.replicate_add, Nat.mul_succ]

theorem Tape.length_wordsOf_frameTree : (wordsOf (frameTree L l)).length = 4 * L + 1 := by
  simp [wordsOf_frameTree]
  omega

/-- What the five passes write. -/
private theorem written_frame {μ : ℕ → Word} {u u' : List Word} {one : Word} (len : u.length = L)
    (len' : u'.length = L) (zero : ∀ v, L ≤ v → μ v = 0) :
    writeAt (writeAt (writeAt (writeAt (writeAt μ L u) (L + L) u') (L + L + L) (.replicate L 0)) (L + L + L + L)
      (.replicate L 0)) 0 (.replicate L one) =
        Prog.memOf (.replicate L one ++ ((u ++ u') ++ .replicate (L + 1) 0)) := by
  have join {f : ℕ → Word} {d e : ℕ} {a b : List Word} (next : e = d + a.length) :
      writeAt (writeAt f d a) e b = writeAt f d (a ++ b) := next ▸ writeAt_append ..
  have blocks {a b : List Word} (size : a.length = L) : writeAt (writeAt μ L b) 0 a = Prog.memOf (a ++ b) := by
    rw [← writeAt_comm _ _ (by omega), join (by omega)]
    funext v
    obtain inside | outside := lt_or_ge v (a ++ b).length
    · simp [writeAt_apply, Prog.memOf, inside, -List.length_append]
    · rw [writeAt_outside _ _ _ (by omega), Prog.memOf, List.getD_eq_default _ _ outside]
      exact zero v (size.ge.trans ((List.prefix_append ..).length_le.trans outside))
  have padded (a : List Word) (k : ℕ) : Prog.memOf (a ++ .replicate k 0) = Prog.memOf a := funext fun v => by
    obtain inside | outside := lt_or_ge v a.length
    · exact List.getD_append _ _ _ _ inside
    · simp [Prog.memOf, List.getElem?_append_right outside, outside]
  rw [join (f := μ) (by rw [len]), join (f := μ) (by simp [len, len', Nat.add_assoc]),
    join (f := μ) (by simp [len, len', Nat.add_assoc]), blocks List.length_replicate]
  simp only [← List.append_assoc, padded]

theorem Tape.reaches_frameCode (count : C.aregs 1 = L) (mem : C.mem = Prog.memOf l) (short : l.length ≤ L) :
    Reaches (inMemory (.Iio (5 * L)) 0) frameCode C fun D k => D.mem = Prog.memOf (wordsOf (frameTree L l)) ∧
      D.aregs 2 = 2 * L + 1 ∧ D.aregs 3 = 4 * L + 1 ∧ D.aregs 4 = 5 * L + 2 ∧ k ≤ 35 * L + 18 + 4 * awt (5 * L) := by
  have inside {d} (h : d + L ≤ 5 * L := by omega) :
      (⟨Asm.cells {0} {5, 6} (.Ico d (d + L)), 0⟩ : WriteSet) ≤ inMemory (.Iio (5 * L)) 0 :=
    le_inMemory (fun _ hv => hv.2.trans_le h) le_rfl
  have input {μ d} {u : List Word} (far : L ≤ d := by omega) : readWords (writeAt μ d u) 0 L = readWords μ 0 L :=
    List.map_congr_left fun i hi => writeAt_outside _ _ _ (.inl (by have := List.mem_range.1 hi; omega))
  refine .atom_seq trivial (.seq ((reaches_pass (L := L) (d := L) _ _ (by simpa) (by simpa) (by omega)).use inside ?_))
  rintro D₁ k₁ ⟨at₁, mem₁, t₁⟩ off₁
  have count₁ : D₁.aregs 1 = L := (off₁.aregs 1 (by simp)).trans (by simpa)
  refine .atom_seq trivial (.atom_seq trivial (.seq ((reaches_pass (L := L) (d := L + L) _ _ (by simpa) (by simpa)
    (by omega)).use inside ?_)))
  rintro D₂ k₂ ⟨at₂, mem₂, t₂⟩ off₂
  have count₂ : D₂.aregs 1 = L := (off₂.aregs 1 (by simp)).trans (by simpa)
  refine .seq ((reaches_pass _ _ count₂ at₂ (by omega)).use inside ?_)
  rintro D₃ k₃ ⟨at₃, mem₃, t₃⟩ off₃
  have count₃ : D₃.aregs 1 = L := (off₃.aregs 1 (by simp)).trans count₂
  refine .atom_seq trivial (.atom_seq trivial (.seq ((reaches_pass (L := L) (d := L + L + L + L) _ _ (by simpa)
    (by simpa) (by omega)).use inside ?_)))
  rintro D₄ k₄ ⟨at₄, mem₄, t₄⟩ off₄
  have count₄ : D₄.aregs 1 = L := (off₄.aregs 1 (by simp)).trans (by simpa)
  refine .atom_seq trivial (.atom_seq trivial (.atom_seq trivial ((reaches_pass (L := L) (d := 0) _ _ (by simpa)
    (by simp) (by omega)).use inside ?_)))
  rintro D₅ k₅ ⟨-, mem₅, t₅⟩ off₅
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have zero (v) (far : L ≤ v) : Prog.memOf l v = 0 := List.getD_eq_default _ _ (short.trans far)
    simp (disch := omega) only [Atom.act, Store.setAddr_mem, mem₅, mem₄, mem₃, mem₂, mem₁, mem, input,
      wordsOf_frameTree]
    simpa [Op.eval, List.map_const'] using written_frame (length_readWords ..) (by simp) zero
  · simp [off₅.aregs 2, off₄.aregs 2, off₃.aregs 2, off₂.aregs 2, at₁, two_mul]
  · simp [off₅.aregs 3, off₄.aregs 3, at₃]
    omega
  · simp [off₅.aregs 4, at₄]
    omega
  · have := awt_le_awt L (5 * L)
    have := awt_le_awt (L + L) (5 * L)
    have := awt_le_awt (L + L + L + L) (5 * L)
    have := awt_le_awt (L + L + L + L + L) (5 * L)
    simp [count, at₁, at₃, at₄]
    omega

/-! ## The run -/

/-- A deterministic program as a guest; its last store shows the output. -/
theorem DeterministicTime.runs_guest {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α} {y : β} {T S : ℕ}
    (h : DeterministicTime P x T (space := S) (· = y)) :
    P.Runs noOracle 0 0 (Store.start [(wordsOf x).length] (wordsOf x)).forget (.done ())
      fun _ D κ => Shows D.mem (D.aregs 0) (true :: bitsOf y) ∧ P.length + κ.steps ≤ T ∧
        P.length + κ.space ≤ S + (wordsOf x).length := by
  obtain ⟨f, D, κ, _, ends, time, space, rfl, spelt⟩ := h.exists_end
  have run := Prog.runs_guest (ends ▸ .done trivial : (treeOn noOracle P x f).Total)
  rw [show P.tree _ _ _ _ f = _ from ends] at run
  refine Prog.Runs.map (f := fun _ => ()) (run.of_path ?_)
  rintro _ _ _ κ p ⟨rfl, steps, cells⟩
  cases p
  dsimp only at steps cells
  norm_cast at time space
  exact ⟨κ, le_rfl, (shows_of_says spelt :), by omega, by omega⟩

/-- The length of the code around the program, and the number of its registers. -/
@[expose, irreducible] def Tape.rawSize : ℕ := (rawCode .nil).overhead + (rawCode .nil).written.card

private theorem add_wt_le (L U : ℕ) : L + wt U ≤ (L + 1) * wt U := by
  rw [Nat.add_mul, one_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Prog.one_le_wt U)) _

/-- The structured code: the input is framed, the program is run on it, and the result is pointed at. -/
private theorem runs_rawCode {A : Prog Empty Empty} {u : List Bool} {T S : ℕ}
    (hA : A.Runs noOracle 0 0 (Store.start [4 * L + 1] (wordsOf (frameTree L l))).forget (.done ()) fun _ D κ =>
      Shows D.mem (D.aregs 0) u ∧ A.length + κ.steps ≤ T ∧ A.length + κ.space ≤ S)
    (short : l.length ≤ L) (long : 64 * (2 * L + 1) ≤ u.length) (hU : U = 7 * L + 2) :
    (rawCode A).Runs noOracle nofun (inMemory (.Iio U) (S + 11 * (L + 1) : ℕ)) 0 (Store.start [L] l).forget
      (.done ()) fun _ E j => (∀ m ≤ 64 * L, E.result m = Common.word m (u.drop (64 * (L + 1)))) ∧
        A.length ≤ S ∧ j + A.length ≤ 2 * T + 70 * ((L + 1) * wt U) := by
  have unit := add_wt_le L U
  have one := Prog.wt_eq U
  obtain ⟨D, k, framed, mem, two, three, four, steps⟩ :=
    reaches_frameCode (C := (Store.start [L] l).forget) (by simp [Store.start]) rfl short
  have read : readWords D.mem 0 (4 * L + 1) = wordsOf (frameTree L l) := by
    rw [mem, ← length_wordsOf_frameTree (l := l), readWords_memOf]
  have entry : Frame.Reads ⟨.reg 3, .reg 2, .lit 0, .reg 3⟩ (.lit 0) D 0 (4 * L + 1) (2 * L + 1) 0 (4 * L + 1) :=
    ⟨rfl, three, two, rfl, three⟩
  refine .seq_pure (framed.runs (le_inMemory (Set.Iio_subset_Iio (by omega)) zero_le) (.seq_pure ((runs_closed_le
    (M := inMemory (.Iio U) _) (T := U) entry (by rwa [Store.guest, read]) (by omega) (fun i hi => show _ < U by omega)
    ?_).mono ?_)))
  · exact fun _ _ _ ⟨_, _, space⟩ => Nat.cast_le.2 (by have := Prog.awt_le_div U; omega)
  rintro _ _ _ ⟨G, κ, ⟨shows, time, space⟩, rfl, cost⟩
  refine .atom trivial ⟨fun m hm => BitVec.eq_of_getLsbD_eq fun j hj => ?_, le_self_add.trans space, ?_⟩
  · have bit := shows.drop (L + 1) j (by rw [List.length_drop]; omega)
    simp only [Store.result, Atom.act, Store.setAddr_aregs, Function.update_self, Operand.eval_reg, Store.write, four,
      Store.setAddr_mem, getLsbD_readBits _ _ _ _ hj]
    rw [writeAt_apply, dite_eq_left (by simp; omega)]
    rw [show (Common.word m _).getLsbD j = _ from getLsbD_word ..]
    simpa [readWords, hj, ← add_assoc, show 5 * L + 2 + j / 64 - (4 * L + 1) = L + 1 + j / 64 by omega] using bit
  · have := And.intro (awt_le_awt (5 * L) U) (awt_le_awt (5 * L + 2) U)
    simp [Store.write, four]
    omega

private theorem runs_raw {A : Prog Empty Empty} {u : List Bool} {T S N : ℕ}
    (hA : A.Runs noOracle 0 0 (Store.start [4 * L + 1] (wordsOf (frameTree L l))).forget (.done ()) fun _ D κ =>
      Shows D.mem (D.aregs 0) u ∧ A.length + κ.steps ≤ T ∧ A.length + κ.space ≤ S)
    (short : l.length ≤ L) (long : 64 * (2 * L + 1) ≤ u.length) (hU : U = 7 * L + 2)
    (hN : N = 2 * T + rawSize + 90 * ((L + 1) * wt U)) :
    (rawCode A).assemble.Runs noOracle 0 0 (Store.start [L] l).forget (.done ()) fun _ D κ =>
      (∀ m ≤ 64 * L, D.result m = Common.word m (u.drop (64 * (L + 1)))) ∧
        (rawCode A).assemble.length + κ.steps ≤ N ∧
        (rawCode A).assemble.length + κ.space ≤ 2 * S + (9 * rawSize + 21) * (L + 1 + wt N) := by
  have run := runs_rawCode hA short long hU
  have unit := add_wt_le L U
  have one := Prog.wt_eq U
  have text : (rawCode A).overhead ≤ A.length + rawSize ∧ (rawCode A).written.card ≤ rawSize := by
    unfold rawSize
    refine ⟨le_add_right (le_of_eq ?_) |>.trans_eq (Nat.add_assoc ..), le_add_left (le_of_eq rfl)⟩
    simp only [overhead, rawCode, length, pool, Prog.length]
    omega
  have parts := (rawCode A).overhead_eq
  refine ((decode_forget_start (ps := [L]) (by simp) l).symm ▸ run).assemble_free.mono ?_
  rintro _ E κ ⟨j, ⟨result, length, time⟩, steps, -, space⟩
  refine ⟨result, by omega, ?_⟩
  have bound := space U (.range U) (Prog.aregs_start_le (M := U) (by simp; omega) l) (Finset.coe_range U).ge
  have address : wt (U + 2 ^ 64 * ((rawCode A).pool.length + j)) ≤ U + (wt N + 1) :=
    (Prog.wt_add_le U _).trans
      (Nat.add_le_add_left ((Prog.wt_mul_le _).trans (Nat.succ_le_succ (Prog.wt_mono (by omega)))) _)
  have addresses := Nat.mul_le_mul (Finset.card_toRight_le.trans text.2)
    (show wt _ ≤ 7 * (L + 1 + wt N) from address.trans (by omega))
  have input : (Store.start [L] l).forget.fp ≤ l.length + wt L := by
    have copied := Prog.fp_guest (Store.start [] l) 0 l.length L
    rwa [Store.guest, Prog.mem_start, readWords_memOf] at copied
  have := Prog.wt_le_succ L
  have registers := Finset.card_toLeft_le.trans text.2
  replace bound := Nat.cast_le.1 (bound.trans_eq (Nat.cast_add ..).symm)
  have more : rawSize ≤ rawSize * (L + 1 + wt N) := Nat.le_mul_of_pos_right _ (by omega)
  rw [spaceBound, Finset.card_range] at bound
  rw [Nat.mul_left_comm] at addresses
  rw [Nat.add_mul, Nat.mul_assoc 9]
  generalize wt (U + _) = x, rawSize * (_ + _) = y at *
  omega

/-! ## The closing -/

private theorem lng_wrapped {Γ : Ctx} {V : Γ.ι → List BinaryTree} {T n : Γ.ι → ℕ} {M : Γ.ι → ℕ∞} {d : Γ.ι → List Bool}
    (hn : Lng Γ V T M fun i => unary (n i)) (hd : Lng Γ V T M d) : Lng Γ V T M fun i => wrapped (n i) (d i) :=
  hn.once fun hn =>
  have copies (b : Bool) : Lng Γ _ T M fun i => List.replicate (n i) b :=
    (hn.map_small (f := fun _ _ => b) .unit (.const b)).congr fun _ => by simp [unary]
  (copies true).append ((hd.tail.once fun hd => hd.append (hd.map_small .bool (by poly))).append
    ((Lng.const false).cons (copies false)))

/-- After the leading one of an output and the ones of the frame stands the string. -/
private theorem word_framed {L m : ℕ} (hm : m ≤ 64 * L) (y : BitVec (64 * L)) :
    Common.word m ((true :: wrapped (64 * L + 63) (bitList y)).drop (64 * (L + 1))) = y.setWidth m := by
  rw [show 64 * (L + 1) = 64 * L + 63 + 1 by omega, List.drop_succ_cons, wrapped, List.drop_left' (by simp),
    List.append_assoc, word_bitList_append hm]

/-- The tree that frames `L` words is turned into the tree that frames the result. -/
private theorem lng_framed {Γ : Ctx} {L T : Γ.ι → ℕ} {M : Γ.ι → ℕ∞} {u out : Γ.ι → List Bool}
    (h : Lng Γ (fun i => [enc (u i)]) T M out) (len : ∀ i, (u i).length = 64 * L i) (hT : Fit Γ (fun i => T i) L)
    (hM : Fit Γ M L) : Lng Γ (fun i => [enc (parse (wrapped (64 * L i) (u i)))]) T M
      fun i => parse (wrapped (64 * L i + 63) (bitList (Common.word (64 * L i) (out i)))) := by
  let x i := parse (wrapped (64 * L i) (u i))
  have code i : (enc (x i)).prefixCode = wrapped (64 * L i) (u i) := prefixCode_parse_wrapped (len i).le
  have size {A} (hA : Fit Γ A L) : Fit Γ A fun i => leafCount (x i) := (hA.mul (.const 128)).succ.of_le fun i => by
    have := length_bitsOf (x i)
    rw [bitsOf_eq, code, length_wrapped, len] at this
    omega
  have input : Lng Γ (fun i => [enc (x i)]) T M fun i => wrapped (64 * L i) (u i) :=
    (Lng.var (size hT) (size hM)).prefixCode.congr code
  have width : Lng Γ (fun i => [enc (x i)]) T M fun i => unary (64 * L i) :=
    (input.strokes.unary_div 4).congr fun i => congrArg unary (by rw [length_wrapped, len]; omega)
  have data : Lng Γ (fun i => [enc (x i)]) T M u := ((input.dropBy width).takeBy width).congr fun i => by
    rw [wrapped, List.drop_left' (by simp), List.append_assoc, List.take_left' (len i)]
  have cut := ((data.share h.only).fillBy (.const false) width).congr fun i =>
    ((bitList_word ..).trans (List.takeD_eq_take_append ..)).symm
  exact (lng_wrapped (width.unary_add (.const (unary 63))) cut).of_prefixCode fun i =>
    (prefixCode_parse_wrapped (by simp)).symm

/-- The addresses of the frame are not much longer than `L`. -/
private theorem wt_frame_le (L : ℕ) : wt (7 * L + 2) ≤ 4 * wt L := by
  have shift := (Prog.wt_add_le 2 (2 ^ 64 * L)).trans (Nat.add_le_add_left (Prog.wt_mul_le L) 2)
  have inside : wt (7 * L + 2) ≤ wt (2 + 2 ^ 64 * L) := Prog.wt_mono (by omega)
  have := Prog.one_le_wt L
  omega

/-- Closing on raw words: told `L`, the program reads `L` words and returns `64 L` bits. Up to a factor polynomial in
`sz` it takes the time `T`, and a step for each word of the address of each of the `L` words, and its memory is `L`. -/
theorem Lng.exists_raw {ι : Type} {sz L T : ι → ℕ} {l : ι → List Word} {out : ι → List Bool}
    (h : Lng (bare sz) (fun i => [enc (inputBits (L i) (l i))]) T (fun i => L i) out) (le : ∀ i, L i ≤ T i)
    (lg : Fit (bare sz) (fun i => L i) fun i => (T i).log2) (short : ∀ i, (l i).length ≤ L i) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i,
    s.raw.Runs noOracle 0 0 (Store.start [L i] (l i)).forget (.done ()) fun _ D κ =>
      (∀ m ≤ 64 * L i, D.result m = Common.word m (out i)) ∧
        s.raw.length + κ.steps ≤ (sz i + 2) ^ C * (T i + (L i + 1) * wt (L i)) ∧
        s.raw.length + κ.space ≤ (sz i + 2) ^ C * (L i + 1) := by
  let Γ := bare sz
  let x i := frameTree (L i) (l i)
  have len i : bitSize (x i) = 256 * L i + 1 := by
    rw [bitSize, bitsOf_eq, enc_val, prefixCode_frameTree, length_wrapped, length_inputBits]
    omega
  have below : Fit Γ (fun i => T i) L := .of_nat_le fun i => (le i).trans (Nat.le_succ _)
  obtain ⟨s, c, run⟩ := (lng_framed h (fun _ => by simp) below .refl).exists_dtime
  let X i := T i + (L i + 1) * wt (L i)
  have round : PBd Γ fun i => roundsAt c (sz i) := PBd.sz.roundsAt c
  have bits {A} (hA : Fit Γ A L) : Fit Γ A fun i => bitSize (x i) :=
    (hA.mul (.const 256)).succ.of_le fun i => (len i).le
  have tape : Fit Γ (fun i => X i) fun i => (T i + bitSize (x i) + 2) * roundsAt c (sz i) :=
    (((Fit.refl.add (bits below)).add (.const 2)).mul_right round).trans (.of_nat_le fun _ => le_add_right le_self_add)
  have passes : Fit Γ (fun i => X i) fun i => (L i + 1) * wt (7 * L i + 2) :=
    (Fit.refl.mul (.const 4)).of_le fun i => (Nat.mul_le_mul_left _ (wt_frame_le _)).trans
      ((Nat.mul_left_comm ..).trans_le (Nat.mul_le_mul_left 4 le_add_self))
  have time := ((tape.mul (.const 2)).add (.const rawSize)).add (passes.mul (.const 90))
  have digits : Fit Γ (fun i => L i) fun i => (X i).log2 := ((Fit.refl.add (.const 2)).add lg.succ).of_le fun i => by
    have word : wt (L i) ≤ T i + 1 := (Prog.wt_le_succ _).trans (Nat.succ_le_succ (le i))
    have product : X i ≤ (L i + 2) * (T i + 1) :=
      (Nat.add_le_add (Nat.le_add_right _ 1) (Nat.mul_le_mul_left _ word)).trans_eq (by ring)
    exact (Nat.log2_le_add product).trans (Nat.add_le_add_right (Nat.size_le.2 Nat.lt_two_pow_self) _)
  have pointer := (Fit.refl.succ.add (bits below)).log2_fit lg
  have cells := (((Fit.refl.add (bits .refl)).add pointer).add (.const 2)).mul_right round
  have clock := (time.log2_fit digits).succ.of_le fun i =>
    (Prog.wt_eq_log2 _).trans_le (Nat.succ_le_succ (Nat.div_le_self ..))
  obtain ⟨C, hC⟩ := time.exists_pow₂ (((cells.add (Fit.refl.mul (.const 4)).succ).mul (.const 2)).add
    ((Fit.refl.succ.add clock).mul (.const (9 * rawSize + 21))))
  refine ⟨s, C + 1, fun i => ?_⟩
  have guest := DeterministicTime.runs_guest (x := x i) (run i (L i) (min_le_left ..))
  rw [bitsOf_eq, enc_val, prefixCode_parse_wrapped (by simp), length_wordsOf_frameTree] at guest
  refine (runs_raw guest (short i) ?_ rfl rfl).mono ?_
  · simp [length_wrapped]
    omega
  rintro _ D κ ⟨result, steps, space⟩
  have pos : 1 ≤ X i := le_add_left (Nat.mul_pos (by omega) (Prog.one_le_wt _))
  have up {a b : ℕ} (h : a ≤ 2 * b) : a * (sz i + 2) ^ C ≤ (sz i + 2) ^ (C + 1) * b :=
    (Nat.mul_le_mul_right _ (h.trans (Nat.mul_le_mul_right b (Nat.le_add_left 2 (sz i))))).trans_eq (by ring)
  exact ⟨fun m hm => (result m hm).trans ((word_framed hm _).trans (setWidth_word (.inr hm))),
    steps.trans ((hC i).1.trans (up (b := X i) (by omega))),
    space.trans ((hC i).2.trans (up (b := L i + 1) (by omega)))⟩

end QL
