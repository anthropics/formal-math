/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Heap
public import Crypto.Lang.Within
public import Crypto.Lang.Program.Sound
import all Init.ShareCommon
import Mathlib.Data.Nat.Size
import Crypto.Circuit.Basic

/-! # A tree as rows without repeated subtrees, and the text that writes them into the heap -/

public section

namespace QL.Machine

open QL.BinaryTree Heap

/-! ## A tree as a list of rows in which equal subtrees are written once -/

/-- Trees as keys. -/
structure Key : Type where
  val : BinaryTree

/-- The address of the tree. -/
unsafe def Key.address (k : Key) : UInt64 := (ptrAddrUnsafe k.val).toUInt64

/-- Compiled code tells keys apart by their addresses: `share` gives equal subtrees the same address. -/
@[expose, implemented_by Key.address] def Key.place (_ : Key) : UInt64 := 0

instance : BEq Key :=
  ⟨fun a b => a.place == b.place && @decide _ (withPtrEqDecEq a.val b.val fun _ => inferInstance)⟩

instance : Hashable Key := ⟨(hash ·.place)⟩

instance : LawfulBEq Key where
  rfl := by simp [BEq.beq]
  eq_of_beq {a b} h := by
    cases a
    cases b
    simp only [BEq.beq] at h
    simp_all

/-- The rows written so far, their number, and the numbers of the trees met. -/
structure Table : Type where
  rows : Heap := []
  len : ℕ := 0
  seen : Std.HashMap Key ℕ := ∅

/-- The number of the tree, in a table with more rows if needed. -/
@[expose] def enter : BinaryTree → Table → ℕ × Table
  | .nil, t => (0, t)
  | c@(a ⫶ b), t =>
    match t.seen[Key.mk c]? with
    | some i => (i, t)
    | none =>
      let (i, t) := enter a t
      let (j, ⟨rows, len, seen⟩) := enter b t
      (len + 1, ⟨(i, j) :: rows, len + 1, seen.insert ⟨c⟩ (len + 1)⟩)

/-- The table is right about the trees met. -/
structure Table.Ok (t : Table) : Prop where
  rows : Ordered t.rows
  len : t.len = t.rows.length
  seen : ∀ c i, t.seen[Key.mk c]? = some i → i ≤ t.len ∧ tree t.rows i = c

/-- The table stays right when the pair of two of its rows is added. -/
private theorem Table.Ok.push {t : Table} (h : t.Ok) {i j : ℕ} (hi : i ≤ t.len) (hj : j ≤ t.len) {c : BinaryTree}
    (hc : tree t.rows i ⫶ tree t.rows j = c) :
    Table.Ok ⟨(i, j) :: t.rows, t.len + 1, t.seen.insert ⟨c⟩ (t.len + 1)⟩ where
  rows := ⟨h.len ▸ hi, h.len ▸ hj, h.rows⟩
  len := congrArg (· + 1) h.len
  seen c' k hk := by
    rw [Std.HashMap.getElem?_insert] at hk
    split at hk
    · cases hk
      cases eq_of_beq ‹_›
      exact ⟨le_rfl, h.len ▸ tree_top.trans hc⟩
    · obtain ⟨le, spelled⟩ := h.seen c' k hk
      exact ⟨le.trans (Nat.le_succ _), (tree_cons (h.len ▸ le)).trans spelled⟩

/-- Entering a tree keeps the table right, keeps its rows, and returns a row that spells the tree. -/
private theorem enter_ok (c : BinaryTree) {t : Table} (h : t.Ok) : (enter c t).2.Ok ∧ t.len ≤ (enter c t).2.len ∧
    (∀ i ≤ t.len, tree (enter c t).2.rows i = tree t.rows i) ∧
    (enter c t).1 ≤ (enter c t).2.len ∧ tree (enter c t).2.rows (enter c t).1 = c := by
  induction c generalizing t with
  | nil => exact ⟨h, le_rfl, fun _ _ => rfl, Nat.zero_le _, tree_zero⟩
  | cons a b iha ihb =>
    rw [enter]
    split
    · exact ⟨h, le_rfl, fun _ _ => rfl, h.seen _ _ ‹_›⟩
    · obtain ⟨ok₁, grow₁, keep₁, row₁, left⟩ := iha h
      obtain ⟨ok₂, grow₂, keep₂, row₂, right⟩ := ihb ok₁
      generalize enter a t = x at *
      obtain ⟨i, t₁⟩ := x
      dsimp only at *
      generalize enter b t₁ = y at *
      obtain ⟨j, t₂⟩ := y
      dsimp only at *
      have pair : tree t₂.rows i ⫶ tree t₂.rows j = a ⫶ b := by rw [keep₂ i row₁, left, right]
      refine ⟨ok₂.push (row₁.trans grow₂) row₂ pair, by omega, fun k hk => ?_, le_rfl, ?_⟩
      · rw [tree_cons (by rw [← ok₂.len]; omega), keep₂ k (hk.trans grow₁), keep₁ k hk]
      · exact ok₂.len ▸ tree_top.trans pair

/-- Rows whose last spells `c ⫶ nil`. -/
@[expose] def share (c : BinaryTree) : Heap :=
  let x := enter (ShareCommon.shareCommon' c) {}
  (x.1, 0) :: x.2.rows

theorem share_spec (c : BinaryTree) : Ordered (share c) ∧ tree (share c) (share c).length = c ⫶ .nil := by
  obtain ⟨ok, -, -, row, spelled⟩ := enter_ok (ShareCommon.shareCommon' c) (t := {}) ⟨trivial, rfl, by simp⟩
  refine ⟨⟨ok.len ▸ row, Nat.zero_le _, ok.rows⟩, tree_top.trans ?_⟩
  rw [spelled, tree_zero]
  rfl

/-! ## The text without nesting that writes the rows, and what it costs -/

open Crypto Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M : ℕ}

/-- The pointer number `i` becomes number `2 i`. -/
@[expose] proc double {M : ℕ} (size M) (var p : vec M) :=
  var big : vec (M * 2)
  for a in p, b in chunk M 2 big do b[1] := a
  copy big[0 ..+ M] p

private theorem den_double (i : ℕ) : ⟦double (Θ := Θ)⟧ {} { p := ptr M i } = .done { p := ptr M (2 * i) } := by
  run_proc [double]
  congr 2
  funext j
  simp only [slice, Shape.Iso.chunk, ptr, Function.update_apply, Fin.ext_iff]
  simp only [Fin.divNat, Fin.modNat, Nat.zero_add]
  split_ifs <;> first | rfl | omega

/-- The instructions that write rows: `out` holds the pointer being spelled in binary, `x` the one before. -/
inductive Ins : Type
  | zero | even | odd | save | join

/-- The procedure of an instruction. -/
@[expose] def Ins.proc (M : ℕ) : Ins → Stmt Θ [.nat M] (.vec M :: .vec M :: Mem M) []
  | zero => stmt% (size M) (var x out) => out := 0
  | even => stmt% (size M) (var x out) => double out
  | odd => stmt% (size M) (var x out) =>
      var c : word := 0
      test out c
      c := ~~~c
      double out
      shift out c
  | save => stmt% (size M) (var x out) => copy out x
  | join => stmt% (size M) (var x out) =>
      var t : vec M
      copy out t
      alloc M x t out

/-- The instructions one after the other. -/
@[expose]
def run (M : ℕ) (l : List Ins) : Stmt Θ [.nat M] (.vec M :: .vec M :: Mem M) [] := l.foldr (.seq <| ·.proc M) .skip

/-- `out :=` the pointer number `i`, then `l`. -/
@[expose] def seek (i : ℕ) (l : List Ins) : List Ins :=
  if i = 0 then .zero :: l else seek (i / 2) ((if i % 2 = 0 then .even else .odd) :: l)

/-- The rows, given last row first, then `l`. -/
@[expose] def text (rows : List (ℕ × ℕ)) (l : List Ins) : List Ins :=
  rows.foldl (fun l r => seek r.1 (.save :: seek r.2 (.join :: l))) l

/-- The instructions with a scratch pointer. -/
@[expose] proc loadOf (M : ℕ) (l : List Ins) (size M) (in s : vec M) (var out : vec M) (var .. Mem M) :=
  var x : vec M
  (run M l) x out

/-- The procedure that writes `c ⫶ nil` into the empty heap. -/
@[expose] def load (M : ℕ) (c : BinaryTree) : Code Θ M := loadOf M (text (share c) [])

/-- The number of its instructions. -/
@[expose] def textSize (c : BinaryTree) : ℕ := (text (share c) []).length

/-- Each instruction once. -/
@[expose] def loadUnit (M : ℕ) : Code Θ M := loadOf M [.zero, .even, .odd, .save, .join]

/-! ### The length of the text and its measures -/

/-- The number `textSize c`, without writing the text out. -/
@[expose] def textLength (c : BinaryTree) : ℕ := (share c).foldl (fun n r => n + (r.1.size + r.2.size + 4)) 0

private theorem length_seek_eq (i : ℕ) (l : List Ins) : (seek i l).length = l.length + (i.size + 1) := by
  induction i using Nat.strong_induction_on generalizing l with | h i ih =>
  rw [seek]
  split_ifs with zero
  · simp [zero]
  all_goals
    have half : i.size = (i / 2).size + 1 := by
      conv_lhs => rw [← Nat.bit_bodd_div2 i, Nat.size_bit (by rwa [Nat.bit_bodd_div2]), Nat.div2_val]
    rw [ih _ (by omega), half, List.length_cons]
    omega

/-- Compiled code counts the instructions by `textLength`. -/
@[csimp] theorem textSize_eq : @textSize = @textLength := by
  have general (rows : List (ℕ × ℕ)) (l : List Ins) :
      (text rows l).length = rows.foldl (fun n r => n + (r.1.size + r.2.size + 4)) l.length := by
    induction rows generalizing l with
    | nil => rfl
    | cons r rows ih =>
      refine (ih _).trans (congrArg (rows.foldl _ ·) ?_)
      simp only [length_seek_eq, List.length_cons]
      omega
  exact funext fun c => general (share c) []

private theorem length_text (rows : List (ℕ × ℕ)) (l : List Ins) : l.length + rows.length ≤ (text rows l).length := by
  induction rows generalizing l with
  | nil => rfl
  | cons r rows ih =>
    refine le_trans ?_ (ih (seek r.1 (.save :: seek r.2 (.join :: l))))
    simp only [length_seek_eq, List.length_cons]
    omega

private theorem length_share_le (c : BinaryTree) : (share c).length ≤ textSize c :=
  (Nat.le_add_left ..).trans (length_text (share c) [])

theorem textSize_pos (c : BinaryTree) : 0 < textSize c := (Nat.succ_pos _).trans_le (length_share_le c)

private theorem run_cons (i : Ins) (l : List Ins) : run (Θ := Θ) M (i :: l) = (i.proc M).seq (run M l) := rfl

/-- An instruction is below every text in which it occurs. -/
private theorem below_of_mem {i : Ins} {l : List Ins} (h : i ∈ l) : (i.proc (Θ := Θ) M).Below 1 (run M l) := by
  induction h with
  | head => exact .first
  | tail _ _ ih => exact ih.last

/-- A text is below one that has all instructions, with the factor `n` for `n` instructions. -/
private theorem below_run {all : List Ins} (h : ∀ i, i ∈ all) (i : Ins) (l : List Ins) :
    (run (Θ := Θ) M (i :: l)).Below (l.length + 1) (run M all) := by
  induction l generalizing i with
  | nil => exact (below_of_mem (h i)).skip
  | cons j l ih => exact Nat.add_comm 1 _ ▸ (below_of_mem (h i)).add (ih j)

theorem below_load (c : BinaryTree) : (load (Θ := Θ) M c).Below (textSize c) (loadUnit M) := by
  obtain ⟨i, l, e⟩ := List.exists_cons_of_length_pos (textSize_pos c)
  rw [load, textSize, e]
  exact .letW (.invoke (below_run (fun j => by cases j <;> simp) i l))

/-! ### What the text does -/

private theorem den_seek (i : ℕ) (hi : i ≤ M) (l x out) (m : Mem.Val M) :
    ⟦run (Θ := Θ) M (seek i l)⟧ ((), ()) (x, out, m) = ⟦run M l⟧ ((), ()) (x, ptr M i, m) := by
  unpack m
  fun_induction seek i l with
  | case1 l =>
    rw [run_cons]
    run_proc [Ins.proc, ptr_zero]
  | case2 i l h ih =>
    rw [dite_eq_ite] at ih
    rw [ih (by omega), run_cons]
    split
    · have even : 2 * (i / 2) = i := by omega
      run_proc [Ins.proc, den_double, even]
    · have half : i / 2 ≤ M := by omega
      obtain ⟨d, shifted⟩ := den_shift (Θ := Θ) (ptr M (2 * (i / 2))) (~~~if i / 2 = 0 then 0 else BitVec.allOnes 64)
      run_proc [Ins.proc, den_double, den_test_ptr half, shifted]
      congr 3
      funext j
      simp only [ptr]
      split_ifs <;> first | rfl | omega

private theorem den_text {rows : Heap} (h : Ordered rows) (room : rows.length ≤ M) (l x out) {m : Mem.Val M}
    (hm : Good m []) : ∃ x' out', ∃ m' : Mem.Val M, ⟦run (Θ := Θ) M (text rows l)⟧ ((), ()) (x, out, m) =
      ⟦run M l⟧ ((), ()) (x', out', m') ∧ Good m' rows ∧ (rows ≠ [] → out' = ptr M rows.length) := by
  induction rows generalizing l with
  | nil => exact ⟨x, out, m, rfl, hm, nofun⟩
  | cons r rows ih =>
    obtain ⟨first, second, earlier⟩ := h
    rw [List.length_cons] at room
    obtain ⟨x₁, out₁, m₁, before, good₁, -⟩ := ih earlier (by omega) (seek r.1 (.save :: seek r.2 (.join :: l)))
    obtain ⟨m₂, joined, good₂⟩ :=
      good₁.alloc_add (Θ := Θ) r (Nat.lt_succ_of_le first) (Nat.lt_succ_of_le second) room (ptr M r.2)
    refine ⟨ptr M r.1, _, m₂, before.trans ?_, good₂, fun _ => rfl⟩
    rw [den_seek _ (by omega), run_cons]
    unpack m₁
    run_proc [Ins.proc, den_seek _ (show r.2 ≤ M by omega)]
    rw [run_cons]
    run_proc [Ins.proc, joined]
    rfl

/-- `S` writes `v` into the empty heap, in at most `k` rows. -/
@[expose] def Loads (S : Code Θ M) (k : ℕ) (v : BinaryTree) : Prop :=
  ∀ s out (m : Mem.Val M), Good m [] → k ≤ M → ∃ out', ∃ m' : Mem.Val M, ∃ g',
    ⟦S⟧ ((), s, ()) (out, m) = .done (out', m') ∧ Good m' g' ∧ g'.top ≤ k + 1 ∧ g'.Pts out' v

theorem loads_load (c : BinaryTree) : Loads (load (Θ := Θ) M c) (3 * textSize c) (c ⫶ .nil) := by
  intro s out m hm room
  have short : (share c).length ≤ textSize c := length_share_le c
  obtain ⟨earlier, last⟩ := share_spec c
  obtain ⟨x, out', m', ran, good, points⟩ := den_text (Θ := Θ) earlier (by omega) [] (fun _ => 0) out hm
  refine ⟨out', m', _, ?_, good, by rw [top]; omega, _, Nat.lt_succ_self _, points nofun, last⟩
  unpack m
  run_proc [load, loadOf, ran]
  rfl

/-! ### The code depends neither on the size of the heap nor on the oracles -/

private theorem code_run {Θ' : QSig Ω Ξ} (l : List Ins) (M M' : ℕ) :
    (run (Θ := Θ) M l).code = (run (Θ := Θ') M' l).code := by
  have one (i : Ins) : (i.proc (Θ := Θ) M).code = (i.proc (Θ := Θ') M').code := by cases i <;> kernel_rfl
  induction l with
  | nil => rfl
  | cons i l ih => exact funext fun E => congrArg₂ Asm.Code.seq (congrFun (one i) E) (congrFun ih E)

theorem code_loadOf {Θ' : QSig Ω Ξ} (l : List Ins) (M M' : ℕ) :
    (loadOf (Θ := Θ) M l).code = (loadOf (Θ := Θ') M' l).code := by
  have same : (run (Θ := Θ) M l).code = (run (Θ := Θ') M' l).code := code_run l M M'
  unfold loadOf
  generalize run M l = S at *
  generalize run M' l = S' at *
  same_code

theorem code_load {Θ' : QSig Ω Ξ} (c : BinaryTree) (M M' : ℕ) (E) :
    (load (Θ := Θ) M c).code E = (load (Θ := Θ') M' c).code E :=
  congrFun (code_loadOf ..) E

end QL.Machine
