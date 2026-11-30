/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Heap.Collect
public import QL.Tree.Enc
public import Crypto.Circuit.Oblivious.Library
public import Crypto.Lang.Formers.While

/-! # A heap in the memory of an oblivious program

A memory of `M` rows holds a heap. A pointer is a vector of `M` words, zero for `nil` and otherwise with all bits set in
the word of its row; every access scans the heap, so all procedures are oblivious. `compile` turns an expression in
`hd`, `tl`, `cons` and tests for `nil` into a procedure. -/

public section

namespace QL.Heap

variable {h h' h'' : Heap} {p k l : ℕ}

/-- `h'` has at most `k` cells more than `h`. -/
structure Ext (h : Heap) (k : ℕ) (h' : Heap) : Prop where
  suffix : h <:+ h'
  le' : top h' ≤ top h + k

theorem Ext.refl (h : Heap) : h.Ext k h := ⟨List.suffix_rfl, Nat.le_add_right ..⟩

theorem ext_cons (h : Heap) (x : ℕ × ℕ) : h.Ext 1 (x :: h) := ⟨List.suffix_cons .., le_rfl⟩

theorem Ext.le (e : h.Ext k h') : top h ≤ top h' := Nat.succ_le_succ e.suffix.length_le

theorem Ext.trans (e : h.Ext k h') (e' : h'.Ext l h'') : h.Ext (k + l) h'' :=
  ⟨e.suffix.trans e'.suffix, e'.le'.trans (Nat.add_assoc .. ▸ Nat.add_le_add_right e.le' l)⟩

theorem Ext.mono (e : h.Ext k h') (le : k ≤ l) : h.Ext l h' := ⟨e.suffix, e.le'.trans (by omega)⟩

theorem Ext.keep (e : h.Ext k h') (hp : p < top h) : tree h' p = tree h p :=
  have ⟨g, same⟩ := e.suffix
  same ▸ tree_append (Nat.le_of_lt_succ hp) g

end QL.Heap

namespace QL.Machine

open Crypto Crypto.Lang QL.BinaryTree

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {M n : ℕ}

/-- The next free row and the two columns of pointers. -/
context Mem (M : ℕ) where
  top : vec M
  A B : vec M (vec M)

/-- The pointer number `i`: `nil` for 0, else row `i - 1`. -/
@[expose] def ptr (M i : ℕ) : Fin M → Word := fun j => if j.1 + 1 = i then BitVec.allOnes 64 else 0

@[simp] theorem ptr_zero : ptr M 0 = fun _ => 0 := by funext j; simp [ptr]

@[simp] theorem and_ones (x : Word) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem allOnes_ne_zero : BitVec.allOnes 64 ≠ (0 : Word) := by decide

theorem decide_bitW_ne_zero (b : Bool) : decide (bitW b ≠ 0) = b := by cases b <;> rfl

/-! ## The procedures -/

/-- `y := y ⊕ x` where the bits of `m` are set. -/
@[expose] proc xorIf {M : ℕ} (size M) (in m : word) (in x : vec M) (var y : vec M) :=
  for a in x, b in y do b := b ^^^ (a &&& m)

/-- `out :=` the entry of the column at `p`, or `nil`. -/
@[expose] proc get {M : ℕ} (size M) (in col : vec M (vec M)) (in p : vec M) (var out : vec M) :=
  out := 0
  for m in p, x in col do xorIf m x out

/-- The words move up by one place and `c` comes in. -/
@[expose] proc shift {M : ℕ} (size M) (var x : vec M) (var c : word) :=
  for a in x do
    let u : word := a
    a := c
    c := u

/-- `out := a ⫶ b` -/
@[expose] proc alloc (M : ℕ) (size M) (in a b : vec M) (var out : vec M) (var .. Mem M) :=
  for m in top, x in A, y in B do
    xorIf m a x
    xorIf m b y
  copy top out
  var c : word := 0
  shift top c

/-- `c := 0` if `p` is `nil`, else all bits set. -/
@[expose] proc test {M : ℕ} (size M) (in p : vec M) (var c : word) :=
  c := 0
  for a in p do c := c ^^^ a

/-- The empty heap, from zero memory. -/
@[expose] proc init (M : ℕ) (size M) (var .. Mem M) :=
  var c : word := ~~~0
  shift top c

/-- A copy of a heap. -/
@[expose] proc copyMem (M : ℕ) (size M) (in top₀ : vec M) (in A₀ B₀ : vec M (vec M)) (var .. Mem M) :=
  copy top₀ top
  for x in A₀, y in A do copy x y
  for x in B₀, y in B do copy x y

/-- `out :=` the list of the bits `x j ≠ 0` for the `j` with `mask j ≠ 0`. -/
@[expose] proc pushBits (M n : ℕ) (size M n) (in mask x : vec n) (var out : vec M) (var .. Mem M) :=
  var one : vec M
  var z : vec M
  var z' : vec M
  alloc M z z' one
  out := 0
  round : for m in rev mask, b in rev x do
    if m ≠ 0 then
      var t : vec M
      var u : vec M
      if b ≠ 0 then copy one t
      copy out u
      alloc M t u out

/-- `y :=` the first `n` bits that the tree at `p` spells, one bit a word. -/
@[expose] proc readBits (M n : ℕ) (size M n) (in p : vec M) (in A B : vec M (vec M)) (var y : vec n) :=
  var q : vec M
  copy p q
  round : for b in y do
    var t : vec M
    var c : word := 0
    get A q t
    test t c
    b := c &&& 1
    get B q t
    copy t q

/-- Procedures from a pointer to a pointer. -/
abbrev Code (Θ : QSig Ω Ξ) (M : ℕ) := Stmt Θ [.nat M, .vec M] (.vec M :: Mem M) []

/-- The head (`left`) or the tail of the tree that `e₁` returns. -/
@[expose]
proc field (M : ℕ) (e₁ : Code Θ M) (left : Bool) (size M) (in s : vec M) (var out : vec M) (var .. Mem M) using Θ :=
  var t : vec M
  e₁ s t
  if left then get A t out else get B t out

/-- The pair of the trees that `e₁` and `e₂` return. -/
@[expose] proc consOf (M : ℕ) (e₁ e₂ : Code Θ M) (size M) (in s : vec M) (var out : vec M) (var .. Mem M) using Θ :=
  var t : vec M
  var u : vec M
  e₁ s t
  e₂ s u
  alloc M t u out

/-- `e₁` if `e₀` returns `nil`, else `e₂`. -/
@[expose] proc ifNilOf (M : ℕ) (e₀ e₁ e₂ : Code Θ M) (size M) (in s : vec M) (var out : vec M) (var .. Mem M) using Θ :=
  var t : vec M
  var c : word := 0
  e₀ s t
  test t c
  if c = 0 then e₁ s out else e₂ s out

/-- The procedure of an expression. -/
@[expose] def compile (M : ℕ) : TreeEx → Code Θ M
  | .self => stmt% (size M) (in s) (var out) => copy s out
  | .nil => stmt% (size M) (in s) (var out) => out := 0
  | .hd e => field M (compile M e) true
  | .tl e => field M (compile M e) false
  | .cons a b => consOf M (compile M a) (compile M b)
  | .ifNil c a b => ifNilOf M (compile M c) (compile M a) (compile M b)

/-- `s := e₁ s` for each `j` with `fuel j ≠ 0`. -/
@[expose] proc repeatOf (M n : ℕ) (e₁ : Code Θ M) (size M n) (in fuel : vec n) (var s : vec M) (var .. Mem M) using Θ :=
  round : for m in fuel do
    if m ≠ 0 then
      var t : vec M
      e₁ s t
      copy t s

/-! ## What the heap holds -/

/-- `p` points to `v`. -/
@[expose] def _root_.QL.Heap.Pts (g : Heap) (p : Fin M → Word) (v : BinaryTree) : Prop :=
  ∃ i < g.top, p = ptr M i ∧ g.tree i = v

/-- The memory holds the cells of `g`. -/
structure Good (m : Mem.Val M) (g : Heap) : Prop where
  top : m.top = ptr M g.top
  le : g.top ≤ M + 1
  ordered : g.Ordered
  row : ∀ j : Fin M, j.1 + 1 < g.top → m.A j = ptr M (g.cell (j + 1)).1 ∧ m.B j = ptr M (g.cell (j + 1)).2
  free : ∀ j : Fin M, g.top ≤ j.1 + 1 → (m.A j = fun _ => 0) ∧ m.B j = fun _ => 0

variable {g g' : Heap} {m : Mem.Val M} {k l : ℕ} {p a b : Fin M → Word} {u v : BinaryTree}

theorem _root_.QL.Heap.Pts.mono (h : g.Pts p v) (h' : g.Ext k g') : g'.Pts p v := by
  obtain ⟨i, in_use, rfl, rfl⟩ := h
  exact ⟨i, in_use.trans_le h'.le, rfl, h'.keep in_use⟩

theorem _root_.QL.Heap.pts_nil (g : Heap) : g.Pts (fun _ : Fin M => (0 : Word)) .nil :=
  ⟨0, Nat.succ_pos _, ptr_zero.symm, Heap.tree_zero⟩

/-- A loop on the heap whose rounds take at most `k` rows each and keep the invariant `I`. -/
theorem Good.loop {σ : Type} {f : Fin n → σ × Mem.Val M → ITree Θ.effects (σ × Mem.Val M)} {s : σ}
    (h : Good m g) (room : g.top + n * k ≤ M + 1) (I : ℕ → Heap → σ → Prop) (start : I 0 g s)
    (round : ∀ (i : Fin n) s m g₁, Good m g₁ → g.Ext (i * k) g₁ → g₁.top + k ≤ M + 1 → I i g₁ s →
      ∃ s' m' g₂, f i (s, m) = .done (s', m') ∧ Good m' g₂ ∧ g₁.Ext k g₂ ∧ I (i + 1) g₂ s') :
    ∃ s' m' g', forM f (s, m) = .done (s', m') ∧ Good m' g' ∧ g.Ext (n * k) g' ∧ I n g' s' := by
  let Inv (i : ℕ) (w : σ × Mem.Val M) : Prop := ∃ g', Good w.2 g' ∧ g.Ext (i * k) g' ∧ I i g' w.1
  have keeps (i : Fin n) (w) (hw : Inv i w) : ∃ w', f i w = .done w' ∧ Inv (i + 1) w' := by
    obtain ⟨g₁, good, ext, holds⟩ := hw
    have used : g₁.top ≤ g.top + i * k := ext.le'
    have left : i * k + k ≤ n * k := Nat.succ_mul .. ▸ Nat.mul_le_mul_right k i.2
    obtain ⟨s', m', g₂, run, good', ext', holds'⟩ := round i w.1 w.2 g₁ good ext (by omega) holds
    exact ⟨_, run, g₂, good', Nat.succ_mul .. ▸ ext.trans ext', holds'⟩
  obtain ⟨⟨s', m'⟩, run, g', final⟩ := forM_inv (s := (s, m)) Inv ⟨g, h, .refl _, start⟩ keeps
  exact ⟨s', m', g', run, final⟩

/-! ## What the procedures do -/

@[den] theorem den_xorIf (c : Word) (x y : Fin M → Word) :
    ⟦xorIf (Θ := Θ)⟧ { m := c, x } { y } = .done { y := fun j => y j ^^^ (x j &&& c) } := by run_proc [xorIf]

@[den] theorem den_shift (x : Fin M → Word) (c : Word) : ∃ d, ⟦shift (Θ := Θ)⟧ {} { x, c } =
    .done { x := fun j => if j.1 = 0 then c else x ⟨j - 1, by omega⟩, c := d } := by
  let carry (k : ℕ) : Word := if h : k = 0 ∨ M < k then c else x ⟨k - 1, by omega⟩
  refine ⟨carry M, ?_⟩
  run_proc [shift]
  refine congrArg ITree.done (foldl_pass (β := Word × Unit) (fun k => (carry k, ())) fun i z hz => ?_)
  simp [carry, hz, Nat.not_lt.2, i.2.le, i.2, -dite_eq_ite]
  rfl

private theorem den_get_ptr (col : Fin M → Fin M → Word) (i : ℕ) (out) : ⟦get (Θ := Θ)⟧ { col, p := ptr M i } { out } =
    .done { out := if h : 0 < i ∧ i ≤ M then col ⟨i - 1, by omega⟩ else fun _ => 0 } := by
  run_proc [get]
  let found (k : ℕ) : Fin M → Word := if h : 0 < i ∧ i ≤ M ∧ i ≤ k then col ⟨i - 1, by omega⟩ else fun _ => 0
  have none_yet : (fun _ => 0) = found 0 := by grind
  congr 2
  refine (foldl_eq found none_yet fun j => funext fun l => ?_).trans (by grind)
  by_cases h : j.1 + 1 = i
  · subst h
    simp [found, ptr]
  · simp [found, ptr, h]
    grind

/-- `hd` and `tl` on pointers. -/
theorem Good.get (h : Good m g) (hp : g.Pts p v) : ∃ a b, (∀ out,
    ⟦get (Θ := Θ)⟧ { col := m.A, p } { out } = .done { out := a } ∧
      ⟦get (Θ := Θ)⟧ { col := m.B, p } { out } = .done { out := b }) ∧ g.Pts a v.hd ∧ g.Pts b v.tl := by
  obtain ⟨i, hi, rfl, rfl⟩ := hp
  refine ⟨_, _, fun _ => ⟨den_get_ptr .., den_get_ptr ..⟩, ?_⟩
  rcases i with _ | i
  · simpa using g.pts_nil
  · have hM : i < M := Nat.lt_of_succ_lt_succ (hi.trans_le h.le)
    obtain ⟨left, right, hd, tl⟩ := Heap.cell_spec h.ordered (Nat.le_of_lt_succ hi)
    simpa [Nat.succ_le_of_lt hM, h.row ⟨i, hM⟩ hi] using
      And.intro ⟨_, Nat.lt_succ_of_le left, rfl, hd⟩ ⟨_, Nat.lt_succ_of_le right, rfl, tl⟩

theorem den_test_ptr {i : ℕ} (hi : i ≤ M) (c : Word) :
    ⟦test (Θ := Θ)⟧ { p := ptr M i } { c } = .done { c := if i = 0 then 0 else BitVec.allOnes 64 } := by
  run_proc [test]
  let seen (k : ℕ) : Word := if 0 < i ∧ i ≤ k then BitVec.allOnes 64 else 0
  have none_yet : 0 = seen 0 := (ite_eq_right (by omega)).symm
  congr 2
  refine (foldl_eq seen none_yet fun j => ?_).trans (by grind)
  by_cases h : j.1 + 1 = i
  · subst h
    simp [seen, ptr]
  · simp [seen, ptr, h]
    grind

theorem Good.test (h : Good m g) (hp : g.Pts p v) (c : Word) :
    ⟦test (Θ := Θ)⟧ { p } { c } = .done { c := if v = .nil then 0 else BitVec.allOnes 64 } := by
  obtain ⟨i, hi, rfl, rfl⟩ := hp
  have hM : i ≤ M := Nat.le_of_lt_succ (hi.trans_le h.le)
  simp only [Heap.tree_eq_nil (Nat.le_of_lt_succ hi), den_test_ptr hM]

theorem Good.alloc_add (h : Good m g) (r : ℕ × ℕ) (h₁ : r.1 < g.top) (h₂ : r.2 < g.top) (room : g.top ≤ M)
    (out : Fin M → Word) : ∃ m' : Mem.Val M,
      ⟦alloc (Θ := Θ) M⟧ { a := ptr M r.1, b := ptr M r.2 } (out, m) = .done (ptr M g.top, m') ∧ Good m' (r :: g) := by
  obtain ⟨d, shifts⟩ := den_shift (Θ := Θ) (ptr M g.top) 0
  have ptr_apply (j : Fin M) : ptr M g.top j = if j.1 + 1 = g.top then BitVec.allOnes 64 else 0 := rfl
  obtain ⟨top_eq, -, ordered, row, free⟩ := h
  unpack m
  simp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at *
  subst top_eq
  refine ⟨_, by run_proc [Machine.alloc, shifts], ?top, Nat.succ_le_succ room,
    ⟨Nat.le_of_lt_succ h₁, Nat.le_of_lt_succ h₂, ordered⟩, fun j (hj : _ < g.top + 1) => ?row,
    fun j (hj : g.top + 1 ≤ _) => ?free⟩
  all_goals simp only [Mem.Val.top, Mem.Val.A, Mem.Val.B] at *
  case top =>
    funext j
    simp only [ptr, show Heap.top (r :: g) = g.top + 1 from rfl]
    grind
  case row =>
    by_cases new : j.1 + 1 = g.top
    · simp [ptr_apply, new, free j new.ge]
    · have old : j.1 + 1 < g.top := by omega
      simp [ptr_apply, new, row j old, Heap.cell_cons (Nat.le_of_lt_succ old)]
  case free => simp [ptr, show j.1 + 1 ≠ g.top by omega, free j (by omega)]

/-- `cons` on pointers. -/
theorem Good.alloc (h : Good m g) (ha : g.Pts a u) (hb : g.Pts b v) (room : g.top ≤ M) (out : Fin M → Word) :
    ∃ out', ∃ m' : Mem.Val M, ∃ g', ⟦alloc (Θ := Θ) M⟧ { a, b } (out, m) = .done (out', m') ∧
      Good m' g' ∧ g.Ext 1 g' ∧ g'.Pts out' (u ⫶ v) := by
  obtain ⟨i, hi, rfl, rfl⟩ := ha
  obtain ⟨j, hj, rfl, rfl⟩ := hb
  obtain ⟨m', run, good⟩ := h.alloc_add (Θ := Θ) (i, j) hi hj room out
  exact ⟨_, m', _, run, good, g.ext_cons _, g.top, Nat.lt_succ_self _, rfl, Heap.tree_top⟩

theorem den_init : ∃ m : Mem.Val M, ⟦init (Θ := Θ) M⟧ {} { top := fun _ => 0, A := fun _ _ => 0, B := fun _ _ => 0 } =
    .done m ∧ Good m [] := by
  obtain ⟨d, shifts⟩ := den_shift (Θ := Θ) (fun _ : Fin M => 0) (~~~0)
  refine ⟨_, by run_proc [init, shifts], ?top, Nat.le_add_left .., trivial, ?row, fun _ _ => ⟨rfl, rfl⟩⟩
  case top =>
    funext j
    simp [Mem.Val.top, ptr, Heap.top]
    rfl
  case row => simp [Heap.top]

@[den] theorem den_copyMem (m m' : Mem.Val M) :
    ⟦copyMem (Θ := Θ) M⟧ { top₀ := m.top, A₀ := m.A, B₀ := m.B } m' = .done m := by
  unpack m
  unpack m'
  run_proc [copyMem]

/-- One round of `pushBits`: the bit `b ≠ 0` goes in front of the list if `c ≠ 0`. -/
private theorem Good.pushBit {one o : Fin M → Word} {l : List Bool} (h : Good m g) (hone : g.Pts one (.nil ⫶ .nil))
    (ho : g.Pts o (bits l)) (room : g.top ≤ M) (c b : Word) : ∃ o', ∃ m' : Mem.Val M, ∃ g',
      ⟦pushBits.round (Θ := Θ) M⟧ (c, b, one, (), ()) (o, m) = .done (o', m') ∧ Good m' g' ∧ g.Ext 1 g' ∧
        g'.Pts o' (bits (if c ≠ 0 then decide (b ≠ 0) :: l else l)) := by
  unpack m
  by_cases hc : c = 0
  · exact ⟨o, _, g, by run_proc [pushBits.round, hc], h, .refl _, by simpa [hc]⟩
  rw [ite_eq_left hc]
  by_cases hb : b = 0
  · obtain ⟨o', m', g', run, rest⟩ := h.alloc (Θ := Θ) g.pts_nil ho room o
    refine ⟨o', m', g', ?_, decide_eq_false (not_not_intro hb) ▸ rest⟩
    run_proc [pushBits.round, hc, hb, not_true, not_false_eq_true, ite_true, ite_false, run]
  · obtain ⟨o', m', g', run, rest⟩ := h.alloc (Θ := Θ) hone ho room o
    refine ⟨o', m', g', ?_, decide_eq_true hb ▸ rest⟩
    run_proc [pushBits.round, hc, hb, not_false_eq_true, ite_true, run]

theorem Good.pushBits (h : Good m g) (mask x : Fin n → Word) (room : g.top + n ≤ M) (out : Fin M → Word) :
    ∃ out', ∃ m' : Mem.Val M, ∃ g', ⟦pushBits (Θ := Θ) M n⟧ { mask, x } (out, m) = .done (out', m') ∧ Good m' g' ∧
      g.Ext (n + 1) g' ∧ g'.Pts out' (bits (((List.finRange n).filter (mask · ≠ 0)).map (x · ≠ 0))) := by
  obtain ⟨one, m₁, g₁, run₁, good₁, ext₁, hone⟩ := h.alloc (Θ := Θ) g.pts_nil g.pts_nil (by omega) fun _ => 0
  have used : g₁.top ≤ g.top + 1 := ext₁.le'
  let last (i : ℕ) : List Bool := (((List.finRange n).drop (n - i)).filter (mask · ≠ 0)).map (x · ≠ 0)
  have last_zero : bits (last 0) = .nil := by simp [last, List.drop_of_length_le]
  have last_succ (i : Fin n) :
      last (i + 1) = if mask i.rev ≠ 0 then decide (x i.rev ≠ 0) :: last i else last i := by
    have drop_eq : (List.finRange n).drop (n - (i + 1)) = i.rev :: (List.finRange n).drop (n - i) := by
      have lt : i.1 < n := i.2
      rw [List.drop_eq_getElem_cons (by simp; omega), show n - (i + 1) + 1 = n - i by omega]
      simp [Fin.rev]
    simp only [last, drop_eq, List.filter_cons]
    split <;> simp_all
  let round (i : Fin n) := ⟦pushBits.round (Θ := Θ) M⟧ (mask i.rev, x i.rev, one, (), ())
  obtain ⟨o, m', g', run, good, ext, ho⟩ := good₁.loop (f := round) (k := 1) (by omega)
    (fun i g o => g.Pts o (bits (last i))) (last_zero ▸ g₁.pts_nil) fun i o m g hm ext room ho =>
      last_succ i ▸ hm.pushBit (hone.mono ext) ho (by omega) ..
  refine ⟨o, m', g', ?_, good, (ext₁.trans ext).mono (by omega), by simpa [last] using ho⟩
  unpack m
  unpack m₁
  simp only [Machine.pushBits, den, run₁]
  let zero : Fin M → Word := fun _ => 0
  refine (congrArg _ (forM_map (g := round) (fun w => (zero, zero, one, w)) (fun _ _ => rfl) (zero, _))).trans ?_
  rw [run]
  rfl

/-- Bit `j` of what a tree spells, read off its right spine. -/
theorem Good.readBits (h : Good m g) (hp : g.Pts p v) (y : Fin n → Word) :
    ⟦readBits (Θ := Θ) M n⟧ { p, A := m.A, B := m.B } { y } = .done { y := fun j => bitW (v.unbits.getD j false) } := by
  simp only [Machine.readBits, den]
  let Inv (i : ℕ) (w : (Fin M → Word) × (Fin n → Word) × Unit) : Prop :=
    g.Pts w.1 (BinaryTree.tl^[i] v) ∧ ∀ j : Fin n, j < i → w.2.1 j = bitW (v.unbits.getD j false)
  suffices ∃ w, forM _ (p, y, ()) = ITree.done w ∧ Inv n w by
    obtain ⟨⟨q, z, ⟨⟩⟩, run, -, read⟩ := this
    obtain rfl : z = fun j : Fin n => bitW (v.unbits.getD j false) := funext fun j => read j j.2
    exact congrArg _ run
  refine forM_inv Inv ⟨hp, by simp⟩ fun i ⟨q, z, ⟨⟩⟩ ⟨hq, read⟩ => ?_
  obtain ⟨a, b, gets, ha, hb⟩ := h.get (Θ := Θ) hq
  refine ⟨_, by run_proc [readBits.round, gets, h.test ha], by rwa [Function.iterate_succ_apply'], fun j hj => ?_⟩
  obtain rfl | ne := eq_or_ne j i
  · rw [getD_unbits]
    by_cases is_nil : (BinaryTree.tl^[j] v).hd = .nil <;> simp [is_nil]
    rfl
  · simpa [ne] using read j (by omega)

/-! ## Procedures that compute a function of trees -/

/-- `S` computes `f` and takes at most `k` rows. -/
@[expose] def Does (S : Code Θ M) (k : ℕ) (f : BinaryTree → BinaryTree) : Prop :=
  ∀ s v out (m : Mem.Val M) g, Good m g → g.Pts s v → g.top + k ≤ M + 1 → ∃ out', ∃ m' : Mem.Val M, ∃ g',
    ⟦S⟧ ((), s, ()) (out, m) = .done (out', m') ∧ Good m' g' ∧ g.Ext k g' ∧ g'.Pts out' (f v)

section
variable {e₀ e₁ e₂ : Code Θ M} {k₀ k₁ k₂ : ℕ} {f₀ f₁ f₂ : BinaryTree → BinaryTree}

theorem Does.field (h : Does e₁ k f₁) (left : Bool) :
    Does (field M e₁ left) k fun v => if left then (f₁ v).hd else (f₁ v).tl := by
  intro s v out m g hm hs room
  obtain ⟨t, m', g', run, good, ext, ht⟩ := h s v (fun _ => 0) m g hm hs room
  obtain ⟨a, b, gets, ha, hb⟩ := good.get (Θ := Θ) ht
  unpack m
  unpack m'
  simp only [Mem.Val.A, Mem.Val.B] at gets
  cases left
  · exact ⟨_, _, g', by run_proc [Machine.field, run, gets, ite_false, Bool.false_eq_true], good, ext, hb⟩
  · exact ⟨_, _, g', by run_proc [Machine.field, run, gets, ite_true], good, ext, ha⟩

theorem Does.consOf (h₁ : Does e₁ k₁ f₁) (h₂ : Does e₂ k₂ f₂) :
    Does (consOf M e₁ e₂) (k₁ + k₂ + 1) fun v => f₁ v ⫶ f₂ v := by
  intro s v out m g hm hs room
  obtain ⟨t, m₁, g₁, run₁, good₁, ext₁, ht⟩ := h₁ s v (fun _ => 0) m g hm hs (by omega)
  have used₁ : g₁.top ≤ g.top + k₁ := ext₁.le'
  obtain ⟨u, m₂, g₂, run₂, good₂, ext₂, hu⟩ := h₂ s v (fun _ => 0) m₁ g₁ good₁ (hs.mono ext₁) (by omega)
  have used₂ : g₂.top ≤ g₁.top + k₂ := ext₂.le'
  obtain ⟨o, m₃, g₃, run₃, good₃, ext₃, ho⟩ := good₂.alloc (Θ := Θ) (ht.mono ext₂) hu (by omega) out
  refine ⟨o, m₃, g₃, ?_, good₃, (ext₁.trans ext₂).trans ext₃, ho⟩
  unpack m
  unpack m₁
  unpack m₂
  run_proc [Machine.consOf, run₁, run₂, run₃]

theorem Does.ifNilOf (h₀ : Does e₀ k₀ f₀) (h₁ : Does e₁ k₁ f₁) (h₂ : Does e₂ k₂ f₂) : Does (ifNilOf M e₀ e₁ e₂)
    (k₀ + max k₁ k₂) fun v => if f₀ v = .nil then f₁ v else f₂ v := by
  intro s v out m g hm hs room
  obtain ⟨t, m', g', run, good, ext, ht⟩ := h₀ s v (fun _ => 0) m g hm hs (by omega)
  have used : g'.top ≤ g.top + k₀ := ext.le'
  by_cases is_nil : f₀ v = .nil
  · obtain ⟨u, m₁, g₁, run₁, good₁, ext₁, hu⟩ := h₁ s v out m' g' good (hs.mono ext) (by omega)
    refine ⟨u, m₁, g₁, ?_, good₁, (ext.trans ext₁).mono (by omega), by simpa [is_nil] using hu⟩
    unpack m
    unpack m'
    run_proc [Machine.ifNilOf, run, good.test ht, is_nil, run₁]
    simp
    rfl
  · obtain ⟨u, m₂, g₂, run₂, good₂, ext₂, hu⟩ := h₂ s v out m' g' good (hs.mono ext) (by omega)
    refine ⟨u, m₂, g₂, ?_, good₂, (ext.trans ext₂).mono (by omega), by simpa [is_nil] using hu⟩
    unpack m
    unpack m'
    run_proc [Machine.ifNilOf, run, good.test ht, is_nil, run₂]
    simp
    rfl

end

theorem does_compile (e : TreeEx) : Does (compile (Θ := Θ) M e) e.rows (e.eval ·) := by
  induction e with
  | self => exact fun s v out m g hm hs _ => ⟨s, m, g, by unpack m; run_proc [compile], hm, .refl _, hs⟩
  | nil => exact fun s v out m g hm hs _ => ⟨_, m, g, by unpack m; run_proc [compile], hm, .refl _, g.pts_nil⟩
  | hd e ih => exact ih.field true
  | tl e ih => exact ih.field false
  | cons a b iha ihb => exact iha.consOf ihb
  | ifNil c a b ihc iha ihb => exact ihc.ifNilOf iha ihb

theorem Does.rounds {e₁ : Code Θ M} {f} (he : Does e₁ k f) (fuel : Fin n → Word) (h : Good m g) (hp : g.Pts p v)
    (room : g.top + n * k ≤ M + 1) : ∃ p', ∃ m' : Mem.Val M, ∃ g',
      ⟦repeatOf M n e₁⟧ { fuel } (p, m) = .done (p', m') ∧ Good m' g' ∧ g.Ext (n * k) g' ∧
        g'.Pts p' (f^[(List.finRange n).countP (fuel · ≠ 0)] v) := by
  let count (i : ℕ) : ℕ := ((List.finRange n).take i).countP (fuel · ≠ 0)
  have count_succ (i : Fin n) : count (i + 1) = count i + if fuel i = 0 then 0 else 1 := by
    simp only [count]
    rw [List.take_add_one, List.countP_append, List.getElem?_eq_getElem (by simp)]
    split <;> simp_all
  obtain ⟨o, m', g', run, good, ext, ho⟩ := h.loop (f := fun i => ⟦repeatOf.round M e₁⟧ (fuel i, (), ())) room
    (fun i g o => g.Pts o (f^[count i] v)) (by simpa [count]) fun i o m g₁ hm _ room ho => by
      rw [count_succ]
      unpack m
      split
      next idle => exact ⟨o, _, g₁, by run_proc [repeatOf.round, idle], hm, .refl _, ho⟩
      next busy =>
        obtain ⟨o', m', g', run, rest⟩ := he o _ (fun _ => 0) _ g₁ hm ho room
        rw [Function.iterate_succ_apply']
        exact ⟨o', m', g', by run_proc [repeatOf.round, busy, run, not_false_eq_true, ite_true], rest⟩
  refine ⟨o, m', g', ?_, good, ext, by simpa [count, List.take_of_length_le] using ho⟩
  unpack m
  simp only [Machine.repeatOf, den]
  exact (congrArg (forM · _) (funext₂ fun i w => ITree.map_id' _)).trans run

/-! ## The procedures are oblivious -/

variable {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} {ξ : Θ.Lift Θ'} (a b c : Bool)

@[simp] theorem obl_xorIf : (xorIf (Θ := Θ) (M := M)).Oblivious ξ (.cons false (.cons a (.cons b .nil))) := by
  simp [xorIf]

@[simp] theorem obl_get : (get (Θ := Θ) (M := M)).Oblivious ξ (.cons false (.cons a (.cons b .nil))) := by
  simp [get]

@[simp] theorem obl_shift : (shift (Θ := Θ) (M := M)).Oblivious ξ (.cons false .nil) := by simp [shift]

@[simp] theorem obl_test : (test (Θ := Θ) (M := M)).Oblivious ξ (.cons false (.cons a .nil)) := by
  cases a <;> simp [test]

@[simp] theorem obl_alloc : (alloc (Θ := Θ) M).Oblivious ξ (.cons false (.cons a (.cons b .nil))) := by
  simp [alloc]

@[simp] theorem obl_copyMem :
    (copyMem (Θ := Θ) M).Oblivious ξ (.cons false (.cons a (.cons b (.cons c .nil)))) := by
  simp [copyMem]

@[simp] theorem obl_pushBits :
    (pushBits (Θ := Θ) M n).Oblivious ξ (.cons false (.cons false (.cons a (.cons b .nil)))) := by
  simp [pushBits, pushBits.round]

@[simp] theorem obl_readBits :
    (readBits (Θ := Θ) M n).Oblivious ξ (.cons false (.cons false (.cons a (.cons b (.cons c .nil))))) := by
  simp [readBits, readBits.round]

theorem obl_rounds {e₁ : Code Θ M} (h : e₁.Oblivious ξ (.cons false (.cons true .nil))) :
    (repeatOf M n e₁).Oblivious ξ (.cons false (.cons false (.cons a .nil))) := by
  cases a <;> simp [repeatOf, repeatOf.round, h]

end QL.Machine
