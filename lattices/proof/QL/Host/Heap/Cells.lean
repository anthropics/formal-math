/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Heap.Steps
public import QL.Tree.Heap.Collect

/-! # Cells in memory, and expressions on pointers

With numbers of `s` words a cell has `6 s + 1` words: its own address, the addresses of its two parts, and `3 s + 1`
words for the collector. The cell at the address `0` is the leaf. The address registers hold: `1` the number `s`, `2`
the first free address, `4` the address of the given tree, `5` the size of a cell. -/

public section

namespace QL.Pointer

open Crypto Crypto.Comp Crypto.Asm Asm.Code Tape Heap Bounds
open Prog (Store)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The words of a cell. -/
@[expose] def size (s : ℕ) : ℕ := 6 * s + 1

theorem size_eq (s : ℕ) : size s = 6 * s + 1 := rfl

/-- A cell ends before the later ones begin. -/
theorem cell_end_le {s p q : ℕ} (lt : p < q) : p * size s + size s ≤ q * size s :=
  (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ lt)

/-- The addresses of the cell `p` and of its parts `x`. -/
@[expose] def fields (s p : ℕ) (x : ℕ × ℕ) : List Word :=
  numWords s (p * size s) ++ (numWords s (x.1 * size s) ++ numWords s (x.2 * size s))

@[simp] theorem length_fields (s p x) : (fields s p x).length = 3 * s := by simp [fields]; omega

/-- The cells `h` lie from the address `a` on. -/
@[expose] def Laid (mem : ℕ → Word) (a s : ℕ) (h : Heap) : Prop :=
  ∀ p ≤ h.length, Lies mem (a + p * size s) (fields s p (cell h p))

/-- The address `v` belongs to the first three parts of a cell up to `n`. -/
abbrev Within (a s n v : ℕ) : Prop := ∃ p ≤ n, a + p * size s ≤ v ∧ v < a + p * size s + 3 * s

variable {mem mem' : ℕ → Word} {a s n p v : ℕ} {h : Heap} {x : ℕ × ℕ}

theorem Laid.frame (laid : Laid mem a s h) (same : ∀ v, Within a s h.length v → mem' v = mem v) : Laid mem' a s h :=
  fun p le => (laid p le).frame fun i hi => same _ ⟨p, le, by omega, by simp at hi; omega⟩

theorem Laid.parts (laid : Laid mem a s h) (le : p ≤ h.length) : Lies mem (a + p * size s) (numWords s (p * size s)) ∧
    Lies mem (a + p * size s + s) (numWords s ((cell h p).1 * size s)) ∧
      Lies mem (a + p * size s + s + s) (numWords s ((cell h p).2 * size s)) := by
  simpa only [fields, lies_append, length_numWords] using laid p le

theorem Laid.cons (laid : Laid mem a s h) (new : Lies mem (a + top h * size s) (fields s (top h) x)) :
    Laid mem a s (x :: h) := fun p le => by
  obtain rfl | lt := (show p ≤ top h from le).eq_or_lt
  · rwa [cell_top]
  · exact cell_cons (Nat.le_of_lt_succ lt) ▸ laid p (Nat.le_of_lt_succ lt)

theorem Within.lt (inside : Within a s n v) : v < a + (n + 1) * size s := by
  obtain ⟨p, le, -, lt⟩ := inside
  have := Nat.mul_le_mul_right (size s) le
  have := size_eq s
  rw [Nat.succ_mul]
  omega

/-- The store holds the cells `h` and nothing else. -/
structure Stored (s : ℕ) (h : Heap) (C : Store) : Prop where
  ordered : Ordered h
  laid : Laid C.mem 0 s h
  clean : ∀ v, ¬Within 0 s h.length v → C.mem v = 0
  width : C.aregs 1 = s
  free : C.aregs 2 = top h * size s
  words : C.aregs 5 = size s
  zero : C.aregs 11 = 0

variable {b : Bounds} {C D : Store} {N r : ℕ}

theorem Stored.of_eq (held : Stored s h C) (mem : D.mem = C.mem) (aregs : ∀ a ∈ [1, 2, 5, 11], D.aregs a = C.aregs a) :
    Stored s h D :=
  ⟨held.ordered, mem ▸ held.laid, mem ▸ held.clean, (aregs 1 (by simp)).trans held.width,
    (aregs 2 (by simp)).trans held.free, (aregs 5 (by simp)).trans held.words, (aregs 11 (by simp)).trans held.zero⟩

theorem Stored.filled_le (held : Stored s h C) : filled C ≤ (top h * size s : ℕ) :=
  Pointer.filled_le fun v le => held.clean v fun inside => by have := inside.lt; simp only [top] at le; omega

/-- The bounds suit `N` cells with numbers of `s` words. -/
structure Room (b : Bounds) (s N : ℕ) : Prop where
  pos : 0 < s
  fits : (N + 1) * size s < 2 ^ (64 * s)
  short : size s + 4 ≤ b.unit
  far : 64 * ((N + 2) * size s) ≤ b.far

theorem Room.address (room : Room b s N) (le : p ≤ N + 1) : p * size s < 2 ^ (64 * s) :=
  (Nat.mul_le_mul_right _ le).trans_lt room.fits

theorem Room.near (room : Room b s N) (le : p ≤ N + 1) : 64 * (p * size s + size s) ≤ b.far :=
  (Nat.mul_le_mul_left _ (cell_end_le (by omega))).trans room.far

theorem Room.square (room : Room b s N) : 9 * b.unit ≤ b.unit ^ 2 := by
  have := room.pos
  have := room.short
  exact (Nat.mul_le_mul_right _ (by rw [size_eq] at *; omega)).trans_eq (sq _).symm

/-- An address is loaded. -/
theorem Room.fetch {a a' : ℕ} {Q} (room : Room b s N) (le : p ≤ N + 1)
    (lies : Lies C.mem (C.aregs a') (numWords s (p * size s))) (len : C.aregs r = s) (j : ℕ)
    (below : p * size s ≤ C.aregs j) (after : Q (C.setAddr a (p * size s))) :
    b.Steps Θ (atom (.ald a (.reg a') (.reg r))) C b.unit Q := by
  have value := wordsNum_numWords (room.address le)
  have := room.short
  exact .le (.load lies (by simpa) j (value.symm ▸ below) (value.symm ▸ after)) (by simp [size] at *; omega)

theorem Stored.below (held : Stored s h C) (le : p ≤ h.length) : p * size s ≤ C.aregs 2 :=
  held.free ▸ Nat.mul_le_mul_right _ (Nat.le_succ_of_le le)

/-! ## Expressions -/

/-- A new cell for the trees at the registers `r` and `r + 1`; `r` gets its address. -/
@[expose] def alloc (r : ℕ) : Code Ω Ξ :=
  (point 8 2 ;; retreat 8 5 ;; point 9 2 ;; often 1 carry ;; point 9 2 ;; bump 1 5) ;;
    (point 8 r ;; advance 9 1 ;; often 1 carry ;; point 8 (r + 1) ;; often 1 carry) ;; point r 2 ;; advance 2 5

/-- The value of an expression; the register `r` gets its address. -/
@[expose] def evalC : ℕ → TreeEx → Code Ω Ξ
  | r, .self => point r 4
  | r, .nil => point r 11
  | r, .hd e => evalC r e ;; advance r 1 ;; atom (.ald r (.reg r) (.reg 1))
  | r, .tl e => evalC r e ;; advance r 1 ;; advance r 1 ;; atom (.ald r (.reg r) (.reg 1))
  | r, .cons x y => evalC r x ;; evalC (r + 1) y ;; alloc r
  | r, .ifNil t x y => evalC r t ;; ite (.eq (.reg r) (.reg 11)) (evalC r x) (evalC r y)

theorem steps_alloc (held : Stored s h C) (room : Room b s N) (few : h.length < N) (high : 20 ≤ r)
    (left : C.aregs r = x.1 * size s) (right : C.aregs (r + 1) = x.2 * size s) (old : x.1 ≤ h.length ∧ x.2 ≤ h.length) :
    b.Steps Θ (alloc r) C (40 * b.unit ^ 2) fun D => Stored s (x :: h) D ∧ D.aregs r = top h * size s ∧
      ∀ a ∉ [2, 7, 8, 9, 10, r], D.aregs a = C.aregs a := by
  obtain ⟨ordered, laid, clean, width, free, words, zero⟩ := held
  have short := room.short
  have wide := size_eq s
  have near := room.near (p := top h) (by simp [top]; omega)
  have below {p} (le : p ≤ h.length) : p * size s + size s ≤ top h * size s := cell_end_le (Nat.lt_succ_of_le le)
  have last : top h * size s - size s = h.length * size s := by rw [top, Nat.succ_mul, Nat.add_sub_cancel]
  have unit := room.square
  have own {p} (le : p ≤ h.length) {l : List Word} : Lies (writeAt C.mem (top h * size s) l) (p * size s)
      (numWords s (p * size s)) := (by simpa using (laid.parts le).1 : Lies _ _ _).frame fun i hi =>
    writeAt_outside _ _ _ (.inl (by have := below le; simp at hi; omega))
  refine .seq (k₁ := 18 * b.unit + 18 * b.unit ^ 2) (.seq (k₁ := b.unit) (.point (.seq (k₁ := 6 * b.unit)
    ((steps_retreat (N := size s) (by simpa) (by simpa) (by omega)).mono fun E ⟨⟨mem, kept⟩, eight⟩ =>
      .seq (k₁ := b.unit) (.point (.seq (k₁ := 9 * b.unit) ((steps_copy (N := s) (l := numWords s (h.length * size s))
        (by simp [kept, width]) (by simp [kept, zero]) (by omega) ?_ (by simp) ?_ ?_).mono fun F ⟨⟨mem₁, kept₁⟩, _⟩ =>
          .seq (k₁ := b.unit) (.point ((steps_bump (N := s) (Z := size s) (v := h.length * size s)
            (by simp [kept₁, kept, width]) (by simp [kept₁, kept, zero]) (by omega) ?_ ?_
            (by simp [kept₁, kept, words]) (by omega)).mono fun G ⟨mem₂, kept₂⟩ => ?_)))))))))
  · simpa [mem, eight, free, last] using (laid.parts le_rfl).1
  · have := below le_rfl
    simp [eight, free, last, kept]
    omega
  · simp [eight, free, last, kept]
    have := below le_rfl
    omega
  · simpa [mem₁, kept₁, kept, free] using lies_writeAt ..
  · simp [kept₁, kept, free]
    omega
  replace mem₂ : G.mem = writeAt C.mem (top h * size s) (numWords s (top h * size s)) := by
    simpa [mem₁, mem, kept₁, kept, free, writeAt_over, ← Nat.succ_mul, top] using mem₂
  have same a (ha : a ∉ [7, 8, 9, 10]) : G.aregs a = C.aregs a := by kept_by ha [kept₂ a, kept₁ a, kept a]
  have nine : G.aregs 9 = top h * size s := by simp [kept₂, kept₁, kept, free]
  clear kept kept₁ kept₂ mem mem₁
  have here : r ∉ [7, 8, 9, 10] ∧ r + 1 ∉ [7, 8, 9, 10] := by simp; omega
  have first := below old.1
  have second := below old.2
  refine .seq (k₁ := 26 * b.unit) (.seq (k₁ := b.unit) (.point (.seq (k₁ := 6 * b.unit)
    ((steps_advance (N := s) (by simp [same, width]) (by simp [same, zero]) (by omega) (by simp [nine]; omega)).mono
      fun E ⟨⟨mem, kept⟩, place⟩ => .seq (k₁ := 9 * b.unit) ((steps_copy (N := s) (l := numWords s (x.1 * size s))
        (by simp [kept, same, width]) (by simp [kept, same, zero]) (by omega)
        (by simpa [kept, same r here.1, left, mem, mem₂] using own old.1) (by simp)
        (by simp [kept, same r here.1, left, place, nine]; omega)
            (by simp [kept, same r here.1, left, place, nine]; omega)
          ).mono fun F ⟨⟨mem₁, kept₁⟩, place₁⟩ => ?_)))))
  replace mem₁ : F.mem = writeAt C.mem (top h * size s) (numWords s (top h * size s) ++ numWords s (x.1 * size s)) := by
    simpa [mem, mem₂, place, nine, ← writeAt_append] using mem₁
  have same₁ a (ha : a ∉ [7, 8, 9, 10]) : F.aregs a = C.aregs a := by kept_by ha [kept₁ a, kept a, same a]
  replace place₁ : F.aregs 9 = top h * size s + s + s := by simpa [place, nine] using place₁
  refine .seq (k₁ := b.unit) (.point ((steps_copy (N := s) (l := numWords s (x.2 * size s)) (by simp [same₁, width])
    (by simp [same₁, zero]) (by omega) (by simpa [same₁ _ here.2, right, mem₁] using own old.2) (by simp)
    (by simp [same₁ _ here.2, right, place₁]; omega) (by simp [same₁ _ here.2, right, place₁]; omega)).mono
      fun H ⟨⟨mem₃, kept₃⟩, _⟩ => ?_))
  replace mem₃ : H.mem = writeAt C.mem (top h * size s) (fields s (top h) x) := by
    rw [mem₃, fields, ← List.append_assoc, ← writeAt_append]
    simp [mem₁, place₁, Nat.add_assoc]
  have same₃ a (ha : a ∉ [7, 8, 9, 10]) : H.aregs a = C.aregs a := by kept_by ha [kept₃ a, same₁ a]
  have other : 2 ≠ r ∧ 5 ≠ r ∧ 11 ≠ r ∧ 1 ≠ r := by omega
  refine .seq (k₁ := b.unit) (.point ((steps_advance (N := size s) (by simp [other, same₃, words])
    (by simp [other, same₃, zero]) (by omega) (by simp [other, same₃, free]; omega)).mono
      fun J ⟨⟨mem₄, kept₄⟩, two⟩ => ⟨⟨⟨old.1, old.2, ordered⟩, ?_, fun v out => ?_,
          by simp [kept₄, other, same₃, width],
        by simp [two, other, same₃, free, top, Nat.succ_mul], by simp [kept₄, other, same₃, words],
        by simp [kept₄, other, same₃, zero]⟩, by rw [kept₄ r (by simp; omega)]; simp [same₃, free],
        fun a ha => by kept_by ha [kept₄ a, same₃ a]⟩))
  · rw [mem₄, Store.setAddr_mem, mem₃]
    exact (laid.frame fun v inside => writeAt_outside _ _ _ (.inl (by simpa [top] using inside.lt))).cons
      (by simpa using lies_writeAt ..)
  · rw [mem₄, Store.setAddr_mem, mem₃, writeAt_outside _ _ _ (by_contra fun inside => out ⟨top h, le_rfl, by
      simp at inside; omega⟩), clean v fun ⟨p, le, inside⟩ => out ⟨p, le.trans (Nat.le_succ _), inside⟩]

/-- The heap grows by `g`, and the register `r` points to the value. -/
theorem steps_evalC (e : TreeEx) (held : Stored s h C) (room : Room b s N) (few : h.length + e.rows ≤ N) (high : 20 ≤ r)
    (given : C.aregs 4 = p * size s) (le : p ≤ h.length) : b.Steps Θ (evalC r e) C (20 * b.unit ^ 2 * e.steps) fun D =>
      ∃ g q, Stored s (g ++ h) D ∧ g.length ≤ e.rows ∧ D.aregs r = q * size s ∧ q ≤ (g ++ h).length ∧
        tree (g ++ h) q = e.eval (tree h p) ∧ ∀ a < r, a ∉ [2, 7, 8, 9, 10] → D.aregs a = C.aregs a := by
  have short := room.short
  have wide := size_eq s
  have unit := room.square
  have set {h C v r} (held : Stored s h C) (high : 20 ≤ r) : Stored s h (C.setAddr r v) :=
    held.of_eq rfl fun a ha => Function.update_of_ne (by simp at ha; omega) ..
  have forth {h C r q} (held : Stored s h C) (high : 20 ≤ r) (far : q + s ≤ b.far) (at' : C.aregs r = q) :
      b.Steps Θ (advance r 1) C (6 * b.unit) fun D => Stored s h D ∧ D.aregs r = q + s ∧
        ∀ a < r, a ∉ [2, 7, 8, 9, 10] → D.aregs a = C.aregs a :=
    (steps_advance held.width held.zero (by omega) (at' ▸ far)).mono fun _ ⟨same, moved⟩ =>
      ⟨held.of_eq same.mem fun a ha => same.aregs a (by simp at ha ⊢; omega), at' ▸ moved,
        fun a lt ha => same.aregs a (by simp at ha ⊢; omega)⟩
  induction e generalizing h C r p with
  | self =>
    exact .le (k₁ := b.unit) (.point ⟨[], p, set held high, le_rfl, by simpa, le, rfl, fun a lt _ => by simp [lt.ne]⟩)
      (by simp [TreeEx.steps]; omega)
  | nil =>
    exact .le (k₁ := b.unit) (.point ⟨[], 0, set held high, le_rfl, by simp [held.zero], Nat.zero_le _, tree_zero,
      fun a lt _ => by simp [lt.ne]⟩) (by simp [TreeEx.steps]; omega)
  | hd e ih =>
    rw [TreeEx.steps, Nat.mul_add]
    refine (ih held few high given le).bind fun D ⟨g, q, held', more, at', inside, value, kept⟩ => ?_
    have small : (g ++ h).length ≤ N := by simp [TreeEx.rows] at few ⊢; omega
    have near := room.near (p := q) (by omega)
    obtain ⟨left, -, head, -⟩ := cell_spec held'.ordered inside
    refine (forth held' high (by omega) at').bind fun E ⟨held₁, at₁, kept₁⟩ => .le (k₁ := b.unit) ?_
    exact room.fetch (p := (cell (g ++ h) q).1) (by omega) (by simpa [at₁] using (held₁.laid.parts inside).2.1)
        held₁.width 2
      (held₁.below left) ⟨g, _,
      set held₁ high, more, by simp, left, head.trans (congrArg _ value),
      fun a lt ha => by simp [lt.ne, kept₁ a lt ha, kept a lt ha]⟩
  | tl e ih =>
    rw [TreeEx.steps, Nat.mul_add]
    refine (ih held few high given le).bind fun D ⟨g, q, held', more, at', inside, value, kept⟩ => ?_
    have small : (g ++ h).length ≤ N := by simp [TreeEx.rows] at few ⊢; omega
    have near := room.near (p := q) (by omega)
    obtain ⟨-, right, -, tail⟩ := cell_spec held'.ordered inside
    refine (forth held' high (by omega) at').bind fun E ⟨held₁, at₁, kept₁⟩ =>
      (forth held₁ high (by omega) at₁).bind fun F ⟨held₂, at₂, kept₂⟩ => .le (k₁ := b.unit) ?_
    exact room.fetch (p := (cell (g ++ h) q).2) (by omega) (by simpa [at₂] using (held₂.laid.parts inside).2.2)
        held₂.width 2
      (held₂.below right) ⟨g, _,
      set held₂ high, more, by simp, right, tail.trans (congrArg _ value),
      fun a lt ha => by simp [lt.ne, kept₂ a lt ha, kept₁ a lt ha, kept a lt ha]⟩
  | cons x y ihx ihy =>
    rw [TreeEx.steps, Nat.mul_add, Nat.mul_add]
    rw [TreeEx.rows] at few
    refine (ihx held (by omega) high given le).bind fun D ⟨g, q, held', more, at', inside, value, kept⟩ =>
      (ihy (p := p) held' (by simp; omega) (by omega) ((kept 4 (by omega) (by simp)).trans given)
        (by simp; omega)).bind fun E ⟨g', q', held₁, more', at₁, inside', value', kept₁⟩ => ?_
    refine (steps_alloc (x := (q, q')) held₁ room (by simp; omega) high
      ((kept₁ r (by omega) (by simp; omega)).trans at') at₁ ⟨by simp at inside ⊢; omega, inside'⟩).mono
      fun F ⟨held₂, at₂, kept₂⟩ => ⟨(q, q') :: (g' ++ g), _, by simpa using held₂, by simp [TreeEx.rows]; omega, at₂,
        by simp [top], ?_, fun a lt ha => ?_⟩
    · rw [List.cons_append, List.append_assoc, tree_top, tree_append inside, value, value', tree_append le, TreeEx.eval]
    · rw [kept₂ a (by simp at ha ⊢; omega), kept₁ a (by omega) ha, kept a lt ha]
  | ifNil t x y iht ihx ihy =>
    rw [TreeEx.steps, Nat.mul_add, Nat.mul_add]
    rw [TreeEx.rows] at few
    refine (iht held (by omega) high given le).bind fun D ⟨g, q, held', more, at', inside, value, kept⟩ => ?_
    have test : D.aregs r = D.aregs 11 ↔ t.eval (tree h p) = .nil := by
      rw [← value, tree_eq_nil inside, at', held'.zero]; simp [size]
    have four := (kept 4 (by omega) (by simp)).trans given
    have first := Nat.mul_le_mul_left (20 * b.unit ^ 2) (le_max_left x.steps y.steps)
    have second := Nat.mul_le_mul_left (20 * b.unit ^ 2) (le_max_right x.steps y.steps)
    by_cases none : t.eval (tree h p) = .nil
    on_goal 1 => refine .ite_pos (test.2 none) ((ihx (p := p) held' (by simp; omega) high four (by simp; omega)).mono
        ?_)
    on_goal 2 =>
      refine .ite_neg (mt test.1 none) ((ihy (p := p) held' (by simp; omega) high four (by simp; omega)).mono ?_)
    all_goals
      exact fun E ⟨g', q', held₁, more', at₁, inside', value', kept₁⟩ => ⟨g' ++ g, q', by simpa using held₁,
        by simp [TreeEx.rows]; omega, at₁, by simpa using inside',
        by simpa [TreeEx.eval, none, tree_append le] using value',
        fun a lt ha => (kept₁ a lt ha).trans (kept a lt ha)⟩

end QL.Pointer
