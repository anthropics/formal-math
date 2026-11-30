/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Heap.Search

/-! # The collector

The cells that the given tree needs are marked. Each of them is copied behind the old cells, unless the search tree
has an equal cell. Then the new cells are moved to the place of the old ones. The registers `12` to `14` hold the
address, the number `s'` and the size of the new cells, `16` the first free address, `15` the cell whose turn it is. -/

public section

namespace QL.Pointer

open Crypto Crypto.Comp Crypto.Asm Asm.Code Tape Heap Packed Bounds
open Prog (Store)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-! ## The text -/

/-- `a := a + 3 n` -/
@[expose] def skipParts (a n : ℕ) : Code Ω Ξ := advance a n ;; advance a n ;; advance a n

/-- The cell at the register `a` is marked with `v`. -/
@[expose] def flag (a : ℕ) (v : Word) : Code Ω Ξ := point 9 a ;; skipParts 9 1 ;; atom (.st (.reg 9) (.lit v))

/-- From the newest cell down, the parts of marked cells are marked. -/
@[expose] def markC : Code Ω Ξ :=
  flag 4 1 ;; point 15 2 ;; whileNot (.eq (.reg 15) (.reg 5)) (retreat 15 5 ;; point 9 15 ;; skipParts 9 1 ;;
    atom (.ld 0 (.reg 9)) ;; ite (.zero 0) skip (point 7 15 ;; advance 7 1 ;; advance 7 1 ;;
      atom (.ald 6 (.reg 7) (.reg 1)) ;; flag 6 1 ;; retreat 7 1 ;; atom (.ald 6 (.reg 7) (.reg 1)) ;; flag 6 1)) ;;
    flag 11 0

/-- Numbers get one word more if the last address needs all words. -/
@[expose] def widenC : Code Ω Ξ :=
  (point 9 2 ;; retreat 9 5 ;; advance 9 1 ;; atom (.asub 9 (.lit 1)) ;; atom (.ld 0 (.reg 9)) ;; point 13 1 ;;
    ite (.zero 0) skip (atom (.aadd 13 (.lit 1)))) ;;
  point 14 13 ;; advance 14 13 ;; advance 14 13 ;; skipParts 14 13 ;; atom (.aadd 14 (.lit 1))

/-- The register `r` gets the new address of the next part of the old cell at the register `7`. -/
@[expose] def part (r : ℕ) : Code Ω Ξ :=
  advance 7 1 ;; atom (.ald 8 (.reg 7) (.reg 1)) ;; skipParts 8 1 ;; atom (.ald r (.reg 8) (.reg 13))

/-- The next bit of the key says to which side of the node `19` the search goes on. The first free word holds the
bits that are left of the word before the register `18`, the register `22` their number. -/
@[expose] def descend : Code Ω Ξ :=
  (point 17 19 ;; skipParts 17 1 ;; advance 17 1 ;; atom (.aadd 17 (.lit 1))) ;;
    ite (.eq (.reg 22) (.reg 11)) (atom (.ld 0 (.reg 18)) ;; atom (.st (.reg 16) (.reg 0)) ;;
      atom (.aadd 18 (.lit 1)) ;; atom (.aset 22 (.lit 64))) skip ;;
    atom (.ld 0 (.reg 16)) ;; atom (.op .urem 1 (.reg 0) (.lit 2)) ;; atom (.op .udiv 0 (.reg 0) (.lit 2)) ;;
    atom (.st (.reg 16) (.reg 0)) ;; atom (.asub 22 (.lit 1)) ;; ite (.zero 1) skip (advance 17 1)

/-- The search for the parts in the registers `20` and `21`, from the place `17`; `19` gets the node, or zero. -/
@[expose] def search : Code Ω Ξ :=
  whileNot (.eq (.reg 25) (.reg 11)) (atom (.ald 19 (.reg 17) (.reg 1)) ;; ite (.eq (.reg 19) (.reg 11)) (point 25 11)
    ((point 7 19 ;; part 23 ;; part 24) ;;
      ite (.eq (.reg 23) (.reg 20)) (ite (.eq (.reg 24) (.reg 21)) (point 25 11) descend) descend))

/-- The new address of the next part of the old cell at the register `7` is copied. -/
@[expose] def forward : Code Ω Ξ := advance 7 1 ;; atom (.ald 8 (.reg 7) (.reg 1)) ;; skipParts 8 1 ;; often 13 carry

/-- The new cell is kept, and the old one becomes a node. -/
@[expose] def keep : Code Ω Ξ :=
  (point 8 16 ;; retreat 8 14 ;; point 9 16 ;; often 13 carry ;; point 9 16 ;; bump 13 14) ;;
    (point 8 15 ;; point 9 17 ;; often 1 carry) ;; point 8 16 ;; advance 16 14 ;; atom (.aadd 3 (.lit 1))

/-- A marked cell gets its new place; the register `6` points to the words for it. -/
@[expose] def placeC : Code Ω Ξ :=
  ((point 9 16 ;; advance 9 13 ;; point 18 9 ;; point 7 15 ;; forward ;; forward) ;;
      point 7 15 ;; part 20 ;; part 21) ;;
    (point 17 5 ;; retreat 17 1 ;; retreat 17 1 ;; point 22 11 ;; point 25 5 ;; search) ;;
    ite (.eq (.reg 19) (.reg 11)) keep (point 8 19 ;; skipParts 8 1) ;; point 9 6 ;; often 13 carry

/-- From the oldest cell up, the marked cells are copied; the register `3` counts the new cells. -/
@[expose] def copyC : Code Ω Ξ :=
  point 12 2 ;; point 16 2 ;; advance 16 14 ;; point 3 11 ;; atom (.aadd 3 (.lit 1)) ;; point 15 5 ;;
    whileNot (.eq (.reg 15) (.reg 12))
      (point 6 15 ;; skipParts 6 1 ;; atom (.ld 0 (.reg 6)) ;; ite (.zero 0) skip placeC ;; advance 15 5)

/-- The new cells are moved down, and what lies behind them is cleared. -/
@[expose] def moveC : Code Ω Ξ :=
  point 8 12 ;; point 9 11 ;; whileNot (.eq (.reg 8) (.reg 16)) carry ;; point 2 9 ;; advance 16 14 ;;
    whileNot (.eq (.reg 9) (.reg 16)) wipe ;; point 1 13 ;; point 5 14

/-- The collector. -/
@[expose] def collectC : Code Ω Ξ :=
  widenC ;; markC ;; copyC ;; (point 8 4 ;; skipParts 8 1 ;; atom (.ald 4 (.reg 8) (.reg 13))) ;; moveC

variable {b : Bounds} {C D : Store} {mem mem' : ℕ → Word} {a n N N' s s' p q i v B : ℕ} {h g : Heap} {M f : List ℕ}
  {x y : ℕ × ℕ}

private theorem steps_skipParts (times : C.aregs n = N) (zero : C.aregs 11 = 0) (short : N ≤ b.unit)
    (far : C.aregs a + 3 * N ≤ b.far) (free : a ≠ 10 ∧ a ≠ 11 ∧ n ≠ a ∧ n ≠ 10 := by omega) :
    b.Steps Θ (skipParts a n) C (18 * b.unit) fun D => Changed C [a, 10] C.mem D ∧ D.aregs a = C.aregs a + 3 * N := by
  have other : n ∉ [a, 10] ∧ 11 ∉ [a, 10] := by simp; omega
  refine .bind (steps_advance times zero short (by omega)) fun D ⟨one, at₁⟩ => .bind (steps_advance
    ((one.aregs n other.1).trans times) ((one.aregs _ other.2).trans zero) short (by omega)) fun E ⟨two, at₂⟩ => ?_
  exact .mono (steps_advance ((two.aregs n other.1).trans ((one.aregs n other.1).trans times))
    ((two.aregs _ other.2).trans ((one.aregs _ other.2).trans zero)) short (by omega)) fun F ⟨three, at₃⟩ =>
      ⟨⟨three.mem.trans (two.mem.trans one.mem), fun r hr => (three.aregs r hr).trans ((two.aregs r hr).trans
        (one.aregs r hr))⟩, by omega⟩

private theorem steps_flag {w} (room : Room b s N) (width : C.aregs 1 = s) (zero : C.aregs 11 = 0)
    (here : C.aregs a = p * size s) (le : p ≤ N) :
    b.Steps Θ (flag a w) C (20 * b.unit) (Changed C [9, 10] (writeAt C.mem (p * size s + 3 * s) [w])) := by
  have := room.short
  have := room.near (p := p) (by omega)
  have := size_eq s
  exact .seq (k₁ := b.unit) (.point (.bind (steps_skipParts (N := s) (by simpa) (by simpa) (by omega)
    (by simp [here]; omega)) fun D ⟨same, place⟩ => .le (k₁ := 1) (.st
      ⟨by simp [same.mem, place, here], fun r hr => by kept_by hr [same.aregs r]⟩)))

/-! ## The old cells -/

/-- The cells up to `i` show their new places `f`, the others whether they are in `M`. -/
private structure Passed (s s' : ℕ) (h : Heap) (M : List ℕ) (i : ℕ) (f : List ℕ) (mem : ℕ → Word) : Prop where
  old : Laid mem 0 s h
  done : ∀ p ≤ i, Lies mem (p * size s + 3 * s) (numWords s' (moved f p * size s'))
  todo : ∀ p, i < p → p ≤ h.length → Lies mem (p * size s + 3 * s) ((if p ∈ M then 1 else 0) :: .replicate (3 * s) 0)

private theorem moved_cons (len : f.length = i) (le : p ≤ i) : moved (q :: f) p = moved f p := by
  simp [moved, len, Nat.succ_sub le]

private theorem Passed.frame (passed : Passed s s' h M i f mem) (le : i ≤ h.length) (wide : s' ≤ s + 1)
    (same : ∀ v < top h * size s, mem' v = mem v) : Passed s s' h M i f mem' := by
  have := size_eq s
  have below {p} (le : p ≤ h.length) : p * size s + size s ≤ top h * size s := cell_end_le (Nat.lt_succ_of_le le)
  exact ⟨passed.old.frame fun v inside => same v (by simpa [top] using inside.lt),
    fun p hp => (passed.done p hp).frame fun j hj => same _ (by have := below (hp.trans le); simp at hj; omega),
    fun p lt hp => (passed.todo p lt hp).frame fun j hj => same _ (by have := below hp; simp at hj; omega)⟩

private theorem Passed.next (passed : Passed s s' h M i f mem) (len : f.length = i) (wide : s' ≤ s + 1) :
    Passed s s' h M (i + 1) (q :: f) (writeAt mem ((i + 1) * size s + 3 * s) (numWords s' (q * size s'))) := by
  have := size_eq s
  have off {p a l} (ne : p ≠ i + 1) (lies : Lies mem a l) (low : p * size s ≤ a)
      (high : a + l.length ≤ p * size s + size s) :
      Lies (writeAt mem ((i + 1) * size s + 3 * s) (numWords s' (q * size s'))) a l :=
    lies.frame fun j hj => writeAt_outside _ _ _ (by have := apart (s := s) ne; simp; omega)
  refine ⟨passed.old.frame ?_, fun p hp => ?_, fun p lt hp =>
    off (p := p) (by omega) (passed.todo p (by omega) hp) (by omega) (by simp; omega)⟩
  · rintro v ⟨p, -, low, high⟩
    refine writeAt_outside _ _ _ ?_
    obtain rfl | ne := eq_or_ne p (i + 1)
    · omega
    · have := apart (s := s) ne; simp; omega
  · obtain rfl | lt := hp.eq_or_lt
    · simpa [moved, len] using lies_writeAt ..
    · rw [moved_cons len (Nat.le_of_lt_succ lt)]
      exact off lt.ne (passed.done p (by omega)) (by omega) (by simp; omega)

/-- The marks `M` are set. -/
private def flagged (mem : ℕ → Word) (s : ℕ) (M : List ℕ) : ℕ → Word :=
  M.foldr (fun p m => writeAt m (p * size s + 3 * s) [1]) mem

open Classical in
private theorem flagged_apply : flagged mem s M v = if ∃ p ∈ M, v = p * size s + 3 * s then 1 else mem v := by
  induction M with
  | nil => simp [flagged]
  | cons p M ih =>
    rw [show flagged mem s (p :: M) = writeAt (flagged mem s M) _ [1] from rfl, writeAt_single_ite, ih]
    by_cases here : v = p * size s + 3 * s <;> simp [here]

private theorem flagged_of_lt (low : p * size s ≤ v) (high : v < p * size s + size s) (ne : v ≠ p * size s + 3 * s) :
    flagged mem s M v = mem v := by
  rw [flagged_apply, ite_eq_right]
  rintro ⟨q, -, rfl⟩
  have := size_eq s
  obtain rfl | other := eq_or_ne p q
  exacts [ne rfl, by have := apart (s := s) other; omega]

private theorem flagged_mark (zero : mem (p * size s + 3 * s) = 0) :
    flagged mem s M (p * size s + 3 * s) = if p ∈ M then 1 else 0 := by
  rw [flagged_apply, zero]
  congr
  exact propext ⟨fun ⟨q, mem, e⟩ => (Nat.eq_of_mul_eq_mul_right (show 0 < size s from s.succ_pos.trans_le (by
    rw [size_eq]; omega)) (Nat.add_right_cancel e)).symm ▸ mem, fun mem => ⟨p, mem, rfl⟩⟩

private theorem Stored.spare (held : Stored s h C) (low : p * size s + 3 * s ≤ v) (high : v < p * size s + size s) :
    C.mem v = 0 := held.clean v fun ⟨q, _, _, _⟩ => by
  obtain rfl | other := eq_or_ne p q
  exacts [by omega, by have := apart (s := s) other; have := size_eq s; omega]

private theorem steps_markC (held : Stored s h C) (room : Room b s N) (few : h.length ≤ N)
    (root : C.aregs 4 = p * size s)
    (le : p ≤ h.length) (wide : s' ≤ s + 1) : b.Steps Θ markC C (20 * b.unit ^ 2 * (h.length + 1)) fun D =>
      Passed s s' h (Packed.marks (h, p)) 0 [] D.mem ∧ Lies D.mem (place s (0, false)) (numWords s 0) ∧
          (∀ v, top h * size s ≤ v → D.mem v = 0) ∧
        ∀ a ∉ [6, 7, 9, 10, 15], D.aregs a = C.aregs a := by
  have short := room.short
  have words := size_eq s
  have pos := room.pos
  have unit := room.square
  let marked (i : ℕ) : List ℕ := ((h.take i).foldl mark (h.length, [p])).2
  have state i (le : i ≤ h.length) : ((h.take i).foldl mark (h.length, [p])).1 = h.length - i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.take_succ_eq_append_getElem le, List.foldl_concat, mark, ih (by omega), Nat.sub_sub]
  have laid i : Laid (flagged C.mem s (marked i)) 0 s h :=
    held.laid.frame fun v ⟨q, _, _, _⟩ => flagged_of_lt (p := q) (by omega) (by omega) (by omega)
  have rounds := Nat.mul_le_mul_right h.length (show 120 * b.unit + 2 ≤ 20 * b.unit ^ 2 by omega)
  rw [Nat.mul_succ]
  refine .bind (steps_flag room held.width held.zero root (by omega)) fun D ⟨mem, kept⟩ => .seq (k₁ := b.unit) (.point
    (.bind (steps_while (N := h.length) (j := 120 * b.unit) (fun i E => Changed C [6, 7, 9, 10, 15]
      (flagged C.mem s (marked i)) E ∧ E.aregs 15 = (h.length - i + 1) * size s)
      ⟨⟨mem, fun r hr => by kept_by hr [kept r]⟩, by simp [kept, held.free, top]⟩
      (fun i le E ⟨same, cursor⟩ => ?_) fun i lt E ⟨same, cursor⟩ => ?_) fun E ⟨same, _⟩ => ?_))
  · simp [cursor, same.aregs, held.words, Nat.succ_mul, show size s ≠ 0 by omega]
    omega
  · obtain ⟨j, hj⟩ : ∃ j, j = h.length - i := ⟨_, rfl⟩
    have next : marked (i + 1) = if j ∈ marked i then (cell h j).1 :: (cell h j).2 :: marked i else marked i := by
      simp only [marked]
      rw [List.take_succ_eq_append_getElem lt, List.foldl_concat, mark, state i lt.le, ← hj, cell,
        show h.length - j = i by omega, List.getD_eq_getElem _ _ lt]
    have near := room.near (p := j) (by omega)
    obtain ⟨left, right, -⟩ := cell_spec held.ordered (show j ≤ h.length by omega)
    obtain ⟨-, head, tail⟩ := (laid i).parts (p := j) (by omega)
    have one := (same.aregs 1 (by simp)).trans held.width
    have zero := (same.aregs 11 (by simp)).trans held.zero
    rw [← hj] at cursor
    refine .bind (steps_retreat ((same.aregs 5 (by simp)).trans held.words) zero (by omega))
      fun F ⟨⟨mem₁, kept₁⟩, at₁⟩ => ?_
    replace at₁ : F.aregs 15 = j * size s := by rw [at₁, cursor, Nat.succ_mul, Nat.add_sub_cancel]
    refine .seq (k₁ := b.unit) (.point (.bind (steps_skipParts (N := s) (by simp [kept₁, one]) (by simp [kept₁, zero])
      (by omega) (by simp [at₁]; omega)) fun G ⟨⟨mem₂, kept₂⟩, at₂⟩ => .seq (k₁ := 1) (.ld ?_)))
    have word : G.mem (G.aregs 9) = if j ∈ marked i then 1 else 0 := by
      simpa [mem₂, mem₁, same.mem, at₂, at₁] using flagged_mark (held.spare (p := j) le_rfl (by omega))
    have old a (ha : a ∉ [6, 7, 9, 10, 15]) : G.aregs a = C.aregs a := by kept_by ha [kept₂ a, kept₁ a, same.aregs a]
    replace mem₂ : G.mem = flagged C.mem s (marked i) := by simp [mem₂, mem₁, same.mem]
    have here : G.aregs 15 = j * size s := by simp [kept₂, at₁]
    have back : h.length - (i + 1) + 1 = j := by omega
    rw [next, back]
    clear kept₁ kept₂ kept
    by_cases on : j ∈ marked i
    swap
    · exact .ite_pos (by simp [word, on]) (.skip ⟨⟨by simp [on, mem₂], old⟩, here⟩)
    refine .ite_neg (by simp [word, on]) (.seq (k₁ := b.unit) (.point (.bind (steps_advance (N := s)
      (by simp [old, held.width]) (by simp [old, held.zero]) (by omega) (by simp [here]; omega))
        fun H ⟨⟨mem₃, kept₃⟩, at₃⟩ => .bind (steps_advance (N := s) (by simp [kept₃, old, held.width])
          (by simp [kept₃, old, held.zero]) (by omega) (by simp [at₃, here]; omega))
            fun J ⟨⟨mem₄, kept₄⟩, at₄⟩ => ?_)))
    refine .seq (k₁ := b.unit) (room.fetch (p := (cell h j).2) (by omega)
      (by simpa [mem₄, mem₃, mem₂, at₄, at₃, here] using tail) (by simp [kept₄, kept₃, old, held.width]) 2
      (by simpa [kept₄, kept₃, old] using held.below right)
          (.bind (steps_flag (p := (cell h j).2) room (by simp [kept₄, kept₃, old, held.width])
        (by simp [kept₄, kept₃, old, held.zero]) (by simp) (by omega)) fun K ⟨mem₅, kept₅⟩ =>
          .bind (steps_retreat (N := s) (by simp [kept₅, kept₄, kept₃, old, held.width])
            (by simp [kept₅, kept₄, kept₃, old, held.zero]) (by omega)) fun L ⟨⟨mem₆, kept₆⟩, at₆⟩ => ?_))
    replace mem₆ : L.mem = flagged C.mem s ((cell h j).2 :: marked i) := by
      simp [mem₆, mem₅, mem₄, mem₃, mem₂, flagged]
    have old₆ a (ha : a ∉ [6, 7, 9, 10]) : L.aregs a = G.aregs a := by kept_by ha [kept₆ a, kept₅ a, kept₄ a, kept₃ a]
    refine .seq (k₁ := b.unit) (room.fetch (p := (cell h j).1) (by omega) ?_ (by simp [old₆, old, held.width]) 2
      (by simpa [old₆, old] using held.below left) (.mono
          (steps_flag (p := (cell h j).1) room (by simp [old₆, old, held.width]) (by simp [old₆, old, held.zero])
        (by simp) (by omega)) fun P ⟨mem₇, kept₇⟩ => ⟨⟨by simp [mem₇, mem₆, on, flagged],
          fun a ha => by kept_by ha [kept₇ a, old₆ a, old a]⟩, by simp [kept₇, old₆, here]⟩))
    rw [mem₆, show L.aregs 7 = 0 + j * size s + s by simp [at₆, kept₅, at₄, at₃, here]]
    exact head.frame fun k hk => (flagged_of_lt (p := j) (by omega) (by simp at hk; omega) (by simp at hk; omega)).trans
      (flagged_of_lt (p := j) (by omega) (by simp at hk; omega) (by simp at hk; omega)).symm
  have all : marked h.length = Packed.marks (h, p) := by simp [marked, Packed.marks]
  have low := (Fits.marking (z := (h, p)) ⟨held.ordered, le, le_rfl⟩ List.prefix_rfl rfl).2.2
  refine .mono (steps_flag (p := 0) room ((same.aregs 1 (by simp)).trans held.width)
      ((same.aregs 11 (by simp)).trans held.zero)
    (by simp [same.aregs, held.zero]) (by omega)) fun F ⟨mem₁, kept₁⟩ =>
      ⟨?_, ?_, fun v hv => ?_, fun a ha => by kept_by ha [kept₁ a, same.aregs a]⟩
  all_goals rw [mem₁, same.mem, all]
  · refine ⟨(all ▸ laid h.length).frame fun v ⟨q, _, _, _⟩ => writeAt_outside _ _ _ ?old, fun q hq => ?done,
      fun q lt hq => ?todo⟩
    case old =>
      obtain rfl | other := eq_or_ne q 0
      exacts [by omega, by have := apart (s := s) other; simp; omega]
    case done =>
      obtain rfl := Nat.le_zero.1 hq
      refine lies_iff.2 fun k hk => ?_
      simp only [moved, List.getD_nil, Nat.zero_mul, numWords_zero, List.getElem_replicate, writeAt_single_ite]
      split
      exacts [rfl, (flagged_of_lt (p := 0) (by omega) (by simp at hk; omega) (by omega)).trans
        (held.spare (p := 0) (by omega) (by simp at hk; omega))]
    case todo =>
      have far := apart (s := s) lt.ne
      refine lies_cons.2 ⟨(writeAt_single_ne _ (by omega) _).trans
          (flagged_mark (held.spare (p := q) le_rfl (by omega))),
        lies_iff.2 fun k hk => ?_⟩
      rw [List.length_replicate] at hk
      rw [writeAt_single_ne _ (by omega), flagged_of_lt (p := q) (by omega) (by omega) (by omega),
          List.getElem_replicate]
      exact held.spare (p := q) (by omega) (by omega)
  · refine lies_iff.2 fun k hk => ?_
    simp only [place, numWords_zero, List.length_replicate, List.getElem_replicate, Bool.cond_false] at hk ⊢
    rw [writeAt_single_ne _ (by omega), flagged_of_lt (p := 0) (by omega) (by omega) (by omega)]
    exact held.spare (p := 0) (by omega) (by omega)
  · have := Nat.mul_le_mul_right (size s) (show 1 ≤ top h from Nat.succ_pos _)
    rw [writeAt_single_ne _ (by omega), flagged_apply, ite_eq_right]
    · exact held.clean v fun inside => by have := inside.lt; simp only [top] at hv; omega
    · rintro ⟨q, mem, rfl⟩
      have := Nat.mul_le_mul_right (size s) (Nat.succ_le_succ (low q mem))
      simp only [top, Nat.succ_mul] at *
      omega

/-! ## The new cells and the search tree -/

/-- The cells `g` lie from `B` on, and one more may have been begun. -/
private structure Built (B s : ℕ) (g : Heap) (mem : ℕ → Word) : Prop where
  new : Laid mem B s g
  gaps : ∀ v, B ≤ v → ¬Within B s (top g) v → mem v = 0

private theorem Built.frame (built : Built B s g mem)
    (same : ∀ v, B ≤ v → ¬(B + top g * size s ≤ v ∧ v < B + top g * size s + 3 * s) → mem' v = mem v) :
    Built B s g mem' :=
  ⟨built.new.frame fun v inside => same v (by obtain ⟨_, _, _, _⟩ := inside; omega)
      (by have := inside.lt; simp only [top]; omega),
    fun v le out => (same v le fun inside => out ⟨_, le_rfl, inside⟩).trans (built.gaps v le out)⟩

/-- The nodes are old cells up to `i`, one for each new cell. -/
private structure Indexed (s s' : ℕ) (h : Heap) (i : ℕ) (g : Heap) (f : List ℕ) (t : Trie) (mem : ℕ → Word) : Prop where
  hangs : t.Hangs mem s (0, false)
  sorted : t.Sorted s' 0
  once : (0 :: t.items.map (·.1)).Nodup
  nodes : ∀ a ∈ t.items, a.1 ≤ i ∧ a.2 = (moved f (cell h a.1).1, moved f (cell h a.1).2) ∧ a.2 ∈ g ∧
    moved f a.1 = g.length - g.idxOf a.2
  all : ∀ x ∈ g, ∃ p, (p, x) ∈ t.items
  moves : ∀ p ∈ f, p ≤ g.length

variable {t : Trie} {d : ℕ} {o : ℕ × Bool}

private theorem moved_le (moves : ∀ p ∈ f, p ≤ n) : moved f p ≤ n := List.getD_of_forall moves (Nat.zero_le _) _

private theorem Indexed.frame (index : Indexed s s' h i g f t mem)
    (same : ∀ p ≤ i, ∀ v, p * size s + 4 * s + 1 ≤ v → v < p * size s + size s → mem' v = mem v) :
    Indexed s s' h i g f t mem' :=
  { index with
    hangs := index.hangs.frame fun o mem k lt => same o.1
      (mem.elim (fun e => e ▸ Nat.zero_le _) fun mem => have ⟨a, ha, e⟩ := List.mem_map.1 mem; e ▸ (index.nodes a ha).1)
      _ (le_add_right place_inside.1) (by have := place_inside (s := s) (o := o); omega) }

private theorem Indexed.next (index : Indexed s s' h i g f t mem) (ordered : Ordered h) (lt : i < h.length)
    (len : f.length = i) (le : q ≤ g.length) : Indexed s s' h (i + 1) g (q :: f) t mem := by
  refine { index with nodes a ha := ?_, moves := List.forall_mem_cons.2 ⟨le, index.moves⟩ }
  obtain ⟨low, parts, mem, place⟩ := index.nodes a ha
  have pos : 0 < a.1 := Nat.pos_of_ne_zero fun e => (List.nodup_cons.1 index.once).1 (e ▸ List.mem_map_of_mem ha)
  obtain ⟨left, right, -⟩ := ordered.tree_cell pos (low.trans lt.le)
  rw [moved_cons len low, moved_cons len (by omega), moved_cons len (by omega)]
  exact ⟨low.trans i.le_succ, parts, mem, place⟩

/-- The registers that the passes over the new cells read. -/
private structure Set (s' B : ℕ) (C : Store) : Prop where
  zero : C.aregs 11 = 0
  base : C.aregs 12 = B
  width : C.aregs 13 = s'
  words : C.aregs 14 = size s'

private theorem Set.of_eq (set : Set s' B C) (same : ∀ a ∈ [11, 12, 13, 14], D.aregs a = C.aregs a) : Set s' B D :=
  ⟨(same 11 (by simp)).trans set.zero, (same 12 (by simp)).trans set.base, (same 13 (by simp)).trans set.width,
    (same 14 (by simp)).trans set.words⟩

/-- The numbers for the new cells. -/
private theorem steps_widenC (held : Stored s h C) (room : Room b s N) (few : h.length ≤ N) :
    b.Steps Θ widenC C (52 * b.unit) fun D => ∃ s', (if h.length * size s < 2 ^ (64 * (s - 1)) then s else s + 1) = s' ∧
      Changed C [9, 10, 13, 14] C.mem D ∧ D.aregs 13 = s' ∧ D.aregs 14 = size s' := by
  have short := room.short
  have words := size_eq s
  have pos := room.pos
  have near := room.near (p := top h) (by simp [top]; omega)
  have last : top h * size s - size s = h.length * size s := by rw [top, Nat.succ_mul, Nat.add_sub_cancel]
  have word : C.mem (h.length * size s + s - 1) = 0 ↔ h.length * size s < 2 ^ (64 * (s - 1)) := by
    have read := lies_iff.1 (held.laid.parts le_rfl).1 (s - 1) (by simp; omega)
    have small : h.length * size s / 2 ^ (64 * (s - 1)) < 2 ^ 64 := Nat.div_lt_of_lt_mul (by
      rw [← pow_add, show 64 * (s - 1) + 64 = 64 * s by omega]; exact room.address (by omega))
    rw [show _ + s - 1 = 0 + h.length * size s + (s - 1) by omega, read, getElem_numWords, ← BitVec.toNat_inj]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    simp
  refine .bind (k₁ := 18 * b.unit) (P := fun D => ∃ s', (if h.length * size s < 2 ^ (64 * (s - 1)) then s else s + 1) =
      s' ∧ Changed C [9, 10, 13] C.mem D ∧ D.aregs 13 = s')
    (.seq (k₁ := b.unit) (.point (.bind (steps_retreat (N := size s) (by simp [held.words]) (by simp [held.zero])
      (by omega)) fun D ⟨⟨mem, kept⟩, at₁⟩ => .bind (steps_advance (N := s) (by simp [kept, held.width])
        (by simp [kept, held.zero]) (by omega) (by simp [at₁, held.free]; omega)) fun E ⟨⟨mem₁, kept₁⟩, at₂⟩ =>
          .seq (k₁ := 1) (.pred (.seq (k₁ := 1) (.ld (.seq (k₁ := b.unit) (.point ?_)))))))) ?_
  · have place : E.aregs 9 = h.length * size s + s := by simp [at₂, at₁, held.free, last]
    by_cases small : h.length * size s < 2 ^ (64 * (s - 1))
    · exact .ite_pos (by simpa [mem₁, mem, place] using word.2 small) (.skip ⟨s, ite_eq_left small,
        ⟨by simp [mem₁, mem], fun r hr => by kept_by hr [kept₁ r, kept r]⟩, by simp [kept₁, kept, held.width]⟩)
    · exact .ite_neg (by simpa [mem₁, mem, place] using mt word.1 small) (.le (k₁ := 1) (.succ
        (by simp [kept₁, kept, held.width]; omega) ⟨s + 1, ite_eq_right small,
          ⟨by simp [mem₁, mem], fun r hr => by kept_by hr [kept₁ r, kept r]⟩, by simp [kept₁, kept, held.width]⟩))
  rintro D ⟨s', wide, ⟨mem, kept⟩, width⟩
  have le : s' ≤ s + 1 := by rw [← wide]; split <;> omega
  have zero := (kept 11 (by simp)).trans held.zero
  refine .seq (k₁ := b.unit) (.point (.bind (steps_advance (N := s') (by simp [width]) (by simp [zero]) (by omega)
    (by simp [width]; omega)) fun E ⟨⟨mem₁, kept₁⟩, at₁⟩ => .bind (steps_advance (N := s') (by simp [kept₁, width])
      (by simp [kept₁, zero]) (by omega) (by simp [at₁, width]; omega)) fun F ⟨⟨mem₂, kept₂⟩, at₂⟩ =>
        .bind (steps_skipParts (N := s') (by simp [kept₂, kept₁, width]) (by simp [kept₂, kept₁, zero]) (by omega)
          (by simp [at₂, at₁, width]; omega)) fun G ⟨⟨mem₃, kept₃⟩, at₃⟩ => .le (k₁ := 1) (.succ
            (by simp [at₃, at₂, at₁, width]; omega) ⟨s', wide, ⟨by simp [mem₃, mem₂, mem₁, mem],
              fun r hr => by kept_by hr [kept₃ r, kept₂ r, kept₁ r, kept r]⟩, by simp [kept₃, kept₂, kept₁, width],
              by simp [at₃, at₂, at₁, width, size]; omega⟩)))

private theorem steps_forward {l} (passed : Passed s s' h M i f mem) (set : Set s' B C) (room : Room b s N)
    (room' : Room b s' N') (wide : s' ≤ s + 1) (width : C.aregs 1 = s) (old : i ≤ h.length ∧ h.length ≤ N) (le : q ≤ i)
    (base : B = top h * size s) (source : C.aregs 7 + s + s ≤ B)
    (part : Lies mem (C.aregs 7 + s) (numWords s (q * size s)))
    (written : C.mem = writeAt mem a l) (target : C.aregs 9 = a + l.length) (high : B ≤ a)
    (far : a + l.length + s' ≤ b.far) : b.Steps Θ forward C (34 * b.unit) fun D =>
      Changed C [7, 8, 9, 10] (writeAt mem a (l ++ numWords s' (moved f q * size s'))) D ∧ D.aregs 7 = C.aregs 7 + s ∧
        D.aregs 9 = C.aregs 9 + s' := by
  have := room.short
  have := room'.short
  have := size_eq s
  have := size_eq s'
  have := room.near (p := top h) (by simp [top]; omega)
  have below : q * size s + size s ≤ B := base ▸ cell_end_le (Nat.lt_succ_of_le (le.trans old.1))
  have stays {v u} (lies : Lies mem v u) (low : v + u.length ≤ B) : Lies C.mem v u :=
    written ▸ lies.frame fun k hk => writeAt_outside _ _ _ (.inl (by omega))
  refine .bind (steps_advance width set.zero (by omega) (by omega)) fun D ⟨⟨mem₁, kept₁⟩, at₁⟩ => .seq (k₁ := b.unit)
    (room.fetch (p := q) (by omega) (by simpa [mem₁, at₁] using stays part (by simp; omega)) (by simp [kept₁, width]) 12
      (by simp [kept₁, set.base]; omega)
      (.bind (steps_skipParts (N := s) (by simp [kept₁, width]) (by simp [kept₁, set.zero]) (by omega) (by simp; omega))
        fun E ⟨⟨mem₂, kept₂⟩, at₂⟩ => .mono (steps_copy (N := s') (l := numWords s' (moved f q * size s'))
          (by simp [kept₂, kept₁, set.width]) (by simp [kept₂, kept₁, set.zero]) (by omega)
          (by simpa [mem₂, mem₁, at₂] using stays (passed.done q le) (by simp; omega)) (by simp)
          (by simp [kept₂, kept₁, at₂, target]; omega) (by simp [kept₂, kept₁, at₂, target]; omega))
            fun F ⟨⟨mem₃, kept₃⟩, at₃⟩ => ⟨⟨by simp [mem₃, mem₂, mem₁, kept₂, kept₁, target, written, writeAt_append],
              fun r hr => by kept_by hr [kept₃ r, kept₂ r, kept₁ r]⟩, by simp [kept₃, kept₂, at₁],
              by simp [at₃, kept₂, kept₁]⟩))

/-- What the passes over marked cells have in common. -/
private structure Stage (b : Bounds) (s s' N N' B : ℕ) (h : Heap) (i n : ℕ) (C : Store) : Prop extends Set s' B C where
  room : Room b s N
  room' : Room b s' N'
  few : i < h.length ∧ h.length ≤ N ∧ h.length + 1 ≤ N' ∧ n ≤ i
  wide : s' ≤ s + 1
  ordered : Ordered h
  old : B = top h * size s
  narrow : C.aregs 1 = s
  free : C.aregs 16 = B + (n + 1) * size s'

private theorem Stage.of_eq (stage : Stage b s s' N N' B h i n C)
    (same : ∀ a ∈ [1, 11, 12, 13, 14, 16], D.aregs a = C.aregs a) : Stage b s s' N N' B h i n D :=
  { stage with
    toSet := stage.toSet.of_eq (by simp [same])
    narrow := (same 1 (by simp)).trans stage.narrow, free := (same 16 (by simp)).trans stage.free }

private theorem Stage.below (stage : Stage b s s' N N' B h i n C) (le : p ≤ h.length) : p * size s + size s ≤ B :=
  stage.old ▸ cell_end_le (Nat.lt_succ_of_le le)

private theorem Stage.far (stage : Stage b s s' N N' B h i n C) :
    64 * (B + size s) ≤ b.far ∧ 64 * ((n + 1) * size s' + size s') ≤ b.far :=
  ⟨stage.old ▸ stage.room.near (by have := stage.few; simp [top]; omega),
    stage.room'.near (by have := stage.few; omega)⟩

private theorem steps_part {r} (stage : Stage b s s' N N' B h i n C) (passed : Passed s s' h M i f C.mem)
    (moves : ∀ p ∈ f, p ≤ n) (le : q ≤ i) (source : C.aregs 7 + s ≤ B)
    (part' : Lies C.mem (C.aregs 7 + s) (numWords s (q * size s))) (free : r ≠ 7 := by omega) :
    b.Steps Θ (part r) C (26 * b.unit) fun D => Changed C [7, 8, 10, r] C.mem D ∧ D.aregs 7 = C.aregs 7 + s ∧
      D.aregs r = moved f q * size s' := by
  have := stage.room.short
  have := size_eq s
  have := stage.far
  have := stage.few
  have := stage.below (p := q) (by omega)
  have new := moved_le (p := q) moves
  have := Nat.mul_le_mul_right (size s') (show moved f q ≤ n + 1 by omega)
  exact .bind (steps_advance stage.narrow stage.zero (by omega) (by omega)) fun D ⟨⟨mem₁, kept₁⟩, at₁⟩ =>
    .seq (k₁ := b.unit) (stage.room.fetch (p := q) (by omega) (by simpa [mem₁, at₁]) (by simp [kept₁, stage.narrow]) 12
      (by simp [kept₁, stage.base]; omega) (.bind (steps_skipParts (N := s) (by simp [kept₁, stage.narrow])
        (by simp [kept₁, stage.zero]) (by omega) (by simp; omega)) fun E ⟨⟨mem₂, kept₂⟩, at₂⟩ => .le
          (stage.room'.fetch (p := moved f q) (by omega) (by simpa [mem₂, mem₁, at₂] using passed.done q le)
            (by simp [kept₂, kept₁, stage.width]) 16 (by simp [kept₂, kept₁, stage.free]; omega)
            ⟨⟨by simp [mem₂, mem₁], fun a ha => by kept_by ha [kept₂ a, kept₁ a]⟩, by simp [free.symm, kept₂, at₁],
              by simp⟩)))

/-- The bits of the key `K` from `d` on are at hand; its words lie behind the first `s` free words at `T`. -/
private structure Bits (T s K d : ℕ) (C : Store) : Prop where
  words : ∀ j < 2 * s, (C.mem (T + s + j)).toNat = K / 2 ^ (64 * j) % 2 ^ 64
  next : ∃ j, C.aregs 18 = T + s + j ∧ 64 * j = d + C.aregs 22
  left : C.aregs 22 ≠ 0 → (C.mem T).toNat = K / 2 ^ d % 2 ^ C.aregs 22

private theorem steps_descend {T} (stage : Stage b s s' N N' B h i n C) (bits : Bits T s' (key s' y) d C)
    (free : C.aregs 16 = T) (low : d < 128 * s') (node : C.aregs 19 = p * size s) (le : p ≤ h.length) :
    b.Steps Θ descend C (34 * b.unit) fun D => Bits T s' (key s' y) (d + 1) D ∧
      D.aregs 17 = place s (p, bit s' y d) ∧ (∀ v ≠ T, D.mem v = C.mem v) ∧
        ∀ a ∉ [10, 17, 18, 22], D.aregs a = C.aregs a := by
  have := stage.room.short
  have := size_eq s
  have := size_eq s'
  have := stage.far
  have := stage.below le
  have := stage.room.pos
  have := stage.room'.pos
  have here := free ▸ stage.free
  obtain ⟨words, ⟨j, cursor, count⟩, left⟩ := bits
  refine .bind (k₁ := 26 * b.unit) (P := fun D => Changed C [17, 10] C.mem D ∧ D.aregs 17 = p * size s + 4 * s + 1)
    (.seq (k₁ := b.unit) (.point (.bind (steps_skipParts (N := s) (by simp [stage.narrow]) (by simp [stage.zero])
      (by omega) (by simp [node]; omega)) fun D ⟨⟨mem, kept⟩, at₁⟩ => .bind (steps_advance (N := s)
        (by simp [kept, stage.narrow]) (by simp [kept, stage.zero]) (by omega) (by simp [at₁, node]; omega))
          fun E ⟨⟨mem₁, kept₁⟩, at₂⟩ => .le (k₁ := 1) (.succ (by simp [at₂, at₁, node]; omega) ⟨⟨by simp [mem₁, mem],
            fun a ha => by kept_by ha [kept₁ a, kept a]⟩, by simp [at₂, at₁, node]; omega⟩))))
      fun D ⟨⟨mem, kept⟩, at₁⟩ =>
    .bind (k₁ := 6) (P := fun E => ∃ j r, E.aregs 18 = T + s' + j ∧ E.aregs 22 = r + 1 ∧ 64 * j = d + (r + 1) ∧
      (E.mem T).toNat = key s' y / 2 ^ d % 2 ^ (r + 1) ∧ (∀ v ≠ T, E.mem v = C.mem v) ∧
        ∀ a ∉ [18, 22], E.aregs a = D.aregs a) ?_ ?_
  · obtain none | pos := (C.aregs 22).eq_zero_or_pos
    · refine .ite_pos (by simp [kept, none, stage.zero])
          (.seq (k₁ := 1) (.ld (.seq (k₁ := 1) (.st (.seq (k₁ := 1) (.succ
        (by simp [kept, cursor]; omega) (.aset (by simp; omega) ⟨j + 1, 63, by simp [kept, cursor, add_assoc], by simp,
          by omega, ?_, fun v ne => by simp [kept, free, ne, mem], fun a ha => by simp_all⟩)))))))
      simpa [kept, free, cursor, mem, show d = 64 * j by omega] using words j (by omega)
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_one.2 pos
      exact .ite_neg (by simp [kept, hr, stage.zero])
          (.skip ⟨j, r, by simp [kept, cursor], by simp [kept, hr], by omega,
        by rw [mem, ← hr, left pos.ne'], fun _ _ => by rw [mem], fun _ _ => rfl⟩)
  rintro E ⟨j, r, cursor, count, sum, word, same, kept₁⟩
  have first : E.aregs 16 = T := by simp [kept₁, kept, free]
  have odd : (E.mem T % 2).toNat = key s' y / 2 ^ d % 2 := by
    simp [BitVec.toNat_umod, word, wordBits, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 r.succ_ne_zero)]
  have half : (E.mem T / 2).toNat = key s' y / 2 ^ (d + 1) % 2 ^ r := by
    rw [BitVec.toNat_udiv, word, pow_succ' 2 r, pow_succ 2 d, ← Nat.div_div_eq_div_mul]
    exact Nat.mod_mul_right_div_self ..
  have bits {F : Store} (mem : F.mem = writeAt E.mem T [E.mem T / 2]) (eighteen : F.aregs 18 = E.aregs 18)
      (rest : F.aregs 22 = r) : Bits T s' (key s' y) (d + 1) F ∧ ∀ v ≠ T, F.mem v = C.mem v :=
    ⟨⟨fun k lt => by rw [mem, writeAt_single_ne _ (by omega), same _ (by omega), words k lt],
      ⟨j, eighteen.trans cursor, by omega⟩, fun _ => by rw [mem, writeAt_single_self, rest, half]⟩,
      fun v ne => by rw [mem, writeAt_single_ne _ ne, same v ne]⟩
  refine .seq (k₁ := 1) (.ld (.seq (k₁ := 1) (.op (.seq (k₁ := 1) (.op (.seq (k₁ := 1) (.st (.seq (k₁ := 1)
    (.pred ?_)))))))))
  have test : E.mem T % 2 = 0 ↔ bit s' y d = false := by
    rw [← BitVec.toNat_inj, odd, bit, decide_eq_false_iff_not]
    generalize key s' y / 2 ^ d = a
    exact (by omega : a % 2 = 0 ↔ ¬a % 2 = 1)
  have old a (ha : a ∉ [10, 17, 18, 22]) : E.aregs a = C.aregs a :=
    (kept₁ a (by simp at ha ⊢; omega)).trans (kept a (by simp at ha ⊢; omega))
  replace at₁ : E.aregs 17 = p * size s + 4 * s + 1 := (kept₁ 17 (by simp)).trans at₁
  cases side : bit s' y d
  · refine .ite_pos (by simpa [first, Op.eval] using test.2 side) (.skip ?_)
    refine have now := bits (by simp [first, Op.eval]) (by simp) (by simp [count]); ⟨now.1, by simp [at₁, place], now.2,
      fun a ha => (Function.update_of_ne (by simp at ha; omega) ..).trans (old a ha)⟩
  · refine .ite_neg (by simpa [first, Op.eval, side] using mt test.1) (.mono (steps_advance (N := s)
      (by simp [old, stage.narrow]) (by simp [old, stage.zero]) (by omega) (by simp [at₁]; omega))
        fun F ⟨⟨mem₂, kept₂⟩, at₂⟩ => ?_)
    have now := bits (F := F) (by simp [mem₂, first, Op.eval]) (by simp [kept₂]) (by simp [kept₂, count])
    exact ⟨now.1, by simp [at₂, at₁, place], now.2, fun a ha => (kept₂ a (by simp at ha ⊢; omega)).trans
      ((Function.update_of_ne (by simp at ha; omega) ..).trans (old a ha))⟩

/-- The new addresses of the parts of the old cell `p` go to the registers `r` and `r + 1`. -/
private theorem steps_parts {a r} (stage : Stage b s s' N N' B h i n C) (passed : Passed s s' h M i f C.mem)
    (moves : ∀ p ∈ f, p ≤ n) (here : C.aregs a = p * size s) (le : p ≤ h.length)
    (old : (cell h p).1 ≤ i ∧ (cell h p).2 ≤ i) (high : 20 ≤ r) :
    b.Steps Θ (point 7 a ;; part r ;; part (r + 1)) C (53 * b.unit) fun D => Changed C [7, 8, 10, r, r + 1] C.mem D ∧
      D.aregs r = moved f (cell h p).1 * size s' ∧ D.aregs (r + 1) = moved f (cell h p).2 * size s' := by
  obtain ⟨-, head, tail⟩ := passed.old.parts le
  have := stage.below le
  have := size_eq s
  refine .seq (k₁ := b.unit) (.point (.bind (steps_part (M := M) (stage.of_eq (by simp)) (by simpa) moves old.1
    (by simp [here]; omega) (by simpa [here] using head)) fun D ⟨⟨mem, kept⟩, seven, new⟩ => .mono (steps_part (M := M)
      (stage.of_eq fun a ha => (kept a (by simp at ha ⊢; omega)).trans
          (Function.update_of_ne (by simp at ha; omega) ..))
      (by simpa [mem]) moves old.2 (by simp [seven, here]; omega) (by simpa [mem, seven, here] using tail))
        fun E ⟨⟨mem₁, kept₁⟩, _, new₁⟩ => ⟨⟨mem₁.trans mem, fun a ha => by kept_by ha [kept₁ a, kept a]⟩,
          (kept₁ r (by simp; omega)).trans new, new₁⟩))

private theorem steps_search {T} (stage : Stage b s s' N N' B h i n C) (passed : Passed s s' h M i f C.mem)
    (moves : ∀ p ∈ f, p ≤ n) (inside : y.1 ≤ n ∧ y.2 ≤ n) (hangs : t.Hangs C.mem s o) (owner : o.1 ≤ i)
    (sorted : t.Sorted s' d) (low : d ≤ 128 * s') (nodes : ∀ a ∈ t.items, (0 < a.1 ∧ a.1 ≤ i) ∧
      a.2 = (moved f (cell h a.1).1, moved f (cell h a.1).2) ∧ key s' a.2 % 2 ^ d = key s' y % 2 ^ d)
    (bits : Bits T s' (key s' y) d C) (free : C.aregs 16 = T) (start : C.aregs 17 = place s o)
    (parts : C.aregs 20 = y.1 * size s' ∧ C.aregs 21 = y.2 * size s') (on : C.aregs 25 ≠ 0) :
    b.Steps Θ search C (92 * b.unit * (128 * s' - d + 1)) fun D =>
      ((∃ p, (p, y) ∈ t.items ∧ D.aregs 19 = p * size s) ∨
        (∀ p, (p, y) ∉ t.items) ∧ D.aregs 19 = 0 ∧ D.aregs 17 = place s (t.slot s' y o d)) ∧
      (∀ v ≠ T, D.mem v = C.mem v) ∧ ∀ a ∉ [7, 8, 10, 17, 18, 19, 22, 23, 24, 25], D.aregs a = C.aregs a := by
  have short := stage.room.short
  have := size_eq s
  have few := stage.few
  have address {a} (le : a ≤ n) := stage.room'.address (p := a) (by omega)
  have high : B ≤ T := by rw [← free, stage.free]; omega
  rw [Nat.mul_succ]
  induction t generalizing C o d with
  | leaf =>
    exact .again (k₁ := 2 * b.unit + 2) (by simp [on, stage.zero]) (.seq (k₁ := b.unit) (stage.room.fetch (p := 0)
      (by omega) (by rw [start, Nat.zero_mul]; exact hangs) stage.narrow 12 (by simp) (.ite_pos (by simp [stage.zero])
        (.le (k₁ := b.unit) (.point (.exit (by simp) ⟨.inr ⟨nofun, by simp, by simp [start, Trie.slot]⟩,
          fun _ _ => rfl, fun a ha => by simp at ha; simp [ha]⟩))))))
  | node p k l r left right =>
    obtain ⟨⟨pos, le⟩, value, agree⟩ := nodes (p, k) (by simp [Trie.items])
    dsimp only at pos le value agree
    obtain ⟨first, second, -⟩ := stage.ordered.tree_cell pos (by omega)
    have below := stage.below (p := p) (by omega)
    have size_pos : size s ≠ 0 ∧ size s' ≠ 0 := ⟨Nat.succ_ne_zero _, Nat.succ_ne_zero _⟩
    refine .again (k₁ := 90 * b.unit - 2) (by simp [on, stage.zero]) (.seq (k₁ := b.unit) (stage.room.fetch (p := p)
      (by omega) (by simpa [start] using hangs.1) stage.narrow 12 (by rw [stage.base]; omega) (.ite_neg
        (by simp [stage.zero, size_pos]; omega) (.bind (steps_parts (M := M) (p := p) (r := 23) (stage.of_eq (by simp))
          (by simpa) moves (by simp) (by omega) (by omega) (by omega)) fun D ⟨⟨mem, kept₀⟩, new₁, new₂⟩ => ?_))))
    replace mem : D.mem = C.mem := mem
    have node : D.aregs 19 = p * size s := by simp [kept₀]
    have kept a (ha : a ∉ [7, 8, 10, 19, 23, 24]) : D.aregs a = C.aregs a := by simp at ha; simp [kept₀, ha]
    replace new₁ : D.aregs 23 = k.1 * size s' := value ▸ new₁
    replace new₂ : D.aregs 24 = k.2 * size s' := value ▸ new₂
    have bound : k.1 ≤ n ∧ k.2 ≤ n := value ▸ ⟨moved_le moves, moved_le moves⟩
    clear value kept₀
    have stage' := stage.of_eq (D := D) (by simp [kept])
    by_cases found : k = y
    · subst found
      exact .ite_pos (by simp [new₁, kept, parts]) (.ite_pos (by simp [new₂, kept, parts]) (.le (k₁ := b.unit) (.point
        (.exit (by simp) ⟨.inl ⟨p, by simp [Trie.items], by simp [node]⟩, fun _ _ => by simp [mem],
          fun a ha => by simp at ha; simp [kept, ha]⟩))))
    have lt : d < 128 * s' := low.lt_of_ne fun e => found (eq_of_key
      ⟨address bound.1, address bound.2⟩ ⟨address inside.1, address inside.2⟩ (e ▸ agree))
    have more : 92 * b.unit * (128 * s' - d) = 92 * b.unit * (128 * s' - (d + 1)) + 92 * b.unit := by
      rw [← Nat.mul_succ]; congr 1; omega
    have down : b.Steps Θ descend D (34 * b.unit) fun E => b.Steps Θ search E (92 * b.unit * (128 * s' - d)) fun F =>
        ((∃ q, (q, y) ∈ (Trie.node p k l r).items ∧ F.aregs 19 = q * size s) ∨
          (∀ q, (q, y) ∉ (Trie.node p k l r).items) ∧ F.aregs 19 = 0 ∧
            F.aregs 17 = place s ((Trie.node p k l r).slot s' y o d)) ∧ (∀ v ≠ T, F.mem v = C.mem v) ∧
          ∀ a ∉ [7, 8, 10, 17, 18, 19, 22, 23, 24, 25], F.aregs a = C.aregs a := by
      refine .mono (steps_descend stage' ⟨mem ▸ bits.words, by simpa [kept] using bits.next,
        by simpa [kept, mem] using bits.left⟩ (by simp [kept, free]) lt node (by omega))
        fun E ⟨bits', at', same, kept₁⟩ => ?_
      have old v (hv : v < B) : E.mem v = C.mem v := (same v (by omega)).trans (congrFun mem v)
      have sub {u : Trie} {c} (side : bit s' y d = c) (hangs : u.Hangs C.mem s (p, c))
          (mem : ∀ a ∈ u.items, a ∈ (Trie.node p k l r).items ∧ bit s' a.2 d = c) :
          u.Hangs E.mem s (p, c) ∧ ∀ a ∈ u.items, (0 < a.1 ∧ a.1 ≤ i) ∧
            a.2 = (moved f (cell h a.1).1, moved f (cell h a.1).2) ∧
            key s' a.2 % 2 ^ (d + 1) = key s' y % 2 ^ (d + 1) := by
        refine ⟨hangs.frame fun o' own j lt => old _ ?_, fun a ha => have ⟨x, y, z⟩ := nodes a (mem a ha).1
          ⟨x, y, key_succ z ((mem a ha).2.trans side.symm)⟩⟩
        have : o'.1 ≤ i := own.elim (· ▸ le) fun own => have ⟨a, ha, e⟩ := List.mem_map.1 own
          e ▸ (nodes a (mem a ha).1).1.2
        have := stage.below (p := o'.1) (by omega)
        have := place_inside (s := s) (o := o')
        omega
      have stage'' := stage.of_eq (D := E) (by simp [kept₁, kept])
      have passed' : Passed s s' h M i f E.mem := passed.frame few.1.le stage.wide fun v hv => old v (stage.old ▸ hv)
      rw [more, Trie.slot]
      cases side : bit s' y d <;> rw [side] at at'
      on_goal 1 =>
        obtain ⟨hangs', nodes'⟩ := sub side hangs.2.1 fun a ha => ⟨by simp [Trie.items, ha], sorted.1 a ha⟩
        have other q (hq : (q, y) ∈ r.items) : False := by simpa [side] using sorted.2.1 _ hq
        refine .mono (left stage'' passed' hangs' le sorted.2.2.1 lt nodes' bits' (by simp [kept₁, kept, free]) at'
          (by simp [kept₁, kept, parts]) (by simp [kept₁, kept, on])) ?_
      on_goal 2 =>
        obtain ⟨hangs', nodes'⟩ := sub side hangs.2.2 fun a ha => ⟨by simp [Trie.items, ha], sorted.2.1 a ha⟩
        have other q (hq : (q, y) ∈ l.items) : False := by simpa [side] using sorted.1 _ hq
        refine .mono (right stage'' passed' hangs' le sorted.2.2.2 lt nodes' bits' (by simp [kept₁, kept, free]) at'
          (by simp [kept₁, kept, parts]) (by simp [kept₁, kept, on])) ?_
      all_goals
        refine fun F ⟨result, same', kept₂⟩ => ⟨result.imp (fun ⟨q, hq, e⟩ => ⟨q, by simp [Trie.items, hq], e⟩)
          (.imp_left fun none q hq => ?_), fun v ne => (same' v ne).trans ((same v ne).trans (congrFun mem v)),
          fun a ha => (kept₂ a ha).trans (by simp at ha; simp [kept₁, kept, ha])⟩
        simp only [Trie.items, List.mem_cons, Prod.mk.injEq, List.mem_append] at hq
        grind
    by_cases same : k.1 = y.1
    · exact .ite_pos (by simp [new₁, kept, parts, same]) (.ite_neg (by
        simpa [new₂, kept, parts, size_pos] using fun e => found (Prod.ext same e)) (.mono down fun _ h => h.le))
    · exact .ite_neg (by simpa [new₁, kept, parts, size_pos] using same) (.mono down fun _ h => h.le)

private theorem steps_keep {T} (stage : Stage b s s' N N' B h i n C) (free : C.aregs 16 = T)
    (last : Lies C.mem (B + n * size s') (numWords s' (n * size s')))
    (own : Lies C.mem (p * size s) (numWords s (p * size s)))
    (le : p ≤ h.length) (cursor : C.aregs 15 = p * size s) (target : C.aregs 17 = a) (low : a + s ≤ p * size s)
    (count : C.aregs 3 = n + 1) : b.Steps Θ keep C (24 * b.unit ^ 2) fun D =>
      D.mem = writeAt (writeAt C.mem T (numWords s' ((n + 1) * size s'))) a (numWords s (p * size s)) ∧ D.aregs 8 = T ∧
        D.aregs 16 = T + size s' ∧ D.aregs 3 = n + 1 + 1 ∧ ∀ a ∉ [3, 7, 8, 9, 10, 16], D.aregs a = C.aregs a := by
  have short := stage.room.short
  have short' := stage.room'.short
  have := size_eq s
  have := size_eq s'
  have unit := stage.room.square
  have := stage.far
  have := stage.below le
  have count_le : n + 1 ≤ (n + 1) * size s' := Nat.le_mul_of_pos_right _ (by omega)
  have next : n * size s' + size s' = (n + 1) * size s' := (Nat.succ_mul ..).symm
  have here : T = B + (n + 1) * size s' := free ▸ stage.free
  have back : T - size s' = B + n * size s' := by omega
  refine .seq (k₁ := 18 * b.unit + 18 * b.unit ^ 2) (.seq (k₁ := b.unit) (.point (.bind (steps_retreat (N := size s')
    (by simp [stage.words]) (by simp [stage.zero]) (by omega)) fun D ⟨⟨mem, kept⟩, at₁⟩ => .seq (k₁ := b.unit) (.point
      (.bind (steps_copy (N := s') (l := numWords s' (n * size s')) (by simp [kept, stage.width])
          (by simp [kept, stage.zero])
        (by omega) (by simpa [mem, at₁, free, back] using last) (by simp) (by simp [at₁, kept, free, back]; omega)
        (by simp [at₁, kept, free, back]; omega)) fun E ⟨⟨mem₁, kept₁⟩, _⟩ => .seq (k₁ := b.unit) (.point (.mono
          (steps_bump (N := s') (Z := size s') (v := n * size s') (by simp [kept₁, kept, stage.width])
            (by simp [kept₁, kept, stage.zero]) (by omega) (by simpa [mem₁, kept₁, kept, free] using lies_writeAt ..)
            (by simp [kept₁, kept, free]; omega) (by simp [kept₁, kept, stage.words]) (by omega))
              fun F ⟨mem₂, kept₂⟩ => ?_)))))))
  replace mem₂ : F.mem = writeAt C.mem T (numWords s' ((n + 1) * size s')) := by
    simpa [mem₁, mem, kept₁, kept, free, writeAt_over, next] using mem₂
  have same a (ha : a ∉ [7, 8, 9, 10]) : F.aregs a = C.aregs a := by simp at ha; simp [kept₂, kept₁, kept, ha]
  clear kept kept₁ kept₂ mem mem₁
  exact .seq (k₁ := 11 * b.unit) (.seq (k₁ := b.unit) (.point (.seq (k₁ := b.unit) (.point (.mono (steps_copy (N := s)
    (l := numWords s (p * size s)) (by simp [same, stage.narrow]) (by simp [same, stage.zero]) (by omega)
    (by simpa [same, cursor, mem₂] using own.frame fun _ hk => writeAt_outside _ _ _ (.inl (by simp at hk; omega)))
    (by simp) (by simp [same, cursor, target]; omega) (by simp [same, cursor, target]; omega))
      fun G ⟨⟨mem₃, kept₃⟩, _⟩ => .seq (k₁ := b.unit) (.point (.bind (steps_advance (N := size s')
        (by simp [kept₃, same, stage.words]) (by simp [kept₃, same, stage.zero]) (by omega)
        (by simp [kept₃, same, free]; omega)) fun H ⟨⟨mem₄, kept₄⟩, at₄⟩ => .le (k₁ := 1) (.succ
          (by simp [kept₄, kept₃, same, count]; omega) ⟨by simp [mem₄, mem₃, mem₂, same, target],
            by simp [kept₄, kept₃, same, free], by simp [at₄, kept₃, same, free], by simp [kept₄, kept₃, same, count],
            fun a ha => by simp at ha; simp [kept₄, kept₃, same, ha]⟩))))))))

/-- The parts are written into the first free cell, and the tree is searched for them. -/
private theorem steps_find {T} (stage : Stage b s s' N N' B h i g.length C) (passed : Passed s s' h M i f C.mem)
    (index : Indexed s s' h i g f t C.mem) (hy : y = (moved f (cell h (i + 1)).1, moved f (cell h (i + 1)).2))
    (words : C.aregs 5 = size s) (cursor : C.aregs 15 = (i + 1) * size s) (free : C.aregs 16 = T) {c : Code Ω Ξ} {k Q}
    (rest : ∀ D, ((∃ p, (p, y) ∈ t.items ∧ D.aregs 19 = p * size s) ∨
        (∀ p, (p, y) ∉ t.items) ∧ D.aregs 19 = 0 ∧ D.aregs 17 = place s (t.slot s' y (0, false) 0)) →
      Lies D.mem (T + s') (numWords s' (y.1 * size s') ++ numWords s' (y.2 * size s')) →
      (∀ v, v < T ∨ T + 3 * s' ≤ v → D.mem v = C.mem v) →
      (∀ a ∈ [1, 3, 4, 5, 6, 11, 12, 13, 14, 15, 16], D.aregs a = C.aregs a) → b.Steps Θ c D k Q) :
    b.Steps Θ (((point 9 16 ;; advance 9 13 ;; point 18 9 ;; point 7 15 ;; forward ;; forward) ;;
        point 7 15 ;; part 20 ;; part 21) ;;
      (point 17 5 ;; retreat 17 1 ;; retreat 17 1 ;; point 22 11 ;; point 25 5 ;; search) ;; c) C
      (2050 * b.unit ^ 2 + k) Q := by
  have short := stage.room.short
  have short' := stage.room'.short
  have := size_eq s
  have := size_eq s'
  have unit := stage.room.square
  have far := stage.far
  have few := stage.few
  have pos := stage.room'.pos
  have below := stage.below (p := i + 1) few.1
  have here : T = B + (g.length + 1) * size s' := free ▸ stage.free
  obtain ⟨left, right, -⟩ := stage.ordered.tree_cell (p := i + 1) i.succ_pos few.1
  obtain ⟨-, head, tail⟩ := passed.old.parts (p := i + 1) few.1
  have inside : y.1 ≤ g.length ∧ y.2 ≤ g.length := hy ▸ ⟨moved_le index.moves, moved_le index.moves⟩
  refine .seq (k₁ := 130 * b.unit) (.seq (k₁ := 77 * b.unit)
      (.seq (k₁ := b.unit) (.point (.bind (steps_advance (N := s')
    (by simp [stage.width]) (by simp [stage.zero]) (by omega) (by simp [free]; omega)) fun G ⟨⟨mem₂, kept₂⟩, at₂⟩ =>
      .seq (k₁ := b.unit) (.point (.seq (k₁ := b.unit) (.point (.bind (steps_forward (l := []) (a := T + s')
        (q := (cell h (i + 1)).1) passed (stage.toSet.of_eq (by simp [kept₂])) stage.room stage.room' stage.wide
        (by simp [kept₂, stage.narrow]) ⟨few.1.le, few.2.1⟩ (by omega) stage.old (by simp [kept₂, cursor]; omega)
        (by simpa [kept₂, cursor] using head) (by simp [mem₂]) (by simp [at₂, free]) (by omega) (by simp; omega))
        fun H ⟨⟨mem₃, kept₃⟩, seven, nine⟩ => .mono (steps_forward (q := (cell h (i + 1)).2) passed
          (stage.toSet.of_eq (by simp [kept₃, kept₂])) stage.room stage.room' stage.wide
          (by simp [kept₃, kept₂, stage.narrow]) ⟨few.1.le, few.2.1⟩ (by omega) stage.old
          (by simp [seven, kept₂, cursor]; omega) (by simpa [seven, kept₂, cursor] using tail) mem₃
          (by simp [nine, at₂, free]) (by omega) (by simp; omega)) fun J ⟨⟨mem₄, kept₄⟩, _⟩ => ?_))))))))
  replace mem₄ : J.mem = writeAt C.mem (T + s') (numWords s' (y.1 * size s') ++ numWords s' (y.2 * size s')) := by
    simpa [hy] using mem₄
  have same₄ a (ha : a ∉ [7, 8, 9, 10, 18]) : J.aregs a = C.aregs a := by simp at ha; simp [kept₄, kept₃, kept₂, ha]
  have eighteen : J.aregs 18 = T + s' := by simp [kept₄, kept₃, at₂, free]
  clear kept₂ kept₃ kept₄ mem₂ mem₃ head tail
  have old v (hv : v < T + s' ∨ T + 3 * s' ≤ v) : J.mem v = C.mem v := mem₄ ▸ writeAt_outside _ _ _ (by simp; omega)
  have passed₄ : Passed s s' h M i f J.mem := passed.frame few.1.le stage.wide fun v hv => old v (.inl (by
    rw [← stage.old] at hv; omega))
  have parts := mem₄ ▸ lies_writeAt C.mem ..
  refine .mono (steps_parts (r := 20) (stage.of_eq (by simp [same₄])) passed₄ index.moves
    ((same₄ 15 (by simp)).trans cursor) few.1 (by omega) le_rfl) fun K ⟨⟨mem₅, kept₅⟩, first, second⟩ =>
      .seq (k₁ := 2030 * b.unit ^ 2) (.seq (k₁ := b.unit) (.point (.bind (steps_retreat (N := s)
        (by simp [kept₅, same₄, stage.narrow]) (by simp [kept₅, same₄, stage.zero]) (by omega))
          fun L ⟨⟨mem₆, kept₆⟩, at₆⟩ => .bind (steps_retreat (N := s) (by simp [kept₆, kept₅, same₄, stage.narrow])
            (by simp [kept₆, kept₅, same₄, stage.zero]) (by omega)) fun P ⟨⟨mem₇, kept₇⟩, at₇⟩ =>
              .seq (k₁ := b.unit) (.point (.seq (k₁ := b.unit) (.point ?_))))))
  replace mem₇ : P.mem = J.mem := mem₇.trans (mem₆.trans mem₅)
  have same₇ a (ha : a ∉ [7, 8, 10, 17, 20, 21]) :
      P.aregs a = J.aregs a := by simp at ha; simp [kept₇, kept₆, kept₅, ha]
  have value : wordsNum (numWords s' (y.1 * size s') ++ numWords s' (y.2 * size s')) = key s' y := by
    rw [wordsNum_append, wordsNum_numWords (stage.room'.address (by omega)),
      wordsNum_numWords (stage.room'.address (by omega)), length_numWords, key]
  have depth : 92 * b.unit * (128 * s' - 0 + 1) ≤ 2024 * b.unit ^ 2 :=
    (Nat.mul_le_mul_left _ (show _ ≤ 22 * b.unit by omega)).trans_eq (by ring)
  refine .mono (steps_search (M := M) (T := T) (o := (0, false)) (d := 0) (stage.of_eq (by simp [same₇, same₄]))
    (by simpa [mem₇]) index.moves inside (mem₇ ▸ (index.frame fun p le v _ lt => old v (.inl (by
      have := stage.below (p := p) (by omega); omega))).hangs) (Nat.zero_le _) index.sorted (Nat.zero_le _)
    (fun a ha => ⟨⟨Nat.pos_of_ne_zero fun e => (List.nodup_cons.1 index.once).1 (e ▸ List.mem_map_of_mem ha),
      (index.nodes a ha).1⟩, (index.nodes a ha).2.1, by simp [Nat.mod_one]⟩) ⟨fun j lt => ?_,
      ⟨0, by simp [same₇, eighteen], by simp [same₇, same₄, stage.zero]⟩, by simp [same₇, same₄, stage.zero]⟩
    (by simp [same₇, same₄, free]) (by simp [at₇, at₆, kept₅, same₄, words, place]; omega)
    (by simp [kept₇, kept₆, first, second, hy]) (by simp [same₇, same₄, words]; omega))
    (fun R ⟨result, same, kept⟩ => .le (rest R result (parts.frame fun _ _ => by rw [same _ (by omega)]; simp [mem₇])
      (fun v hv => (same v (by omega)).trans (by simpa [mem₇] using old v (by omega))) (by simp [kept, same₇, same₄])))
  have word := lies_iff.1 parts j (by simp; omega)
  rw [List.getElem_of_eq (numWords_wordsNum _).symm, getElem_numWords, value] at word
  simp [mem₇, word]

private theorem steps_placeC (stage : Stage b s s' N N' B h i g.length C) (passed : Passed s s' h M i f C.mem)
    (built : Built B s' g C.mem) (index : Indexed s s' h i g f t C.mem) (places : f.length = i)
    (hy : y = (moved f (cell h (i + 1)).1, moved f (cell h (i + 1)).2)) (count : C.aregs 3 = top g)
    (words : C.aregs 5 = size s) (target : C.aregs 6 = (i + 1) * size s + 3 * s)
        (cursor : C.aregs 15 = (i + 1) * size s) :
    b.Steps Θ placeC C (2080 * b.unit ^ 2) fun D => ∃ g' q t', (if y ∈ g then (g, g.length - g.idxOf y) else
      (y :: g, g.length + 1)) = (g', q) ∧ Passed s s' h M (i + 1) (q :: f) D.mem ∧ Built B s' g' D.mem ∧
        Indexed s s' h (i + 1) g' (q :: f) t' D.mem ∧ D.aregs 16 = B + top g' * size s' ∧ D.aregs 3 = top g' ∧
          ∀ a ∈ [1, 4, 5, 11, 12, 13, 14, 15], D.aregs a = C.aregs a := by
  have short := stage.room.short
  have short' := stage.room'.short
  have := size_eq s
  have := size_eq s'
  have unit := stage.room.square
  have far := stage.far
  have few := stage.few
  have wide := stage.wide
  have below := stage.below (p := i + 1) few.1
  obtain ⟨T, here⟩ : ∃ T, B + (g.length + 1) * size s' = T := ⟨_, rfl⟩
  have free := stage.free.trans here
  -- The new address is copied from the register `8`.
  have finish {L : Store} {g' q t'} (passed : Passed s s' h M i f L.mem) (built : Built B s' g' L.mem)
      (index : Indexed s s' h (i + 1) g' (q :: f) t' L.mem)
      (source : Lies L.mem (L.aregs 8) (numWords s' (q * size s')))
      (apart : (i + 1) * size s + 3 * s ≤ L.aregs 8 ∨ L.aregs 8 + s' ≤ (i + 1) * size s) (low : L.aregs 8 ≤ T)
      (same : ∀ a ∈ [1, 4, 5, 6, 11, 12, 13, 14, 15], L.aregs a = C.aregs a) :
      b.Steps Θ (point 9 6 ;; often 13 carry) L (10 * b.unit) fun D => Passed s s' h M (i + 1) (q :: f) D.mem ∧
        Built B s' g' D.mem ∧ Indexed s s' h (i + 1) g' (q :: f) t' D.mem ∧ D.aregs 16 = L.aregs 16 ∧
          D.aregs 3 = L.aregs 3 ∧ ∀ a ∈ [1, 4, 5, 11, 12, 13, 14, 15], D.aregs a = C.aregs a := by
    refine .seq (k₁ := b.unit) (.point (.mono (steps_copy (N := s') (l := numWords s' (q * size s'))
        (by simp [same, stage.width])
      (by simp [same, stage.zero]) (by omega) (by simpa using source) (by simp) (by simp [same, target]; omega)
      (by simp [same, target]; omega)) fun P ⟨⟨mem, kept⟩, _⟩ => ?_))
    replace mem : P.mem = writeAt L.mem ((i + 1) * size s + 3 * s) (numWords s' (q * size s')) := by
      simpa [same, target] using mem
    refine ⟨mem ▸ passed.next places wide, built.frame fun v hv _ =>
        mem ▸ writeAt_outside _ _ _ (.inr (by simp; omega)),
      index.frame fun p _ v _ _ => mem ▸ writeAt_outside _ _ _ ?_, by simp [kept], by simp [kept], by simp [kept, same]⟩
    obtain rfl | ne := eq_or_ne p (i + 1)
    exacts [.inr (by simp; omega), by have := Pointer.apart (s := s) ne; simp; omega]
  refine .le (steps_find (k := 30 * b.unit ^ 2) stage passed index hy words cursor free fun D result parts old same =>
      ?_)
  have low v (hv : v < B) : D.mem v = C.mem v := old v (.inl (by omega))
  have passed' : Passed s s' h M i f D.mem := passed.frame few.1.le wide fun v hv => low v (stage.old ▸ hv)
  have built' : Built B s' g D.mem := built.frame fun v _ out => old v (by rw [top, here] at out; omega)
  have index' : Indexed s s' h i g f t D.mem := index.frame fun p le v _ lt => low v (by
    have := stage.below (p := p) (by omega); omega)
  have stage' := stage.of_eq (D := D) (by simp [same])
  obtain ⟨p, found, node⟩ | ⟨none, zero, slot⟩ := result
  · obtain ⟨le, -, known, new⟩ := index.nodes _ found
    have pos : p ≠ 0 := fun e => (List.nodup_cons.1 index.once).1 (e ▸ List.mem_map_of_mem found)
    have before : p * size s + size s ≤ (i + 1) * size s := cell_end_le (Nat.lt_succ_of_le le)
    exact .seq (k₁ := 19 * b.unit + 2) (.ite_neg (by simp [node, stage'.zero, pos]; omega) (.seq (k₁ := b.unit) (.point
      (.mono (steps_skipParts (N := s) (by simp [stage'.narrow]) (by simp [stage'.zero]) (by omega)
        (by simp [node]; omega)) fun E ⟨⟨mem, kept⟩, at₁⟩ => .mono (finish (q := g.length - g.idxOf y)
          (by simpa [mem]) (by simpa [mem]) (mem ▸ index'.next stage.ordered few.1 places (Nat.sub_le ..))
          (by simpa [mem, at₁, node, ← new] using passed'.done p le) (by simp [at₁, node]; omega)
          (by simp [at₁, node]; omega) (by simp [kept, same])) fun F ⟨passed, built, index, sixteen, three, rest⟩ =>
            ⟨_, _, _, ite_eq_left known, passed, built, index, by simp [sixteen, kept, stage'.free, top],
              by simp [three, kept, same, count], rest⟩))))
  have fresh : y ∉ g := fun mem => have ⟨p, hp⟩ := index.all y mem; none p hp
  have owner : (t.slot s' y (0, false) 0).1 ≤ i := Trie.slot_mem.elim (fun e => by simp [e]) fun mem =>
    have ⟨a, ha, e⟩ := List.mem_map.1 mem; e ▸ (index.nodes a ha).1
  have inside := place_inside (s := s) (o := t.slot s' y (0, false) 0)
  have before : (t.slot s' y (0, false) 0).1 * size s + size s ≤ (i + 1) * size s :=
    cell_end_le (Nat.lt_succ_of_le owner)
  obtain ⟨-, spare⟩ := lies_cons.1 (passed'.todo (i + 1) i.lt_succ_self few.1)
  refine .seq (k₁ := 24 * b.unit ^ 2 + 2) (.ite_pos (zero.trans stage'.zero.symm)
      (.mono (steps_keep (T := T) (p := i + 1) stage'
    (by simp [same, free]) (built'.new.parts le_rfl).1 (by simpa using (passed'.old.parts (p := i + 1) few.1).1) few.1
    (by simp [same, cursor]) slot (by omega) (by simp [same, count, top])) fun E ⟨mem, eight, sixteen, three, kept⟩ =>
        ?_))
  have high v (hv : (i + 1) * size s ≤ v) : E.mem v = writeAt D.mem T (numWords s' ((g.length + 1) * size s')) v :=
    mem ▸ writeAt_outside _ _ _ (.inr (by simp; omega))
  have new : Lies E.mem T (fields s' (top g) y) := (lies_append.2 ⟨lies_writeAt .., by
    rw [length_numWords]
    exact parts.frame fun _ _ => writeAt_outside _ _ _ (.inr (by simp [add_assoc]))⟩).frame fun _ _ => high _ (by omega)
  have built₁ : Built B s' g E.mem := built'.frame fun v _ out => (high v (by omega)).trans
    (writeAt_outside _ _ _ (by rw [top, here] at out; simp; omega))
  have under : ∀ v < T, writeAt D.mem T (numWords s' ((g.length + 1) * size s')) v = D.mem v :=
    fun v hv => writeAt_outside _ _ _ (.inl hv)
  refine .mono (finish (q := g.length + 1) (g' := y :: g) (t' := t.insert s' (i + 1) y 0) ?_
    ⟨built₁.new.cons (by rwa [top, here]), fun v le out => built₁.gaps v le fun ⟨q, hq, inside⟩ =>
      out ⟨q, hq.trans (Nat.le_succ _), inside⟩⟩ ⟨?_, index.sorted.insert, ?_, fun a ha => ?_, fun x hx => ?_,
      List.forall_mem_cons.2 ⟨le_rfl, fun p hp => (index.moves p hp).trans (Nat.le_succ _)⟩⟩
    (eight ▸ (lies_append.1 new).1) (by omega) eight.le (by simp [kept, same]))
    fun F ⟨passed, built, index, sixteen', three', rest⟩ => ⟨_, _, _, ite_eq_right fresh, passed, built, index,
      by rw [sixteen', sixteen, ← here, top, List.length_cons, Nat.succ_mul (_ + 1), Nat.add_assoc],
      three'.trans three, rest⟩
  · have off {p a l} (lies : Lies D.mem a l) (le : p ≤ h.length) (low : p * size s ≤ a)
        (high : a + l.length ≤ p * size s + 4 * s + 1 ∨ i < p ∧ a + l.length ≤ p * size s + size s) : Lies E.mem a l :=
      lies.frame fun k hk => by
        have := stage.below le
        rw [mem, writeAt_outside, under _ (by omega)]
        obtain rfl | ne := eq_or_ne p (t.slot s' y (0, false) 0).1
        exacts [by omega, by have := apart (s := s) ne; simp; omega]
    exact ⟨fun p le => off (passed'.old p le) le (by omega) (by simp; omega),
      fun p le => off (p := p) (passed'.done p le) (by omega) (by omega) (by simp; omega),
      fun p lt le => off (passed'.todo p lt le) le (by omega) (by simp; omega)⟩
  · refine mem ▸ (index'.frame fun p le v _ _ => under v
        (by have := stage.below (p := p) (by omega); omega)).hangs.insert
      (List.nodup_cons.2 ⟨?_, index.once⟩) fun c => lies_iff.2 fun k hk => ?_
    · simpa using fun x y ha => by have := (index.nodes _ ha).1; omega
    · have := place_inside (s := s) (o := (i + 1, c))
      simp only [numWords_zero, List.length_replicate, List.getElem_replicate] at hk this ⊢
      have word := lies_iff.1 spare (place s (i + 1, c) + k - ((i + 1) * size s + 3 * s + 1)) (by simp; omega)
      rwa [Nat.add_sub_cancel' (by omega), List.getElem_replicate, ← under _ (by omega)] at word
  · refine ((Trie.items_insert.map _).cons _).nodup_iff.2 ((List.Perm.swap ..).nodup_iff.1
      (List.nodup_cons.2 ⟨?_, index.once⟩))
    simpa using fun x y ha => by have := (index.nodes _ ha).1; omega
  · obtain ⟨left, right, -⟩ := stage.ordered.tree_cell (p := i + 1) i.succ_pos few.1
    obtain rfl | ha := List.mem_cons.1 (Trie.items_insert.subset ha)
    · exact ⟨le_rfl, by rw [moved_cons places (Nat.le_of_lt_succ left), moved_cons places (Nat.le_of_lt_succ right),
          hy],
        List.mem_cons_self,
        by simp [moved, places]⟩
    · obtain ⟨le, parts, known, place⟩ := (index.next (q := g.length) stage.ordered few.1 places le_rfl).nodes a ha
      have old := index.nodes a ha
      have ne : y ≠ a.2 := fun e => fresh (e ▸ known)
      have pos : 0 < a.1 := Nat.pos_of_ne_zero fun e => (List.nodup_cons.1 index.once).1 (e ▸ List.mem_map_of_mem ha)
      obtain ⟨first, second, -⟩ := stage.ordered.tree_cell pos (by omega)
      rw [moved_cons places old.1, moved_cons places (by omega), moved_cons places (by omega)]
      exact ⟨le, old.2.1, List.mem_cons_of_mem _ known, by simp [old.2.2.2, List.idxOf_cons_ne _ ne]⟩
  · obtain rfl | hx := List.mem_cons.1 hx
    · exact ⟨_, Trie.items_insert.symm.subset List.mem_cons_self⟩
    · exact (index.all x hx).imp fun p hp => Trie.items_insert.symm.subset (List.mem_cons_of_mem _ hp)

private theorem steps_copyC (passed : Passed s s' h M 0 [] C.mem)
    (root : Lies C.mem (place s (0, false)) (numWords s 0)) (clean : ∀ v, B ≤ v → C.mem v = 0)
    (ordered : Ordered h) (room : Room b s N) (room' : Room b s' N') (few : h.length ≤ N ∧ h.length + 1 ≤ N')
    (wide : s' ≤ s + 1) (base : B = top h * size s) (width : C.aregs 1 = s) (free : C.aregs 2 = B)
    (words : C.aregs 5 = size s) (zero : C.aregs 11 = 0) (width' : C.aregs 13 = s') (words' : C.aregs 14 = size s')
    {w} (e : h.foldr (copy M) ([], []) = w) :
    b.Steps Θ copyC C (2100 * b.unit ^ 2 * (h.length + 1)) fun D => Passed s s' h M h.length w.2 D.mem ∧
      Built B s' w.1 D.mem ∧ (∀ p ∈ w.2, p ≤ w.1.length) ∧ Set s' B D ∧ D.aregs 16 = B + top w.1 * size s' ∧ D.aregs 3
          = top w.1 ∧
        ∀ a ∈ [1, 4, 5], D.aregs a = C.aregs a := by
  have short := room.short
  have short' := room'.short
  have := size_eq s
  have := size_eq s'
  have unit := room.square
  have near := room.near (p := top h) (by simp [top]; omega)
  have one := room'.near (p := 1) (by omega)
  let done (i : ℕ) := (h.drop (h.length - i)).foldr (copy M) ([], [])
  have rounds := Nat.mul_le_mul_right h.length (show 2090 * b.unit ^ 2 + 2 ≤ 2100 * b.unit ^ 2 by omega)
  rw [Nat.mul_succ]
  refine .seq (k₁ := b.unit) (.point (.seq (k₁ := b.unit) (.point (.bind (steps_advance (N := size s')
    (by simp [words']) (by simp [zero]) (by omega) (by simp [free]; omega)) fun D ⟨⟨mem, kept⟩, at₁⟩ =>
      .seq (k₁ := b.unit) (.point (.seq (k₁ := 1) (.succ (by simp [kept, zero]; omega) (.seq (k₁ := b.unit) (.point
        (.mono (steps_while (N := h.length) (j := 2090 * b.unit ^ 2) (fun i E => Passed s s' h M i (done i).2 E.mem ∧
          Built B s' (done i).1 E.mem ∧ (∃ t, Indexed s s' h i (done i).1 (done i).2 t E.mem) ∧ Set s' B E ∧ E.aregs
              16 = B + top (done i).1 * size s' ∧
            E.aregs 3 = top (done i).1 ∧ E.aregs 15 = (i + 1) * size s ∧ ∀ a ∈ [1, 4, 5], E.aregs a = C.aregs a)
          ?first (fun i le E now => ?test) fun i lt E ⟨passed, built, ⟨t, index⟩, set, free, count, cursor, same⟩ =>
              ?round)
          fun E ⟨passed, built, ⟨_, index⟩, set, free, count, _, same⟩ => ?last))))))))))
  case first =>
    simp only [done, Nat.sub_zero, List.drop_length, List.foldr_nil, Store.setAddr_mem, mem]
    refine ⟨passed, ⟨fun p le => lies_iff.2 fun k hk => ?_, fun v le _ => clean v le⟩,
      ⟨.leaf, root, trivial, by simp [Trie.items], nofun, nofun, nofun⟩,
      ⟨by simp [kept, zero], by simp [kept, free], by simp [kept, width'], by simp [kept, words']⟩,
      by simp [at₁, free, top], by simp [kept, zero, top], by simp [kept, words], by simp [kept]⟩
    obtain rfl := Nat.le_zero.1 le
    simp [clean _ le_self_add, fields, cell, numWords_zero]
  case last =>
    simp only [done, Nat.sub_self, List.drop_zero, e] at passed built index free count
    exact ⟨passed, built, index.moves, set, free, count, same⟩
  case test =>
    simp [now.2.2.2.2.2.2.1, now.2.2.2.1.base, base, top]
    omega
  obtain ⟨fewer, -, places, -⟩ := copying M (h.drop (h.length - i)) rfl
  rw [List.length_drop, Nat.sub_sub_self lt.le] at fewer places
  have next : done (i + 1) = copy M (cell h (i + 1)) (done i) := by
    simp only [done]
    rw [List.drop_eq_getElem_cons (by omega), List.foldr_cons, cell, List.getD_eq_getElem _ _ (by omega),
      show h.length - (i + 1) + 1 = h.length - i by omega]
  obtain ⟨mark, rest⟩ := lies_cons.1 (passed.todo (i + 1) i.lt_succ_self lt)
  have below : (i + 1) * size s + size s ≤ B := base ▸ cell_end_le (Nat.lt_succ_of_le lt)
  rw [next, copy]
  change (done i).1.length ≤ i at fewer
  change (done i).2.length = i at places
  generalize done i = w at *
  obtain ⟨g, f⟩ := w
  dsimp only at *
  have width := (same 1 (by simp)).trans width
  have finish {F : Store} {g' f' t'} (passed : Passed s s' h M (i + 1) f' F.mem) (built : Built B s' g' F.mem)
      (index : Indexed s s' h (i + 1) g' f' t' F.mem)
      (free : F.aregs 16 = B + top g' * size s') (count : F.aregs 3 = top g')
      (kept : ∀ a ∈ [1, 4, 5, 11, 12, 13, 14, 15], F.aregs a = E.aregs a) : b.Steps Θ (advance 15 5) F (6 * b.unit)
        fun G => Passed s s' h M (i + 1) f' G.mem ∧ Built B s' g' G.mem ∧
          (∃ t, Indexed s s' h (i + 1) g' f' t G.mem) ∧ Set s' B G ∧
          G.aregs 16 = B + top g' * size s' ∧ G.aregs 3 = top g' ∧ G.aregs 15 = (i + 1 + 1) * size s ∧
            ∀ a ∈ [1, 4, 5], G.aregs a = C.aregs a :=
    .mono (steps_advance (N := size s) (by simp [kept, same, words]) (by simp [kept, set.zero]) (by omega)
      (by simp [kept, cursor]; omega)) fun G ⟨⟨mem, kept'⟩, at'⟩ => ⟨mem ▸ passed, mem ▸ built, ⟨t', mem ▸ index⟩,
        set.of_eq (by simp [kept', kept]), by simp [kept', free], by simp [kept', count],
        by simp [at', kept, cursor, Nat.succ_mul], by simp [kept', kept, same]⟩
  refine .seq (k₁ := b.unit) (.point (.bind (steps_skipParts (N := s) (by simp [width]) (by simp [set.zero]) (by omega)
    (by simp [cursor]; omega)) fun F ⟨⟨mem₁, kept₁⟩, at₁⟩ => .seq (k₁ := 1) (.ld ?_)))
  replace at₁ : F.aregs 6 = (i + 1) * size s + 3 * s := by simpa [cursor] using at₁
  replace mem₁ : F.mem = E.mem := mem₁
  have same₁ a (ha : a ∉ [6, 10]) : F.aregs a = E.aregs a := by kept_by ha [kept₁ a]
  clear kept₁ kept
  rw [places]
  by_cases on : i + 1 ∈ M
  swap
  · rw [ite_eq_right on] at mark ⊢
    have zeros : Lies E.mem ((i + 1) * size s + 3 * s) (numWords s' (0 * size s')) := by
      rw [Nat.zero_mul, numWords_zero]
      exact (lies_cons.2 ⟨mark, rest⟩).of_prefix (List.replicate_succ ▸ List.prefix_replicate_iff.2
          ⟨by simp; omega, by simp⟩)
    exact .seq (k₁ := 2) (.ite_pos (by simp [mem₁, at₁, mark]) (.skip (.le (finish
      (by simpa only [Store.setReg_mem, mem₁, writeAt_of_lies zeros] using passed.next (q := 0) places wide)
      (by simpa [mem₁]) (by simpa [mem₁] using index.next ordered lt places (Nat.zero_le _))
      (by simp [same₁, free]) (by simp [same₁, count]) (by simp [same₁])))))
  rw [ite_eq_left on] at mark ⊢
  refine .seq (k₁ := 2080 * b.unit ^ 2 + 2) (.ite_neg (by simp [mem₁, at₁, mark]) (.mono (steps_placeC (M := M) (f := f)
    (t := t) ⟨set.of_eq (by simp [same₁]), room, room', ⟨lt, few.1, few.2, fewer⟩, wide, ordered, base,
      by simp [same₁, width], by simp [same₁, free, top]⟩ (by simpa [mem₁]) (by simpa [mem₁]) (by simpa [mem₁]) places
          rfl
    (by simp [same₁, count]) (by simp [same₁, same, words]) (by simp [at₁]) (by simp [same₁, cursor]))
      fun G ⟨g', q, t', result, passed, built, index, free, count, kept⟩ => .le (k₁ := 6 * b.unit) ?_))
  have := finish passed built index free count fun a ha => (kept a ha).trans (same₁ a (by simp at ha ⊢; omega))
  split at result <;> cases result <;> simpa only [*, ite_true, ite_false] using this

private theorem steps_moveC (built : Built B s g C.mem) (set : Set s B C) (ordered : Ordered g)
    (room : Room b s N) (few : g.length + 1 ≤ N) (far : 64 * B ≤ b.far)
    (free : C.aregs 16 = B + top g * size s) :
    b.Steps Θ moveC C (6 * (top g * size s) + 4 * (B + size s) + 12 * b.unit) fun D => Stored s g D ∧
      ∀ a ∈ [3, 4], D.aregs a = C.aregs a := by
  have short := room.short
  have words := size_eq s
  have near := room.near (p := top g) (by simp [top]; omega)
  obtain ⟨L, hL⟩ : ∃ L, top g * size s = L := ⟨_, rfl⟩
  rw [hL] at near free ⊢
  refine .seq (k₁ := b.unit) (.point (.seq (k₁ := b.unit) (.point (.bind (steps_while (N := L) (j := 4)
    (fun i D => Changed C [8, 9, 10] (writeAt C.mem 0 (readWords C.mem B i)) D ∧ D.aregs 8 = B + i ∧ D.aregs 9 = 0 + i)
    ⟨⟨by simp [readWords], fun r hr => by simp_all⟩, by simp [set.base], by simp [set.zero]⟩
    (fun i _ D h => by simp [h.2.1, h.1.aregs, free]) fun i lt D h => .mono (steps_carry (.inl (Nat.zero_le _))
      (by omega) lt h) fun _ h => h.1) fun D ⟨⟨mem, kept⟩, _, nine⟩ => .seq (k₁ := b.unit) (.point (.bind
        (steps_advance (N := size s) (by simp [kept, set.words]) (by simp [kept, set.zero]) (by omega)
          (by simp [kept, free]; omega)) fun E ⟨⟨mem₁, kept₁⟩, at₁⟩ => .bind (steps_while (N := B + size s) (j := 2)
            (fun i F => Changed E [9, 10] (writeAt E.mem L (.replicate i 0)) F ∧ F.aregs 9 = L + i)
            ⟨⟨by simp, fun _ _ => rfl⟩, by simp [kept₁, nine]⟩
            (fun i _ F h => by simp [h.2, h.1.aregs, at₁, kept, free]; omega)
            fun i lt F h => .mono (steps_wipe (by omega) h) fun _ h => h.1) fun F ⟨⟨mem₂, kept₂⟩, _⟩ =>
              .seq (k₁ := b.unit) (.point (.le (k₁ := b.unit) (.point ⟨⟨ordered, ?_, fun v out => ?_,
                by simp [kept₂, kept₁, kept, set.width], by simp [kept₂, kept₁, nine, hL],
                by simp [kept₂, kept₁, kept, set.words], by simp [kept₂, kept₁, kept, set.zero]⟩,
                by simp [kept₂, kept₁, kept]⟩)))))))))
  all_goals
    have moved v (lt : v < L) : F.mem v = C.mem (B + v) := by
      rw [mem₂, writeAt_outside _ _ _ (.inl lt), mem₁, Store.setAddr_mem, mem, writeAt_apply, dite_eq_left (by simpa)]
      simp [readWords]
    simp only [Store.setAddr_mem]
  · refine fun p le => lies_iff.2 fun k hk => (moved _ ?_).trans (by
      simpa [Nat.add_assoc] using lies_iff.1 (built.new p le) k hk)
    have := Within.lt (a := 0) (s := s) ⟨p, le, Nat.le_add_right _ k, by simp at hk; omega⟩
    simpa [← hL, top] using this
  · obtain lt | le := lt_or_ge v L
    · refine (moved v lt).trans (built.gaps _ (by omega) fun ⟨p, le, _, _⟩ =>
          out ⟨p, ?_, by omega, by omega⟩)
      exact Nat.le_of_lt_succ (le.lt_of_ne fun e => by subst e; omega)
    rw [mem₂, writeAt_apply]
    split
    next => simp
    next away =>
      rw [mem₁, Store.setAddr_mem, mem, writeAt_outside _ _ _ (.inr (by simpa))]
      refine built.gaps v (by simp at away; omega) fun inside => ?_
      have := inside.lt
      rw [Nat.succ_mul, hL] at this
      simp at away
      omega

/-- The collection. Numbers get a word more only if the last address needs all words. -/
theorem steps_collectC (held : Stored s h C) (room : Room b s N) (few : h.length ≤ N) (root : C.aregs 4 = p * size s)
    (le : p ≤ h.length) (wide : (if h.length * size s < 2 ^ (64 * (s - 1)) then s else s + 1) = s')
    (room' : Room b s' N') (few' : h.length + 1 ≤ N') :
    b.Steps Θ collectC C (2200 * b.unit ^ 2 * (h.length + 1)) fun D => Stored s' (collect (h, p)).1 D ∧
      D.aregs 4 = (collect (h, p)).2 * size s' ∧ D.aregs 3 = top (collect (h, p)).1 := by
  have short := room.short
  have short' := room'.short
  have := size_eq s
  have := size_eq s'
  have unit := room.square
  have range : s' ≤ s + 1 := by rw [← wide]; split <;> omega
  have near := room.near (p := top h) (by simp [top]; omega)
  have near' := room.near (p := p) (by omega)
  obtain ⟨w, hw⟩ : ∃ w, h.foldr (copy (Packed.marks (h, p))) ([], []) = w := ⟨_, rfl⟩
  obtain ⟨fewer, -⟩ := copying _ h hw
  have ordered := (Fits.collect (z := (h, p)) ⟨held.ordered, le, le_rfl⟩).1.1
  rw [show collect (h, p) = (w.1, moved w.2 p) by rw [← hw]; rfl] at ordered ⊢
  have old : top h * size s ≤ (h.length + 1) * b.unit := Nat.mul_le_mul_left _ (by omega)
  have new : top w.1 * size s' ≤ (h.length + 1) * b.unit := Nat.mul_le_mul (Nat.succ_le_succ fewer) (by omega)
  have square : 9 * ((h.length + 1) * b.unit) ≤ b.unit ^ 2 * (h.length + 1) := by
    rw [mul_comm _ b.unit, ← mul_assoc]
    exact Nat.mul_le_mul_right _ unit
  have once : b.unit ≤ (h.length + 1) * b.unit := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  simp only [Nat.mul_assoc] at *
  refine .bind (steps_widenC held room few) fun D ⟨_, e, ⟨mem, kept⟩, width, words⟩ => ?_
  obtain rfl := wide.symm.trans e
  have held' : Stored s h D := held.of_eq mem (by simp [kept])
  refine .bind (Nat.mul_assoc .. ▸ steps_markC held' room few (by simp [kept, root]) le range)
    fun E ⟨passed, leaf, clean, kept₁⟩ => .bind (Nat.mul_assoc .. ▸ steps_copyC passed leaf clean held.ordered room
        room'
      ⟨few, few'⟩ range rfl (by simp [kept₁, held'.width]) (by simp [kept₁, held'.free]) (by simp [kept₁, held'.words])
      (by simp [kept₁, held'.zero]) (by simp [kept₁, width]) (by simp [kept₁, words]) hw)
      fun F ⟨passed, built, moves, set, free, count, same⟩ => ?_
  have new' := moved_le (p := p) moves
  have below := Nat.mul_le_mul_right (size s') (show moved w.2 p ≤ top w.1 from new'.trans (Nat.le_succ _))
  have four : F.aregs 4 = p * size s := by simp [same, kept₁, kept, root]
  refine .seq (k₁ := 20 * b.unit) (.seq (k₁ := b.unit) (.point (.bind (steps_skipParts (N := s)
    (by simp [same, kept₁, held'.width]) (by simp [set.zero]) (by omega) (by simp [four]; omega))
      fun G ⟨⟨mem₂, kept₂⟩, at₂⟩ => .le (room'.fetch (p := moved w.2 p) (by omega)
        (by simpa [mem₂, at₂, four] using passed.done p le) (by simp [kept₂, set.width]) 16
            (by simp [kept₂, free]; omega)
        (.mono (steps_moveC (g := w.1) (by simpa [mem₂]) (set.of_eq (by simp [kept₂])) ordered room' (by omega)
            (by omega)
          (by simp [kept₂, free])) fun J ⟨held, kept₄⟩ => ⟨held, by simp [kept₄], by simp [kept₄, kept₂, count]⟩)))))

end QL.Pointer
