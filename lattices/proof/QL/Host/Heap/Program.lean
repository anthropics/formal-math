/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Heap.Collect
public import QL.Host.Heap.Load
public import QL.Run.Short.Sim.Plain
public import QL.Poly.Core.Bounded
import QL.Poly.Tactic.Derive

/-! # The machine on pointers

A table of rules is applied to a tree again and again. A rule may call a name, and it builds the next tree from the
symbol that comes back. After a collection that leaves `n` cells, `n + 1` rounds pass until the next one. -/

public section

open scoped ENNReal

namespace QL.Pointer

open Crypto Crypto.Comp Crypto.Asm Asm.Code Tape Machine Heap Packed Bounds
open Prog (Store wt)

variable {Ω ω : Type}

/-- The rule applies to the trees on which `test` is the leaf. -/
structure Rule (Ω : Type) : Type where
  test : TreeEx
  name : Option Ω
  next : Sym → TreeEx

/-- The size of the expressions. -/
@[expose] def Rule.size (r : Rule Ω) : ℕ :=
  6 * (r.test.parts.length + (r.next none).parts.length + (r.next (some false)).parts.length +
    (r.next (some true)).parts.length)

/-- The rule for a tree; without one the program halts. -/
@[expose] def pick (table : List (Rule Ω)) (v : BinaryTree) : Option (Rule Ω) := table.find? (·.test.eval v = .nil)

/-- The symbol in a word. -/
@[expose] def heard (y : Word) : Sym := if y = 0 then none else some (y ≠ 2)

/-- Names without a query, which answer a word. -/
abbrev asks (Ω : Type) : QSig Ω Empty := ⟨fun _ => 0, fun _ => 64, nofun, nofun⟩

variable (table : List (Rule Ω)) (E : FnT (callSig (asks Ω)) ω)

/-- What a round is worth, if the next tree is worth `T` and the end `F`. -/
@[expose] noncomputable def turn (T : BinaryTree → ω → ℝ≥0∞) (F : ω → ℝ≥0∞) (v : BinaryTree) (ν : ω) : ℝ≥0∞ :=
  (pick table v).elim (F ν) fun r => r.name.elim (T ((r.next none).eval v) ν) fun o =>
    E ⟨o, 0⟩ (fun y => T ((r.next (heard y)).eval v)) ν

/-- The value of the first rounds on trees with at most `cap` distinct subtrees, at the price `x` for each. -/
@[expose] noncomputable def turns (x : ℝ≥0∞) (cap : ℕ) (F : ω → ℝ≥0∞) : ℕ → BinaryTree → ω → ℝ≥0∞
  | 0, _, _ => 0
  | n + 1, v, ν => ⨅ _ : v.dag ≤ cap, x + turn table E (turns x cap F n) F v ν

/-! ## The text -/

/-- The tree at the register `20` is the next one. The register `6` is zero at the end only. -/
@[expose] def goOn (e : TreeEx) : Code Ω Empty := evalC 20 e ;; point 4 20 ;; point 6 5

/-- A rule is applied; the answer passes through the first free cell. -/
@[expose] def Rule.code (r : Rule Ω) : Code Ω Empty := r.name.elim (goOn (r.next none)) fun o =>
  call o (.reg 2) ;; atom (.ld 0 (.reg 2)) ;; atom (.st (.reg 2) (.lit 0)) ;; ite (.zero 0) (goOn (r.next none))
    (atom (.op .sub 0 (.reg 0) (.lit 2)) ;; ite (.zero 0) (goOn (r.next (some false))) (goOn (r.next (some true))))

/-- The first rule that applies. -/
@[expose] def choose : List (Rule Ω) → Code Ω Empty
  | [] => point 6 11
  | r :: rest => evalC 20 r.test ;; ite (.eq (.reg 20) (.reg 11)) r.code (choose rest)

/-- Words for the addresses of `15 m + 14` cells, and one more. -/
@[expose] def width (m : ℕ) : ℕ := wt ((15 * m + 14) * (12 * wt (15 * m + 14) + 13)) + 1

/-- The first tree, then the rounds. -/
@[expose] def machine (z : Packed) : Code Ω Empty :=
  (inc 1 (width z.1.length) ;; inc 5 (size (width z.1.length)) ;; point 2 5 ;; load z ;; point 6 5) ;;
    whileNot (.eq (.reg 6) (.reg 11))
      ((ite (.eq (.reg 3) (.reg 11)) collectC skip ;; atom (.asub 3 (.lit 1))) ;; choose table)

/-- The PROGRAM. -/
@[expose] def program (z : Packed) : Prog Ω Empty := (machine table z).assemble

/-! ## Sizes -/

private theorem width_mono {m m' : ℕ} (le : m ≤ m') : width m ≤ width m' := by
  have := Prog.wt_mono (show 15 * m + 14 ≤ 15 * m' + 14 by omega)
  exact Nat.succ_le_succ (Prog.wt_mono (Nat.mul_le_mul (by omega) (by omega)))

private theorem width_le (m : ℕ) : width m ≤ 2 * wt (15 * m + 14) + 2 := by
  obtain ⟨pos, lt⟩ := Prog.wt_le_iff.1 (le_refl (wt (15 * m + 14)))
  rw [width]
  generalize wt (15 * m + 14) = t at *
  have small : t < 2 ^ (64 * t) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  refine Nat.succ_le_succ (Prog.wt_le_iff.2 ⟨by omega, ?_⟩)
  rw [show 64 * (2 * t + 1) = 64 * t + (64 * t + 64) by omega, pow_add, pow_add]
  exact Nat.mul_lt_mul'' lt (by omega)

private theorem width_spec (m : ℕ) : (15 * m + 14) * size (width m) < 2 ^ (64 * (width m - 1)) :=
  (Nat.mul_le_mul_left _ (by have := width_le m; rw [size]; omega)).trans_lt (Prog.wt_le_iff.1 le_rfl).2

/-- The size of the table. -/
abbrev weight : ℕ := (table.map Rule.size).sum

/-- The words of the longest address. -/
@[expose] def unit (m : ℕ) : ℕ := size (width m) + 4

/-- The largest address. -/
@[expose] def far (m : ℕ) : ℕ := 64 * ((225 * m + 227) * size (width m))

/-- The steps for a round. -/
@[expose] def rate (m : ℕ) : ℕ := 40000 * (weight table + 1) * unit m ^ 2

/-- The bounds for trees with `m` distinct subtrees. -/
@[expose] def bounds (m : ℕ) : Bounds where
  regs := 26 + weight table
  far := far m
  unit := unit m
  cells := 40000 * (weight table + m + 1) * unit m ^ 2
  wide := Prog.wt_le_iff.2 ⟨Nat.succ_pos _, by
    have := width_spec m
    refine lt_of_lt_of_le (b := 2 ^ (64 * (width m - 1)) * 2 ^ 11) (by rw [far]; nlinarith) ?_
    exact pow_add 2 .. ▸ Nat.pow_le_pow_right two_pos (by simp only [unit, size]; omega)⟩

/-- The space. -/
@[expose] def space (m : ℕ) : ℕ := (bounds table m).space

variable {table E} {m s N r R : ℕ} {e : TreeEx} {z : Packed}

private theorem regs_eq : (bounds table m).regs = 26 + weight table := rfl

private theorem unit_eq : (bounds table m).unit = unit m := rfl

private theorem cells_eq : (bounds table m).cells = 40000 * (weight table + m + 1) * unit m ^ 2 := rfl

private theorem steps_le (e : TreeEx) : 1 ≤ e.steps ∧ e.steps ≤ 6 * e.parts.length := by
  induction e <;> simp [TreeEx.steps, TreeEx.parts] <;> omega

private theorem Rule.steps_le (r : Rule Ω) : r.test.steps ≤ r.size ∧ ∀ s, (r.next s).steps ≤ r.size := by
  refine ⟨(Pointer.steps_le _).2.trans (by rw [size]; omega), fun s => (Pointer.steps_le _).2.trans ?_⟩
  rcases s with _ | _ | _ <;> rw [size] <;> omega

private theorem tame_evalC (low : 11 ≤ R) (high : r + e.steps ≤ R) : Tame R (evalC r e : Code Ω Empty) := by
  have pos (e : TreeEx) := (steps_le e).1
  induction e generalizing r with
  | self | nil => exact .of_check (by simpa [evalC, Tame.check, TreeEx.steps, Nat.succ_le_iff] using high)
  | hd e ih | tl e ih =>
    rw [TreeEx.steps] at high
    exact (ih (by omega)).seq (.of_check (by simp [Tame.check, advance, often, Tame.plain, Tame.modest]; omega))
  | cons x y first second =>
    rw [TreeEx.steps] at high
    exact (first (by omega)).seq ((second (by omega)).seq (.of_check (by
      simp [Tame.check, alloc, advance, retreat, carry, bump, count, often, Tame.plain, Tame.modest]; omega)))
  | ifNil t x y test first second =>
    rw [TreeEx.steps] at high
    exact (test (by omega)).seq ((first (by omega)).ite (second (by omega)))

private theorem tame_goOn (high : 20 + e.steps ≤ R) : Tame R (goOn e : Code Ω Empty) :=
  (tame_evalC (by omega) high).seq (.mono (r := 20) (.of_check rfl) (by omega))

private theorem tame_code {rule : Rule Ω} (high : 20 + rule.size ≤ R) : Tame R rule.code := by
  have small {c : Code Ω Empty} (h : Tame.check 20 c) : Tame R c := .mono (.of_check h) (by omega)
  have on s : Tame R (goOn (rule.next s) : Code Ω Empty) := tame_goOn (by have := rule.steps_le.2 s; omega)
  rw [Rule.code]
  cases rule.name
  exacts [on _, (small rfl).seq ((small rfl).seq ((small rfl).seq ((on _).ite ((small rfl).seq ((on _).ite (on _))))))]

private theorem tame_choose (high : 20 + weight table ≤ R) : Tame R (choose table) := by
  induction table with
  | nil => exact .mono (r := 20) (.of_check rfl) (by omega)
  | cons rule rest ih =>
    simp only [weight, List.map_cons, List.sum_cons] at high ih
    exact (tame_evalC (by omega) (by have := rule.steps_le.1; omega)).seq ((tame_code (by omega)).ite (ih (by omega)))

/-! ## Room -/

private theorem nine_le (m : ℕ) : 9 ≤ unit m := by simp only [unit, size, width]; omega

private theorem room (pos : 0 < s) (le : s ≤ width m) (fits : (N + 1) * size s < 2 ^ (64 * s))
    (few : N ≤ 225 * m + 225) : Room (bounds table m) s N :=
  ⟨pos, fits, by simp only [unit_eq, unit, size]; omega,
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by simp only [size]; omega))⟩

/-- After a collection there is room for fifteen times as many cells. -/
private theorem room_next {n s' : ℕ} (old : Room (bounds table m) s N) (le : s ≤ width m) (few : n ≤ N)
    (most : n ≤ 15 * m + 14) (wide : (if n * size s < 2 ^ (64 * (s - 1)) then s else s + 1) = s') :
    s' ≤ width m ∧ Room (bounds table m) s' (15 * n + 15) := by
  have pos := old.pos
  split at wide <;> subst wide
  next small =>
    refine ⟨le, room pos le ?_ (by omega)⟩
    have : s - 1 < 2 ^ (64 * (s - 1)) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have := size_eq s
    rw [show 64 * s = 64 * (s - 1) + 64 by omega, pow_add, show (15 * n + 15 + 1) * size s = 15 * (n * size s) +
      16 * size s by ring]
    omega
  next large =>
    have lt : s < width m := le.lt_of_ne fun e => large ((Nat.mul_le_mul_right _ most).trans_lt (e ▸ width_spec m))
    have fits := old.address (p := n + 1) (by omega)
    refine ⟨lt, room (by omega) lt ?_ (by omega)⟩
    rw [Nat.mul_succ, pow_add]
    simp only [size] at fits ⊢
    nlinarith

/-! ## The rounds -/

/-- The store holds the tree `v`; there is room for the rounds until the next collection, of which `paid` steps are
paid. -/
private def Holding (table : List (Rule Ω)) (m more : ℕ) (v : BinaryTree) (paid : ℕ) (C : Store) : Prop :=
  ∃ s h p N, Stored s h C ∧ C.aregs 4 = p * size s ∧ p ≤ h.length ∧ tree h p = v ∧ s ≤ width m ∧
    Room (bounds table m) s N ∧ h.length + more + 14 * C.aregs 3 ≤ min N (15 * m + 14) ∧
    2200 * unit m ^ 2 * (h.length + more + 14 * C.aregs 3 + 1) ≤ paid + 33000 * unit m ^ 2 * C.aregs 3

variable {C : Store} {v : BinaryTree} {paid more cap : ℕ}

private theorem Holding.filled_le (h : Holding table m more v paid C) : filled C ≤ (16 * (m + 1) * unit m : ℕ) := by
  obtain ⟨s, h, p, N, held, -, -, -, -, room, few, -⟩ := h
  have : size s + 4 ≤ unit m := room.short
  exact held.filled_le.trans (Nat.cast_le.2 (Nat.mul_le_mul (by simp [top] at few ⊢; omega) (by omega)))

private theorem steps_goOn (h : Holding table m more v paid C) (rows : e.rows ≤ more) :
    (bounds table m).Steps (asks Ω) (goOn e) C (20 * unit m ^ 2 * (e.steps + 1)) fun D =>
      Holding table m 0 (e.eval v) paid D ∧ D.aregs 6 ≠ D.aregs 11 := by
  obtain ⟨s, h, p, N, held, root, le, rfl, narrow, room, few, due⟩ := h
  have same : (bounds table m).unit = unit m := rfl
  have : unit m ≤ unit m ^ 2 := Nat.le_self_pow two_ne_zero _
  rw [Nat.mul_succ (20 * _)]
  refine .bind (k₁ := 20 * unit m ^ 2 * e.steps) (steps_evalC e held room (by omega) le_rfl root le)
    fun D ⟨g, q, held', grown, at', inside, value, kept⟩ => .seq (.point (.le (k₁ := (bounds table m).unit) (.point
      ⟨⟨s, g ++ h, q, N, held'.of_eq rfl (by simp), by simpa, inside, value, narrow, room, ?_⟩,
        by simp [held'.words, held'.zero, size]⟩)))
  have three : ((D.setAddr 4 (D.aregs 20)).setAddr 6 ((D.setAddr 4 (D.aregs 20)).aregs 5)).aregs 3 = C.aregs 3 := by
    simp [kept]
  rw [three, List.length_append]
  exact ⟨by omega, (Nat.mul_le_mul_left _ (by omega)).trans due⟩

/-- The collection, if it is due. -/
private theorem steps_tidy (h : Holding table m 0 v paid C) (fits : v.dag ≤ m) : ∃ k paid',
    k + paid' ≤ paid + 33000 * unit m ^ 2 + 3 ∧ k ≤ 33000 * (m + 1) * unit m ^ 2 + 3 ∧ (bounds table m).Steps (asks Ω)
      (ite (.eq (.reg 3) (.reg 11)) collectC skip ;; atom (.asub 3 (.lit 1))) C k (Holding table m 14 v paid') := by
  obtain ⟨s, h, p, N, held, root, le, rfl, narrow, room, few, due⟩ := h
  obtain none | pos := (C.aregs 3).eq_zero_or_pos
  · simp only [none, Nat.mul_zero, Nat.add_zero, le_min_iff] at few due
    obtain ⟨narrow', room'⟩ := room_next room narrow few.1 few.2 rfl
    obtain ⟨⟨-, inside, small⟩, same⟩ := Fits.collect (z := (h, p)) ⟨held.ordered, le, le_rfl⟩
    have live := le_min_iff.1 small
    refine ⟨2200 * unit m ^ 2 * (h.length + 1) + 3, 33000 * unit m ^ 2, by omega,
      Nat.add_le_add_right ((Nat.mul_le_mul_left _ (show _ ≤ 15 * (m + 1) by omega)).trans_eq (by ring)) 3,
      .seq (k₁ := 2200 * unit m ^ 2 * (h.length + 1) + 2) (.ite_pos (none.trans held.zero.symm) (.mono
        (steps_collectC held room few.1 root le rfl room' (by omega)) (fun D ⟨held', root', count⟩ => .le (k₁ := 1)
          (.pred ⟨_, _, _, _, held'.of_eq rfl (by simp), by simpa, inside, same, narrow', room', ?_, ?_⟩)) le_rfl))⟩
    · have : (collect (h, p)).1.length ≤ m := live.2.trans fits
      have : (collect (h, p)).1.length ≤ h.length := live.1
      simp [count, top]
      omega
    · simp only [Store.setAddr_aregs, Function.update_self, count, top, Nat.add_sub_cancel]
      exact le_of_eq (by ring)
  · obtain ⟨l, left⟩ := Nat.exists_eq_add_one.2 pos
    rw [left] at few due
    exact ⟨3, paid + 33000 * unit m ^ 2, by omega, by omega, .seq (k₁ := 2) (.ite_neg (by simp [left, held.zero]) (.skip
      (.le (k₁ := 1) (.pred ⟨s, h, p, N, held.of_eq rfl (by simp), by simpa, le, rfl, narrow, room,
        by simp [left] at few ⊢; omega, by simp [left]; linarith⟩))))⟩

variable {W : Watch} {τ y : ℝ≥0∞} {p : Pool} {post : Store → ω → ℝ≥0∞} {T : BinaryTree → ω → ℝ≥0∞} {F : ω → ℝ≥0∞}
    {ν : ω}

private theorem Holding.room (h : Holding table m more v paid C) {k : ℕ} (a : ℕ) (le : k ≤ a * unit m ^ 2)
    (small : a ≤ 39000 * (weight table + m + 1)) : filled C + 1 + k ≤ (bounds table m).cells := by
  have pos : 1 ≤ unit m := Nat.succ_pos _
  have := Nat.mul_le_mul_left (m + 1) (Nat.le_self_pow two_ne_zero (unit m))
  have := Nat.mul_le_mul_right (unit m ^ 2) small
  grw [h.filled_le]
  have := Nat.mul_le_mul_right (unit m ^ 2) (show m + 1 ≤ weight table + m + 1 by omega)
  have := Nat.le_mul_of_pos_left (unit m) m.succ_pos
  rw [cells_eq, ← Nat.cast_add_one, ← Nat.cast_add, Nat.cast_le]
  simp only [Nat.mul_assoc, Nat.succ_eq_add_one] at *
  omega

private theorem Holding.room' (h : Holding table m more v paid C) {k : ℕ} (a : ℕ) (le : k ≤ a * unit m ^ 2)
    (small : a ≤ 39000 * (weight table + m + 1)) : filled C + k ≤ (bounds table m).cells :=
  (add_le_add_left le_self_add _).trans (h.room a le small)

private theorem Holding.of_eq {D : Store} (h : Holding table m more v paid C) (mem : D.mem = C.mem)
    (aregs : ∀ a ∈ [1, 2, 3, 4, 5, 11], D.aregs a = C.aregs a) : Holding table m more v paid D :=
  have ⟨s, h, p, N, held, root, rest⟩ := h
  ⟨s, h, p, N, held.of_eq mem (by simp [aregs]), (aregs 4 (by simp)).trans root, aregs 3 (by simp) ▸ rest⟩

private theorem value_code {rule : Rule Ω} (hE : E.Good ⊤) (own : W.top ≤ W.own)
    (onward : ∀ D μ v', Holding table m 0 v' paid D → D.aregs 6 ≠ D.aregs 11 → post D μ ≤ y + T v' μ)
    (rows : ∀ s, (rule.next s).rows ≤ 14) (light : rule.size ≤ weight table)
    (h : Holding table m 14 v paid C) : rule.code.Value ((bounds table m).invariant p) (byCalls E) τ 0 C post ν
      (τ * (30 * (rule.size + 1) * unit m ^ 2 : ℕ) + (y + rule.name.elim (T ((rule.next none).eval v) ν) fun o =>
        E ⟨o, 0⟩ (fun y => T ((rule.next (heard y)).eval v)) ν)) := by
  have hV := good_byCalls hE
  have square : 1 ≤ unit m ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have tame := tame_code (R := (bounds table m).regs) (rule := rule) (by rw [regs_eq]; omega)
  have on s {D} (h : Holding table m 14 v paid D) := (steps_goOn (Ω := Ω) h (rows s)).le
    (k := 20 * unit m ^ 2 * (rule.size + 1)) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (rule.steps_le.2 s)))
  rw [Rule.code] at tame ⊢
  cases named : rule.name with
  | none =>
    rw [named] at tame
    exact (on none h tame W _ _ τ p post ν _ hV own (h.room' (20 * (rule.size + 1)) (le_of_eq (by ring)) (by omega))
      fun D _ hD => onward D ν _ hD.1 hD.2).le (add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by nlinarith)) τ) _)
  | some o =>
    rw [named] at tame
    obtain ⟨s, g, -, -, held, -⟩ := id h
    have spare : C.mem (C.aregs 2) = 0 := held.clean _ fun inside => by
      have := inside.lt; rw [held.free, top] at this; omega
    have written (a : Word) :
        C.answered (C.aregs 2) ((asks Ω).inW o) (m := (asks Ω).outW o) a = C.write (C.aregs 2) [a] := by
      simp [Store.answered, toWords_single]
    have rest (a : Word) : (bounds table m).Steps (asks Ω) (atom (.ld 0 (.reg 2)) ;; atom (.st (.reg 2) (.lit 0)) ;;
        ite (.zero 0) (goOn (rule.next none)) (atom (.op .sub 0 (.reg 0) (.lit 2)) ;;
          ite (.zero 0) (goOn (rule.next (some false))) (goOn (rule.next (some true))))) (C.write (C.aregs 2) [a])
        (20 * unit m ^ 2 * (rule.size + 1) + 7) fun D => Holding table m 0 ((rule.next (heard a)).eval v) paid D ∧
          D.aregs 6 ≠ D.aregs 11 := by
      have back {D : Store} (mem : D.mem = writeAt (writeAt C.mem (C.aregs 2) [a]) (C.aregs 2) [0])
          (aregs : D.aregs = C.aregs) := on (heard a) (h.of_eq (D := D) (by simp [mem, ← spare]) (by simp [aregs]))
      refine .seq (k₁ := 1) (.ld (.seq (k₁ := 1) (.st ?_)))
      by_cases none : a = 0
      · rw [show heard a = .none from ite_eq_left none] at back ⊢
        exact .ite_pos (by simp [none]) (.le (back (by rfl) (by rfl)))
      refine .ite_neg (by simpa using none) (.seq (k₁ := 1) (.op ?_))
      by_cases two : a = 2
      · rw [show heard a = some false by rw [two]; rfl] at back ⊢
        exact .ite_pos (by simp [two, Op.eval]) (.le (back (by rfl) (by rfl)))
      · rw [show heard a = some true by rw [heard, ite_eq_right none, decide_eq_true two]] at back ⊢
        exact .ite_neg (by simpa [Op.eval, BitVec.sub_eq_iff_eq_add] using two) (.le (back (by rfl) (by rfl)))
    have few (a : Word) :
        filled (C.write (C.aregs 2) [a]) + (20 * unit m ^ 2 * (rule.size + 1) + 7 : ℕ) ≤ (bounds table m).cells :=
      (add_le_add_left (filled_write ..) _).trans (h.room (20 * (rule.size + 1) + 7) (by nlinarith) (by omega))
    refine .le (.seq_least (.call_of_keeps hV rfl ?_)) ?_
    · rintro D a rfl ⟨loaded, near, low, -⟩
      exact ⟨loaded.write, near.write fun _ _ => trivial, low,
        (congrArg filled (written a)).trans_le (le_of_add_le_left (few a))⟩
    · refine (add_le_add_right (hE.le_apply ⟨o, _⟩ _ (fun a => T ((rule.next (heard a)).eval v))
          (τ * (20 * unit m ^ 2 * (rule.size + 1) + 7 : ℕ) + y)
        (fun a _ μ => (Value.least_le (written a ▸ rest a ⟨(Pool.union_subset.1 tame.pool).2,
          Finset.subset_union_right.trans tame.targets⟩ W _ _ τ p post μ _ hV own (few a)
            fun D _ hD => onward D μ _ hD.1 hD.2)).trans_eq (add_assoc ..).symm) ν) _).trans ?_
      have cost : 2 + (20 * unit m ^ 2 * (rule.size + 1) + 7) ≤ 30 * (rule.size + 1) * unit m ^ 2 := by
        clear * - square
        generalize unit m ^ 2 = Q at *
        nlinarith
      rw [Subsingleton.elim (readBits _ _ _) 0, show (asks Ω).callSteps (.inl o) = 2 by simp
          [QSig.callSteps, words, wordBits], add_assoc, ← add_assoc,
        ← mul_add, ← Nat.cast_add]
      exact add_le_add (mul_le_mul_right (Nat.cast_le.2 cost) τ) le_rfl

private theorem value_choose {part : List (Rule Ω)} (hE : E.Good ⊤) (own : W.top ≤ W.own)
    (onward : ∀ D μ v', Holding table m 0 v' paid D → D.aregs 6 ≠ D.aregs 11 → post D μ ≤ y + T v' μ)
    (rows : ∀ r ∈ part, r.test.rows = 0 ∧ ∀ s, (r.next s).rows ≤ 14)
    (light : weight part ≤ weight table) (h : Holding table m 14 v paid C)
    (ended : ∀ D μ, D.aregs 6 = D.aregs 11 → post D μ ≤ y + F μ) :
    (choose part).Value ((bounds table m).invariant p) (byCalls E) τ 0 C post ν
      (τ * (100 * (weight part + 1) * unit m ^ 2 : ℕ) + (y + turn part E T F v ν)) := by
  have hV := good_byCalls hE
  have square : unit m ≤ unit m ^ 2 := Nat.le_self_pow two_ne_zero _
  have pos : 1 ≤ unit m := Nat.succ_pos _
  induction part generalizing C with
  | nil =>
    exact (Steps.point (b := bounds table m) (C := C) (a := 6) (a' := 11) (Q := fun D => D.aregs 6 = D.aregs 11)
        (by simp) (.mono (r := 20) (.of_check rfl)
        (by rw [regs_eq]; omega)) W _ _ τ p post ν _ hV own (h.room' 1 (by simpa) (by omega))
        fun D _ => ended D ν).le (add_le_add_left (mul_le_mul_right
            (Nat.cast_le.2 (by rw [unit_eq]; simp only [weight, List.map_nil, List.sum_nil]; omega)) τ) _)
  | cons rule rest ih =>
    simp only [weight, List.map_cons, List.sum_cons, List.forall_mem_cons] at rows light ih ⊢
    have test : 1 ≤ rule.test.steps ∧ rule.test.steps ≤ rule.size :=
      ⟨(steps_le _).1, rule.steps_le.1⟩
    obtain ⟨s, g, q, N, held, root, le, value, narrow, room, few, due⟩ := id h
    refine .le ((steps_evalC rule.test held room (by omega) le_rfl root le).value_seq
      (B := τ * (30 * (rule.size + 1) * unit m ^ 2 + 100 * ((rest.map Rule.size).sum + 1) * unit m ^ 2 + 2 : ℕ) +
        (y + turn (rule :: rest) E T F v ν))
      (tame_evalC (by rw [regs_eq]; omega) (by simp only [regs_eq, weight]; omega)) hV own
      (h.room' (20 * rule.test.steps) (le_of_eq (by rw [unit_eq]; ring)) (by simp only [weight]; omega))
      fun D ⟨new, r, held', empty, at', inside, found, kept⟩ => ?_) ?_
    · obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 (rows.1.1 ▸ empty))
      have h' : Holding table m 14 v paid D := ⟨s, g, q, N, held', (kept 4 (by omega) (by simp)).trans root, le, value,
        narrow, room, kept 3 (by omega) (by simp) ▸ ⟨few, due⟩⟩
      have applies : D.aregs 20 = D.aregs 11 ↔ rule.test.eval v = .nil := by
        rw [← value, ← found, tree_eq_nil inside, at', held'.zero]; simp [size]
      by_cases yes : rule.test.eval v = .nil
      · refine .le (.ite_pos hV (applies.2 yes) (value_code hE own onward rows.1.2 (le_of_add_le_left light) h')) ?_
        simp only [turn, pick, List.find?_cons, yes, decide_true, Option.elim, Test.size, ← add_assoc, ← mul_add,
          ← Nat.cast_add]
        exact add_le_add_left (add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by omega)) τ) _) _
      · refine .le (.ite_neg hV (mt applies.1 yes) ((ih rows.2 (le_of_add_le_right light) h').of_le hV
          fun _ _ => le_rfl)) ?_
        simp only [turn, pick, List.find?_cons, yes, decide_false, Test.size, ← add_assoc, Nat.cast_one, mul_one]
        gcongr
        push_cast
        grw [← zero_le (a := 30 * _ * _)]
        exact le_of_eq (by ring)
    · rw [← add_assoc, ← mul_add, ← Nat.cast_add]
      exact add_le_add_left (mul_le_mul_right (Nat.cast_le.2 (by rw [unit_eq]; nlinarith)) τ) _

private theorem tame_machine : Tame (bounds table m).regs (machine table z) := by
  have small {c : Code Ω Empty} (h : Tame.check 26 c) : Tame (bounds table m).regs c :=
    .mono (.of_check h) (by rw [regs_eq]; omega)
  exact (((small rfl).times _).seq (((small rfl).times _).seq ((small rfl).seq
    (((tame_load z).mono (by rw [regs_eq]; omega)).seq (small rfl))))).seq
        ((small rfl).seq (tame_choose (by rw [regs_eq]; omega))).whileNot

private theorem steps_inc {b : Bounds} {a k : ℕ} {Q} (le : C.aregs a + k ≤ b.far)
    (h : Q (C.setAddr a (C.aregs a + k))) :
    b.Steps (asks Ω) (inc a k) C k Q := by
  induction k generalizing C with
  | zero => exact .skip (by simpa [Store.setAddr] using h)
  | succ k ih =>
    refine .seq (k₁ := 1) (.succ (by omega) (ih (by simp; omega) ?_))
    simpa [Store.setAddr, Nat.add_assoc, Nat.add_comm 1] using h

/-- The run of the machine is worth what its rounds are worth. -/
theorem goes_program {cap : ℕ} {price B : ℝ≥0∞} (fits : z.Fits z.1.length) (hm : cap + (z.1.length + 1) ^ 2 ≤ m)
    (hE : E.Good ⊤) (rows : ∀ r ∈ table, r.test.rows = 0 ∧ ∀ s, (r.next s).rows ≤ 14) (own : W.top ≤ W.own)
    (paid : τ * rate table m ≤ price)
    (hB : ∀ n : ℕ, n ≤ W.horizon → turns table E price cap F n z.val ν ≤ B) :
    Goes (byCalls E) τ (fun _ => F) (space table m) 0 (program table z) (Store.start [0] []).forget ν
      (price * (z.1.length + 1) ^ 2 + B) := by
  have hV := good_byCalls hE
  have once : z.1.length + 1 ≤ (z.1.length + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have large : cap ≤ m ∧ z.1.length ≤ m := by omega
  have tame := tame_machine (table := table) (m := m) (z := z)
  have unit_le := nine_le m
  have square : 9 * unit m ≤ unit m ^ 2 := (Nat.mul_le_mul_right _ unit_le).trans_eq (sq _).symm
  have blank : (Store.start [0] []).forget = {} := by
    simp [Store.start, Store.forget]
  have narrow := width_mono large.2
  have short : size (width z.1.length) + 4 ≤ unit m := by simp only [unit, size]; omega
  have first : Room (bounds table m) (width z.1.length) z.1.length := room (Nat.succ_pos _) narrow
    ((Nat.mul_le_mul_right _ (by omega)).trans_lt ((width_spec _).trans_le (Nat.pow_le_pow_right two_pos (by omega))))
        (by omega)
  have near := first.near (p := 0) (Nat.zero_le _)
  let X k (D : Store) μ : ℝ≥0∞ := if D.aregs 6 = D.aregs 11 then τ + F μ else
    ⨅ (v) (due) (_ : Holding table m 0 v due D), τ * due + turns table E price cap F k v μ
  have loop {D} (h : Holding table m 0 z.val (2200 * unit m ^ 2 * (z.1.length + 1)) D) (on : D.aregs 6 ≠ D.aregs 11) :
      (whileNot (.eq (.reg 6) (.reg 11)) ((ite (.eq (.reg 3) (.reg 11)) collectC skip ;; atom (.asub 3 (.lit 1))) ;;
        choose table)).Value ((bounds table m).invariant (machine table z).pool) (byCalls E) τ 0 D (fun _ => F) ν
        (τ * (2200 * unit m ^ 2 * (z.1.length + 1) : ℕ) + B) := by
    refine .loop hV X (fun _ D μ off => by simp [X, show D.aregs 6 = D.aregs 11 from off, Test.size])
        (fun k D μ on => ⟨⨅
      (v) (due) (_ : Holding table m 0 v due D) (_ : v.dag ≤ cap), τ * (due + (rate table m - 1) : ℕ) +
        turn table E (turns table E price cap F k) F v μ, ?_, .of_iInf fun v => .of_iInf₂ fun due h => .of_iInf
          fun small => ?_⟩) fun k soon => ?_
    · simp only [X, show D.aregs 6 ≠ D.aregs 11 from on, ite_false, turns, ENNReal.add_iInf, Test.size]
      refine iInf_mono fun v => iInf₂_mono fun due _ => iInf_mono fun _ => ?_
      grw [← paid, show rate table m = rate table m - 1 + 1 from
        (Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (by omega))).symm]
      exact le_of_eq (by push_cast; ring)
    · obtain ⟨j, due', cost, most, tidy⟩ := steps_tidy (Ω := Ω) h (small.trans large.1)
      refine .le (tidy.value_seq (.mono (r := 26) (.of_check rfl) (by rw [regs_eq]; omega)) hV own
        (h.room' (33000 * (m + 1) + 1) (by rw [Nat.succ_mul]; omega) (by omega)) fun G h' =>
            value_choose (y := τ * (due' + 2 : ℕ)) (T := turns table E price cap F k) (F := F) hE own
          (fun D μ v' h on => ?_) rows le_rfl h' fun D μ off => ?_) ?_
      · simp only [X, on, ite_false, Test.Holds, ite_true, Test.size]
        grw [iInf_le _ v', iInf₂_le due' h]
        push_cast
        grw [← one_le_two]
        exact le_of_eq (by ring)
      · simp only [X, off, Test.Holds, ite_true, Test.size]
        push_cast
        grw [← zero_le (a := (due' : ℝ≥0∞))]
        exact le_of_eq (by ring)
      · simp only [← add_assoc, ← mul_add, ← Nat.cast_add]
        refine add_le_add_left (mul_le_mul_right (Nat.cast_le.2 ?_) τ) _
        have := Nat.le_mul_of_pos_left (unit m ^ 2) (weight table).succ_pos
        simp only [rate, Nat.mul_assoc, Nat.succ_eq_add_one] at *
        omega
    · simp only [X, on, ite_false]
      exact iInf_le_of_le z.val (iInf₂_le_of_le _ h (add_le_add_right (hB k soon) _))
  have start : (bounds table m).Steps (asks Ω) (inc 1 (width z.1.length) ;; inc 5 (size (width z.1.length)) ;;
      point 2 5 ;; load z ;; point 6 5) {} (4 * unit m + 100 * unit m ^ 2 * (z.1.length + 1) ^ 2) fun D =>
        Holding table m 0 z.val (2200 * unit m ^ 2 * (z.1.length + 1)) D ∧ D.aregs 6 ≠ D.aregs 11 := by
    have := size_eq (width z.1.length)
    rw [← unit_eq (table := table)] at short ⊢
    refine .seq (k₁ := (bounds table m).unit) (.le (steps_inc (by simp; omega) (.seq (k₁ := (bounds table m).unit)
      (.le (steps_inc (by simp; omega) (.seq (.point (.bind (steps_load first ⟨trivial, fun p le => ?_, fun _ _ => rfl,
        by simp, by simp [top], by simp, by simp⟩ fits) fun D ⟨held, root, three⟩ => .le (k₁ := (bounds table m).unit)
          (.point ⟨⟨_, z.1, z.2, _, held.of_eq rfl (by simp), by simpa, fits.2.1, rfl, narrow, first,
            by simp [three]; omega, by simp [three, unit_eq]⟩, by simp [held.words, held.zero, size]⟩)))))))))
    obtain rfl := Nat.le_zero.1 le
    exact lies_iff.2 fun _ _ => by simp [fields, cell, numWords_zero]
  have pool := tame.pool_length_le
  have setup : 65 + (4 * unit m + 100 * unit m ^ 2 * (z.1.length + 1) ^ 2) ≤
      200 * unit m ^ 2 * (z.1.length + 1) ^ 2 := by
    clear * - unit_le square once
    generalize unit m ^ 2 = Q, (z.1.length + 1) ^ 2 = n at *
    nlinarith
  have room : filled {} + (4 * unit m + 100 * unit m ^ 2 * (z.1.length + 1) ^ 2 : ℕ) ≤ (bounds table m).cells := by
    rw [show filled {} = 0 by simp [filled], zero_add, cells_eq, Nat.cast_le]
    clear * - setup hm
    generalize unit m ^ 2 = Q, (z.1.length + 1) ^ 2 = n at *
    nlinarith [Nat.mul_le_mul_left Q (le_of_add_le_right hm), Nat.zero_le (weight table * Q)]
  refine blank ▸ (Value.assemble_within (c := machine table z) hV
      (start.value_seq ⟨(Pool.union_subset.1 tame.pool).1, Finset.subset_union_left.trans tame.targets⟩ hV
      own
    room fun D h => loop h.1 h.2) (T := 0)
        rfl rfl
      (fun _ => le_rfl) (fun D near => ?_) (fun D shown near loaded => ⟨loaded, { near with
        regs d out := near.regs d fun inside => out (tame.written inside), aregs a out := near.aregs a fun inside =>
            out (tame.written inside)
        mem _ out := (out trivial).elim }, fun a => by simp [shown], by simp [filled, show D.mem = fun _ => 0 from
          congrArg Store.mem shown]⟩) fun _ _ _ => le_rfl).mono ?_
  · have fp := Near.fp_le_of_finite (A := ∅) (B := {}) (T := 2 ^ 64 * 65)
        (by simpa using near.mono (mod_cast by simp; omega))
    have regs := spaceBound_le_of_subset tame.written (2 ^ 64 * 65) ∅
    have two : wt (2 ^ 64 * 65) ≤ unit m := (show _ ≤ 2 by decide).trans (by omega)
    have := Nat.mul_le_mul_left (bounds table m).regs two
    exact Nat.cast_le.2 (fp.trans ((le_of_eq (by simp [Store.fp])).trans
        (regs.trans (by simp only [Bounds.space, unit_eq, Finset.card_empty]; omega))))
  · have cost : (machine table z).pool.length + (4 * unit m + 100 * unit m ^ 2 * (z.1.length + 1) ^ 2) +
        2200 * unit m ^ 2 * (z.1.length + 1) ≤ rate table m * (z.1.length + 1) ^ 2 := by
      rw [rate]
      clear * - setup pool once
      generalize unit m ^ 2 = Q, (z.1.length + 1) ^ 2 = n at *
      nlinarith [Nat.zero_le (weight table * Q * n), Nat.mul_le_mul_left Q once]
    rw [← add_assoc, ← add_assoc, ← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add]
    grw [cost, ← paid, Nat.cast_mul, mul_assoc, Nat.cast_pow, Nat.cast_add_one]

private theorem classical_evalC : (evalC r e : Code Ω Empty).Classical := by
  induction e generalizing r <;> simp [evalC, alloc, advance, retreat, often, carry, bump, count, *]

private theorem length_evalC : (evalC r e : Code Ω Empty).length ≤ 70 * e.parts.length := by
  induction e generalizing r with
  | self | nil => exact (by decide : 1 ≤ 70)
  | hd e ih | tl e ih => have := @ih r; simp [evalC, advance, often, TreeEx.parts, Code.length, Test.size]; omega
  | cons x y first second =>
    have := @first r
    have := @second (r + 1)
    simp [evalC, alloc, advance, retreat, often, carry, bump, count, TreeEx.parts, Code.length, Test.size]
    omega
  | ifNil t x y test first second =>
    have := And.intro (@test r) (And.intro (@first r) (@second r))
    simp [evalC, TreeEx.parts, Code.length, Test.size]
    omega

private theorem plain_choose : (choose table).Classical ∧ (choose table).length ≤ 20 * weight table + 1 := by
  induction table with
  | nil => exact ⟨trivial, le_rfl⟩
  | cons rule rest ih =>
    have one (e : TreeEx) := And.intro (length_evalC (Ω := Ω) (r := 20) (e := e)) (steps_le e)
    have := And.intro (And.intro (one rule.test) (one (rule.next none)))
      (And.intro (one (rule.next (some false))) (one (rule.next (some true))))
    have := ih.2
    rw [choose, Rule.code]
    cases rule.name <;> simp [goOn, classical_evalC, ih.1, weight, Rule.size, Code.length, Test.size] at * <;> omega

theorem classical_program : (program table z).Classical := by
  have steps a k : (inc a k : Code Ω Empty).Classical := by induction k <;> simp_all [inc, times, Nat.repeat]
  exact Classical.assemble (by simp [machine, avoids_load, plain_choose, steps, collectC, widenC, markC, copyC,
    placeC, moveC, keep, forward, part, search, descend, flag, skipParts, advance, retreat, often, carry, wipe, bump,
    count])

theorem length_program :
    (program table z).length ≤ 400 * (weight table + z.1.length + 10) + 80 * (letters z).length := by
  have collector : (collectC : Code Ω Empty).length ≤ 1000 := (by decide : (collectC : Code Empty Empty).length ≤ 1000)
  have := (plain_choose (table := table)).2
  have := length_load (Ω := Ω) (Ξ := Empty) z
  have := Prog.wt_le_succ (15 * z.1.length + 14)
  have := width_le z.1.length
  refine (tame_machine (m := 0)).length_assemble_le.trans ?_
  simp [machine, inc, size, Code.length, Test.size]
  omega

section
variable {Γ : Ctx} {m : Γ.ι → ℕ} (h : PBd Γ m)
include h

theorem pbd_unit : PBd Γ fun i => unit (m i) :=
  PBd.of_le (show PBd Γ fun i => 12 * (15 * m i + 15) + 17 by poly) fun i => by
    have := Prog.wt_le_succ (15 * m i + 14)
    have := width_le (m i)
    simp only [unit, size]
    omega

theorem pbd_rate : PBd Γ fun i => rate table (m i) := (PBd.const _).mul ((pbd_unit h).pow 2)

theorem pbd_space : PBd Γ fun i => space table (m i) := by
  have := pbd_unit h
  simp only [space, Bounds.space, regs_eq, unit_eq, cells_eq]
  poly

end

end QL.Pointer
