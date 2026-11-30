/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Heap.Cells
public import QL.Host.Oblivious.Load

/-! # A heap is written into the empty memory by a text without nesting

The register `21` holds the address that is being spelled in binary, `20` the one before. -/

public section

namespace QL.Pointer

open Crypto Crypto.Asm Asm.Code Tape Machine Heap Bounds
open Prog (Store)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- The code of an instruction. -/
@[expose] def insC : Ins → Code Ω Ξ
  | .zero => point 21 11
  | .even => advance 21 21
  | .odd => advance 21 21 ;; advance 21 5
  | .save => point 20 21
  | .join => alloc 20

/-- The instructions one after the other. -/
abbrev spell (l : List Ins) : Code Ω Ξ := l.foldr (insC · ;; ·) skip

/-- The instructions that write the cells, the oldest first, and spell the address of the tree. -/
abbrev letters (z : Packed) : List Ins := text z.1 (seek z.2 [])

/-- The heap is written, and the register `4` gets the address of the tree. -/
@[expose] def load (z : Packed) : Code Ω Ξ := spell (letters z) ;; point 4 21

theorem tame_load (z : Packed) : Tame 22 (load z : Code Ω Ξ) := by
  refine .seq ?_ (.point (by decide))
  induction letters z with
  | nil => exact .skip
  | cons i _ ih => exact .seq (by cases i <;> exact .of_check rfl) ih

theorem avoids_load (z : Packed) (q n) : (load z : Code Ω Ξ).Avoids q n := by
  refine ⟨?_, trivial⟩
  induction letters z with
  | nil => trivial
  | cons i _ ih => exact ⟨by cases i <;> exact avoids_of_hostFree rfl, ih⟩

theorem length_load (z : Packed) : (load z : Code Ω Ξ).length ≤ 80 * (letters z).length + 1 := by
  refine Nat.succ_le_succ ?_
  induction letters z with
  | nil => rfl
  | cons i l ih =>
    have : (insC i : Code Ω Ξ).length ≤ 80 := by
      cases i <;> simp [insC, alloc, advance, retreat, often, bump, count, carry, Code.length, Test.size]
    exact (add_le_add this ih).trans_eq (by rw [List.length_cons]; ring)

variable {b : Bounds} {s N k : ℕ} {h : Heap} {C : Store} {l : List Ins} {Q : Store → Prop}

/-- The store holds `h`, and the registers `3` and `20` are as in `C`. -/
private def Kept (s : ℕ) (h : Heap) (C D : Store) : Prop :=
  Stored s h D ∧ D.aregs 3 = C.aregs 3 ∧ D.aregs 20 = C.aregs 20

private theorem Kept.set {D : Store} (kept : Kept s h C D) {a : ℕ} (v : ℕ) (ha : a = 10 ∨ a = 21) :
    Kept s h C (D.setAddr a v) :=
  ⟨kept.1.of_eq rfl fun r hr => Function.update_of_ne (by simp at hr; omega) ..,
    (Function.update_of_ne (by omega) ..).trans kept.2.1, (Function.update_of_ne (by omega) ..).trans kept.2.2⟩

/-- The register `21` grows by the number `n` in the register `r`. -/
private theorem steps_more {D : Store} {r n v : ℕ} (kept : Kept s h C D) (times : D.aregs r = n) (now : D.aregs 21 = v)
    (far : v + n ≤ b.far) : b.Steps Θ (advance 21 r) D (b.unit + 4 * n + 1) fun E =>
        Kept s h C E ∧ E.aregs 21 = v + n :=
  steps_often (j := 1) (fun i E => Kept s h C E ∧ E.aregs 21 = v + i) times kept.1.zero ⟨kept.set _ (.inl rfl), now⟩
    (fun _ _ _ h => ⟨h.1.set _ (.inl rfl), h.2⟩) fun _ _ _ h =>
      .succ (by omega) ⟨⟨h.1.set _ (.inr rfl), congrArg (· + 1) h.2⟩, rfl, rfl⟩

variable (room : Room b s N)
include room

private theorem steps_seek {i : ℕ} (held : Stored s h C) (le : i ≤ N)
    (rest : ∀ D, Kept s h C D → D.aregs 21 = i * size s → b.Steps Θ (spell l) D k Q) :
    b.Steps Θ (spell (seek i l)) C (16 * b.unit * (i + 1) + k) Q := by
  have short := room.short
  fun_induction seek i l generalizing k with
  | case1 l =>
    exact .seq (k₁ := b.unit) (.point ((rest _ (Kept.set ⟨held, rfl, rfl⟩ _ (.inr rfl))
      (held.zero.trans (zero_mul _).symm)).le))
  | case2 i l pos ih =>
    have near := room.near (p := i) (by omega)
    have half : i / 2 * size s ≤ i / 2 * b.unit := Nat.mul_le_mul_left _ (by omega)
    have split := Nat.div_add_mod i 2
    refine (ih (k := 4 * (i / 2 * b.unit) + 8 * b.unit + k) (by omega) fun D kept at' => ?_).le (by
      nlinarith [Nat.mul_le_mul_right b.unit (show 20 * (i / 2) + 8 ≤ 16 * i by omega)])
    obtain even | odd := Nat.mod_two_eq_zero_or_one i
    · have same : i * size s = i / 2 * size s + i / 2 * size s := by rw [← add_mul]; congr 1; omega
      rw [dite_eq_left even]
      exact .bind (steps_more kept at' at' (by omega)) fun E ⟨kept, at'⟩ => (rest E kept (same ▸ at')).le
    · have same : i * size s = i / 2 * size s + i / 2 * size s + size s := by
        rw [← add_mul, ← add_one_mul]; congr 1; omega
      rw [dite_eq_right (by omega)]
      exact .seq (k₁ := 4 * (i / 2 * b.unit) + 8 * b.unit) (.bind (steps_more kept at' at' (by omega))
        fun E ⟨kept, at'⟩ => (steps_more kept kept.1.words at' (by omega)).mono fun F ⟨kept, at'⟩ =>
          (rest F kept (same ▸ at')).le)

private theorem steps_text (empty : Stored s [] C) (ordered : Ordered h) (few : h.length ≤ N)
    (rest : ∀ D, Stored s h D → D.aregs 3 = C.aregs 3 → b.Steps Θ (spell l) D k Q) :
    b.Steps Θ (spell (text h l)) C (80 * b.unit ^ 2 * h.length * (h.length + 1) + k) Q := by
  induction h generalizing l k with
  | nil => exact (rest C empty rfl).le (by simp)
  | cons x h ih =>
    obtain ⟨left, right, ordered⟩ := ordered
    have unit : b.unit ≤ b.unit ^ 2 := Nat.le_self_pow (by decide) _
    rw [List.length_cons] at few ⊢
    refine (ih ordered (by omega) (k := 16 * b.unit * (x.1 + 1) + (b.unit + (16 * b.unit * (x.2 + 1) +
      (40 * b.unit ^ 2 + k)))) fun D held three => steps_seek room held (by omega) fun E kept first => ?_).le
      (by nlinarith [Nat.mul_le_mul unit left, Nat.mul_le_mul unit right])
    have saved : Stored s h (E.setAddr 20 (E.aregs 21)) :=
      kept.1.of_eq rfl fun r hr => Function.update_of_ne (by simp at hr; omega) ..
    refine .seq (k₁ := b.unit) (.point (.le (steps_seek room saved (k := 40 * b.unit ^ 2 + k) (by omega)
      fun F kept' second => .bind (steps_alloc kept'.1 room (by omega) le_rfl (kept'.2.2.trans first) second
        ⟨left, right⟩) fun G ⟨held, _, same⟩ => (rest G held ?_).le)))
    exact (same 3 (by decide)).trans (kept'.2.1.trans (kept.2.1.trans three))

theorem steps_load {z : Packed} (empty : Stored s [] C) (fits : z.Fits N) :
    b.Steps Θ (load z) C (100 * b.unit ^ 2 * (z.1.length + 1) ^ 2) fun D =>
      Stored s z.1 D ∧ D.aregs 4 = z.2 * size s ∧ D.aregs 3 = C.aregs 3 := by
  have unit : b.unit ≤ b.unit ^ 2 := Nat.le_self_pow (by decide) _
  refine .bind (steps_text room empty fits.1 fits.2.2 (k := 16 * b.unit * (z.2 + 1) + 0)
    (Q := fun D => Stored s z.1 D ∧ D.aregs 21 = z.2 * size s ∧ D.aregs 3 = C.aregs 3) fun D held three =>
      steps_seek room held (fits.2.1.trans fits.2.2) fun E kept at' => .skip ⟨kept.1, at', kept.2.1.trans three⟩)
    (fun D ⟨held, at', three⟩ => .le (.point ⟨held.of_eq rfl fun r hr =>
        Function.update_of_ne (by simp at hr; omega) ..,
      at', three⟩) (Nat.le_sub_of_add_le ?_)) ?_
  all_goals nlinarith [Nat.mul_le_mul unit fits.2.1, Nat.zero_le (b.unit ^ 2 * z.1.length)]

end QL.Pointer
