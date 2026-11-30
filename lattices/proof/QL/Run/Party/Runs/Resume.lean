/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Runs.Plays
public import QL.Data.Index.Heap
import QL.Circuit.Compile.Lines
import QL.Data.Basic.Prefix

/-! # A party is interrupted at each message and resumed from its saved configuration

The configuration of the tree machine shares subtrees, so it is saved as a heap. -/

public section

namespace QL

open QL.BinaryTree

/-! ## The configuration `tape ⫶ value ⫶ stack` of a party -/

namespace Cryptography

open Process

section
open TreeEx

/-- One round: rest at the end, make a step, read a bit from the tape, or rest at a query. -/
def roundEx : TreeEx :=
  let tape := hd self; let value := hd (tl self); let stack := tl (tl self)
  ifNil stack self <| ifNil stack.hd.hd.tl.tl.tl.tl.tl.tl.tl.tl.tl.tl (cons tape (TreeEx.subst (.tl .self) stepEx)) <|
    ifNil (hd value) (cons (tl tape) (cons (hd tape) (tl stack))) self

/-- On `answer ⫶ configuration`: the answer is taken, unless the run has ended. -/
@[expose] def takeEx : TreeEx :=
  let stack := tl (tl (tl self))
  ifNil stack (tl self) (cons (hd (tl self)) (cons (hd self) (tl stack)))

/-- The message: the output or the query. -/
@[expose] def sayEx : TreeEx :=
  ifNil (tl (tl self)) (cons (quote (.nil ⫶ .nil)) (hd (tl self))) (cons nil (tl (hd (tl self))))

end

/-- The program `c` waits for its input, as for an answer. -/
@[expose] def fresh (c tape : BinaryTree) : BinaryTree := tape ⫶ nil ⫶ circ ⫶ c ⫶ nil

/-- The answer `a` is taken and `n` rounds are made. -/
private def turn (n : ℕ) (a x : BinaryTree) : BinaryTree := (roundEx.eval ·)^[n] (takeEx.eval (a ⫶ x))

/-- The same on a heap. -/
@[expose] def resume (n : ℕ) (a : BinaryTree) (z : Packed) : Packed :=
  (Packed.run roundEx.ops)^[n] (.run takeEx.ops (.run (TreeEx.cons (.quote a) .self).ops z))

/-- The message of a saved configuration, if it has at most `m` bits. -/
@[expose] def saying (m : ℕ) (z : Packed) : BinaryTree := Packed.unpack m (.run sayEx.ops z)

/-- A tree is put on an empty heap. -/
@[expose] def stored (v : BinaryTree) : Packed := .run (TreeEx.quote v).ops ([], 0)

/-- The number of cells that `resume` adds, for answers of size at most `s`. -/
@[expose] def growth (n s : ℕ) : ℕ := 2 * s + 1 + takeEx.ops.length + n * roundEx.ops.length

section
variable {n s N : ℕ} {a v : BinaryTree} {z : Packed}

private theorem fits_empty : Packed.Fits 0 ([], 0) := ⟨trivial, le_rfl, le_rfl⟩

theorem fits_stored : (stored v).Fits (2 * v.size) :=
    (fits_empty.run _).mono (by have := TreeEx.length_ops_quote v; omega)

theorem val_stored : (stored v).val = v := (fits_empty.val_run _).trans (TreeEx.eval_quote ..)

private theorem fits_rounds (fits : z.Fits N) (n : ℕ) :
    ((Packed.run roundEx.ops)^[n] z).Fits (N + n * roundEx.ops.length) ∧
      ((Packed.run roundEx.ops)^[n] z).val = (roundEx.eval ·)^[n] z.val := by
  induction n with
  | zero => exact ⟨fits.mono (by omega), rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih.2]
    exact ⟨(ih.1.run _).mono (by rw [add_one_mul, add_assoc]), ih.1.val_run _⟩

private theorem fits_taken (fits : z.Fits N) (small : a.size ≤ s) :
    (Packed.run takeEx.ops (.run (TreeEx.cons (.quote a) .self).ops z)).Fits (N + growth 0 s) := by
  refine ((fits.run _).run _).mono ?_
  have := TreeEx.length_ops_quote a
  simp only [TreeEx.ops, growth, List.length_append, List.length_singleton]
  omega

theorem fits_resume (fits : z.Fits N) (small : a.size ≤ s) : (resume n a z).Fits (N + growth n s) :=
  (fits_rounds (fits_taken fits small) n).1.mono (by simp only [growth]; omega)

private theorem val_resume (fits : z.Fits N) : (resume n a z).val = turn n a z.val := by
  rw [resume, (fits_rounds (fits_taken fits le_rfl) n).2, (fits.run _).val_run, fits.val_run]
  simp [turn, TreeEx.eval]

end

section
variable {Γ : Ctx} {n N : Γ.ι → ℕ} {a : Γ.ι → BinaryTree} {z : Γ.ι → Packed}

theorem poly_stored (ha : Poly Γ a) : Poly Γ fun i => stored (a i) :=
  Packed.poly_run (.const 0) (PBd.length ha.ops_quote).lg ha.ops_quote (.const _) (fun _ => fits_empty)
    fun _ => (congrArg _ (Nat.zero_add _)).le

/-- The time depends on the bounds `N` for the number of cells and `D` for the digits of an address. -/
theorem poly_saying_of_digits {D : Γ.ι → ℕ} (hN : PBd Γ N) (hD : PBd Γ D) (hn : PolyU Γ n) (hz : Poly Γ z)
    (fits : ∀ i, (z i).Fits (N i)) (digits : ∀ i, (N i + sayEx.ops.length).size ≤ D i) :
    Poly Γ fun i => saying (n i) (z i) :=
  Packed.poly_unpack hD (Packed.poly_run hN hD (.const _) hz fits digits) (fun i => (fits i).run _) digits hn

theorem pbd_growth {s : Γ.ι → ℕ} (hn : PBd Γ n) (hs : PBd Γ s) : PBd Γ fun i => growth (n i) (s i) := by poly [growth]

private theorem poly_resume_of_digits {D : Γ.ι → ℕ} (hN : PBd Γ N) (hD : PBd Γ D) (hn : PolyU Γ n) (ha : Poly Γ a)
    (hz : Poly Γ z) (fits : ∀ i, (z i).Fits (N i))
    (digits : ∀ i, (N i + growth (n i + 1) (a i).size).size ≤ D i) : Poly Γ fun i => resume (n i) (a i) (z i) := by
  have short {i m} (le : m ≤ N i + growth (n i + 1) (a i).size) : m.size ≤ D i := (Nat.size_le_size le).trans (digits i)
  have length i : (TreeEx.cons (.quote (a i)) .self).ops.length = 2 * (a i).size + 1 := by
    have := TreeEx.length_ops_quote (a i)
    simp only [TreeEx.ops, List.length_append, List.length_singleton]
    omega
  have answer : Poly Γ fun i => (TreeEx.cons (.quote (a i)) .self).ops :=
    ((Poly.const [Heap.Op.given]).list_append ha.ops_quote).list_append (.const [Heap.Op.join])
  have loaded := Packed.poly_run hN hD answer hz fits fun i => short (by rw [length, growth]; omega)
  have taken := Packed.poly_run (hN.add (.length answer)) hD (.const takeEx.ops) loaded (fun i => (fits i).run _)
    fun i => short (by rw [length, growth]; omega)
  let room i j := N i + growth 0 (a i).size + j * roundEx.ops.length
  have last i : room i (n i) + roundEx.ops.length ≤ N i + growth (n i + 1) (a i).size := by
    simp only [room, growth, add_one_mul]
    omega
  have bound : PBd Γ fun i => room i (n i) := by poly [room, growth, ha.leafCount]
  have within {i j w} (hj : j ≤ n i) (h : Packed.Fits (room i j) w) : w.Fits (room i (n i)) :=
    h.mono (by simp only [room]; gcongr)
  exact .iterate_inv (fun i j => Packed.Fits (room i j)) hn taken
    (fun i => (fits_taken (fits i) le_rfl).mono (Nat.le_add_right ..))
    (fun i j _ w h => (h.run _).mono (by simp only [room, add_one_mul]; omega))
    ((Packed.small_fits_of_digits bound hD fun i => short (le_self_add.trans (last i))).mono
      fun i w ⟨j, hj, h⟩ => within hj h)
    (Packed.poly_run bound.weaken hD.weaken (.const _) .var (fun p => have ⟨_, hj, h⟩ := p.2.2; within hj.le h)
      fun p => short (last p.1))

variable {Δ : Ctx} {φ : Δ.ι → Γ.ι} {a : Δ.ι → BinaryTree} {z : Δ.ι → Packed} (le : Δ.Le Γ φ) (hn : PolyU Γ n)
include le hn

/-- The time depends on the bound `N` for the number of cells. -/
theorem poly_saying_le (hN : PBd Γ N) (hz : Poly Δ z) (fits : ∀ j, (z j).Fits (N (φ j))) :
    Poly Δ fun j => saying (n (φ j)) (z j) :=
  poly_saying_of_digits (hN.le le) ((hN.add (.const _)).lg.le le) (hn.le le) hz fits fun _ => le_rfl

@[inherit_doc poly_saying_le]
theorem poly_resume_le {N : Δ.ι → ℕ} (hN : PBd Δ N) (ha : Poly Δ a) (hz : Poly Δ z) (fits : ∀ j, (z j).Fits (N j)) :
    Poly Δ fun j => resume (n (φ j)) (a j) (z j) :=
  poly_resume_of_digits hN (hN.add (pbd_growth ((hn.bd.add (.const 1)).le le) ha.leafCount)).lg (hn.le le) ha hz fits
    fun _ => le_rfl

theorem poly_resume {N : Δ.ι → ℕ} (ha : Poly Δ a) (hz : Poly Δ z) (fits : ∀ j, (z j).Fits (N j)) :
    Poly Δ fun j => resume (n (φ j)) (a j) (z j) :=
  poly_resume_le le hn (.length hz.fst) ha hz fun j => (fits j).tight

end

variable {S : Interface} [InterfaceCode S] {α : Type} [Enc α] {ans : AllowedAnswers S} {m n N : ℕ}
  {a c v k x : BinaryTree} {z : Packed} {t : Process S α} {r : List Bool}

/-- The configuration rests at the next message of a party that reads its coins from the tape; from one message to
the next it takes at most `n` steps. -/
inductive Rests (ans : AllowedAnswers S) (n : ℕ) : BinaryTree → Process S α → Prop
  | ret {r b} : Rests ans n (r ⫶ enc b ⫶ nil) (.ret b)
  | ask {r : List Bool} {q k} {f : S.Answer q → Process S α} : (∀ a, ans q a → Plays ans nil n (enc a) k (f a)) →
      Rests ans n (enc r ⫶ ((nil ⫶ nil) ⫶ InterfaceCode.q q) ⫶ circ ⫶ k) (.ask q fun a => (f a).tape r)

private theorem Rests.round (h : Rests ans n x t) : roundEx.eval x = x := by
  cases h <;> simp [roundEx, TreeEx.eval, circ, ofUnary_zero, ofUnary_succ]

private theorem _root_.QL.StepsIf.rounds {w l tape} (h : Loose n v k w l) :
    ∃ j ≤ n, (roundEx.eval ·)^[j] (tape ⫶ v ⫶ k) = tape ⫶ w ⫶ l := by
  induction h with
  | refl => exact ⟨0, Nat.zero_le _, rfl⟩
  | @step _ v c k _ _ own _ _ ih =>
    obtain ⟨j, le, rest⟩ := ih
    refine ⟨j + 1, Nat.succ_le_succ le, ?_⟩
    rw [Function.iterate_succ_apply, ← rest]
    simp [roundEx, TreeEx.eval, (foreign_eq_nil c).2 own, TreeEx.eval_subst, eval_stepEx, BinaryTree.step]

private theorem Plays.rounds (h : Plays ans nil n v k t) (le : n ≤ N) :
    ∃ j ≤ n, Rests ans N ((roundEx.eval ·)^[j] (enc r ⫶ v ⫶ k)) (t.tape r) := by
  induction h generalizing r with
  | ret run =>
    obtain ⟨j, few, rest⟩ := run.rounds (tape := enc r)
    exact ⟨j, few, rest ▸ .ret⟩
  | @coin _ _ _ _ l _ run _ ih =>
    obtain ⟨j, few, rest⟩ := run.rounds (tape := enc r)
    obtain ⟨j', few', rests⟩ := ih (r.headD false) (by omega) (r := r.tail)
    have bit : roundEx.eval (enc r ⫶ (nil ⫶ nil) ⫶ circ ⫶ l) = enc r.tail ⫶ enc (r.headD false) ⫶ l := by
      cases r <;> simp [roundEx, TreeEx.eval, circ, ofUnary_zero, ofUnary_succ]
    refine ⟨j' + (j + 1), by omega, ?_⟩
    rwa [Function.iterate_add_apply, Function.iterate_succ_apply', rest, bit, tape_bool]
  | ask run next =>
    obtain ⟨j, few, rest⟩ := run.rounds (tape := enc r)
    exact ⟨j, by omega, rest ▸ .ask fun a ha => (next a ha).mono (by omega)⟩

private theorem Plays.rests (h : Plays ans nil n a k t) :
    Rests ans n (turn n a (enc r ⫶ v ⫶ circ ⫶ k)) (t.tape r) := by
  obtain ⟨j, few, rests⟩ := h.rounds le_rfl (r := r)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' few
  have taken : takeEx.eval (a ⫶ enc r ⫶ v ⫶ circ ⫶ k) = enc r ⫶ a ⫶ k := by simp [takeEx, TreeEx.eval]
  rwa [turn, taken, Function.iterate_add_apply, Function.iterate_fixed rests.round]

/-- The run up to the first message. -/
theorem Plays.rests_first (h : Plays ans nil n a (c ⫶ nil) t) :
    Rests ans n (resume n a (stored (fresh c (enc r)))).val (t.tape r) := by
  rw [val_resume fits_stored, val_stored]
  exact h.rests

/-- The message is read off the saved configuration, and the run goes on from there. After the end it stays. -/
theorem Rests.resume (h : Rests ans n z.val t) (fits : z.Fits N)
    (short : ∀ y, t.Next ans [] y → (enc y).prefixCode.length ≤ m) :
    (∃ q f, t = .ask q f ∧ saying m z = enc (.inl q : S.Query ⊕ α) ∧
      ∀ a, ans q a → Rests ans n (resume n (enc a) z).val (f a)) ∨
    ∃ b, t = .ret b ∧ saying m z = enc (.inr b : S.Query ⊕ α) ∧ ∀ a, Rests ans n (resume n a z).val t := by
  have said {y} (next : t.Next ans [] y) (e : sayEx.eval z.val = enc y) : saying m z = enc y := by
    rw [saying, (fits.run _).unpack_eq, fits.val_run, e]
    rw [fits.val_run, e]
    exact short y next
  simp only [val_resume fits]
  generalize z.val = x at h said
  cases h with
  | @ret r b =>
    refine .inr ⟨_, rfl, said ⟨rfl, rfl⟩ (by simp [sayEx, TreeEx.eval]), fun a => ?_⟩
    have ignored : takeEx.eval (a ⫶ r ⫶ enc b ⫶ nil) = r ⫶ enc b ⫶ nil := by simp [takeEx, TreeEx.eval]
    have rests : Rests ans n (r ⫶ enc b ⫶ nil) (.ret b) := .ret
    rwa [turn, ignored, Function.iterate_fixed (f := (roundEx.eval ·)) rests.round]
  | ask next =>
    exact .inl ⟨_, _, rfl, said (.inl ⟨rfl, rfl⟩) (by simp [sayEx, TreeEx.eval]; rfl), fun a ha => (next a ha).rests⟩

end Cryptography

end QL
