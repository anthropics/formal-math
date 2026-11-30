/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Unfolds
public import QL.Quantum.Stream.Term.Spell
public import QL.Quantum.Registers.Ctx
public import QL.Data.Sizes.Binary

/-! # A term is unfolded step by step, with a small state (P01 Definition A.8, uniform families) -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree
open scoped Kronecker

/-- The kinds of terms; a measurement is a kind of move. -/
private abbrev Tm.View : Type :=
  Circ Wire ⊕ Option ℕ ⊕ Option Bool ⊕ (Tm × Tm) ⊕ Tm ⊕ ((UnaryNumber × ℕ) × Tm) ⊕ BinaryTree × BinaryTree

/-- The kind of a term, with its parts. -/
private def Tm.view : Tm → Tm.View
  | .gates C => .inl C
  | .swap z => .inr (.inl z)
  | .move f => .inr (.inr (.inl (some f)))
  | .observe => .inr (.inr (.inl none))
  | .seq s t => .inr (.inr (.inr (.inl (s, t))))
  | .adj t => .inr (.inr (.inr (.inr (.inl t))))
  | .lift s t => .inr (.inr (.inr (.inr (.inr (.inl (s, t))))))
  | .call c x => .inr (.inr (.inr (.inr (.inr (.inr (c, x))))))

/-- A number in unary in front becomes a place in a sum of `n + 1` types. -/
private def BinaryTree.toSum : ℕ → BinaryTree → BinaryTree
  | 0, v => v.tl
  | n + 1, v => if v.hd = nil then v else (nil ⫶ nil) ⫶ toSum n (v.hd.tl ⫶ v.tl)

/-- The state of the machine: the width of the cells, the stack, the head, and the number of visited trash cells. -/
abbrev Unfolder : Type := UnaryNumber × List Frame × ℕ × ℕ

/-- The gates of the next step with its place, and the next state; `r` is the result of the call on top of the stack. -/
@[expose] def Unfolder.step (r : Tm) : Unfolder → (Circ Site × ℕ × ℕ) × Unfolder
  | (b, [], p) => (([], p), b, [], p)
  | (b, f :: st, x, top) =>
    ((Ins.spelt b.n (Tm.emit f) x, x, top), b, Tm.push r f ++ st, Ins.after (Tm.emit f) x, max top (x + 1))

/-- `Tm.push` by the kind of the term. -/
private def pushV (r : Tm) : Tm.View → (Bool × Bool) × UnaryNumber × ℕ → List Frame
  | .inr (.inr (.inr (.inl p))), x => bif x.1.1 then [(p.2, x), (p.1, x)] else [(p.1, x), (p.2, x)]
  | .inr (.inr (.inr (.inr (.inl t)))), x => [(t, (!x.1.1, true), x.2)]
  | .inr (.inr (.inr (.inr (.inr (.inl p))))), x => [(p.2, x.1, ⟨p.1.1.n + x.2.1.n⟩, x.2.2 + p.1.2)]
  | .inr (.inr (.inr (.inr (.inr (.inr _))))), x => [(r, x)]
  | _, _ => []

/-- Two rows of wires are exchanged. -/
private def swapV (A B : List Site) : Circ Site := [.xor .id 1 A B, .xor .id 1 B A, .xor .id 1 A B]

/-- The gates of the step that a frame emits, and the head after it, by the kind of the term. -/
private def coreV (b h : ℕ) : Tm.View → (Bool × Bool) × UnaryNumber × ℕ → Circ Site × ℕ
  | .inl C, x => ((bif x.1.1 then C.adj else C).on fun w => ((.loc, w.tape + x.2.1.n), w.pos), h)
  | .inr (.inl none), x => (swapV (Ins.row b (.loc, x.2.1.n + 1)) (Ins.row b (.trash, h)), h)
  | .inr (.inl (some c)), x => (swapV (Ins.row b (.loc, x.2.1.n + 1)) (Ins.row b (.work, x.2.2 + c)), h)
  | .inr (.inr (.inl (some p))), x => ([], bif p ^^ x.1.1 then h + 1 else h - 1)
  | .inr (.inr (.inl none)), x => bif x.1.1 || x.1.2 then ([], bif !x.1.1 then h + 1 else h - 1)
      else ([.xor .id 0 (Ins.row b (.trash, h)) []], h + 1)
  | _, _ => ([], h)

/-- The state is computed; the bound, the terms on the stack, their places and the head have bounds of their own. -/
structure Unfolder.Parts (Γ : Ctx) (σ : Γ.ι → Unfolder) : Prop where
  poly : Poly Γ σ
  width : PBd Γ fun i => (σ i).1.n
  term : Small Γ (fun _ => Tm) fun i t => ∃ x, (t, x) ∈ (σ i).2.1
  place : Small Γ (fun _ => (Bool × Bool) × UnaryNumber × ℕ) fun i x => ∃ t, (t, x) ∈ (σ i).2.1
  head : PBd Γ fun i => leafCount (σ i).2.2

namespace Poly

variable {Γ : Ctx} {t r : Γ.ι → Tm} {b : Γ.ι → ℕ} {f : Γ.ι → Frame}

private theorem toSum_succ {n} {Γ : Ctx} {v : Γ.ι → BinaryTree} (hv : Poly Γ v)
    (h : Poly (.of BinaryTree) (toSum n)) : Poly Γ fun i => toSum (n + 1) (v i) :=
  hv.val_hd.val_eq_nil.ite' hv ((const (BinaryTree.nil ⫶ .nil)).val_cons (h.call (hv.val_hd.val_tl.val_cons hv.val_tl)))

private theorem tm_view (h : Poly Γ t) : Poly Γ fun i => (t i).view :=
  (toSum_succ h.enc (toSum_succ self (toSum_succ self (toSum_succ self (toSum_succ self (toSum_succ self
    (n := 0) self.val_tl)))))).of_enc fun i => by cases t i <;> rfl

private theorem tm_job (h : Poly Γ t) : Poly Γ fun i => (t i).job := by
  have e (t : Tm) :
      (if (QL.enc t).hd.tl.tl.tl.tl.tl = .nil then (BinaryTree.id, QL.enc t) else ((QL.enc t).tl.hd, (QL.enc t).tl)) =
    t.job := by cases t <;> rfl
  exact (h.enc.val_hd.val_tl.val_tl.val_tl.val_tl.val_tl.val_eq_nil.ite' ((const BinaryTree.id).mk h.enc)
    (by poly)).congr fun i => e _

private theorem tm_push (hr : Poly Γ r) (hf : Poly Γ f) : Poly Γ fun i => Tm.push (r i) (f i) := by
  have hv := hf.fst.tm_view
  refine Poly.congr (a := fun i => pushV (r i) (f i).1.view (f i).2) ?_ fun i => by
    rcases f i with ⟨_ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> rfl
  poly [pushV]

@[local poly] private theorem ins_row {c : Γ.ι → Cell} (hb : PolyU Γ b) (hc : Poly Γ c) :
    Poly Γ fun i => Ins.row (b i) (c i) := by poly [Ins.row]

private theorem ins_core {x : Γ.ι → (Bool × Bool) × UnaryNumber × ℕ} {h : Γ.ι → ℕ} (hb : PolyU Γ b) (ht : Poly Γ t)
    (hx : Poly Γ x) (hh : Poly Γ h) :
    Poly Γ fun i => (Ins.spelt (b i) (Tm.emit (t i, x i)) (h i), Ins.after (Tm.emit (t i, x i)) (h i)) := by
  refine Poly.congr (a := fun i => (t i).view.elim (fun C => coreV (b i) (h i) (.inl C) (x i))
    fun v => coreV (b i) (h i) (.inr v) (x i)) (sum_elim ht.tm_view ?_ (by poly [coreV, swapV])) fun i => by
    rcases x i with ⟨⟨_ | _, _ | _⟩, _⟩ <;> rcases t i with _ | ⟨_ | _⟩ | _ | _ | _ | _ | _ | _ <;>
      first | rfl | simp [coreV, Tm.view, Tm.emit, Ins.spelt, Ins.after, Ins.next, Circ.on_on, Wire.tapes, Wire.loc,
        add_comm]
  have turned : Poly (Γ.ext (fun _ => Circ Wire) fun i C => (t i).view = .inl C)
    fun p => bif (x p.1).1.1 then p.2.1.adj else p.2.1 := by poly
  refine (turned.circ_on ?_).mk hh.weaken
  have tape := (Wire.polyU_tape (Γ := (Γ.ext (fun _ => Circ Wire) fun i C => (t i).view = .inl C).ext (fun _ => Wire)
    fun p w => w ∈ (bif (x p.1).1.1 then p.2.1.adj else p.2.1).wires) var).toPoly
  have pos := (Wire.polyU_pos (Γ := (Γ.ext (fun _ => Circ Wire) fun i C => (t i).view = .inl C).ext (fun _ => Wire)
    fun p w => w ∈ (bif (x p.1).1.1 then p.2.1.adj else p.2.1).wires) var).toPoly
  poly

section
variable {σ : Γ.ι → Unfolder} (parts : Unfolder.Parts Γ σ)
include parts

/-- The gates for the frame on top, and the position of the head after them. -/
private theorem ins_top : Poly (Γ.ext (fun _ => Frame × List Frame) fun i a => (σ i).2.1 = a.1 :: a.2) fun p =>
    (Ins.spelt (σ p.1).1.n (Tm.emit p.2.1.1) (σ p.1).2.2.1, Ins.after (Tm.emit p.2.1.1) (σ p.1).2.2.1) :=
  have top {st : List Frame} {a : Frame × List Frame} (e : st = a.1 :: a.2) : a.1 ∈ st := e ▸ .head _
  ins_core (parts.poly.fst.un_n.resize parts.width.leafCount_un).weaken
    (var.fst.fst.resize_small parts.term.weaken fun p => ⟨_, top p.2.2⟩)
    (var.fst.snd.resize_small parts.place.weaken fun p => ⟨_, top p.2.2⟩)
    (parts.poly.snd.snd.resize parts.head).fst.weaken

theorem unfolder_step (hr : Poly Γ r) : Poly Γ fun i => (σ i).step (r i) := by
  have h := parts.poly
  refine Poly.congr (listCases (b := fun i => ((([] : Circ Site), (σ i).2.2), σ i))
    (f := fun i f st => Unfolder.step (r i) ((σ i).1, f :: st, (σ i).2.2)) h.snd.fst
    (((const _).mk h.snd.snd.weakenSub).mk h.weakenSub) ?_) fun i => by rcases σ i with ⟨_, _ | _, _⟩ <;> rfl
  have h' := h.weaken (α := fun _ => Frame × List Frame) (P := fun i a => (σ i).2.1 = a.1 :: a.2)
  have hp := (tm_push hr.weaken (f := fun p : (Γ.ext _ fun i (a : Frame × List Frame) => (σ i).2.1 = a.1 :: a.2).ι =>
    p.2.1.1) var.fst).list_append var.snd
  exact (ins_top parts).share fun core => (core.fst.mk h'.snd.snd.weaken).mk (h'.fst.weaken.mk (hp.weaken.mk
    (core.snd.mk (h'.snd.snd.snd.nat_max (h'.snd.snd.fst.nat_add (const 1))).weaken)))

/-- The gates of a step are short, whatever waits on the stack. -/
theorem _root_.QL.Unfolder.Parts.gates : PBd Γ fun i => QL.leafCount ((σ i).step (r i)).1 :=
  have head := parts.poly.snd.snd.resize parts.head
  (Poly.congr (listCases (b := fun i => (([] : Circ Site), (σ i).2.2))
    (f := fun i f st => (Unfolder.step (r i) ((σ i).1, f :: st, (σ i).2.2)).1) parts.poly.snd.fst
    ((const _).mk head.weakenSub) ((ins_top parts).fst.mk head.weaken))
    fun i => by rcases σ i with ⟨_, _ | _, _⟩ <;> rfl).leafCount

end

/-- A program that is computed is run, by the universal program, on an argument that is computed. -/
theorem apply {c x y : Γ.ι → BinaryTree} {n : Γ.ι → ℕ} (h : Poly Γ fun i => (c i, x i)) (hn : PBd Γ n)
    (e : ∀ i, Eval (c i) (x i) (y i) (n i)) (hy : PBd Γ fun i => (y i).size) : PolyT Γ y :=
  have ⟨_, _, g, e'⟩ := h.1
  ⟨⟨_, _, (g.add (hn.add (.const 1))).add (.const 1), fun i => (e' i).comp (e i).apply⟩, hy⟩

end Poly

/-- What the interpreter of a term may use. -/
structure Tm.Limits where
  /-- the time of a call -/
  time : ℕ
  /-- the bits of a term that a call gives -/
  bits : ℕ
  /-- the places of a cell -/
  width : ℕ
  /-- the bits of the terms that wait -/
  stack : ℕ
  /-- the local tapes -/
  tapes : ℕ
  /-- `2 ^ shift` bounds the shifts to the right -/
  shift : ℕ
  /-- `2 ^ digits` bounds the position of the head and the number of visited cells -/
  digits : ℕ

/-- The limits are polynomial. -/
structure Tm.Limits.Bd (Γ : Ctx) (m : Γ.ι → Tm.Limits) : Prop where
  time : PBd Γ fun i => (m i).time
  bits : PBd Γ fun i => (m i).bits
  width : PBd Γ fun i => (m i).width
  stack : PBd Γ fun i => (m i).stack
  tapes : PBd Γ fun i => (m i).tapes
  shift : PBd Γ fun i => (m i).shift
  digits : PBd Γ fun i => (m i).digits

theorem Tm.Limits.Bd.pull {Γ : Ctx} {m} (h : Bd Γ m) {κ : Type} {φ : κ → Γ.ι} (y) : Bd (Γ.pull φ y) fun k => m (φ k) :=
  ⟨h.time.pull _, h.bits.pull _, h.width.pull _, h.stack.pull _, h.tapes.pull _, h.shift.pull _, h.digits.pull _⟩

/-- The terms are unfolded within the limits. -/
abbrev Tm.Limits.Walk (m : Tm.Limits) := Tm.Walk m.time m.bits m.width m.stack m.tapes (2 ^ m.shift)

/-- The state is short, and `r` is the result of the call on top of the stack. -/
structure Unfolder.Ok (m : Tm.Limits) (st : List Frame) (s : ℕ × ℕ) (r : Tm) : Prop where
  short : Tm.Short m.bits m.stack m.tapes (2 ^ m.shift) st
  head : s.1 ≤ 2 ^ m.digits ∧ s.2 ≤ 2 ^ m.digits
  eval : Eval (st.headD (.gates [], (false, false), ⟨0⟩, 0)).1.job.1
    (st.headD (.gates [], (false, false), ⟨0⟩, 0)).1.job.2 (enc r) (m.time + 1)
  size : leafCount r ≤ m.bits + 2

theorem Unfolder.Ok.nil {m s} (h : s.1 ≤ 2 ^ m.digits ∧ s.2 ≤ 2 ^ m.digits) : Ok m [] s (.gates []) :=
  ⟨⟨Nat.zero_le _, nofun⟩, h, Eval.id.mono (Nat.le_add_left ..), Nat.le_add_left ..⟩

private theorem leafCount_place_le {u E : ℕ} {x : (Bool × Bool) × UnaryNumber × ℕ} (h : x.2.1.n ≤ u ∧ x.2.2 ≤ 2 ^ E) :
    leafCount x ≤ u + (2 * E + 8) := by
  obtain ⟨⟨rev, under⟩, v, o⟩ := x
  have := leafCount_nat_le_of_le h.2
  change leafCount rev + leafCount under + ((ofUnary v.n).size + leafCount o) ≤ _
  cases rev <;> cases under <;> simp [leafCount] at * <;> omega

private theorem Unfolder.Ok.leafCount_le {m st s r} (h : Ok m st s r) :
    leafCount ((⟨m.width⟩, st, s) : Unfolder) ≤
      m.width + 1 + (m.stack * (m.tapes + (2 * m.shift + 8) + 1) + 1 + (2 * m.digits + 3 + (2 * m.digits + 3))) := by
  refine Nat.add_le_add (size_ofUnary _).le
    (Nat.add_le_add ?_ (Nat.add_le_add (leafCount_nat_le_of_le h.head.1) (leafCount_nat_le_of_le h.head.2)))
  refine (leafCount_list st).trans_le (Nat.add_le_add_right ?_ 1)
  refine le_trans ?_ (Nat.mul_le_mul_right _ h.short.1)
  rw [← List.sum_map_mul_right]
  refine List.sum_le_sum fun f hf => ?_
  have place := (leafCount_place_le (h.short.2 f hf).2).trans (Nat.le_mul_of_pos_left _ (enc f.1).size_pos)
  exact (Nat.add_le_add_left place _).trans_eq ((add_comm ..).trans (Nat.mul_succ ..).symm)

section
variable {Γ : Ctx} {m : Γ.ι → Tm.Limits} (hm : Tm.Limits.Bd Γ m) {s : Γ.ι → ℕ × ℕ} {st : Γ.ι → List Frame}
  {r : Γ.ι → Tm} (ok : ∀ i, Unfolder.Ok (m i) (st i) (s i) (r i))
include hm ok

theorem Unfolder.Ok.pbd : PBd Γ fun i => leafCount ((⟨(m i).width⟩, st i, s i) : Unfolder) :=
  have two := (PBd.const 2).mul hm.digits
  ((hm.width.add (.const 1)).add (((hm.stack.mul ((hm.tapes.add (((PBd.const 2).mul hm.shift).add (.const 8))).add
    (.const 1))).add (.const 1)).add ((two.add (.const 3)).add (two.add (.const 3))))).of_le
      fun i => (ok i).leafCount_le

theorem Unfolder.Ok.parts (hσ : Poly Γ fun i => ((⟨(m i).width⟩, st i, s i) : Unfolder)) :
    Unfolder.Parts Γ fun i => (⟨(m i).width⟩, st i, s i) :=
  ⟨hσ, hm.width, .of_le hm.bits fun i _ ⟨_, hf⟩ => ((ok i).short.2 _ hf).1, .of_le
    (hm.tapes.add (((PBd.const 2).mul hm.shift).add (.const 8)))
    fun i _ ⟨_, hf⟩ => leafCount_place_le ((ok i).short.2 _ hf).2,
    have number := ((PBd.const 2).mul hm.digits).add (.const 3)
    (number.add number).of_le fun i =>
      Nat.add_le_add (leafCount_nat_le_of_le (ok i).head.1) (leafCount_nat_le_of_le (ok i).head.2)⟩

/-- The call on top of the stack is carried out. -/
theorem Unfolder.Ok.top (hσ : Poly Γ fun i => ((⟨(m i).width⟩, st i, s i) : Unfolder)) : Poly Γ r :=
  Poly.apply (hσ.snd.fst.list_headD (.const (Tm.gates [], (false, false), UnaryNumber.mk 0, 0))).fst.tm_job
    (hm.time.add (.const 1)) (fun i => (ok i).eval) ((hm.bits.add (.const 2)).of_le fun i => (ok i).size)

end

/-- The steps use few local tapes. -/
theorem Tm.Walk.few_tapes {τ m b W u D st o st'} (h : Tm.Walk τ m b W u D st o st') : ∀ i ∈ o,
    Ins.UsesTapes (2 * u + 2) i := by
  induction h with
  | refl => nofun
  | @step f _ _ _ _ short low _ _ _ ih =>
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    have place := (short.2 f (.head _)).2.1
    obtain ⟨_ | _ | _ | _ | _ | _ | _ | _, ⟨rev, under⟩, v, o⟩ := f
    · intro w hw
      obtain ⟨w, own, rfl⟩ := List.mem_map.1 (Circ.wires_on .. ▸ hw)
      clear hw
      have := low w (by cases rev; exacts [own, Circ.mem_wires_adj own])
      simp only [Wire.tapes] at *
      omega
    · exact show v.n + 1 < _ by dsimp only at place; omega
    case observe => cases rev <;> cases under <;> trivial
    all_goals trivial

/-- A state from which the interpreter goes on is short. -/
theorem Tm.Walk.ok {m : Tm.Limits} {st o st' s} (h : m.Walk st o st') (low : max s.1 s.2 + o.length ≤ 2 ^ m.digits)
    (last : ∃ r, Unfolder.Ok m st' (Ins.reached o s) r) : ∃ r, Unfolder.Ok m st s r := by
  obtain _ | ⟨short, _, call, size, _⟩ := h
  exacts [last, ⟨_, short, by omega, call, by omega⟩]

end QL
