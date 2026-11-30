/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Streams
public import QL.Quantum.Stream.Term.Interp
import QL.Poly.Tactic.Reuse.Keep

/-! # What is written for the steps of a term is computed piece by piece (P01 Definition A.8) -/

public section

namespace QL

open Crypto QL.BinaryTree

variable {β : Type} [Enc β]

/-- What is written for the gates of a step at its place, on cells of a given width; it is not empty. -/
abbrev Writing.Step (β : Type) : Type := ℕ → Circ Site × ℕ × ℕ → β × List β

/-- It is computed in polynomial time. -/
abbrev Writing.Step.Quick (F : Writing.Step β) : Prop :=
  ∀ {Γ : Ctx} {b u}, PolyU Γ b → Poly Γ u → Poly Γ fun i => F (b i) (u i)

/-- What is written for a step. -/
@[expose] def Ins.At.written (F : Writing.Step β) (b : ℕ) (a : Ins.At) : List β :=
  (F b (Ins.spelt b a.1 a.2.1, a.2)).1 :: (F b (Ins.spelt b a.1 a.2.1, a.2)).2

/-- What is still to be given, and the state of the interpreter. -/
abbrev Unfolder.Mem (β : Type) : Type := List β × Unfolder

namespace Unfolder.Mem

/-- The next piece and the memory after it; `r` is the term that the frame on top unfolds to. -/
private def step (F : Writing.Step β) (r : Tm) : Mem β → BinaryTree
  | (v :: q, σ) => enc (v, ((q, σ) : Mem β))
  | ([], b, f :: st, s) =>
    let x := Unfolder.step r (b, f :: st, s); enc ((F b.n x.1).1, (((F b.n x.1).2, x.2) : Mem β))
  | ([], _, [], _) => nil

private theorem poly_step {F : Writing.Step β} (hF : F.Quick) {Γ : Ctx} {r : Γ.ι → Tm} {m : Γ.ι → Mem β}
    (hr : Poly Γ r)
    (hm : Poly Γ m) (parts : Unfolder.Parts Γ fun i => (m i).2) : Poly Γ fun i => (m i).step F (r i) := by
  have run : Poly Γ fun i => let x := Unfolder.step (r i) (m i).2
      enc ((F (m i).2.1.n x.1).1, (((F (m i).2.1.n x.1).2, x.2) : Mem β)) :=
    (Poly.unfolder_step parts hr).let_
      (f := fun i x => enc ((F (m i).2.1.n x.1).1, (((F (m i).2.1.n x.1).2, x.2) : Mem β)))
      ((hF (parts.poly.fst.un_n.resize parts.width.leafCount_un).weaken
        (Poly.var.fst.resize ((parts.gates (r := r)).weaken.of_le fun p => (congrArg (leafCount ·.1) p.2.2).le))).share
        fun y => (y.fst.mk (y.snd.mk Poly.var.snd.weaken)).enc)
  have pending {n : Γ.ι → BinaryTree} (empty : Poly Γ n) := Poly.listCases (b := n)
    (f := fun i v q => QL.enc (v, ((q, (m i).2) : Mem β))) hm.fst empty.weakenSub (by poly)
  refine (pending (hm.snd.snd.fst.list_eq_nil.ite' (.const nil) run)).congr fun i => ?_
  rcases m i with ⟨_ | _, _, _ | _, _⟩ <;> rfl

/-- From one memory to another the program `c` gives the members of the list; the memories are short. -/
inductive Gives {μ : Type} [Enc μ] (c : BinaryTree) (t : ℕ) : μ → List β → μ → Prop
  | refl {m} : Gives c t m [] m
  | next {m v m' l m''} : (enc m).size ≤ t → Eval c (enc m) (enc (v, m')) t → (enc (v, m')).size ≤ t →
      Gives c t m' l m'' → Gives c t m (v :: l) m''

theorem Gives.emits {μ : Type} [Enc μ] {c t} {m m' : μ} {l : List β} (h : Gives c t m l m')
    (stop : Eval c (enc m') nil t) : Emits c t (enc m) (l.map enc) := by
  induction h with
  | refl => exact .stop stop
  | next _ ev short _ ih => exact .next ev short (ih stop)

/-- Within the limits, `c` gives what is written for the steps, of which each takes at most `B` bits; then it stops. -/
structure Writes (F : Writing.Step β) (m : Tm.Limits) (c : BinaryTree) (t B : ℕ) : Prop where
  gives : ∀ {st o st' s}, m.Walk st o st' → max s.1 s.2 + o.length ≤ 2 ^ m.digits →
    (∃ r, Unfolder.Ok m st' (Ins.reached o s) r) →
    (∀ a ∈ Ins.track o s.1 s.2, leafCount (a.written F m.width) ≤ B) ∧ Gives (μ := Mem β) c t ([], ⟨m.width⟩, st, s)
      ((Ins.track o s.1 s.2).flatMap (·.written F m.width)) ([], ⟨m.width⟩, st', Ins.reached o s)
  stops : ∀ s, s.1 ≤ 2 ^ m.digits ∧ s.2 ≤ 2 ^ m.digits →
    (enc (([], ⟨m.width⟩, [], s) : Mem β)).size ≤ t ∧ Eval c (enc (([], ⟨m.width⟩, [], s) : Mem β)) nil t

/-- A memory without the width of the cells, and the term `r` that the frame on top unfolds to. -/
private structure Spot (β : Type) where
  q : List β
  st : List Frame
  s : ℕ × ℕ
  r : Tm

/-- One program gives the pieces. -/
theorem exists_writes {F : Writing.Step β} (hF : F.Quick) {Γ : Ctx} {m : Γ.ι → Tm.Limits} (hm : Tm.Limits.Bd Γ m) :
    ∃ᵈ c : BinaryTree, ∃ t B, PBd Γ t ∧ PBd Γ B ∧ ∀ i, Writes F (m i) c (t i) (B i) := by
  let mem (i : Γ.ι) (x : Spot β) : Mem β := (x.q, ⟨(m i).width⟩, x.st, x.s)
  let Δ (B : Γ.ι → ℕ) := Γ.pull (κ := {k : Γ.ι × Spot β // Unfolder.Ok (m k.1) k.2.st k.2.s k.2.r ∧
    leafCount k.2.q ≤ B k.1}) (·.1.1) fun k => enc (mem k.1.1 k.1.2)
  have state {B} := Unfolder.Ok.pbd (Γ := Δ B) (hm.pull _) (·.2.1)
  have inp {B} (hB : PBd Γ B) : Poly (Δ B) fun k => mem k.1.1 k.1.2 :=
    have pending : PBd (Δ B) fun k => B k.1.1 := hB.pull _
    ⟨.inp, (pending.of_le (·.2.2)).add state⟩
  have top {B} (hB : PBd Γ B) := Unfolder.Ok.top (hm.pull _) (·.2.1) (inp hB).snd
  have parts {B} (hB : PBd Γ B) := Unfolder.Ok.parts (hm.pull _) (·.2.1) ((inp hB).snd.resize state)
  have one := parts (.const 1)
  obtain ⟨B, hB, first⟩ := (hF (one.poly.fst.un_n.resize one.width.leafCount_un)
    ((Poly.unfolder_step one (top (.const 1))).fst.resize one.gates)).2.of_pull
  obtain ⟨⟨c, _, time, ev⟩, size⟩ :=
    poly_step hF (top (hB.max (.const 1))) (inp (hB.max (.const 1))) (parts (hB.max (.const 1)))
  obtain ⟨t, ht, le⟩ := ((time.max size).max (inp (hB.max (.const 1))).2).of_pull
  refine ⟨c, t, B, ht, hB, fun i => ?_⟩
  have runs q st s r (ok : Unfolder.Ok (m i) st s r) (hq : leafCount q ≤ max (B i) 1) :
      (enc (mem i ⟨q, st, s, r⟩)).size ≤ t i ∧ Eval c (enc (mem i ⟨q, st, s, r⟩))
        ((mem i ⟨q, st, s, r⟩).step F r) (t i) ∧ ((mem i ⟨q, st, s, r⟩).step F r).size ≤ t i := by
    have := le ⟨(i, ⟨q, st, s, r⟩), ok, hq⟩
    simp only [max_le_iff] at this
    exact ⟨this.2, (ev ⟨(i, ⟨q, st, s, r⟩), ok, hq⟩).mono this.1.1, this.1.2⟩
  have pending {q : List β} {st s r l m'} (ok : Unfolder.Ok (m i) st s r) (hq : leafCount q ≤ max (B i) 1)
      (h : Gives (μ := Mem β) c (t i) ([], ⟨(m i).width⟩, st, s) l m') :
      Gives (μ := Mem β) c (t i) (q, ⟨(m i).width⟩, st, s) (q ++ l) m' := by
    induction q with
    | nil => exact h
    | cons x q ih =>
      have := runs _ _ _ _ ok hq
      exact .next this.1 this.2.1 this.2.2 (ih ((Nat.le_add_left ..).trans hq))
  refine ⟨fun {st o st' s} walk low last => ?_, fun s hs =>
    (runs [] [] s _ (.nil hs) (le_max_right ..)).imp_right (·.1)⟩
  induction walk generalizing s with
  | refl => exact ⟨nofun, .refl⟩
  | @step f st r o _ short _ call size walk ih =>
    rw [List.length_cons] at low
    have ok : Unfolder.Ok (m i) (f :: st) s r := ⟨short, by omega, call, by omega⟩
    have small := first ⟨(i, ⟨[], _, s, r⟩), ok, le_rfl⟩
    have here := runs [] _ s r ok (le_max_right ..)
    have := Ins.after_le (Tm.emit f) s.1
    obtain ⟨sizes, rest⟩ := ih (s := (Ins.after (Tm.emit f) s.1, max s.2 (s.1 + 1))) (by dsimp only; omega) last
    have piece : leafCount (Ins.At.written F (m i).width (Tm.emit f, s)) ≤ B i := small
    refine ⟨List.forall_mem_cons.2 ⟨piece, sizes⟩, .next here.1 here.2.1 here.2.2 ?_⟩
    obtain ⟨_, next⟩ := walk.ok (s := (Ins.after (Tm.emit f) s.1, max s.2 (s.1 + 1))) (by dsimp only; omega) last
    exact pending next (le_max_of_le_left ((Nat.le_add_left ..).trans piece)) rest

end Unfolder.Mem

/-- The gates of a step, after a gate on no qubit. -/
abbrev Writing.gates : Writing.Step (Gate Site) := fun _ u => (.probe [], u.1)

/-- One program gives the gates of the steps of a term. -/
theorem Tm.exists_streams {Γ : Ctx} {t : Γ.ι → Tm} {m : Γ.ι → Tm.Limits} {o : Γ.ι → List (Option Ins)}
    (ht : Poly Γ t) (hm : Tm.Limits.Bd Γ m) (width : PolyU Γ fun i => (m i).width)
    (walk : ∀ i, (m i).Walk [(t i, (false, false), ⟨0⟩, 0)] (o i) []) (len : ∀ i, (o i).length ≤ 2 ^ (m i).digits) :
    ∃ B, PBd Γ B ∧ (∀ i, ∀ a ∈ Ins.track (o i) 0 0, leafCount (a.written Writing.gates (m i).width) ≤ B i) ∧
      Streams Γ fun i => (Ins.track (o i) 0 0).flatMap (·.written Writing.gates (m i).width) := by
  obtain ⟨c, T, B, hT, hB, h⟩ :=
    Unfolder.Mem.exists_writes (F := Writing.gates) (fun _ hu => (Poly.const _).mk hu.fst) hm
  have start : Poly Γ fun i =>
    (([], ⟨(m i).width⟩, [(t i, (false, false), ⟨0⟩, 0)], 0, 0) : Unfolder.Mem (Gate Site)) := by poly
  have low i := (Ins.reached_le (o i) (0, 0)).imp (·.trans (by simpa using len i)) (·.trans (by simpa using len i))
  have run i := (h i).gives (s := (0, 0)) (walk i) (by simpa using len i) ⟨_, .nil (low i)⟩
  refine ⟨B, hB, fun i => (run i).1, .intro start.computes hT (fun i => (run i).2.emits ((h i).stops _ (low i)).2)
    (.of_le hB fun i γ hγ => ?_)⟩
  obtain ⟨a, ha, hγ⟩ := List.mem_flatMap.1 hγ
  exact (leafCount_le_of_mem hγ).trans ((run i).1 a ha)

end QL
