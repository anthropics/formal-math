/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Ctx

/-! # Registers; uniform lists of gates that take states to states -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree

variable {Q Q' : QCtx} {A B C : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (C j)]

theorem QCtx.Reg.bool : Q.Reg fun _ => Bool := Small.bool

namespace QCtx.Reg

theorem prod (hA : Q.Reg A) (hB : Q.Reg B) : Q.Reg fun j => A j × B j :=
  (Small.prod hA hB).mono fun _ _ _ => ⟨trivial, trivial⟩

theorem pi {J : Q.all.ι → Type} [∀ j, Enumeration (J j)] [∀ j, Enc (J j)] (hJ : PolyEnum Q.all J) (hA : Q.Reg A) :
    Q.Reg fun j => J j → A j := (Small.pi hJ hA).mono fun _ _ _ _ => trivial

theorem ext (hA : Q.Reg A) {P : ∀ j, B j → Prop} : (Q.ext B P).Reg fun p => A p.1 :=
  Small.weaken hA

theorem extPar (hA : Q.Reg A) {α : Q.par.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    (Q.extPar α P).Reg fun p => A p.1 := Small.weaken hA

theorem unit : Q.Reg fun _ => Unit := Small.unit

theorem zmod {q : Q.all.ι → ℕ} [∀ j, NeZero (q j)] (hq : Poly Q.all q) : Q.Reg fun j => ZMod (q j) := Small.zmod hq

theorem bits {n : Q.all.ι → ℕ} (hn : PBd Q.all n) : Q.Reg fun j => Bits (n j) := Small.bits hn

end QCtx.Reg

/-- Two contents of the tapes agree, both given on the first five tapes. -/
scoped macro "tapes_rfl" : tactic => `(tactic| exact funext fun n => by rcases n with _ | _ | _ | _ | _ | n <;> rfl)

theorem lay_bool (x : BinaryTree) (u v : Bool) :
    Function.update (lay (tapes [x, enc u])) ⟨1, 0⟩ v = lay (tapes [x, enc v]) := by
  funext ⟨t, n⟩
  rcases t with _ | _ | t <;> rcases n with _ | _ | _ | n <;> cases u <;> cases v <;> rfl

theorem lay_bool' (x : BinaryTree) (u : Bool) : lay (tapes [x, enc u]) ⟨1, 0⟩ = u := by cases u <;> rfl

variable [Extra]

/-- The circuits of `n` rounds, one after the other. -/
theorem Wired.rounds [Phase] {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n)
    {C : (Γ.ext (fun _ => UnaryNumber) fun i l => l.n < n i).ι → Circ Wire} (h : Wired _ C) (w : ∀ p, (C p).WF) :
    ∃ D : Γ.ι → ℕ → Circ Wire, (∀ i l (hl : l < n i), D i l = C ⟨i, ⟨l⟩, hl⟩) ∧
      Wired Γ (fun i => (List.range (n i)).flatMap (D i)) ∧ ∀ i, Circ.WF ((List.range (n i)).flatMap (D i)) := by
  obtain ⟨p, _, _, _, hT, hP, hN, box⟩ := h
  have small : Small Γ (fun _ => UnaryNumber) fun i l => l.n < n i :=
    .of_le hn.bd fun _ l hl => (size_ofUnary l.n).trans_le hl
  obtain ⟨_, hT, leT⟩ := hT.of_ext small
  obtain ⟨_, hP, leP⟩ := hP.of_ext small
  obtain ⟨N, hN, leN⟩ := hN.of_ext small
  let D (i) (l : ℕ) : Circ Wire := if h : l < n i then C ⟨i, ⟨l⟩, h⟩ else []
  refine ⟨D, fun _ _ hl => dite_eq_left hl, ⟨(Poly.map_range (f := D) hn (p.congr fun p => ?_)).list_flatten.congr
    fun _ => List.flatMap_def.symm, _, _, _, hT, hP, hn.bd.mul hN, fun i => ⟨fun x hx => ?_, ?_⟩⟩,
    fun i => .flatMap fun l _ => ?_⟩
  · simp only [D, show p.2.1.n < n p.1 from p.2.2, dite_true]
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨l, hl, hg⟩ := List.mem_flatMap.1 hg
    have hl := List.mem_range.1 hl
    simp only [D, hl, dite_true] at hg
    obtain ⟨tape, pos⟩ := (box ⟨i, ⟨l⟩, hl⟩).1 x (List.mem_flatMap.2 ⟨g, hg, hx⟩)
    exact ⟨tape.trans_le (leT ..), pos.trans_le (leP ..)⟩
  · change (((List.range (n i)).flatMap (D i)).flatMap Gate.wires).length ≤ _
    rw [List.flatMap_assoc, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (N i) (List.forall_mem_map.2 fun l hl => ?_)).trans_eq (by simp)
    have hl := List.mem_range.1 hl
    simp only [D, hl, dite_true]
    exact (box ⟨i, ⟨l⟩, hl⟩).2.trans (leN ..)
  · unfold D
    split
    exacts [w _, Circ.wf_nil]

/-- A uniform circuit takes the state `ψ k` to `ψ' k`. -/
@[expose] def Runs [ph : Phase] (Γ : Ctx) {κ : Type} (φ : κ → Γ.ι) (ψ ψ' : κ → Amp Wire) : Prop :=
  ∃ C : Γ.ι → Circ Wire, Wired Γ C ∧ (∀ i, (C i).WF) ∧ ∀ k, (C (φ k)).act (ψ k) = ψ' k

namespace Runs

variable [Phase] {Γ Δ : Ctx} {κ κ' : Type} {φ : κ → Γ.ι} {ψ ψ' ψ'' : κ → Amp Wire}

theorem trans : Runs Γ φ ψ ψ' → Runs Γ φ ψ' ψ'' → Runs Γ φ ψ ψ'' := fun ⟨_, p, w, e⟩ ⟨_, p', w', e'⟩ =>
  ⟨_, p.append p', fun i => Circ.wf_append.2 ⟨w i, w' i⟩, fun k => by rw [Circ.act_append, e, e']⟩

theorem symm : Runs Γ φ ψ ψ' → Runs Γ φ ψ' ψ := fun ⟨_, p, w, e⟩ =>
  ⟨_, p.adj, fun i => (w i).adj, fun k => by rw [← e, (w _).act_adj_act]⟩

theorem congr (h : Runs Γ φ ψ ψ') (e : ∀ k, ψ' k = ψ'' k) : Runs Γ φ ψ ψ'' := funext e ▸ h

theorem comp (h : Runs Γ φ ψ ψ') (f : κ' → κ) : Runs Γ (fun k => φ (f k)) (fun k => ψ (f k)) fun k => ψ' (f k) :=
  h.imp fun _ ⟨wired, wf, acts⟩ => ⟨wired, wf, fun k => acts (f k)⟩

/-- A blank tape receives what is computed from the parameters. -/
theorem write {y : Γ.ι → BinaryTree} (hy : Poly Γ y) {t : ℕ} {T T' : κ → ℕ → BinaryTree} (blank : ∀ k, T k t = nil)
    (e : ∀ k, T' k = Function.update (T k) t (y (φ k))) :
    Runs Γ φ (fun k => .ket (lay (T k))) fun k => .ket (lay (T' k)) := by
  refine ⟨fun i => [tapeGate (quote (BinaryTree.bits (y i).prefixCode)) 1 ((y i).size + (y i).size) (t + 1) (t + 1) t],
    ⟨.cons ((PolyT.const _).cons (((PolyT.const _).cons (PolyT.congr hy.val_prefixCode fun _ => enc_bits _)).cons
      (Poly.tapeGate (.const (UnaryNumber.mk 1)) (hy.un_leafCount.un_add hy.un_leafCount) nil ..).tl.tl)) .nil,
      .tapeGate (hy.2.add hy.2)⟩,
    fun _ => Circ.wf_cons.2 ⟨tapeGate_wf t.succ_ne_self t.succ_ne_self, Circ.wf_nil⟩, fun k => ?_⟩
  simp only [e]
  exact act_tapeGate t.succ_ne_self t.succ_ne_self (blank k) (by omega) .quote

end Runs

/-- A uniform circuit takes the contents `T k` of the tapes to `T' k`. -/
@[expose] def Moves [ph : Phase] (Q : QCtx) {κ : Type} (φ : κ → Q.all.ι) (T T' : κ → ℕ → BinaryTree) : Prop :=
  ∃ C : Q.par.ι → Circ Wire, Wired Q.par C ∧ (∀ i, (C i).WF) ∧
    ∀ k, (C (Q.π (φ k))).act (.ket (lay (T k))) = .ket (lay (T' k))

namespace Moves

variable [Phase] {κ : Type} {φ : κ → Q.all.ι} {T T' T'' : κ → ℕ → BinaryTree}

theorem trans (h : Moves Q φ T T') (h' : Moves Q φ T' T'') : Moves Q φ T T'' := Runs.trans h h'

theorem symm (h : Moves Q φ T T') : Moves Q φ T' T := Runs.symm h

/-- A blank tape receives what is computed from two other tapes. -/
theorem write (hQ : Q.Ok) {s s' t : ℕ} (hs : s ≠ t) (hs' : s' ≠ t) {y : κ → BinaryTree} (blank : ∀ k, T k t = nil)
    (hy : PolyT ⟨κ, fun k => T k s ⫶ T k s', fun k => Q.all.sz (φ k)⟩ y)
    (hT : PBd ⟨κ, y, fun k => Q.all.sz (φ k)⟩ fun k => (T k s ⫶ T k s').size)
    (e : ∀ k, T' k = Function.update (T k) t (y k)) : Moves Q φ T T' := by
  obtain ⟨m, hm, le⟩ := hQ.exists_le_of (hT.add hy.2)
  have le (k) : (T k s).size + (T k s').size + (y k).size ≤ m (Q.π (φ k)) := le k
  obtain ⟨c, _, hf, h⟩ := (hy.mixed ((hQ.pbd (hm.un_add hm).bd).pull φ) fun k => by have := le k; omega).1
  obtain ⟨f, hf, le'⟩ := hQ.exists_le_of hf
  refine ⟨_, ⟨.cons (.tapeGate hf (hm.un_add hm) c s s' t) .nil, .tapeGate (c := fun _ => c) (hm.bd.add hm.bd)⟩,
    fun _ => Circ.wf_cons.2 ⟨tapeGate_wf hs hs', Circ.wf_nil⟩, fun k => ?_⟩
  rw [e]
  exact act_tapeGate hs hs' (blank k) (by have := le k; omega) ((h k).mono (le' k))

/-- What is computed from the input is written on the fourth tape, whatever the register holds. -/
theorem input (hQ : Q.Ok) {x : Q.all.ι → BinaryTree} (hx : PolyT Q.all x) : Moves Q (κ := Q.all.ι × BinaryTree) (·.1)
    (fun p => tapes [Q.all.inp p.1, p.2]) fun p => tapes [Q.all.inp p.1, p.2, nil, x p.1] :=
  .write hQ (s := 0) (s' := 0) (t := 3) nofun nofun (fun _ => rfl) (hx.le (Ctx.Le.refl.pull Computes.inp.hd))
    ((hQ.inp.add hQ.inp).pull _) fun _ => by tapes_rfl

/-- The input of a round, which contains the number of the round, is written on the fourth tape. -/
theorem round {n : Q.par.ι → ℕ} (hQ : (Q.round n).Ok) : Moves (Q.round n) (κ := (Q.round n).all.ι × BinaryTree) (·.1)
    (fun p => tapes [Q.all.inp p.1.1, p.2])
    fun p => tapes [Q.all.inp p.1.1, p.2, enc p.1.2.1, (Q.round n).all.inp p.1] :=
  have inp : PBd ⟨(Q.round n).all.ι × BinaryTree, Prod.snd, fun p => (Q.round n).all.sz p.1⟩ _ := hQ.inp.pull Prod.fst
  .trans (T' := fun p => tapes [Q.all.inp p.1.1, p.2, enc p.1.2.1, nil])
    (Runs.write (t := 2) (Poly.enc (Poly.var (Γ := Q.par) (α := fun _ => UnaryNumber)))
      (fun _ => rfl) fun _ => by tapes_rfl)
    (.write hQ (s := 0) (s' := 2) (t := 3) nofun nofun (fun _ => rfl) ⟨.inp, inp⟩ inp fun _ => by tapes_rfl)

/-- The first part of the register is joined to the input. -/
theorem unpack {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] {P : ∀ j, (Σ c, A j c) → Prop} (hQ : Q.Ok)
    (hA : Small Q.all _ P) : Moves (Q.ext _ P) id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, nil, Q.all.inp p.1 ⫶ enc p.2.1.1, enc p.2.1.2] := by
  have ok := hQ.ext hA
  have inp : PolyT (Q.all.ext _ P) _ := ⟨.inp, ok.inp⟩
  have le : PBd (Q.all.ext _ P) fun p => ((Q.all.inp p.1 ⫶ enc p.2.1.1) ⫶ enc p.2.1.2).size :=
    ((inp.hd.cons inp.tl.hd).cons inp.tl.tl).2
  have inp' : PolyT ⟨_, fun p => (Q.all.inp p.1 ⫶ enc p.2.1.1) ⫶ enc p.2.1.2, (Q.all.ext _ P).sz⟩ _ := ⟨.inp, le⟩
  refine .trans (T' := fun p => tapes [Q.all.inp p.1, enc p.2.1, Q.all.inp p.1 ⫶ enc p.2.1.1, enc p.2.1.2])
    (.trans (T' := fun p => tapes [Q.all.inp p.1, enc p.2.1, Q.all.inp p.1 ⫶ enc p.2.1.1]) ?_ ?_) (.symm ?_)
  · exact .write ok (s := 0) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) (inp.hd.cons inp.tl.hd) ok.inp
      fun _ => by tapes_rfl
  · exact .write ok (s := 0) (s' := 1) (t := 3) nofun nofun (fun _ => rfl) inp.tl.tl ok.inp fun _ => by tapes_rfl
  · exact .write ok (s := 2) (s' := 3) (t := 1) nofun nofun (fun _ => rfl) (inp'.hd.tl.cons inp'.tl) le
      fun _ => by tapes_rfl

/-- … and stays on the second tape. -/
theorem spread {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] {P : ∀ j, (Σ c, A j c) → Prop} (hQ : Q.Ok)
    (hA : Small Q.all _ P) : Moves (Q.ext _ P) id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, enc p.2.1.1, Q.all.inp p.1 ⫶ enc p.2.1.1, enc p.2.1.2] :=
  have ok := hQ.ext hA
  have inp : PolyT (Q.all.ext _ P) _ := ⟨.inp, ok.inp⟩
  have joined := inp.hd.cons inp.tl.hd
  have inp' : PolyT ⟨_, fun p => (Q.all.inp p.1 ⫶ enc p.2.1.1) ⫶ Q.all.inp p.1 ⫶ enc p.2.1.1, (Q.all.ext _ P).sz⟩ _ :=
    ⟨.inp, (joined.cons joined).2⟩
  (unpack hQ hA).trans (.write ok (s := 2) (s' := 2) (t := 1) nofun nofun (fun _ => rfl) inp'.hd.tl
    (joined.cons joined).2 fun _ => by tapes_rfl)

/-- Proof of P01 Fact A.10(a), second assertion: `f a` is computed into a second register, the computation of `a` from
`f a` is undone, and the contents of the registers are exchanged (the first being blank, by a copy and an undone
copy). -/
theorem map {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} (hQ : Q.Ok) (hA : Small Q.all A P) (hB : Small Q.all B P')
    {f : ∀ j, A j → B j} (hf : Poly (Q.all.ext A P) fun p => f p.1 p.2.1)
    (hg : Poly ⟨(Q.all.ext A P).ι, fun p => Q.all.inp p.1 ⫶ enc (f p.1 p.2.1), (Q.all.ext A P).sz⟩ fun p => p.2.1)
    (maps : ∀ j a, P j a → P' j (f j a)) : Moves (Q.ext A P) id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, enc (f p.1 p.2.1)] := by
  have ok := hQ.ext hA
  replace hf := hf.resize_small hB.weaken fun p => maps _ _ p.2.2
  replace hg := hg.resize (PBd.var.pull fun p => p)
  have hf₂ : PBd (Q.all.ext A P) fun p => (enc (f p.1 p.2.1) ⫶ enc (f p.1 p.2.1)).size := hf.2.add hf.2
  have compute : Moves (Q.ext A P) id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, enc (f p.1 p.2.1)] :=
    .write ok (s := 0) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) hf ok.inp fun _ => by tapes_rfl
  have recover : Moves (Q.ext A P) id (fun p => tapes [Q.all.inp p.1, nil, enc (f p.1 p.2.1)])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, enc (f p.1 p.2.1)] :=
    .write ok (s := 0) (s' := 2) (t := 1) nofun nofun (fun _ => rfl) hg (hQ.inp.weaken.add hf.2) fun _ => by tapes_rfl
  have copyBack : Moves (Q.ext A P) id (fun p => tapes [Q.all.inp p.1, nil, enc (f p.1 p.2.1)])
      fun p => tapes [Q.all.inp p.1, enc (f p.1 p.2.1), enc (f p.1 p.2.1)] :=
    .write ok (s := 2) (s' := 2) (t := 1) nofun nofun (fun _ => rfl) (.hd ⟨.inp, hf₂⟩) hf₂ fun _ => by tapes_rfl
  have copyOut : Moves (Q.ext A P) id (fun p => tapes [Q.all.inp p.1, enc (f p.1 p.2.1)])
      fun p => tapes [Q.all.inp p.1, enc (f p.1 p.2.1), enc (f p.1 p.2.1)] :=
    .write ok (s := 1) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) (.hd ⟨.inp, hf₂⟩) hf₂ fun _ => by tapes_rfl
  exact ((compute.trans recover.symm).trans copyBack).trans copyOut.symm

end Moves

end QL
