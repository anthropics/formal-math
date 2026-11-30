/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Stg
import QL.Quantum.Uniform.Rules
import QL.Quantum.Stream.Rules.Moves

/-! # Long circuits that apply an operator: circuits of one stage -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree
open scoped Kronecker

variable {Q : QCtx} {Z : Q.par.ι → Reach} {H H' N e e' o n : Q.par.ι → ℕ} {S S' : Q.par.ι → ℕ∞}
  {A B C D : Q.all.ι → Type}
  [∀ j, Fintype (B j)] {α : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} {γ : ∀ j, Lay (C j)} {U U' : ∀ j, Matrix (B j) (A j) ℂ}
  [Extra]

/-- A uniform circuit applies `U j`: a circuit of one stage, on all basis states. -/
abbrev LOpX (Q : QCtx) (Z : Q.par.ι → Reach) (H N : Q.par.ι → ℕ) (S : Q.par.ι → ℕ∞) (e : Q.par.ι → ℕ)
    {A B : Q.all.ι → Type} (α : ∀ j, Lay (A j)) (β : ∀ j, Lay (B j)) (U : ∀ j, Matrix (B j) (A j) ℂ) : Prop :=
  LJob False Q Z H N S e fun j => ⟨α j, ⊤, β j, ⊤, .step (U j)⟩

/-- A uniform circuit of at most `(N + 1) poly` operations applies `U j` in a window of `e` work cells; if `S` is
finite, it goes back on the trash by at most `S poly` cells (P01 Definition A.8, Definition 32.1). -/
abbrev LOp (Q : QCtx) (N : Q.par.ι → ℕ) (S : Q.par.ι → ℕ∞) (e : Q.par.ι → ℕ) {A B : Q.all.ι → Type}
    (α : ∀ j, Lay (A j)) (β : ∀ j, Lay (B j)) (U : ∀ j, Matrix (B j) (A j) ℂ) : Prop :=
  LOpX Q (fun _ => 0) (fun _ => 0) N S e α β U

/-- … maps `|0⟩` to `ψ j`. -/
abbrev LState (Q : QCtx) (N : Q.par.ι → ℕ) (S : Q.par.ι → ℕ∞) (e : Q.par.ι → ℕ) {A : Q.all.ι → Type}
    (α : ∀ j, Lay (A j)) (ψ : ∀ j, A j → ℂ) : Prop :=
  LOp Q N S e (fun _ => .unit) α fun j => replicateCol Unit (ψ j)

open Lay Faithful

omit [Extra] in
theorem Lay.InjOn.inj {A : Type} {α : Lay A} (h : α.InjOn ⊤) : α.Inj :=
  fun a a' e e' => Subtype.mk.inj (h ⟨a, trivial⟩ ⟨a', trivial⟩ e e')

theorem LOpX.intro {q : Q.par.ι → ℕ} {l : Q.par.ι → List Ins} (hQ : Q.Fine) (he : Poly Q.par e) (hq : PBd Q.par q)
    (u : Unfolds Q.par Z H N q l) (h : ∀ j, LImpl (l (Q.π j)) (Q.all.inp j) (e (Q.π j))
      (S (Q.π j) * (q (Q.π j) + (Z (Q.π j)).pace + 1 : ℕ)) (α j) (β j) (U j))
    [∀ j, (α j).Faithful] [∀ j, (β j).Faithful] (plain : ∀ i, .observe ∉ l i := by simp [Ins.moves, Ins.onto]) :
    LOpX Q Z H N S e α β U :=
  ⟨hQ, he, q, l, hq, u, fun i => Carries.ofImpl (fun ⟨j, e⟩ => by subst e; exact h j) (fun _ _ => plain i)
    (fun _ => inj) fun _ => inj⟩

/-- A short circuit on one cell. -/
theorem LOpX.small [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (B j)] (hQ : Q.Fine)
    (h : QOp Q U) : LOp Q (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) (fun _ => .cell) U :=
  have ⟨_, hC, wf, h⟩ := h.built
  intro hQ (.const 1) (.const 5) ((Unfolds.swap _).seq ((Unfolds.gates hC).seq (.swap _)))
    fun j => .small (wf _) (h j)

/-- The usual ways to regroup registers lose nothing. -/
macro "one_to_one" : tactic => `(tactic| first
  | exact fun _ => Equiv.injective _ | exact fun _ _ _ e => e | exact fun _ => Function.injective_of_subsingleton _
  | exact fun _ => Prod.swap_injective | exact fun _ _ _ e => congrArg Prod.fst e
  | exact fun _ _ _ e => congrArg Prod.snd e)

/-! ## Rules for operators -/

namespace LJob

omit [∀ j, Fintype (B j)] in
theorem congr (h : LOpX Q Z H N S e α β U) (eq : ∀ j, U j = U' j) : LOpX Q Z H N S e α β U' := funext eq ▸ h

theorem mul [∀ j, Fintype (C j)] {V : ∀ j, Matrix (C j) (B j) ℂ} (hV : LOpX Q Z H' N S e β γ V)
    (hU : LOpX Q Z H N S e α β U) : LOpX Q Z (fun i => H i + H' i) N S e α γ fun j => V j * U j :=
  hU.append hV fun _ _ _ _ I I' => Carries.ofImpl (fun j => (Carries.impl I' j).mul (Carries.impl I j))
    (fun j a => List.not_mem_append (Carries.plain I j a)
      (Carries.plain I' j (Carries.exists_ne I j (a := a) trivial).choose))
    (fun j => (I.src j).inj) fun j => (I'.tgt j).inj

private theorem back [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] (h : LOpX Q Z H N S' e α β U)
    (hU : ∀ j, U j * (U j)ᴴ = 1) (hS : S = (fun _ => ⊤) ∨ S = S' ∧ ∀ j, (α j).g = (β j).g) :
    LOpX Q Z H N S e β α fun j => (U j)ᴴ :=
  h.reverse fun _ _ _ I => Carries.ofImpl (fun j => (Carries.impl I j).adj (hU j) (hS.imp
      (by rintro rfl; exact ENat.top_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))) fun ⟨e, g⟩ => ⟨e ▸ rfl, g j⟩))
    (fun _ _ => Ins.observe_not_mem_adj) (fun j => (I.tgt j).inj) fun j => (I.src j).inj

/-- The inverse circuit. -/
theorem adj [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] (h : LOpX Q Z H N S e α β U) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    LOpX Q Z H N (fun _ => ⊤) e β α fun j => (U j)ᴴ := h.back hU (.inl rfl)

/-- The inverse of a circuit that leaves the trash where it was goes back as far as the circuit goes forward. -/
theorem adjLevel [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] (h : LOpX Q Z H N S e α β U) (hU : ∀ j, U j * (U j)ᴴ = 1)
    (hg : ∀ j, (α j).g = (β j).g) : LOpX Q Z H N S e β α fun j => (U j)ᴴ := h.back hU (.inr ⟨rfl, hg⟩)

/-- A move of cells that leaves the trash where it was is undone. -/
theorem undo [∀ j, DecidableEq (B j)] {β' : ∀ j, Lay (B j)} (h : LOpX Q Z H N S e β β' fun _ => 1)
    (hg : ∀ j, (β j).g = (β' j).g) : LOpX Q Z H N S e β' β fun _ => 1 :=
  (h.adjLevel (by simp) hg).congr fun _ => conjTranspose_one

/-- The same steps do more. -/
theorem pointwise [∀ j, Fintype (D j)] {δ : ∀ j, Lay (D j)} {V : ∀ j, Matrix (D j) (C j) ℂ}
    (h : LOpX Q Z H N S e α β U) (he : Poly Q.par e') (f : ∀ j, C j → A j) (src : ∀ j, (γ j).Inj) (tgt : ∀ j, (δ j).Inj)
    (H' : ∀ l j s, LImpl l (Q.all.inp j) (e (Q.π j)) s (α j) (β j) (U j) →
      LImpl l (Q.all.inp j) (e' (Q.π j)) s (γ j) (δ j) (V j)) : LOpX Q Z H N S e' γ δ V :=
  h.imp he fun _ _ _ I => Carries.ofImpl (fun ⟨j, e⟩ => by subst e; exact H' _ _ _ (Carries.impl I ⟨j, rfl⟩))
    (fun j c => Carries.plain I j (f j c)) (fun _ => src _) fun _ => tgt _

/-- The circuit on a part of the basis states, or on another type that lies on the same cells. -/
theorem src_comp (h : LOpX Q Z H N S e α β U) {f : ∀ j, C j → A j} (hf : ∀ j, (γ j).Agree (α j) (f j))
    (le : ∀ j, (γ j).w ≤ e (Q.π j)) (inj : ∀ j, (f j).Injective := by one_to_one) :
    LOpX Q Z H N S e γ β fun j => (U j).submatrix id (f j) :=
  h.pointwise h.win f (fun j => (hf j).inj (h.src_inj j).inj (inj j)) (fun j => (h.tgt_inj j).inj)
    fun _ j _ H => H.src_comp (hf j) (le j)

/-- The basis states that occur in the image. -/
theorem tgt_comp [∀ j, Fintype (C j)] (h : LOpX Q Z H N S e α β U) {f : ∀ j, C j → B j}
    (hf : ∀ j, (γ j).Agree (β j) (f j)) (le : ∀ j, (γ j).w ≤ e (Q.π j)) (inj : ∀ j, (f j).Injective)
    (supp : ∀ j b a, U j b a ≠ 0 → b ∈ Set.range (f j)) : LOpX Q Z H N S e α γ fun j => (U j).submatrix (f j) id :=
  h.pointwise h.win (fun _ => id) (fun j => (h.src_inj j).inj) (fun j => (hf j).inj (h.tgt_inj j).inj (inj j))
    fun _ j _ H => H.tgt_comp (hf j) (le j) (inj j) (supp j)

/-- The same cells, read as members of another type. -/
theorem tgt_map [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] (h : LOpX Q Z H N S e α β U) {f : ∀ j, B j → C j}
    (hf : ∀ j, (β j).Agree (γ j) (f j)) (le : ∀ j, (γ j).w ≤ e (Q.π j)) [∀ j, (γ j).Faithful] :
    LOpX Q Z H N S e α γ fun j => funMatrix (f j) * U j :=
  h.pointwise h.win (fun _ => id) (fun j => (h.src_inj j).inj) (fun _ => inj) fun _ j _ H => H.tgt_map (hf j) (le j)

/-- Registers that are grouped in another way. -/
theorem reindex [∀ j, Fintype (D j)] {δ : ∀ j, Lay (D j)} (h : LOpX Q Z H N S e α β U) (f : ∀ j, D j ≃ B j)
    (g : ∀ j, C j → A j) (hf : ∀ j, (δ j).Agree (β j) (f j)) (hg : ∀ j, (γ j).Agree (α j) (g j))
    (le : ∀ j, (δ j).w ≤ e (Q.π j)) (le' : ∀ j, (γ j).w ≤ e (Q.π j)) (inj : ∀ j, (g j).Injective := by one_to_one) :
    LOpX Q Z H N S e γ δ fun j => (U j).submatrix (f j) (g j) :=
  (h.src_comp hg le' inj).tgt_comp hf le (fun j => (f j).injective) fun j b _ _ => (f j).surjective b

variable [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]

/-- The circuit fills its window; a further register lies to the right of it. -/
theorem first (h : LOpX Q Z H N S e α β U) (hα : ∀ j, (α j).w = e (Q.π j)) (hβ : ∀ j, (β j).w = e (Q.π j))
    (hγ : ∀ j, (γ j).g = 0) (he : Poly Q.par e') (le : ∀ j, e (Q.π j) + (γ j).w ≤ e' (Q.π j)) [∀ j, (γ j).Faithful] :
    LOpX Q Z H N S e' (fun j => (α j).prod (γ j)) (fun j => (β j).prod (γ j))
      fun j => U j ⊗ₖ (1 : Matrix (C j) (C j) ℂ) :=
  h.pointwise he (fun _ => Prod.fst) (fun j => (h.src_inj j).inj.prod inj) (fun j => (h.tgt_inj j).inj.prod inj)
    fun _ j _ H => H.first (hα j) (hβ j) (hγ j) (le j)

/-- A further register lies to the left, and below on the trash. -/
theorem second (h : LOpX Q Z H N S e α β U) (ho : Poly Q.par o) (hγ : ∀ j, (γ j).w = o (Q.π j)) [∀ j, (γ j).Faithful] :
    LOpX Q Z H N S (fun i => o i + e i) (fun j => (γ j).prod (α j)) (fun j => (γ j).prod (β j))
      fun j => (1 : Matrix (C j) (C j) ℂ) ⊗ₖ U j :=
  h.shift ho fun _ _ _ I => Carries.ofImpl (fun ⟨j, e⟩ => by subst e; exact (Carries.impl I ⟨j, rfl⟩).second (hγ j))
    (fun j x => mt Ins.observe_mem_onto.1 (Carries.plain I j x.2)) (fun j => .prod inj (I.src j).inj)
    fun j => .prod inj (I.tgt j).inj

end LJob

namespace LOpX

open LJob

variable [∀ j, DecidableEq (B j)]

/-- All work cells of a register are put on the trash. -/
theorem drop [∀ j, (β j).Faithful] (hQ : Q.Fine) (ho : Poly Q.par o) (hβ : ∀ j, (β j).w = o (Q.π j)) :
    LOp Q o (fun _ => 0) o β (fun j => (β j).dropped) fun _ => 1 :=
  intro hQ ho (.const 9) (((Unfolds.swap (some 0)).seq ((Unfolds.swap none).seq (.move true))).times ho (.const 1))
    (fun j => hβ j ▸ LImpl.drop.skipping)

/-- A cell is carried to the front over a register of `o` cells, which moves one cell to the right. -/
theorem carry [∀ j, (β j).Faithful] [∀ j, Enc (C j)] [∀ j, Enc.Injective (C j)]
    [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] (hQ : Q.Fine) (ho : Poly Q.par o)
    (hβ : ∀ j, (β j).w = o (Q.π j)) :
    LOp Q o (fun _ => 0) (fun i => o i + 1) (fun j => ((β j).prod .cell).comap Prod.swap)
      (fun j => (Lay.cell (A := C j)).prod (β j)) fun j => (1 : Matrix (C j × B j) (C j × B j) ℂ) :=
  intro hQ (ho.nat_add (.const 1)) (.const 12) ((Unfolds.swapAt ho.some).seq
    (((Unfolds.swap (some 0)).times (ho.nat_add (.const 1)) (.const 1)).absorb (p := fun _ => 1) (by simp))) fun j =>
        hβ j ▸ .carry

section
variable [∀ j, Enc (B j)] [∀ j, Enc (C j)] [∀ j, Enc.Injective (B j)] [∀ j, Enc.Injective (C j)]

/-- A pair in one cell is put into two cells. -/
theorem split [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] (hQ : Q.Fine)
    (hB : Q.Reg B) (hC : Q.Reg C) : LOp Q (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun j => (Lay.cell : Lay (B j × C j)))
      (fun _ => Lay.cell.prod .cell) fun j => (1 : Matrix (B j × C j) (B j × C j) ℂ) := by
  have hA := hB.prod hC
  have ok := hQ.ok.ext hA
  have inp : PolyT (Q.on fun j => B j × C j) _ := ⟨.inp, ok.inp⟩
  have le : PBd (Q.on fun j => B j × C j) fun p => (enc p.2.1.1 ⫶ enc p.2.1.2).size := PBd.var
  have m₁ : Moves (Q.reg fun j => B j × C j) _root_.id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, enc p.2.1.1] :=
    .write ok (s := 0) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) inp.tl.hd ok.inp fun _ => by tapes_rfl
  have m₂ : Moves (Q.reg fun j => B j × C j) _root_.id (fun p => tapes [Q.all.inp p.1, enc p.2.1, enc p.2.1.1])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, enc p.2.1.1, enc p.2.1.2] :=
    .write ok (s := 0) (s' := 1) (t := 3) nofun nofun (fun _ => rfl) inp.tl.tl ok.inp fun _ => by tapes_rfl
  have m₃ : Moves (Q.reg fun j => B j × C j) _root_.id (fun p => tapes [Q.all.inp p.1, nil, enc p.2.1.1, enc p.2.1.2])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, enc p.2.1.1, enc p.2.1.2] :=
    .write ok (s := 2) (s' := 3) (t := 1) nofun nofun (fun _ => rfl) ⟨.inp, le⟩ le fun _ => by tapes_rfl
  obtain ⟨_, hD, wf, h⟩ := (m₁.trans m₂).trans m₃.symm
  exact intro hQ (.const 2) (.const 9) ((Unfolds.swap (some 0)).seq
      ((Unfolds.gates hD).seq (((Unfolds.swap (some 0)).lift 1
      (o := fun _ => 0)).seq ((Unfolds.swap (some 1)).lift 2 (o := fun _ => 0)))))
    fun j => .split (wf _) fun a => h ⟨j, a, trivial⟩

theorem join [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] (hQ : Q.Fine)
    (hB : Q.Reg B) (hC : Q.Reg C) : LOp Q (fun _ => 0) (fun _ => 0) (fun _ => 2) (fun _ => Lay.cell.prod .cell)
      (fun j => (Lay.cell : Lay (B j × C j))) fun j => (1 : Matrix (B j × C j) (B j × C j) ℂ) :=
  (split hQ hB hC).undo fun _ => rfl

end

/-- Tuples, written as lists from the last entry to the first. -/
private def Rev (n : ℕ) (B : Type) : Type := Fin n → B

private instance {n : ℕ} {B : Type} [Enc B] : Enc (Rev n B) := ⟨fun f => enc (List.ofFn f).reverse⟩

omit [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] in
private theorem exists_cons [∀ j, Enc (B j)] (ok : Q.Ok) (hn : PolyU Q.par n) (hB : Q.Reg B) :
    ∃ D : Q.par.ι → Circ Wire, Wired Q.par D ∧ (∀ i, (D i).WF) ∧ ∀ j (l : List (B j)) (b : B j), l.length < n (Q.π j) →
      (D (Q.π j)).act (.ket (lay (tapes [Q.all.inp j, enc l, enc b]))) =
        .ket (lay (tapes [Q.all.inp j, enc (b :: l)])) :=
  have hP : Small Q.all (fun j => B j × List (B j)) fun j p => p.2.length < n (Q.π j) :=
    (Small.prod hB (hB.list (ok.pbd hn.bd))).mono fun _ _ h => ⟨trivial, h.le, fun _ _ => trivial⟩
  have ⟨D, hD, wf, eD⟩ :=
    Moves.cons (ok.ext hP) (φ := fun p => p) (x := fun p => Q.all.inp p.1) (u := fun p => enc p.2.1.2)
    (v := fun p => enc p.2.1.1) (PBd.var.pull fun p => p)
  ⟨D, hD, wf, fun j l b h => eD ⟨j, (b, l), h⟩⟩

omit [(j : Q.all.ι) → Fintype (B j)] [(j : Q.all.ι) → DecidableEq (B j)] in
private theorem exists_rev [∀ j, Enc (B j)] (ok : Q.Ok) (hn : PolyU Q.par n) (hB : Q.Reg B) :
    ∃ E : Q.par.ι → Circ Wire, Wired Q.par E ∧ (∀ i, (E i).WF) ∧ ∀ j (f : Fin (n (Q.π j)) → B j),
      (E (Q.π j)).act (.ket (lay (tapes [Q.all.inp j, enc (List.ofFn f).reverse]))) =
        .ket (lay (tapes [Q.all.inp j, enc f])) := by
  have hn' : PolyU Q.all _ := ok.poly hn
  obtain ⟨_, hm, le⟩ := Small.list hB hn'.bd
  have hA : Q.Reg fun j => Rev (n (Q.π j)) (B j) :=
    .of_le hm fun j f _ =>
      le j (List.ofFn f).reverse ⟨(List.length_reverse.trans List.length_ofFn).le, fun _ _ => trivial⟩
  have hF : Q.Reg fun j => Fin (n (Q.π j)) → B j := .pi (.fin hn') hB
  have ⟨_, hs, le'⟩ := hF
  let f j (x : Rev (n (Q.π j)) (B j)) : Fin (n (Q.π j)) → B j := x
  have v : Poly (Q.on fun j => Rev (n (Q.π j)) (B j)) fun p => (List.ofFn (f p.1 p.2.1)).reverse :=
    Poly.var.of_enc fun _ => rfl
  have w : Poly ⟨(Q.on fun j => Rev (n (Q.π j)) (B j)).ι, fun p => Q.all.inp p.1 ⫶ enc (f p.1 p.2.1),
      (Q.on fun j => Rev (n (Q.π j)) (B j)).sz⟩ fun p => f p.1 p.2.1 :=
    ⟨Computes.inp.tl, (hs.weaken.of_le fun p => le' p.1 _ trivial).pull fun p => p⟩
  obtain ⟨E, hE, wf, eE⟩ := Moves.map ok hA hF (f := f)
    (.of_ofFn' hn'.weaken (v.list_reverse.congr fun _ => List.reverse_reverse _))
    (w.ofFn_fun.list_reverse.of_enc fun _ => rfl) fun _ _ _ => trivial
  exact ⟨E, hE, wf, fun j x => eE ⟨j, x, trivial⟩⟩

/-- `n` cells, one in each of `n` blocks, are collected in one cell before the blocks. -/
theorem collect [∀ j, Enc (B j)] [∀ j, Enc.Injective (B j)] [∀ j, (γ j).Faithful]
    [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] (hQ : Q.Fine) (hn : PolyU Q.par n)
    (hB : Q.Reg B) (ho : Poly Q.par o) (hγ : ∀ j, (γ j).w = o (Q.π j)) :
    LOp Q n (fun _ => 0) (fun i => n i * (o i + 1) + 1)
      (fun j => (Lay.cell.prod (((Lay.cell (A := B j)).prod (γ j)).pi (n (Q.π j)))).comap
        fun x : Fin (n (Q.π j)) → B j × C j => ((), x))
      (fun j => (Lay.cell.prod (((Lay.cell (A := Unit)).prod (γ j)).pi (n (Q.π j)))).comap
        fun x : Fin (n (Q.π j)) → B j × C j => (fun k => (x k).1, fun k => ((), (x k).2))) fun _ => 1 := by
  obtain ⟨D, hD, wf, eD⟩ := exists_cons hQ.ok hn hB
  obtain ⟨E, hE, wf', eE⟩ := exists_rev hQ.ok hn hB
  have ho' := ho.nat_add (.const 1)
  have all := ((((Unfolds.swap (some 1)).lift 1 (o := fun _ => 0)).seq (.gates hD)).times hn.toPoly
    ho').seq ((Unfolds.gates hE).seq (.swap (Z := fun _ => 0) (some 0)))
  have src j : Faithful ((cell.prod (((cell (A := B j)).prod (γ j)).pi (n (Q.π j)))).comap fun x => ((), x)) :=
    ⟨.comap inj fun _ _ e => congrArg Prod.snd e⟩
  have tgt j : Faithful ((cell.prod (((cell (A := Unit)).prod (γ j)).pi (n (Q.π j)))).comap
      fun x : Fin (n (Q.π j)) → B j × C j => (fun k => (x k).1, fun k => ((), (x k).2))) :=
    ⟨.comap inj fun _ _ e => funext fun k => Prod.ext (congrArg (·.1 k) e) (congrArg (·.2 k |>.2) e)⟩
  refine intro hQ ((hn.toPoly.nat_mul ho').nat_add (.const 1)) (.const 12) all fun j => ?_
  rw [zero_mul]
  exact LImpl.collect (hγ j) (wf _) (wf' _) (eD j) (eE j)

/-- The inverse of `collect`. -/
theorem spread [∀ j, Enc (B j)] [∀ j, Enc.Injective (B j)] [∀ j, (γ j).Faithful]
    [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] (hQ : Q.Fine) (hn : PolyU Q.par n)
    (hB : Q.Reg B) (ho : Poly Q.par o) (hγ : ∀ j, (γ j).w = o (Q.π j)) :
    LOp Q n (fun _ => 0) (fun i => n i * (o i + 1) + 1)
      (fun j => (Lay.cell.prod (((Lay.cell (A := Unit)).prod (γ j)).pi (n (Q.π j)))).comap
        fun x : Fin (n (Q.π j)) → B j × C j => (fun k => (x k).1, fun k => ((), (x k).2)))
      (fun j => (Lay.cell.prod (((Lay.cell (A := B j)).prod (γ j)).pi (n (Q.π j)))).comap
        fun x : Fin (n (Q.π j)) → B j × C j => ((), x))
      fun _ => 1 := (collect hQ hn hB ho hγ).undo fun _ => rfl

end LOpX

variable {T Y : Q.all.ι → Type} {β' : ∀ j, Lay (B j)} {γ : ∀ j, Lay (T j)}

namespace LJob

/-- What lies on the trash is not touched. -/
theorem under [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] (h : LOpX Q Z H N S e α β U) (hγ : ∀ j, (γ j).w = 0)
    [∀ j, (γ j).Faithful] :
    LOpX Q Z H N S e (fun j => (γ j).prod (α j)) (fun j => (γ j).prod (β j))
      fun j => (1 : Matrix (T j) (T j) ℂ) ⊗ₖ U j :=
  (h.second (o := fun _ => 0) (.const 0) hγ).widen h.win fun _ => (Nat.zero_add _).le

/-- The register is moved to other cells. -/
theorem relay [∀ j, DecidableEq (B j)] (h : LOpX Q Z H N S e α β U) (h' : LOp Q N S e β β' fun _ => 1) :
    LOpX Q Z H N S e α β' U :=
  ((h'.slack (H := fun _ => 0)).mul h).congr fun _ => Matrix.one_mul _

/-- A classical step that loses nothing moves cells: `a` lies where `f a` does. -/
theorem onto [∀ j, DecidableEq (B j)] [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] {γ' : ∀ j, Lay (T j)}
    {f : ∀ j, T j → B j} (h : LOpX Q Z H N S e γ β fun j => funMatrix (f j)) (inj : ∀ j, (f j).Injective)
    (hγ' : ∀ j, (γ' j).Agree (β j) (f j)) (le : ∀ j, (γ' j).w ≤ e (Q.π j)) : LOpX Q Z H N S e γ γ' fun _ => 1 :=
  (h.tgt_comp hγ' le inj fun _ _ a h => ⟨a, (ite_ne_right_iff.1 h).1.symm⟩).congr fun j => by
    ext; exact if_congr (inj j).eq_iff rfl rfl

/-- A move of cells, on a part of the basis states. -/
theorem restrict [∀ j, DecidableEq (B j)] [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] {γ' : ∀ j, Lay (T j)}
    (h : LOpX Q Z H N S e β β' fun _ => 1) (f : ∀ j, T j → B j) (inj : ∀ j, (f j).Injective)
    (hγ : ∀ j, (γ j).Agree (β j) (f j)) (hγ' : ∀ j, (γ' j).Agree (β' j) (f j)) (le : ∀ j, (γ j).w ≤ e (Q.π j))
    (le' : ∀ j, (γ' j).w ≤ e (Q.π j)) : LOpX Q Z H N S e γ γ' fun _ => 1 :=
  onto (h.src_comp hγ le inj) inj hγ' le'

end LJob

namespace LOpX

open LJob

variable [∀ j, Enc (B j)] [∀ j, Enc (C j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (B j)] [∀ j, DecidableEq (C j)]
  [∀ j, Enc.Injective (B j)] [∀ j, Enc.Injective (C j)]

/-- The second member of a pair is put on the trash. -/
theorem shed (hQ : Q.Fine) (hB : Q.Reg B) (hC : Q.Reg C) : LOp Q (fun _ => 0) (fun _ => 0) (fun _ => 2)
    (fun j => (Lay.cell : Lay (B j × C j))) (fun _ => Lay.cell.prod .junk)
    fun j => (1 : Matrix (B j × C j) (B j × C j) ℂ) :=
  (split hQ hB hC).relay (restrict (((drop (β := fun j => (.cell : Lay (C j))) hQ (.const 1) fun _ => rfl).second
    (γ := fun j => (.cell : Lay (B j))) (.const 1) fun _ => rfl).fit (p := 1) (fun _ => le_rfl) (fun _ => le_rfl)
      (.const 2)
      (fun _ => le_rfl) |>.congr fun _ => one_kronecker_one) (fun _ x => x) (fun _ _ _ e => e)
    (fun _ => by dsimp only [Lay.prod, Lay.cell]; lay_agree)
    (fun _ => by dsimp only [Lay.prod, Lay.cell, Lay.junk, Lay.dropped]; lay_agree) (fun _ => le_rfl)
    fun _ => one_le_two)

/-- A short circuit on the cell in use; a part of its result is put on the trash. -/
theorem onCell [∀ j, (γ j).Faithful] [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)]
    [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] {V : ∀ j, Matrix (B j × C j) (A j) ℂ}
    (hQ : Q.Fine) (hV : QOp Q V) (hB : Q.Reg B) (hC : Q.Reg C) (hγ : ∀ j, (γ j).w = 0) (he : Poly Q.par e)
    (two : ∀ j, 2 ≤ e (Q.π j)) : LOp Q N S e (fun j => (γ j).prod .cell) (fun j => (γ j).prod (Lay.cell.prod .junk))
      fun j => (1 : Matrix (T j) (T j) ℂ) ⊗ₖ V j :=
  ((((small hQ hV).widen (.const 2) fun _ => one_le_two).relay (shed hQ hB hC)).under hγ).fit (p := 0) (fun _ => le_rfl)
    (fun _ => zero_le) he two

/-- `f (c x)` is computed from `c x`, which is put on the trash. The rest `d x` lies on the trash as `δ`; `d x` and
`c x` determine `x`. -/
theorem remark [∀ j, Enc (Y j)] [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] [∀ j, Fintype (D j)]
    {δ : ∀ j, Lay (D j)} [∀ j, (δ j).Faithful] {c : ∀ j, T j → C j} {f : ∀ j, C j → Y j} {d : ∀ j, T j → D j}
    (hQ : Q.Fine) (hC : Q.Reg C) (hf : Poly (Q.on C) fun p => f p.1 p.2.1) (hγ : ∀ j, (δ j).w = 0) (he : Poly Q.par e)
    (two : ∀ j, 2 ≤ e (Q.π j)) (inj : ∀ j, Function.Injective fun x => (d j x, c j x) := by one_to_one) :
    LOp Q N S e (fun j => .mark (c j) ((δ j).comap (d j)))
      (fun j => .mark (fun x => f j (c j x)) (((δ j).comap (d j)).shed (c j))) fun _ => 1 := by
  classical
  let R j := {v : BinaryTree // v ∈ Set.range fun a => enc (f j a)}
  have : ∀ j, Fintype (R j) := fun j => (Set.finite_range _).fintype
  have hR : Q.Reg R :=
    have ⟨_, hm, le⟩ := hC.image hf; .of_le hm fun j y _ =>
      have ⟨a, e⟩ := y.2; (congrArg BinaryTree.size e).ge.trans (le j _ ⟨a, trivial, rfl⟩)
  have hV := QOp.funMatrix hQ.ok hC (hR.prod hC) (f := fun j a => ((⟨_, a, rfl⟩ : R j), a)) (fun _ => Prod.snd)
    (PolyT.cons hf Poly.var) Poly.var.snd fun _ _ => rfl
  refine ((((onCell (γ := δ) hQ hV hR hC hγ he two).src_comp (f := fun j x => (d j x, c j x)) (fun j => ?_)
    (fun j => ?_) inj).tgt_comp (f := fun j x => (d j x, ⟨_, c j x, rfl⟩, c j x)) (fun j => ?_) (fun j => ?_)
    (fun j x y e => inj j (Prod.ext (congrArg (·.1) e) (congrArg (·.2.2) e))) fun j b a h => ⟨a, ?_⟩).congr fun j => ?_)
  · have := hγ j
    dsimp only [Lay.mark, Lay.comap, Lay.prod, Lay.cell]
    lay_agree
  · have := two j
    have := hγ j
    dsimp only [Lay.mark, Lay.comap, Lay.prod, Lay.cell]
    omega
  · have := hγ j
    dsimp only [Lay.mark, Lay.shed, Lay.comap, Lay.prod, Lay.cell, Lay.junk]
    lay_agree
  · have := two j
    have := hγ j
    dsimp only [Lay.mark, Lay.shed, Lay.comap, Lay.prod, Lay.cell, Lay.junk]
    omega
  · simp [one_apply, funMatrix_apply] at h; ext1 <;> simp [h]
  · ext x y
    simp [one_apply, funMatrix_apply, ← (inj j).eq_iff (a := x), ite_and]
    grind

/-- The first cell is put on the trash, and the `o` cells after it move up. -/
theorem pass [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)] {β : ∀ j, Lay (T j)} [∀ j, (β j).Faithful]
    (hQ : Q.Fine) (ho : Poly Q.par o)
    (hβ : ∀ j, (β j).w = o (Q.π j)) :
    LOp Q o (fun _ => 0) (fun i => o i + 1) (fun j => (Lay.cell (A := C j)).prod (β j))
      (fun j => ((β j).prod .junk).comap Prod.swap) fun j => (1 : Matrix (C j × T j) (C j × T j) ℂ) := by
  have dropped := ((drop (β := fun j => (.cell : Lay (C j))) hQ (.const 1) fun _ => rfl).second (γ := β) ho hβ).absorb
    (N' := o) (.const 1) fun _ => by omega
  refine ((carry hQ ho hβ).undo fun _ => (Nat.zero_add _).symm).relay
      (restrict (dropped.congr fun _ => one_kronecker_one) (fun _ => Prod.swap)
    (fun _ => Prod.swap_injective) (fun _ => .comap ..) (fun j => ⟨rfl, fun x k i => ?_, fun _ _ _ => rfl⟩) ?_ ?_)
  all_goals dsimp only [Lay.comap, Lay.prod, Lay.cell, Lay.junk, Lay.dropped]
  all_goals simp [hβ]

/-- The contents of `o` cells are collected in the first cell. -/
theorem assemble (hQ : Q.Fine) (ho : PolyU Q.par o) (hC : Q.Reg C) :
    LOp Q o (fun _ => 0) (fun i => o i + 1) (fun j => (Lay.cell (A := C j)).pi (o (Q.π j)))
      (fun j => (.cell : Lay (Fin (o (Q.π j)) → C j))) fun _ => 1 := by
  have blank (i : ℕ) : Lay.code (enc ()) i = false := by rcases i with _ | i <;> rfl
  have room := carry (C := fun _ => Unit) (β := fun j => (Lay.cell (A := C j)).pi (o (Q.π j))) hQ ho.toPoly
    fun _ => Nat.mul_one _
  have first := collect (C := fun _ => Unit) (γ := fun _ => .unit) (o := fun _ => 0) hQ ho hC (.const 0) fun _ => rfl
  simp only [zero_add, mul_one] at first
  refine (room.restrict (γ' := fun j => (Lay.cell.prod (Lay.cell.pi (o (Q.π j)))).comap fun x => ((), x))
    (fun _ x => ((), x)) (fun _ _ _ same => congrArg Prod.snd same) (fun j => ⟨?_, fun x k i => ?_, ?_⟩)
    (fun _ => .comap ..) ?_ ?_).relay (first.restrict (fun _ x k => (x k, ()))
      (fun _ _ _ same => funext fun k => congrArg (· k |>.1) same) (fun j => ⟨?_, fun x k i => ?_, ?_⟩)
      (fun j => ⟨?_, fun x k i => ?_, ?_⟩) ?_ ?_)
  all_goals dsimp only [Lay.comap, Lay.prod, Lay.pi, Lay.cell, Lay.unit]
  all_goals simp [add_comm]
  all_goals grind

end LOpX

variable {b : Q.par.ι → ℕ}

/-- Fresh qubits on the trash. -/
theorem LState.alloc (hQ : Q.Fine) (hn : Poly Q.par n) :
    LState Q n (fun _ => 0) (fun _ => 0) (fun j => .raw (n (Q.π j)) (b (Q.π j))) fun _ => Ket.ket 0 := by
  refine .intro hQ (.const _) (.const 5) (.moves hn true) fun j => .skipping ⟨⟨le_rfl, le_rfl,
      Ins.keeps_moves_fwd, by simp [Lay.unit, Lay.raw], .of_forall (by simp [Ins.moves])⟩, fun a => ?_⟩
  rw [Finset.sum_eq_single 0 (fun c _ hc => by simp [hc]) (by simp), Ins.run_moves]
  refine (Eq.trans ?_ (one_smul ℂ _).symm).trans (congrArg (· • _) (Pi.single_eq_same (M := fun _ => ℂ) 0 1).symm)
  exact congrArg Amp.ket (funext fun ⟨⟨z, c⟩, k⟩ => by cases z <;> simp [Lay.seat, Lay.unit, Lay.raw])

/-- Qubits on the trash that the circuit does not touch. -/
theorem LJob.beside {A B C : Q.all.ι → Type} [∀ j, Fintype (B j)] [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)]
    {α : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} {γ : ∀ j, Lay (C j)} {U : ∀ j, Matrix (B j) (A j) ℂ}
    (h : LOpX Q Z H N S e α β U) (hα : ∀ j, (α j).g = 0 ∧ (α j).w ≤ e (Q.π j))
    (hβ : ∀ j, (β j).g = 0 ∧ (β j).w ≤ e (Q.π j)) (hγ : ∀ j, (γ j).w = 0) [∀ j, (γ j).Faithful] :
    LOpX Q Z H N S e (fun j => (α j).prod (γ j)) (fun j => (β j).prod (γ j))
      fun j => U j ⊗ₖ (1 : Matrix (C j) (C j) ℂ) := by
  have agree {A C : Type} {α : Lay A} {γ : Lay C} (hα : α.g = 0) (hγ : γ.w = 0) :
      (α.prod γ).Agree (γ.prod α) Prod.swap :=
    ⟨Nat.add_comm .., fun x k i => by by_cases k < α.w <;> simp [Lay.prod, *],
      fun x k hk => by simp [Lay.prod, hα] at hk ⊢; simp [hk]⟩
  exact ((h.under hγ).reindex (fun _ => .prodComm ..) (fun _ => Prod.swap) (fun j => agree (hβ j).1 (hγ j))
    (fun j => agree (hα j).1 (hγ j)) (fun j => by simp [Lay.prod, hγ, (hβ j).2])
    fun j => by simp [Lay.prod, hγ, (hα j).2]).congr fun j => by ext; exact mul_comm ..

/-- The bits of a register are spread over a cell. -/
theorem LOp.rawCell (hQ : Q.Fine) (hb : PolyU Q.par b) :
    LOp Q (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) (fun j => rawCell (b (Q.π j)))
      fun j => (1 : Matrix (Bits (b (Q.π j))) (Bits (b (Q.π j))) ℂ) := by
  obtain ⟨K, wired, wf, packs⟩ := exists_pack hb (PolyEnum.fin hb).leafCount (S := fun _ => []) .nil
    (.rows 0 (.const 0) (.const 0) (by simp)) (by simp) (δ := ZMod 2) (e := finTwoEquiv) _ leafCount_zmod_le
    (Poly.bitEquiv .self) (Poly.bitEquiv_symm .self)
  have key i (x : BinaryTree) (u : Bits (b i)) :
      (K i).act (.ket (rawTapes x.prefixCode [] (List.ofFn fun k => decide (u k = 1)))) =
      .ket (rawTapes x.prefixCode (enc u).prefixCode []) := by
    simpa [finTwoEquiv, Bool.beq_eq_decide_eq] using! packs i x u
  refine .intro (l := fun i => [.swap (some 0) 1, .gates (K i).adj, .swap (some 0) 2]) hQ (.const _) (.const 6)
    ((Unfolds.swap (some 0)).seq ((Unfolds.gates wired.adj).seq ((Unfolds.swap (some 0)).lift 1 (o := fun _ => 0))))
    fun j => .moved (.still (by simpa [Ins.Inside] using (wf _).adj) le_rfl le_rfl) fun u => ?_
  have spread := Circ.act_on_ket (C := (K (Q.π j)).adj) (B := Unit) (c := fun _ => 1) Wire.loc_injective
    (u := lay (tapes [Q.all.inp j, enc u]))
    (v := fun _ => rawTapes (Q.all.inp j).prefixCode [] (List.ofFn fun k => decide (u k = 1)))
    (by rw [lay_eq_raw, ← key, (wf _).act_adj_act]; simp) (Lay.unit.seat (tapes []) ())
  simp only [← setLoc_eq_extend, setLoc_seat, Finset.univ_unique, Finset.sum_singleton, one_smul] at spread
  rw [(Ins.run_swap_one u).1, Ins.run_gates, spread, Ins.run_swap_ket, Ins.run_nil]
  refine congrArg Amp.ket (funext fun ⟨⟨z, t⟩, k⟩ => ?_)
  clear spread key packs wf wired K hb hQ
  have loc (y) (v : Site → Bool) (t k) : Function.extend Wire.loc y v ((.loc, t), k) = y ⟨t, k⟩ :=
      Wire.loc_injective.extend_apply y v ⟨t, k⟩
  have off (y) (v : Site → Bool) (s : Site) (h : s.1.1 ≠ .loc) : Function.extend Wire.loc y v s = v s :=
    Function.extend_apply' _ _ _ (by rintro ⟨_, rfl⟩; exact h rfl)
  rw [show tapes [Q.all.inp j] = tapes [Q.all.inp j, nil] by tapes_rfl]
  cases z <;> simp only [Function.comp_apply, Prod.map_apply, Ins.cell, Equiv.swap_apply_def, id_eq] <;>
    split_ifs <;> simp_all [Lay.seat, Lay.unit, QL.rawCell, rawTapes, lay_eq_raw]
  · rcases t with _ | _ | _ | t <;> cases k <;> simp_all [prefixCode]
  · split <;> rfl

namespace LStgX

variable {rev : Prop} {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} [∀ j, DecidableEq (C j)] {γ γ' : ∀ j, Lay (C j)}

omit [∀ j, Fintype (B j)]

/-- A move of cells is a classical step on what they hold. -/
theorem mapOn (h : LOpX Q Z H N S e γ γ' fun _ => 1) {f : ∀ j, A j → B j}
    (hα : ∀ j, (α j).w ≤ e (Q.π j) ∧ (α j).g = (γ j).g ∧ (α j).InjOn (P j))
    (hβ : ∀ j, (β j).w ≤ e (Q.π j) ∧ (β j).g = (γ' j).g ∧ (β j).InjOn (P' j))
    (same : ∀ j a, P j a → P' j (f j a) ∧ ∃ b, (α j).Same a (γ j) b ∧ (β j).Same (f j a) (γ' j) b)
    (back : rev → ∀ j b, P' j b → ∃ a, P j a ∧ ∀ a', f j a' = b ↔ a' = a) :
    LStgX Q rev Z H N S e α P β P' fun j => .map (f j) :=
  asMap h hα hβ (fun j a o => (same j a o).imp_right fun ⟨b, s, s'⟩ =>
    ⟨b, b, trivial, s, s', one_apply_eq _, fun _ ne => by_contra fun off => ne (one_apply_ne off)⟩) back

/-- A move of cells. -/
theorem move {P : ∀ j, C j → Prop} (h : LOpX Q Z H N S e γ γ' fun _ => 1) :
    LStgX Q rev Z H N S e γ P γ' P fun _ => .map id :=
  mapOn h (fun j => ⟨h.src_le j, rfl, (h.src_inj j).mono fun _ _ => trivial⟩)
    (fun j => ⟨h.tgt_le j, rfl, (h.tgt_inj j).mono fun _ _ => trivial⟩) (fun _ a ha => ⟨ha, a, .rfl, .rfl⟩)
    fun _ _ b hb => ⟨b, hb, fun _ => .rfl⟩

end LStgX

end QL
