/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Rules
public import QL.Quantum.Staged.LongRules.Basic
public import QL.Quantum.Staged.Long.CStg
import QL.Quantum.Staged.Long.Registers
import QL.Quantum.Stages.Rules.Forms

/-! # Long staged circuits on registers all of whose basis states occur -/

public section

namespace QL

open Crypto QL.BinaryTree Ins Staged

variable [Extra] [so : Sockets]

/-- The register lies after cells with a fixed content. -/
theorem Carries.offset {rev : Prop} {l : List Ins} {e o : ℕ} {S : ℕ∞} {X : Type} {inp : X → BinaryTree}
    {A B K : X → Type} {α : ∀ k, Lay (A k)} {β : ∀ k, Lay (B k)} {γ : ∀ k, Lay (K k)} {P : ∀ k, A k → Prop}
    {P' : ∀ k, B k → Prop} {C : ∀ k, Staged (A k) (B k)} (H : Carries rev l e S inp fun k => ⟨α k, P k, β k, P' k, C k⟩)
    (c : ∀ k, K k) (hγ : ∀ k, (γ k).w = o ∧ (γ k).g = 0) :
    Carries rev (l.map (lift 0 o)) (o + e) S inp fun k =>
      ⟨((γ k).prod (α k)).comap (c k, ·), P k, ((γ k).prod (β k)).comap (c k, ·), P' k, C k⟩ := by
  have only k : (γ k).InjOn (· = c k) := fun a b _ _ => Subtype.ext (a.2.trans b.2.symm)
  have after {D : X → Type} {δ : ∀ k, Lay (D k)} {O : ∀ k, D k → Prop} (inj : ∀ k, (δ k).InjOn (O k)) k :
      (((γ k).prod (δ k)).comap (c k, ·)).InjOn (O k) := fun a b e e' =>
    Subtype.ext (congrArg (·.1.2) ((only k).prod (inj k) ⟨(_, a.1), rfl, a.2⟩ ⟨(_, b.1), rfl, b.2⟩ e e'))
  refine intro (fun k => (hγ k).1 ▸ (H.box k).onto 0 _ (fun _ => (Nat.add_lt_add_left · _))
    (Nat.add_le_add_left (H.box k).src _) (Nat.add_le_add_left (H.box k).tgt _)) (after H.src) (after H.tgt)
    fun φ y₀ hg _ => ?_
  obtain ⟨m, M, moved⟩ := (H.box (φ y₀)).keeps.moved (add_right_injective o) 0 0
  change Op.ops.Enacts _ (trace _ ((γ (φ y₀)).g + (α (φ y₀)).g)) _ _ _ _
  rw [(hγ _).2, moved]
  refine ((H.run φ _ fun y => by simpa [Lay.comap, Lay.prod, hγ] using hg y).frame M
    (fun y => (γ (φ y)).seat (tapes [inp (φ y)]) (c _)) fun _ _ e _ => e).seats ?_ ?_
  all_goals
    intro k a
    simp only [Lay.seated, apply_ite (Option.map _), Option.map_some, Option.map_none, Lay.seat_comap, ← Lay.seat_right,
      hγ]

/-- All basis states occur, and the head on the trash does not go back. -/
abbrev LAll (Q : QCtx) (rev : Prop) (Z : Q.par.ι → Reach) (H N e : Q.par.ι → ℕ) {A B : Q.all.ι → Type}
    (α : ∀ j, Lay (A j))
    (β : ∀ j, Lay (B j)) (C : ∀ j, Staged (A j) (B j)) : Prop :=
  LStgX Q rev Z H N (fun _ => 0) e α ⊤ β ⊤ C

variable {Q : QCtx} {rev : Prop} {Z : Q.par.ι → Reach} {H N e e' o n : Q.par.ι → ℕ} {A B K : Q.all.ι → Type}
  {α : ∀ j, Lay (A j)}
  {β : ∀ j, Lay (B j)} {γ : ∀ j, Lay (K j)} {C : ∀ j, Staged (A j) (B j)}

theorem LStgX.offset {S P P'} (h : LStgX Q rev Z H N S e α P β P' C) (c : ∀ j, K j) (ho : Poly Q.par o)
    (hγ : ∀ j, (γ j).w = o (Q.π j) ∧ (γ j).g = 0) :
    LStgX Q rev Z H N S (fun i => o i + e i) (fun j => ((γ j).prod (α j)).comap (c j, ·)) P
      (fun j => ((γ j).prod (β j)).comap (c j, ·)) P' C :=
  h.shift ho fun _ _ _ carries => Carries.offset carries (fun j => c j.1) fun ⟨j, e⟩ => by subst e; exact hγ j

namespace LAll

theorem src_inj (h : LAll Q rev Z H N e α β C) (j) : (α j).Inj :=
  fun a b e e' => congrArg Subtype.val (LJob.src_inj h j ⟨a, trivial⟩ ⟨b, trivial⟩ e e')

theorem tgt_inj (h : LAll Q rev Z H N e α β C) (j) : (β j).Inj :=
  fun a b e e' => congrArg Subtype.val (LJob.tgt_inj h j ⟨a, trivial⟩ ⟨b, trivial⟩ e e')

theorem first (h : LAll Q rev Z H N e α β C) (inj : ∀ j, (γ j).Inj) (he : Poly Q.par e') (hγ : ∀ j, (γ j).g = 0 ∧
      e (Q.π j) + (γ j).w ≤ e' (Q.π j) ∧ (α j).w = e (Q.π j) ∧ (β j).w = e (Q.π j)) :
    LAll Q rev Z H N e' (fun j => (α j).prod (γ j)) (fun j => (β j).prod (γ j)) fun j => onFst fun _ => C j :=
  (LStgX.first (R := ⊤) h (fun j => (inj j).injOn _) he fun j => ⟨(hγ j).1, (hγ j).2.1, .inl (hγ j).2.2⟩).top
    (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => ⟨trivial, trivial⟩

theorem second (h : LAll Q rev Z H N e α β C) (inj : ∀ j, (γ j).Inj) (ho : Poly Q.par o)
    (hγ : ∀ j, (γ j).w = o (Q.π j) ∧ (γ j).g = 0) :
    LAll Q rev Z H N (fun i => o i + e i) (fun j => (γ j).prod (α j)) (fun j => (γ j).prod (β j))
      fun j => onSnd fun _ => C j :=
  (LStgX.second (R := ⊤) (g := fun _ => 0) h (fun j => (inj j).injOn _) ho hγ).top
    (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => ⟨trivial, trivial⟩

/-- A circuit on each of `n` blocks of `e` cells. -/
theorem each {C : ∀ j, Fin (n (Q.π j)) → Staged (A j) (B j)} (hQ : Q.Fine) (hn : PolyU Q.par n) (he : Poly Q.par e)
    (h : LAll (Q.extPar (fun i => Fin (n i)) fun _ _ => True) rev (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => e p.1) (fun p => α p.1) (fun p => β p.1) fun p => C p.1 p.2.1)
    (hα : ∀ j, (α j).Inj ∧ (α j).g = 0 ∧ ((α j).w = e (Q.π j) ∨ (α j).w = 0))
    (hβ : ∀ j, (β j).Inj ∧ (β j).w = e (Q.π j) ∧ (β j).g = 0) :
    LAll Q rev Z (fun i => n i * H i) (fun i => n i * (N i + 1)) (fun i => n i * e i)
      (fun j => (α j).pi (n (Q.π j))) (fun j => (β j).pi (n (Q.π j))) fun j => .each (n (Q.π j)) (C j) :=
  (LStgX.each (r := fun _ => 0) (g := fun _ => 0) (P := ⊤) (P' := ⊤) hQ hn he (.const 0) h
    (fun j => ⟨(hα j).1.injOn _, (hα j).2.1, (hα j).2.2.imp_left (⟨·, rfl⟩)⟩)
    (fun j => ⟨(hβ j).1.injOn _, (hβ j).2⟩) fun _ => le_rfl).top (fun _ _ _ => trivial) fun _ _ _ => trivial

/-- A classical step, from a circuit for its matrix. -/
theorem ofMap [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] {f : ∀ j, A j → B j}
    (h : LOpX Q Z H N (fun _ => 0) e α β fun j => funMatrix (f j)) :
    LAll Q False Z H N e α β fun j => .map (f j) :=
  have h := h.opened
  LStgX.asMap h (fun j => ⟨h.src_le j, rfl, h.src_inj j⟩) (fun j => ⟨h.tgt_le j, rfl, h.tgt_inj j⟩)
    (fun j a _ => ⟨trivial, a, f j a, trivial, .rfl, .rfl, by simp [funMatrix_apply], by simp [funMatrix_apply]⟩) nofun

/-- The same cells, read as members of a larger type. -/
theorem embed (hQ : Q.Fine) (he : Poly Q.par e) {f : ∀ j, A j → B j} (agree : ∀ j, (α j).Agree (β j) (f j))
    (hα : ∀ j, (α j).w ≤ e (Q.π j) ∧ (α j).Inj) (hβ : ∀ j, (β j).w ≤ e (Q.π j) ∧ (β j).Inj) :
    LAll Q False Z H N e α β fun j => .map (f j) :=
  .recast hQ he (fun j => (agree j).on _) (fun j => ⟨(hα j).1, (hα j).2.injOn _⟩)
    (fun j => ⟨(hβ j).1, (hβ j).2.injOn _⟩)
    (fun _ _ _ => trivial) nofun

/-- A circuit on fresh cells is carried out after a cell into which `c j` is written. -/
theorem behind [∀ j, Enc (K j)] [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)] [∀ j, Enc.Injective (K j)] {c : ∀ j, K j}
    (h : LAll Q False Z H N e α β C) (hK : Q.Reg K) (hc : Poly Q.all c) (hα : ∀ j, (α j).w = 0 ∧ (α j).g = 0) :
    LAll Q False Z H N (fun i => 1 + e i) α (fun j => (Lay.cell.prod (β j)).comap (c j, ·)) C := by
  have later := LStgX.offset (γ := fun _ => .cell) h c (.const 1) fun _ => ⟨rfl, rfl⟩
  have write := (LOpX.small h.fine (QState.ket h.fine.ok hK hc)).src_comp (γ := fun _ => .unit) (f := fun _ x => x)
    (fun _ => ⟨rfl, fun _ k i => by cases k <;> cases i <;> rfl, nofun⟩) fun _ => Nat.zero_le _
  refine later.before ((LStgX.asMap write.opened
    (fun j => ⟨(hα j).1.trans_le zero_le_one, (hα j).2, LJob.src_inj h j⟩)
    (fun j => ⟨(congrArg (1 + ·) (hα j).1).le, (zero_add _).trans (hα j).2, later.src_inj j⟩)
    (fun j a _ => ⟨trivial, (), c j, trivial, ?_, ?_, by simp, by simp +contextual [Pi.single_apply]⟩) nofun).fit
      (p := 0) (fun _ => le_rfl) (fun _ => le_rfl) later.win fun _ => Nat.le_add_right ..)
  · exact ⟨(hα j).2, fun _ _ _ => by simp [Lay.comap, Lay.unit, hα], fun _ _ => by simp [Lay.comap, hα]⟩
  · exact ⟨(zero_add _).trans (hα j).2, fun _ k _ => by cases k <;> simp [Lay.comap, Lay.prod, Lay.cell, hα],
      fun _ _ => by simp [Lay.comap, Lay.prod, Lay.cell, hα]⟩

/-- The circuit is run on fresh cells; the first cell is the outcome, the others are discarded. All of them hold
bits of `v`. -/
theorem born [∀ j, Enc (K j)] [∀ j, Enc.Injective (K j)] [∀ j, Fintype (K j)] [∀ j, DecidableEq (K j)]
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] {W p : Q.par.ι → ℕ} {C : ∀ j, Staged Unit (K j × B j)}
    (h : LAll Q False (fun _ => 0) (fun _ => 0) N (fun i => e i + 1) (fun _ => .unit) (fun j => Lay.cell.prod (β j)) C)
    (hK : Q.Reg K) (he : Poly Q.par e) (hβ : ∀ j, (β j).w = e (Q.π j) ∧ (β j).Inj) (hW : Poly Q.par W)
    (hp : PBd Q.par p) (le : ∀ i, e i + 1 ≤ p i * (W i + 1)) {v : ∀ j, K j × B j → List Bool × ℕ → Bool}
    (first : BitsOf Q.π ⊤ (fun _ x => (enc x.1).bitAt) v) (rest : Lay.Tidy Q.π (fun j => (β j).comap Prod.snd) ⊤ v) :
    CTrial Q (fun i => N i + e i) W fun j => ((Trial.born (C j) Prod.fst).leaving (v j)).keeping := by
  obtain ⟨g, hg⟩ := LStgX.exists_g h (g := fun _ => 0) fun _ => rfl
  have tall j : (β j).g = g (Q.π j) := (Nat.zero_add _).symm.trans (hg j)
  have tidy : Lay.Tidy Q.π (fun j => ((β j).dropped.comap Prod.snd).shed Prod.fst) ⊤ v :=
    (rest.dropped fun j _ _ => tall j).shed (g := g + e) first fun j _ _ => ⟨rfl, congrArg₂ _ (tall j) (hβ j).1⟩
  have : ∀ j, (β j).Faithful := fun j => ⟨(hβ j).2⟩
  have drop : LAll Q False (fun _ => 0) (fun _ => 0) e e β (fun j => (β j).dropped) fun _ => .map id :=
    (LStgX.move (.drop h.fine he fun j => (hβ j).1)).opened
  have inj j : (((β j).dropped).comap Prod.snd |>.mark (Prod.fst : K j × B j → _)).Inj :=
    Lay.inj_cell.prod (hβ j).2.dropped
  have moved : LAll Q False (fun _ => 0) (fun _ => 0) e (fun i => 1 + e i)
      (fun j => Lay.cell.prod (β j)) (fun j => .mark Prod.fst (((β j).dropped).comap Prod.snd)) fun _ => .map id :=
    (drop.second (fun _ => Lay.inj_cell) (.const 1) fun _ => ⟨rfl, rfl⟩).asMap
      (fun j => ⟨(congrArg (1 + ·) (hβ j).1).le, rfl, LJob.tgt_inj h j⟩)
      (fun j => ⟨Nat.le_add_right .., rfl, (inj j).injOn _⟩)
      (fun j a _ => by
        exact ⟨trivial, a, a, trivial, .rfl, .rfl, by simp [Ket.ctl, funMatrix_apply],
          by simp +contextual [Ket.ctl, funMatrix_apply, Prod.ext_iff]⟩) nofun
  have kept j : ((((β j).dropped).comap Prod.snd).shed (Prod.fst : K j × B j → _)).Inj :=
    ((hβ j).2.dropped.prod Lay.inj_junk).comap Prod.swap_injective
  have whole := (LStgX.after
    (h.mono (N' := fun i => N i + e i + 1) (fun _ => le_rfl) (fun _ => by omega) fun _ => le_rfl)
    ((moved.mono (fun _ => le_rfl) (fun _ => by omega) fun _ => le_rfl).widen h.win fun _ => by omega)).cjob hW hp
      (fun _ => zero_le) le
  refine (CTrial.born (c := fun _ => Prod.fst) (O := ⊤) (out := fun _ x => x) (whole.imp fun two h => LStgX.after h
    (LStgX.move (.remark (f := fun _ x => x) h.fine hK .var (fun _ => rfl) h.win (fun _ => two _)
      fun _ => Prod.swap_injective)).opened)
    (fun _ => rfl) (fun j => (kept j).injOn _)
    (hK.mono fun _ _ _ => trivial) .var (first.mono fun _ _ _ => trivial)
    (tidy.mono fun _ _ _ => trivial)).absorb (.const 1) fun _ => by omega

end LAll

end QL
