/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Carrying.Stream
public import QL.Quantum.Stream.Rules.Mark
import QL.Quantum.Stages.Rules.Mat

/-! # Lists of steps that carry out a staged circuit on cells -/

public section

namespace QL

open Function Matrix QL.BinaryTree Ins Staged

section
variable {rev : Prop} {X L : Type} {A B : X → Type} {key : X → L}

/-- A further register `c` lies off the wires `e`. -/
theorem Acts.Enacts.amid {G G' ι κ L₀ : Type} {O : Ops G ι} {O' : Ops G' κ} {m e l} {K : X → Type} {R : ∀ k, K k → Prop}
    {A B : ∀ k, K k → Type} {C : ∀ k c, Staged (A k c) (B k c)} {key₀ : (Σ k, {c // R k c}) → L₀} {s s'}
    (h : O.Enacts rev l key₀ (fun p => C p.1 p.2) s s') (M : O.Moved O' m e) (out : ∀ k, K k → κ → Bool)
    (keys : ∀ p p', key₀ p = key₀ p' → (∀ w ∉ Set.range e, out p.1 p.2 w = out p'.1 p'.2 w) → key p.1 = key p'.1)
    (apart : ∀ k (c c' : {c // R k c}), key₀ ⟨k, c⟩ = key₀ ⟨k, c'⟩ → (∀ w ∉ Set.range e, out k c w = out k c' w) →
      c = c') {t : Seats _ fun k => Σ c, A k c} {t' : Seats _ fun k => Σ c, B k c}
    (ht : ∀ k c a, t k ⟨c.1, a⟩ = (s ⟨k, c⟩ a).map (extend e · (out k c)))
    (ht' : ∀ k c b, t' k ⟨c.1, b⟩ = (s' ⟨k, c⟩ b).map (extend e · (out k c)))
    (off : ∀ k c a, ¬R k c → t k ⟨c, a⟩ = none) (off' : ∀ k c b, ¬R k c → t' k ⟨c, b⟩ = none) :
    O'.Enacts rev (l.map m) key (fun k => .ctl (C k)) t t' :=
  .ctl (key' := fun p => (key₀ p, fun w : {w // w ∉ Set.range e} => out p.1 p.2 w))
    ((h.frame M (fun p => out p.1 p.2) fun _ _ eq same => Prod.ext eq (funext fun w : {w // w ∉ Set.range e} =>
      same w w.2)).seats (fun p a => (ht p.1 p.2 a).symm) fun p b => (ht' p.1 p.2 b).symm)
    (fun _ _ e => keys _ _ (Prod.mk.inj e).1 fun w hw => congrFun (Prod.mk.inj e).2 ⟨w, hw⟩)
    (fun _ _ _ e => apart _ _ _ (Prod.mk.inj e).1 fun w hw => congrFun (Prod.mk.inj e).2 ⟨w, hw⟩) off off'

variable [Extra] {C : ∀ k, Staged (A k) (B k)} {q : List Op} {s : Seats (Site → Bool) A} {s' : Seats (Site → Bool) B}

omit [Extra] in
private theorem mat_id {A : Type} [DecidableEq A] : (Staged.map (id : A → A)).mat = 1 := by
  ext; simp [Staged.map, one_apply]

theorem Compiles.id_seq {Γ lay lay'} (h : Compiles (Op.ops.hardware Γ rev) q (fun k => .map id ⨾ C k) lay lay') :
    Compiles (Op.ops.hardware Γ rev) q C lay lay' := by
  classical
  obtain ⟨_, _, _, rfl, h, h'⟩ := h.of_seq fun _ => rfl
  exact .before (h.of_idle Op.run_adj_adj (fun _ => trivial) fun _ => mat_id) h'

theorem Compiles.seq_id {Γ lay lay'} (h : Compiles (Op.ops.hardware Γ rev) q (fun k => C k ⨾ .map id) lay lay') :
    Compiles (Op.ops.hardware Γ rev) q C lay lay' := by
  classical
  obtain ⟨_, _, _, rfl, h, h'⟩ := h.of_seq fun _ => rfl
  exact .after h (h'.of_idle Op.run_adj_adj (fun _ => trivial) fun _ => mat_id)

/-- A list that takes the seat of `a` to the seat of `f a`. -/
theorem Ins.Keeps.takes [Sockets] {l e g} (hl : Keeps e l g) (plain : observe ∉ l) {f : ∀ k, A k → B k}
    (apart : s.Apart key) (apart' : s'.Apart key)
    (run : ∀ k a, ∀ y ∈ s k a, ∃ z, s' k (f k a) = some z ∧ Ins.run l g (.ket y) = .ket z)
    (back : rev → ∀ k b, (s' k b).isSome → ∃ a, (s k a).isSome ∧ ∀ a', f k a' = b ↔ a' = a) :
    Seats.Moves Op.ops rev (trace l g) key f s s' :=
  ⟨run, plain_trace.2 plain, apart', fun r => ⟨hl.adj_trace ▸ hl.run_adj_run, apart, back r⟩⟩

end

/-! ## Tasks -/

/-- A circuit between registers that lie on cells; `P` and `P'` hold of the basis states that occur. -/
structure CellTask : Type 1 where
  {A B : Type}
  α : Lay A
  P : A → Prop
  β : Lay B
  P' : B → Prop
  C : Staged A B

/-- The cells determine the basis states that occur. -/
@[expose] def Lay.InjOn {A : Type} (α : Lay A) (P : A → Prop) : Prop := (α.comap (Subtype.val (p := P))).Inj

theorem Lay.Inj.injOn {A : Type} {α : Lay A} (h : α.Inj) (P : A → Prop) : α.InjOn P := h.comap Subtype.val_injective

section
variable {X : Type} {A : X → Type} {α : ∀ k, Lay (A k)} {P : ∀ k, A k → Prop} {T T' : X → List BinaryTree}

open Classical in
/-- The seat of a basis state that occurs, the local tapes holding `T`. -/
@[expose] noncomputable def Lay.seated {A : Type} (α : Lay A) (P : A → Prop) (T : List BinaryTree) (a : A) :
    Option (Site → Bool) := if P a then some (α.seat (tapes T) a) else none

variable (α P T) in
@[inherit_doc Lay.seated] noncomputable abbrev Lay.seats : Seats (Site → Bool) A := fun k => (α k).seated (P k) (T k)

theorem Lay.mem_seats {A : Type} {α : Lay A} {P T a y} : α.seated P T a = some y ↔ P a ∧ y = α.seat (tapes T) a := by
  simp [seated, eq_comm]

@[simp] theorem Lay.isSome_seats {A : Type} {α : Lay A} {P T a} : (α.seated P T a).isSome ↔ P a := by
  unfold seated; split <;> simp [*]

/-- The first tape holds the key. -/
theorem Lay.apart {key : X → BinaryTree} (inj : ∀ k, (α k).InjOn (P k)) :
    (seats α P fun k => key k :: T k).Apart key := by
  refine ⟨fun k a k' a' y at₁ at₂ => ?_, fun k a a' y at₁ at₂ => ?_⟩ <;>
    obtain ⟨ha, rfl⟩ := mem_seats.1 at₁ <;> obtain ⟨ha', same⟩ := mem_seats.1 at₂
  · exact code_injective (funext fun i => congrFun same ((.loc, 0), i))
  · exact congrArg Subtype.val ((inj k).seat _ (a₁ := ⟨a, ha⟩) (a₂ := ⟨a', ha'⟩) same)

variable [Extra]

/-- The operations carry out the circuits, the local tapes holding `key k :: T k`. -/
abbrev CellTask.Done (rev : Prop) (q : List Op) (key : X → BinaryTree) (T : X → List BinaryTree) (t : X → CellTask) :
    Prop :=
  Op.ops.Enacts rev q key (fun k => (t k).C) (Lay.seats (fun k => (t k).α) (fun k => (t k).P) fun k => key k :: T k)
    (Lay.seats (fun k => (t k).β) (fun k => (t k).P') fun k => key k :: T k)

variable [so : Sockets]

/-- The registers are moved. -/
theorem Ins.Keeps.moves {rev l e g} (hl : Keeps e l g) (plain : observe ∉ l) {α' : ∀ k, Lay (A k)}
    {key : X → BinaryTree} (inj : ∀ k, (α k).InjOn (P k)) (inj' : ∀ k, (α' k).InjOn (P k))
    (run : ∀ k a, P k a → Ins.run l g (.ket ((α k).seat (tapes (key k :: T k)) a)) =
      .ket ((α' k).seat (tapes (key k :: T' k)) a)) :
    Seats.Moves Op.ops rev (trace l g) key (fun _ => id) (Lay.seats α P fun k => key k :: T k)
      (Lay.seats α' P fun k => key k :: T' k) := by
  refine hl.takes plain (Lay.apart inj) (Lay.apart inj') (fun k a y hy => ?_) fun _ k b hb =>
    ⟨b, by simpa using hb, fun _ => .rfl⟩
  obtain ⟨ha, rfl⟩ := Lay.mem_seats.1 hy
  exact ⟨_, Lay.mem_seats.2 ⟨ha, rfl⟩, run k a ha⟩

end

variable [Extra] [so : Sockets]

/-- With the inputs `inp k`, the steps `l` carry out the circuits inside a window of `e` cells. -/
structure Carries (rev : Prop) (l : List Ins) (e : ℕ) (S : ℕ∞) {X : Type} (inp : X → BinaryTree) (t : X → CellTask) :
    Prop where
  box : ∀ k, LBox l e S (t k).α.w (t k).α.g (t k).β.w (t k).β.g
  src : ∀ k, (t k).α.InjOn (t k).P
  tgt : ∀ k, (t k).β.InjOn (t k).P'
  run : ∀ {Y : Type} (φ : Y → X) (g : ℕ), (∀ y, (t (φ y)).α.g = g) →
    CellTask.Done rev (trace l g) (fun y => inp (φ y)) (fun _ => []) fun y => t (φ y)

namespace Carries

variable {rev : Prop} {l : List Ins} {e e' : ℕ} {S S' : ℕ∞} {X : Type} {inp : X → BinaryTree} {t : X → CellTask}

/-- One of the circuits may be taken as given. -/
theorem intro (box : ∀ k, LBox l e S (t k).α.w (t k).α.g (t k).β.w (t k).β.g) (src : ∀ k, (t k).α.InjOn (t k).P)
    (tgt : ∀ k, (t k).β.InjOn (t k).P') (run : ∀ {Y : Type} (φ : Y → X) (y₀ : Y),
      (∀ y, (t (φ y)).α.g = (t (φ y₀)).α.g) → (∀ y, (t (φ y)).β.g = (t (φ y₀)).β.g) →
      CellTask.Done rev (trace l (t (φ y₀)).α.g) (fun y => inp (φ y)) (fun _ => []) fun y => t (φ y)) :
    Carries rev l e S inp t := by
  refine ⟨box, src, tgt, fun φ g hg X' _ ψ τ inj => (isEmpty_or_nonempty X').elim (fun _ => .of_isEmpty) fun ⟨x⟩ => ?_⟩
  have level y := (hg y).trans (hg (ψ x)).symm
  exact hg (ψ x) ▸ run φ (ψ x) level (fun y => by rw [← (box _).last, level, (box _).last]) X' _ ψ τ inj

theorem opened (H : Carries (so := .none) rev l e S inp t) : Carries rev l e S inp t := by
  obtain ⟨box, src, tgt, run⟩ := H
  exact ⟨fun k => .opened (box k), src, tgt, run⟩

theorem mono (H : Carries rev l e S inp t) (le : S ≤ S') : Carries rev l e S' inp t :=
  { H with box k := (H.box k).mono le }

theorem widen (H : Carries rev l e S inp t) (le : X → e ≤ e') : Carries rev l e' S inp t :=
  { H with box k := (H.box k).widen (le k) }

theorem congr {t' : X → CellTask} (H : Carries rev l e S inp t) (eq : ∀ k, t k = t' k) : Carries rev l e S inp t' :=
  funext eq ▸ H

theorem pull {X' : Type} (H : Carries rev l e S inp t) (φ : X' → X) :
    Carries rev l e S (fun k => inp (φ k)) fun k => t (φ k) :=
  ⟨fun _ => H.box _, fun _ => H.src _, fun _ => H.tgt _, fun ψ => H.run fun k => φ (ψ k)⟩

/-- The steps two tapes further up, their input being on the third tape. -/
theorem up (H : Carries rev l e S inp t) {Y : Type} (φ : Y → X) (y₀ : Y) (hg : ∀ y, (t (φ y)).α.g = (t (φ y₀)).α.g)
    (u v : Y → BinaryTree) : CellTask.Done rev (trace (l.map (lift 2 0)) (t (φ y₀)).α.g) u
      (fun y => [v y, inp (φ y)]) fun y => t (φ y) := by
  obtain ⟨m, M, moved⟩ := (H.box (φ y₀)).keeps.moved (add_right_injective 0) 2 0
  rw [Nat.zero_add] at moved
  refine moved ▸ ((H.run φ _ hg).frame M (fun y => Lay.unit.seat (tapes [u y, v y]) ()) fun y y' _ same => ?_).seats
    ?_ ?_
  · exact Lay.code_injective (funext fun i => same ((.loc, 0), i) (Site.not_mem_range_shift.2 (by simp)))
  all_goals exact fun k a => by simp only [Lay.seated, apply_ite (Option.map _), Option.map_some, Option.map_none,
      Lay.seat_up]

theorem wrap {inp' w : X → BinaryTree} {D : Circ Wire} (H : Carries rev l e S inp' t) (wf : D.WF)
    (hD : ∀ k, D.act (.ket (lay (tapes [inp k]))) = .ket (lay (tapes [inp k, w k, inp' k]))) :
    Carries rev (gates D :: (l.map (lift 2 0) ++ [gates D.adj])) e S inp t := by
  have inner k := Nat.zero_add (t k).α.g ▸ Nat.zero_add (t k).β.g ▸
    (H.box k).onto (f := (0 + ·)) 2 0 (fun _ => by simp) (H.box k).src (H.box k).tgt
  have write {w g} (le : w ≤ e) : LBox [gates D] e S w g w g := .still (by simpa [Inside] using wf.ok) le le
  have erase {w g} (le : w ≤ e) : LBox [gates D.adj] e S w g w g := .still (by simpa [Inside] using wf.adj.ok) le le
  refine intro (fun k => (write (H.box k).src).append ((inner k).append (erase (H.box k).tgt))) H.src H.tgt
    fun φ y₀ hg _ => ?_
  rw [← List.singleton_append, trace_append, trace_append]
  refine (H.up φ y₀ hg _ _).around ((write (H.box (φ y₀)).src).keeps.moves (by simp) (fun _ => H.src _)
    (fun _ => H.src _) fun k a _ => Lay.act_seat (hD _) a) ((erase (H.box (φ y₀)).tgt).keeps.moves (by simp)
      (fun _ => H.tgt _) (fun _ => H.tgt _) fun k a _ => Lay.act_seat ?_ a)
  rw [← hD, wf.act_adj_act]

end Carries

end QL
