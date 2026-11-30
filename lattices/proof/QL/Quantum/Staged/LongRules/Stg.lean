/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Job
public import Mathlib.Data.Nat.Dist
import QL.Quantum.Stream.Rules.Moves
import QL.Quantum.Stages.Rules.Mat
public import QL.Quantum.Staged.Carrying.Carries
public import QL.Quantum.Staged.Carrying.Frames

/-! # Uniform long circuits that carry out staged circuits -/

public section

namespace QL

open Matrix QL.BinaryTree Ins Staged

variable [Extra]

/-- A uniform long circuit carries out `C j`, stage by stage. The registers lie as `α j`, `β j` say; `P j`, `P' j` hold
of the basis states that occur. -/
abbrev LStgX [so : Sockets] (Q : QCtx) (rev : Prop) (Z : Q.par.ι → Reach) (H N : Q.par.ι → ℕ) (S : Q.par.ι → ℕ∞)
    (e : Q.par.ι → ℕ) {A B : Q.all.ι → Type}
    (α : ∀ j, Lay (A j)) (P : ∀ j, A j → Prop) (β : ∀ j, Lay (B j)) (P' : ∀ j, B j → Prop)
    (C : ∀ j, Staged (A j) (B j)) : Prop :=
  LJob rev Q Z H N S e fun j => ⟨α j, P j, β j, P' j, C j⟩

/-- `LStgX` without calls of circuits not yet constructed. -/
abbrev LStg [so : Sockets] (Q : QCtx) (rev : Prop) (N : Q.par.ι → ℕ) (S : Q.par.ι → ℕ∞) (e : Q.par.ι → ℕ)
    {A B : Q.all.ι → Type} (α : ∀ j, Lay (A j)) (P : ∀ j, A j → Prop) (β : ∀ j, Lay (B j)) (P' : ∀ j, B j → Prop)
    (C : ∀ j, Staged (A j) (B j)) : Prop :=
  LStgX Q rev (fun _ => 0) (fun _ => 0) N S e α P β P' C

/-- `a` lies as `b` does, but for blank work cells at the end. -/
abbrev Lay.Same {A B : Type} (α : Lay A) (a : A) (β : Lay B) (b : B) : Prop :=
  (α.comap fun _ : Unit => a).Agree β fun _ => b

omit [Extra] in
theorem Lay.Same.rfl {A : Type} {α : Lay A} {a} : α.Same a α a := Lay.Agree.comap ..

namespace LStgX

variable {Q : QCtx} {rev : Prop} {Z : Q.par.ι → Reach} {H H' N e e' o n g : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞}
  {A B K A₀ B₀ : Q.all.ι → Type} {α α' : ∀ j, Lay (A j)} {β β' : ∀ j, Lay (B j)} {γ : ∀ j, Lay (K j)}
  {α₀ : ∀ j, Lay (A₀ j)} {β₀ β₁ : ∀ j, Lay (B₀ j)} {P P₁ : ∀ j, A j → Prop} {P' P₁' : ∀ j, B j → Prop}
  {R : ∀ j, K j → Prop} {C C₁ : ∀ j, Staged (A j) (B j)}

/-- The inverse circuit. -/
theorem adj (h : LStgX Q True Z H N S e α P β P' C) : LStgX Q True Z H N (fun _ => ⊤) e β P' α P fun j => (C j).adj :=
  h.reverse fun _ _ _ c => Carries.adj c (.inl (ENat.top_mul (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))))

variable [Sockets]

section
variable (h : LStgX Q rev Z H N S e α P β P' C)
include h

private theorem carries (j) : ∃ l s, Carries rev l (e (Q.π j)) s (fun _ : Unit => Q.all.inp j)
    fun _ => ⟨α j, P j, β j, P' j, C j⟩ :=
  have ⟨_, _, _, _, h⟩ := h.prog; ⟨_, _, (h _).pull fun _ => ⟨j, rfl⟩⟩

theorem _root_.QL.LJob.src_le (j) : (α j).w ≤ e (Q.π j) := have ⟨_, _, h⟩ := h.carries j; (h.box ()).src
theorem _root_.QL.LJob.tgt_le (j) : (β j).w ≤ e (Q.π j) := have ⟨_, _, h⟩ := h.carries j; (h.box ()).tgt
theorem _root_.QL.LJob.src_inj (j) : (α j).InjOn (P j) := have ⟨_, _, h⟩ := h.carries j; h.src ()
theorem _root_.QL.LJob.tgt_inj (j) : (β j).InjOn (P' j) := have ⟨_, _, h⟩ := h.carries j; h.tgt ()

theorem congr (eq : ∀ j, C j = C₁ j) : LStgX Q rev Z H N S e α P β P' C₁ := funext eq ▸ h

theorem oneWay {rev' : Prop} (imp : rev' → rev) : LStgX Q rev' Z H N S e α P β P' C :=
  h.imp h.win fun _ _ _ c => Carries.imp c fun _ _ _ _ h => h.forget imp

theorem named (m : ℕ) : LStgX Q rev Z H N S e α P β P' (fun j => .named m (C j)) :=
  h.imp h.win fun _ _ _ c => Carries.imp c fun _ _ _ _ h => .named h

/-- One circuit after the other. -/
theorem seq {E : ∀ j, Staged (B j) (K j)} (h' : LStgX Q rev Z H' N S e β P' γ R E) :
    LStgX Q rev Z (fun i => H i + H' i) N S e α P γ R (fun j => C j ⨾ E j) :=
  h.append h' fun _ _ _ _ => Carries.seq

/-- The registers are moved afterward. -/
theorem after (h' : LStg Q rev N S e β P' β' P₁' (fun _ => .map id)) : LStgX Q rev Z H N S e α P β' P₁' C :=
  h.append (H' := fun _ => 0) h'.slack fun _ _ _ _ => Carries.after

/-- The registers are moved beforehand. -/
theorem before (h' : LStg Q rev N S e α' P₁ α P (fun _ => .map id)) : LStgX Q rev Z H N S e α' P₁ β P' C :=
  LJob.mono (LJob.append (H := fun _ => 0) h'.slack h fun _ _ _ _ => Carries.before) (fun _ => (Nat.zero_add _).le)
    (fun _ => le_rfl) fun _ => le_rfl

theorem reached (j) {a b} (ha : P j a) (ne : (C j).mat b a ≠ 0) : P' j b :=
  have ⟨_, _, h⟩ := h.carries j
  have ⟨_, supp, occ, _⟩ := Carries.act h () ha
  occ b (supp b ne)

theorem exists_ne (j) {a} (ha : P j a) : ∃ b, (C j).mat b a ≠ 0 :=
  have ⟨_, _, h⟩ := h.carries j; Carries.exists_ne h () ha

/-- The number of cells put on the trash depends on the parameters only. -/
theorem exists_g (hα : ∀ j, (α j).g = g (Q.π j)) : ∃ g' : Q.par.ι → ℕ, ∀ j, (β j).g = g' (Q.π j) :=
  have ⟨_, l, _, _, h⟩ := h.prog
  ⟨fun i => last (l i) (g i), fun j => (hα j ▸ ((h _).box ⟨j, rfl⟩).last :).symm⟩

/-- A further register lies to the right. -/
theorem first (inj : ∀ j, (γ j).InjOn (R j)) (he : Poly Q.par e') (hγ : ∀ j, (γ j).g = 0 ∧
      e (Q.π j) + (γ j).w ≤ e' (Q.π j) ∧ ((α j).w = e (Q.π j) ∧ (β j).w = e (Q.π j) ∨ (γ j).w = 0)) :
    LStgX Q rev Z H N S e' (fun j => (α j).prod (γ j)) (fun j x => P j x.1 ∧ R j x.2) (fun j => (β j).prod (γ j))
      (fun j x => P' j x.1 ∧ R j x.2) fun j => onFst fun _ => C j :=
  h.imp he fun _ _ _ c => Carries.first (g₀ := 0) c (fun _ => inj _) fun ⟨j, e⟩ => by subst e; exact hγ j

/-- A further register lies to the right, and below on the trash, where the circuit keeps nothing. -/
theorem aside (inj : ∀ j, (γ j).InjOn (R j)) (he : Poly Q.par e')
    (hγ : ∀ j, (γ j).g = g (Q.π j) ∧ e (Q.π j) + (γ j).w ≤ e' (Q.π j))
    (hα : ∀ j, (α j).w = e (Q.π j) ∧ (α j).g = 0) (hβ : ∀ j, (β j).w = e (Q.π j) ∧ (β j).g = 0) :
    LStgX Q rev Z H N S e' (fun j => (α j).prod (γ j)) (fun j x => P j x.1 ∧ R j x.2) (fun j => (β j).prod (γ j))
      (fun j x => P' j x.1 ∧ R j x.2) fun j => onFst fun _ => C j :=
  h.imp he fun i _ _ c => Carries.first (g₀ := g i) c (fun _ => inj _)
    (fun ⟨j, e⟩ => by subst e; exact ⟨(hγ j).1, (hγ j).2, .inl ⟨(hα j).1, (hβ j).1⟩⟩)
    (.inr fun j => ⟨(hα j).2, (hβ j).2⟩)

/-- A further register lies to the left, and below on the trash. -/
theorem second (inj : ∀ j, (γ j).InjOn (R j)) (ho : Poly Q.par o)
    (hγ : ∀ j, (γ j).w = o (Q.π j) ∧ (γ j).g = g (Q.π j)) :
    LStgX Q rev Z H N S (fun i => o i + e i) (fun j => (γ j).prod (α j))
      (fun j x => R j x.1 ∧ P j x.2) (fun j => (γ j).prod (β j))
      (fun j x => R j x.1 ∧ P' j x.2) fun j => onSnd fun _ => C j :=
  h.shift ho fun i _ _ c => Carries.second (g₀ := g i) c (fun _ => inj _) fun ⟨j, e⟩ => by subst e; exact hγ j

/-- What lies on the trash is not touched. -/
theorem under (inj : ∀ j, (γ j).InjOn (R j)) (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j)) :
    LStgX Q rev Z H N S e (fun j => (γ j).prod (α j)) (fun j x => R j x.1 ∧ P j x.2)
      (fun j => (γ j).prod (β j)) (fun j x => R j x.1 ∧ P' j x.2) fun j => onSnd fun _ => C j :=
  (h.second (o := fun _ => 0) inj (.const 0) hγ).widen h.win fun _ => (Nat.zero_add _).le

/-- A further register lies on the first `o` cells, and below on the trash; it is written as a control. -/
theorem beside (inj : ∀ j, (γ j).InjOn (R j)) (ho : Poly Q.par o) (he : Poly Q.par e') (le : ∀ i, o i + e i ≤ e' i)
    (hγ : ∀ j, (γ j).w = o (Q.π j) ∧ (γ j).g = g (Q.π j)) :
    LStgX Q rev Z H N S e' (fun j => ((γ j).prod (α j)).comap fun x : Σ _ : K j, A j => (x.1, x.2))
      (fun j x => R j x.1 ∧ P j x.2) (fun j => ((γ j).prod (β j)).comap fun x : Σ _ : K j, B j => (x.1, x.2))
      (fun j x => R j x.1 ∧ P' j x.2) fun j => .ctl fun _ => C j :=
  (h.shift ho fun i _ _ c =>
    Carries.beside (g₀ := g i) c (fun _ => inj _) fun ⟨j, e⟩ => by subst e; exact hγ j).widen he le

end

/-- After the circuit only the basis states of nonzero amplitude occur. -/
theorem settled (h : LStgX Q False Z H N S e α P β P' C) (le : ∀ j b, P₁' j b → P' j b)
    (reach : ∀ j a b, P j a → (C j).mat b a ≠ 0 → P₁' j b) :
    LStgX Q False Z H N S e α P β P₁' fun j => .settled (C j) :=
  h.imp h.win fun _ _ _ c => Carries.settled c (fun _ => le _) fun _ => reach _

/-- Without trash at the start, the head on the trash goes back by at most the number of operations. -/
theorem _root_.QL.LJob.close (h : LStg Q rev N S e α P β P' C) (hg : ∀ j, (α j).g = 0) (quiet : ∀ j, (C j).Quiet) :
    LStg Q rev N (fun i => (N i + 1 : ℕ)) e α P β P' C :=
  have ⟨_, _, hq, u, h'⟩ := h.prog
  have muted i := Carries.mute (h' i) fun j => quiet j
  ⟨h.fine, h.win, _, _, hq.add (.const 2), u.mute, fun i => { muted i with
    box j := ((muted i).box j).close (hg j) (by
      have := u.mute.length_le i; norm_cast; exact this.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
      observe_not_mem_mute }⟩

/-! ## Steps -/

/-- A circuit that takes the basis states that occur to basis states is a classical step on what the cells hold. -/
theorem asMap {P₀ : ∀ j, A₀ j → Prop} {P₀' : ∀ j, B₀ j → Prop} {C₀ : ∀ j, Staged (A₀ j) (B₀ j)}
    (h : LStgX Q False Z H N S e α₀ P₀ β₀ P₀' C₀) {f : ∀ j, A j → B j}
    (hα : ∀ j, (α j).w ≤ e (Q.π j) ∧ (α j).g = (α₀ j).g ∧ (α j).InjOn (P j))
    (hβ : ∀ j, (β j).w ≤ e (Q.π j) ∧ (β j).g = (β₀ j).g ∧ (β j).InjOn (P' j))
    (same : ∀ j a, P j a → P' j (f j a) ∧ ∃ a₀ b₀, P₀ j a₀ ∧ (α j).Same a (α₀ j) a₀ ∧ (β j).Same (f j a) (β₀ j) b₀ ∧
      (C₀ j).mat b₀ a₀ = 1 ∧ ∀ b, (C₀ j).mat b a₀ ≠ 0 → b = b₀)
    (back : rev → ∀ j b, P' j b → ∃ a, P j a ∧ ∀ a', f j a' = b ↔ a' = a) :
    LStgX Q rev Z H N S e α P β P' fun j => .map (f j) := by
  refine h.mute h.win fun i _ _ I => ?_
  have src (j : Q.Over i) : (α j).w ≤ e i := (hα j).1.trans_eq (congrArg e j.2)
  have tgt (j : Q.Over i) : (β j).w ≤ e i := (hβ j).1.trans_eq (congrArg e j.2)
  refine Carries.map (fun j => { (hα j).2.1 ▸ (hβ j).2.1 ▸ (I.box j).mute with
      src := src j, tgt := tgt j }) observe_not_mem_mute (fun j => (hα j).2.2) (fun j => (hβ j).2.2)
        (fun _ _ h => (same _ _ h).1) (fun j a ha => ?_)
    fun r _ => back r _
  obtain ⟨-, a₀, b₀, o, s, s', one, only⟩ := same j a ha
  obtain ⟨F, supp, -, run⟩ := Carries.act I j o
  rw [run_mute, show (α j).seat _ a = _ from s.seat_eq _ (), show (β j).seat _ _ = _ from s'.seat_eq _ (),
    (hα j).2.1, run,
    Finset.sum_eq_single_of_mem b₀ (supp _ (one ▸ one_ne_zero)) fun b _ ne => by
    rw [not_not.1 (mt (only b) ne), zero_smul], one, one_smul]

/-- The same cells, read as members of another type. -/
theorem recast {f : ∀ j, A j → B j} (hQ : Q.Fine) (he : Poly Q.par e)
    (agree : ∀ j, (α j).AgreeOn (P j) (β j) (f j)) (hα : ∀ j, (α j).w ≤ e (Q.π j) ∧ (α j).InjOn (P j))
    (hβ : ∀ j, (β j).w ≤ e (Q.π j) ∧ (β j).InjOn (P' j)) (maps : ∀ j a, P j a → P' j (f j a))
    (back : rev → ∀ j b, P' j b → ∃ a, P j a ∧ ∀ a', f j a' = b ↔ a' = a) :
    LStgX Q rev Z H N S e α P β P' (fun j => .map (f j)) := by
  refine LJob.fit (p := 0) (LJob.skip hQ he fun i _ => ?_) (fun _ => le_rfl) (fun _ => zero_le) he
    fun _ => le_rfl
  have src (j : Q.Over i) : (α j).w ≤ e i := (hα j).1.trans_eq (congrArg e j.2)
  have tgt (j : Q.Over i) : (β j).w ≤ e i := (hβ j).1.trans_eq (congrArg e j.2)
  exact Carries.recast (.inr rfl) (fun j => ⟨src j, tgt j⟩) (fun j => agree j) (fun j => (hα j).2) (fun j => (hβ j).2)
    (fun _ => maps _) fun r _ => back r _

/-- Nothing is done. -/
theorem idle (hQ : Q.Fine) (he : Poly Q.par e)
    (hα : ∀ j, (α j).w ≤ e (Q.π j) ∧ (α j).InjOn (P j)) : LStgX Q rev Z H N S e α P α P (fun _ => .map id) :=
  recast hQ he (fun _ => (Lay.Agree.comap ..).on _) hα hα (fun _ _ => id)
    fun _ _ b hb => ⟨b, hb, fun _ => .rfl⟩

/-- The work cell `c` holds a value from the place `s` on. -/
theorem holds {v : ∀ j, A j → BinaryTree} (hQ : Q.Fine) (he : Poly Q.par e) (c : Q.par.ι → ℕ)
    (s : ℕ) (hα : ∀ j, c (Q.π j) < (α j).w ∧ (α j).w ≤ e (Q.π j) ∧ (α j).InjOn (P j))
    (h : ∀ j a, P j a → ∃ t : BinaryTree, t.At s (v j a) ∧ (α j).work a (c (Q.π j)) = Lay.code t) :
    LStgX Q rev Z H N S e α P α P (fun j => .holds (v j)) :=
  (idle hQ he fun j => (hα j).2).imp he fun i l _ rest => List.append_nil l ▸ Carries.before rest
    (.holds (c i) s (fun ⟨j, e⟩ => by subst e; exact (hα j).imp_right And.left) (fun j => (hα j).2.2)
      fun ⟨j, e⟩ => by subst e; exact h j)

/-- The cells hold the bits `v j a` and bits `u j a` that are the same for all `a` that are alike, and nothing else. -/
theorem only {M : Type} {v : ∀ j, A j → List Bool × ℕ → Bool} {alike : ∀ j, A j → A j → Prop}
    {u : ∀ j, A j → M → Bool} (hQ : Q.Fine) (he : Poly Q.par e)
    (hα : ∀ j, (α j).w ≤ e (Q.π j) ∧ (α j).InjOn (P j)) (same : ∀ j a a', alike j a a' → u j a = u j a')
    (h : Lay.Tidy Q.π α P fun j a => Sum.elim (v j a) (u j a)) :
    LStgX Q rev Z H N S e α P α P (fun j => .only (v j) (alike j)) :=
  (idle hQ he hα).imp he fun i l _ stay => List.append_nil l ▸ Carries.before stay
    (.only (fun ⟨j, e⟩ => by subst e; exact (hα j).1) (fun j => (hα j).2) (fun j => same j)
      (h.pull (fun _ => i) fun j a o => ⟨j.1, a, j.2, o, rfl, rfl⟩))

/-- The first two cells hold `c j a`; the second is put on the trash and measured. -/
theorem measured [∀ j, Enc (K j)] {c : ∀ j, A j → K j} (hQ : Q.Fine) (he : Poly Q.par e) (two : ∀ i, 2 ≤ e i)
    (hα : ∀ j, (α j).w = 0 ∧ (α j).InjOn (P j)) : LStg Q False N S e
      (fun j => .front (Lay.cell.prod .cell) (fun a => (c j a, c j a)) (α j)) P
      (fun j => .mark (c j) ((α j).shed (c j))) P fun j => .measured fun a => enc (c j a) :=
  ⟨hQ, he, _, _, .const 5, ((Unfolds.swap _).seq (.swap _)).seq .observe,
    fun i => Carries.measured (two i) (fun j => (hα j).1) fun j => (hα j).2⟩

/-- A short circuit on one cell; it may apply sockets. -/
theorem socket [∀ j, Enc (A j)] [∀ j, Enc (B j)] (hQ : Q.Fine) (h : QStg (al := Sockets.allowed) Q rev P P' C) :
    LStg Q rev (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) P (fun _ => .cell) P' C := by
  obtain ⟨-, src, tgt, built⟩ := h
  obtain ⟨D, hD, wf, run⟩ := built.exists_gates
  exact ⟨hQ, .const 1, _, fun i => [swap (some 0) 1] ++ (single (D i) ++ [swap (some 0) 1]),
    ((PBd.const 2).mul hD.poly.un_length.bd).add (.const 3),
    ((((Unfolds.swap _).single hD).seq (.swap _)).mono (fun _ => le_rfl) (fun _ => le_rfl)
      fun _ => by omega).congr fun _ => List.append_assoc ..,
    fun i => Carries.small (wf i) (fun j => Lay.injOn_cell (src.inj j)) (fun j => Lay.injOn_cell (tgt.inj j))
      (run i)⟩

/-- A short circuit on one cell. -/
theorem small [∀ j, Enc (A j)] [∀ j, Enc (B j)] (hQ : Q.Fine) (h : QStg Q rev P P' C) :
    LStg Q rev (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) P (fun _ => .cell) P' C :=
  socket hQ (h.le fun _ _ => Sockets.of_allows)

/-- The circuit is controlled by a register `T j`, which lies on the trash; its part `c t` in the first cell is a part
of the input. -/
theorem ctlOn [∀ j, Enc (K j)] {T : Q.all.ι → Type} {c : ∀ j, T j → K j} {O : ∀ j, T j → Prop} {δ : ∀ j, Lay (T j)}
    {A B : ∀ j, K j → Type} {α : ∀ j c, Lay (A j c)} {β : ∀ j c, Lay (B j c)}
    {P : ∀ j c, A j c → Prop} {P' : ∀ j c, B j c → Prop} {C : ∀ j c, Staged (A j c) (B j c)} {w w' g₁ g₂ : Q.all.ι → ℕ}
    (hQ : Q.Fine) (hK : Small Q.all K R) (ne : ∀ j, ∃ t, O j t) (ok : ∀ j t, O j t → R j (c j t))
    (hδ : ∀ j, (δ j).w = 0 ∧ (δ j).g = g (Q.π j) ∧ (Lay.mark (c j) (δ j)).InjOn (O j))
    (h : LStgX (Q.ext K R) rev Z H N S e (fun p => α p.1 p.2.1) (fun p => P p.1 p.2.1) (fun p => β p.1 p.2.1)
      (fun p => P' p.1 p.2.1) fun p => C p.1 p.2.1)
    (hα : ∀ j c, R j c → (α j c).w ≤ w j ∧ (α j c).g = g₁ j) (hβ : ∀ j c, R j c → (β j c).w ≤ w' j ∧ (β j c).g = g₂ j)
    (le : ∀ j, w j ≤ e (Q.π j) ∧ w' j ≤ e (Q.π j)) :
    LStgX Q rev Z H N S (fun i => e i + 1)
      (fun j => @Lay.above _ ⟨fun t => enc (c j t)⟩ _ (δ j) (w j) (g₁ j) fun t => α j (c j t))
      (fun j x => O j x.1 ∧ P j _ x.2)
      (fun j => @Lay.above _ ⟨fun t => enc (c j t)⟩ _ (δ j) (w' j) (g₂ j) fun t => β j (c j t))
      (fun j x => O j x.1 ∧ P' j _ x.2) fun j => .ctl fun t => C j (c j t) :=
  h.control hQ hK fun i _ _ _ wf hD I => by
    let (j : Q.Over i) : Enc (T j) := ⟨fun t => enc (c j t)⟩
    refine Carries.ctlOn (inp := fun j => Q.all.inp j.1) (R := fun j : Q.Over i => O j) (g₀ := g i)
      (P := fun j t => P j (c j t)) (P' := fun j t => P' j (c j t)) ?_ (fun _ => ne _) ?_ (fun j => (hδ j).2.2)
      (fun j t o => hα j _ (ok j t o)) (fun j t o => hβ j _ (ok j t o)) ?_ wf fun j t o => hD ⟨⟨j, _, ok _ t o⟩, j.2⟩
    · exact I.pull fun x : Σ j : Q.Over i, {t // O j t} => ⟨⟨x.1, c _ x.2, ok _ _ x.2.2⟩, x.1.2⟩
    · exact fun ⟨j, e⟩ => by subst e; exact (hδ j).imp_right And.left
    · exact fun ⟨j, e⟩ => by subst e; exact le j

/-- P01 Convention A.9, Superposition: a part of the input is the content of the first cell. -/
theorem ctl [∀ j, Enc (K j)] {A B : ∀ j, K j → Type} {α : ∀ j c, Lay (A j c)} {β : ∀ j c, Lay (B j c)}
    {P : ∀ j c, A j c → Prop} {P' : ∀ j c, B j c → Prop} {C : ∀ j c, Staged (A j c) (B j c)} {w w' g g' : Q.all.ι → ℕ}
    (hQ : Q.Fine) (hK : Q.Occ K R) (ne : ∀ j, ∃ c, R j c)
    (h : LStgX (Q.ext K R) rev Z H N S e (fun p => α p.1 p.2.1) (fun p => P p.1 p.2.1) (fun p => β p.1 p.2.1)
      (fun p => P' p.1 p.2.1) fun p => C p.1 p.2.1)
    (hα : ∀ j c, R j c → (α j c).w ≤ w j ∧ (α j c).g = g j) (hβ : ∀ j c, R j c → (β j c).w ≤ w' j ∧ (β j c).g = g' j)
    (le : ∀ j, w j ≤ e (Q.π j) ∧ w' j ≤ e (Q.π j)) :
    LStgX Q rev Z H N S (fun i => e i + 1) (fun j => .sigma (w j) (g j) (α j)) (fun j x => R j x.1 ∧ P j x.1 x.2)
      (fun j => .sigma (w' j) (g' j) (β j)) (fun j x => R j x.1 ∧ P' j x.1 x.2) fun j => .ctl (C j) := by
  simpa only [Lay.above_void] using ctlOn (c := fun _ c => c) (g := fun _ => 0)
    (δ := fun _ => ⟨0, 0, fun _ _ _ => false, fun _ _ _ => false⟩) hQ hK.small ne (fun _ _ => id)
    (fun j => ⟨rfl, rfl, fun a a' e _ => Subtype.ext (hK.inj j _ _ a.2 a'.2 (Lay.code_injective (e 0 one_pos)))⟩) h hα
    hβ le

/-- The value `v j` is computed on a local tape, controls the circuit, and is uncomputed. -/
theorem given [∀ j, Enc (K j)] {v : ∀ j, K j} {C : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Fine) (hv : Poly Q.all v)
    (h : LStgX (Q.ext K fun j k => k = v j) rev Z H N S e (fun p => α p.1) (fun p => P p.1) (fun p => β p.1)
      (fun p => P' p.1) fun p => C p.1 p.2.1) : LStgX Q rev Z H N S e α P β P' fun j => .given (v j) (C j) :=
  h.extended hQ hv fun i _ _ _ wf hD I => Carries.given (I.pull fun j : Q.Over i => ⟨⟨j, v j, rfl⟩, j.2⟩) wf hD

/-- `n` blocks side by side; each fills its window, or starts on no cell and uses the blank cells to its right. -/
theorem each {r : Q.par.ι → ℕ} {C : ∀ j, Fin (n (Q.π j)) → Staged (A j) (B j)} (hQ : Q.Fine) (hn : PolyU Q.par n)
    (ho : Poly Q.par o) (hr : Poly Q.par r)
    (h : LStgX (Q.extPar (fun i => Fin (n i)) fun _ _ => True) rev (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => S p.1) (fun p => e p.1) (fun p => α p.1) (fun p => P p.1) (fun p => β p.1) (fun p => P' p.1)
      fun p => C p.1 p.2.1)
    (hα : ∀ j, (α j).InjOn (P j) ∧ (α j).g = 0 ∧ ((α j).w = o (Q.π j) ∧ e (Q.π j) = o (Q.π j) ∨ (α j).w = 0))
    (hβ : ∀ j, (β j).InjOn (P' j) ∧ (β j).w = o (Q.π j) ∧ (β j).g = g (Q.π j)) (he : ∀ i, e i ≤ o i + r i) :
    LStgX Q rev Z (fun i => n i * H i) (fun i => n i * (N i + 1)) S (fun i => n i * o i + r i)
      (fun j => (α j).pi (n (Q.π j))) (fun j x => ∀ k, P j (x k)) (fun j => (β j).pi (n (Q.π j)))
      (fun j x => ∀ k, P' j (x k)) fun j => .each (n (Q.π j)) (C j) :=
  LJob.stagger (v := fun j k => (⟨α j, P j, β j, P' j, C j k⟩ : CellTask)) hQ hn ho hr h fun i _ _ I =>
    (Carries.each (g := g i) (C := fun (j : Q.Over i) k => C j (k.cast (congrArg n j.2.symm))) I
      (fun ⟨j, e⟩ => by subst e; exact (hα j).2) (fun ⟨j, e⟩ => by subst e; exact (hβ j).2) (he i) (fun j => (hα j).1)
      fun j => (hβ j).1).skip.congr fun ⟨_, e⟩ => by subst e; rfl

section Big

variable {T : ℕ → Type}

/-- The circuits `V l`, `x.1 ≤ l < x.2`, by halves. -/
private noncomputable def halves (V : ∀ l, Staged (T l) (T (l + 1))) (x : ℕ × ℕ) : Staged (T x.1) (T x.2) :=
  if _ : x.1 + 1 < x.2 then halves V (x.1, (x.1 + x.2) / 2) ⨾ halves V ((x.1 + x.2) / 2, x.2)
  else if h : x.1 + 1 = x.2 then h ▸ V x.1 else .step 0
termination_by x.2 - x.1
decreasing_by all_goals omega

omit [Extra] [Sockets] in
private theorem halves_one (V : ∀ l, Staged (T l) (T (l + 1))) (a : ℕ) : halves V (a, a + 1) = V a := by
  rw [halves]; simp

omit [Extra] [Sockets] in
private theorem halves_two (V : ∀ l, Staged (T l) (T (l + 1))) {x : ℕ × ℕ} (h : x.1 + 1 < x.2) :
    halves V x = halves V (x.1, (x.1 + x.2) / 2) ⨾ halves V ((x.1 + x.2) / 2, x.2) := by
  rw [halves, dite_eq_left h]

omit [Sockets] in
private theorem iter_halves {X Γ : Type} {T : X → ℕ → Type} {V : ∀ k l, Staged (T k l) (T k (l + 1))} (d a b : ℕ)
    (hd : b - a ≤ d) (lt : a < b) {l lay lay'}
    (h : Compiles (Op.ops.hardware Γ rev) l (fun k => .iter (V k) a ⨾ halves (V k) (a, b)) lay lay') :
    Compiles (Op.ops.hardware Γ rev) l (fun k => .iter (V k) b) lay lay' := by
  induction d generalizing a b l lay' with
  | zero => omega
  | succ d ih =>
    obtain rfl | two := (Nat.succ_le_of_lt lt).eq_or_lt
    · simpa only [halves_one, Staged.iter] using h
    · simp only [halves_two _ (x := (a, b)) two] at h
      obtain ⟨_, _, _, rfl, first, second⟩ := h.assoc.of_seq fun _ => rfl
      exact ih ((a + b) / 2) _ (by omega) (by omega) ((ih _ _ (by omega) (by omega) first).seq second)

private theorem carries_halves {X : Type} {T : X → ℕ → Type} {τ : ∀ k l, Lay (T k l)} {O : ∀ k l, T k l → Prop}
    {V : ∀ k l, Staged (T k l) (T k (l + 1))} {N : X → ℕ} {n l e S} {inp : X → BinaryTree} (hN : ∀ k, N k = n)
    (pos : 0 < n) (h : Carries rev l e S inp
      fun k => ⟨τ k 0, O k 0, τ k (N k), O k (N k), .iter (V k) 0 ⨾ halves (V k) (0, N k)⟩) :
    Carries rev l e S inp fun k => ⟨τ k 0, O k 0, τ k (N k), O k (N k), .iter (V k) (N k)⟩ := by
  obtain rfl := funext hN
  exact h.imp fun _ _ _ _ => iter_halves n 0 n le_rfl pos

section
omit [Extra] [Sockets]

private theorem halved {a b : ℕ} (h : a + 1 < b) : a < (a + b) / 2 ∧ (a + b) / 2 < b := by omega

/-- The halves are shorter by one binary digit. -/
private theorem size_halves {a b : ℕ} (h : a + 1 < b) :
    ((a + b) / 2 - a - 1).size < (b - a - 1).size ∧ (b - (a + b) / 2 - 1).size < (b - a - 1).size :=
  ⟨Nat.size_lt_of_two_mul_le (by omega) (by omega), Nat.size_lt_of_two_mul_le (by omega) (by omega)⟩

/-- Halving costs at most as many steps as there are rounds. -/
private theorem cost_halves {f : ℕ → ℕ} {a b : ℕ} (h : a < b) (c : ℕ) :
    let s (a b : ℕ) := 2 * ∑ l ∈ Finset.Ico a b, (f l + 1) - 2 + 1
    ((if a + 1 < b then 0 else f a) + 1) * c +
      (if a + 1 < b then s a ((a + b) / 2) * c + s ((a + b) / 2) b * c else 0) ≤ s a b * c := by
  intro s
  have pos {a b} (h : a < b) : f a + 1 ≤ ∑ l ∈ Finset.Ico a b, (f l + 1) :=
    Finset.single_le_sum (f := fun l => f l + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.2 ⟨le_rfl, h⟩)
  split
  · have := Finset.sum_Ico_consecutive (fun l => f l + 1) (show a ≤ (a + b) / 2 by omega) (show _ ≤ b by omega)
    have := pos (show a < (a + b) / 2 by omega)
    have := pos (show (a + b) / 2 < b by omega)
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by simp only [s]; omega)
  · have := pos h
    exact Nat.mul_le_mul_right _ (by simp only [s]; omega)

end

end Big

/-- `n` rounds, the number being given in binary. -/
theorem iterBig {T : Q.all.ι → ℕ → Type} {τ : ∀ j l, Lay (T j l)} {O : ∀ j l, T j l → Prop}
    {V : ∀ j l, Staged (T j l) (T j (l + 1))} {N' : Q.par.ι → ℕ → ℕ} (hQ : Q.Fine) (hn : Poly Q.par n)
    (he : Poly Q.par e) (h₀ : ∀ j, (τ j 0).w ≤ e (Q.π j) ∧ (τ j 0).InjOn (O j 0))
    (hV : LStg (Q.extPar (fun _ => ℕ) fun i l => l < n i) rev (fun p => N' p.1 p.2.1) (fun p => S p.1)
      (fun p => e p.1) (fun p => τ p.1 p.2.1) (fun p => O p.1 p.2.1) (fun p => τ p.1 (p.2.1 + 1))
      (fun p => O p.1 (p.2.1 + 1)) fun p => V p.1 p.2.1) :
    LStg Q rev (fun i => ∑ l ∈ Finset.range (n i), (N' i l + 1)) S e (τ · 0) (O · 0) (fun j => τ j (n (Q.π j)))
      (fun j => O j (n (Q.π j))) fun j => .iter (V j) (n (Q.π j)) := by
  let ok i (x : ℕ × ℕ) := x.1 < x.2 ∧ x.2 ≤ n i
  let rank (_ : Q.par.ι) (x : ℕ × ℕ) := (x.2 - x.1 - 1).size
  let task j (x : ℕ × ℕ) (C : Staged (T j x.1) (T j x.2)) : CellTask := ⟨τ j x.1, O j x.1, τ j x.2, O j x.2, C⟩
  let t j x := task j x (halves (V j) x)
  let cost i (x : ℕ × ℕ) := ∑ l ∈ Finset.Ico x.1 x.2, (N' i l + 1)
  let Γ := Q.hole rev ok rank (fun i _ => S i) (fun i _ => e i) t
  have fine : Γ.Fine := (hQ.extPar _ ok).code ..
  have he' := he.weaken (α := fun _ => ℕ × ℕ) (P := ok)
  have down : Γ.Hom (Q.extPar _ ok) _ _ := .weakenCode ..
  let span (p : Γ.par.ι) : ℕ × ℕ := p.1.1.2.1
  let Long (p : Γ.par.ι) := (span p).1 + 1 < (span p).2
  let inner (p : Γ.all.ι) : (Q.extPar _ ok).all.ι := p.1.1
  have valid (p : Γ.par.ι) : (span p).1 < (span p).2 ∧ (span p).2 ≤ n p.1.1.1 := p.1.1.2.2
  have hx : Poly Γ.par span := Poly.var.le down.par
  have all := LJob.fix (ok := ok) (rank := rank) (S := fun i _ => S i) (e := fun i _ => e i) (t := t)
    (N := fun i x => if x.1 + 1 < x.2 then 0 else N' i x.1) (N' := fun i x => 2 * cost i x - 2)
    (H := fun _ x c => if x.1 + 1 < x.2 then c (x.1, (x.1 + x.2) / 2) + c ((x.1 + x.2) / 2, x.2) else 0) hQ
    (((Small.nat_le hn).prod (.nat_le hn)).mono fun _ _ h => ⟨h.1.le.trans h.2, h.2⟩)
    ((PBd.size Poly.var.snd).of_le fun _ => Nat.size_le_size (by omega))
    (.cases (R := Long) fine (hx.fst.nat_succ.nat_lt hx.snd) (he'.le down.par) ?_ ?_) he' fun i x c h =>
      cost_halves h.1 c
  · have start : LStg Q rev (fun i => ∑ l ∈ Finset.range (n i), (N' i l + 1)) S e _ _ _ _ _ := idle hQ he h₀
    refine .cases (R := fun i => n i = 0) hQ hn.nat_eq_zero he ?_ ?_
    · exact LJob.cast (Q := Q.extPar _ _) (fun p _ => S p.1) (fun p _ => e p.1)
        (fun p l => task p.1 (0, l) (.iter (V p.1) l)) (f := fun _ => 0) (g := fun p => n p.1)
        (fun p => p.2.2.symm) start.weakenPar
    · have fine := hQ.extPar (fun _ => Unit) fun i _ => ¬n i = 0
      have rest := (all.via fine ((QCtx.Hom.weakenPar ..).toExtPar fine.ok ((Poly.const 0).mk hn.weaken) fun p =>
        ⟨Nat.pos_of_ne_zero p.2.2, le_rfl⟩)).absorb (N' :=
          fun p : (Q.extPar _ _).par.ι => ∑ l ∈ Finset.range (n p.1), (N' p.1 l + 1))
        (.const 2) fun p => by simp only [cost, Finset.range_eq_Ico]; omega
      exact (seq (Q := Q.extPar _ _) start.weakenPar rest).imp he.weaken fun i _ _ c =>
          carries_halves (fun j => congrArg (n ·.1) j.2) (Nat.pos_of_ne_zero i.2.2) c
  · have fine := fine.extPar (fun _ => Unit) fun p _ => Long p
    have up := QCtx.Hom.weakenPar Γ (fun _ => Unit) fun p _ => Long p
    have mid := ((hx.fst.nat_add hx.snd).nat_div (.const 2)).le up.par
    have ψ := (up.trans (down.trans (.weakenPar ..))).all
    refine ((LJob.append (Q := Γ.extPar _ _) (t := fun p => task (inner p.1).1 (inner p.1).2.1 (_ ⨾ _))
      (LJob.hole he' fine up ψ (fun _ => rfl) ((hx.fst.le up.par).mk mid) (fun p => ?_) hQ)
      (LJob.hole he' fine up ψ (fun _ => rfl) (mid.mk (hx.snd.le up.par)) (fun p => ?_) hQ)
        fun _ _ _ _ => Carries.seq).mono
      (fun p => (ite_eq_left p.2.2).ge) (fun _ => Nat.zero_le _) fun _ => le_rfl).retask fun p =>
        congrArg (task _ _) (halves_two _ p.2.2).symm
    · exact ⟨⟨(halved p.2.2).1, (halved p.2.2).2.le.trans (valid p.1).2⟩, (size_halves p.2.2).1⟩
    · exact ⟨⟨(halved p.2.2).2, (valid p.1).2⟩, (size_halves p.2.2).2⟩
  · have fine := fine.extPar (fun _ => Unit) fun p _ => ¬Long p
    have up := (QCtx.Hom.weakenPar Γ (fun _ => Unit) fun p _ => ¬Long p).trans down
    have one := hV.via fine ((up.trans (.weakenPar ..)).toExtPar fine.ok (P := fun i l => l < n i)
      (Poly.var.fst.le up.par) fun p => (valid p.1).1.trans_le (valid p.1).2)
    let i (p : Γ.par.ι) : Q.par.ι := p.1.1.1
    exact LJob.cast (Q := Γ.extPar _ _) (fun p _ => S (i p.1)) (fun p _ => e (i p.1)) (fun p => t (inner p.1).1)
      (f := fun p => ((span p.1).1, (span p.1).1 + 1)) (g := fun p => span p.1)
      (fun p => Prod.ext rfl (le_antisymm (valid p.1).1 (Nat.le_of_not_lt p.2.2)))
      ((one.retask fun _ => congrArg (task _ (_, _)) (halves_one ..).symm).slack.mono (fun _ => le_rfl)
        (fun p => (ite_eq_right p.2.2).ge) fun _ => le_rfl)

end LStgX

end QL
