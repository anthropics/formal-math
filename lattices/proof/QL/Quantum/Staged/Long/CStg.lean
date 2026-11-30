/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Stg
public import QL.Quantum.Stages.Trial

/-! # Staged circuits of a given size and space, up to a polynomial factor; circuits that measure -/

public section

namespace QL

open QL.BinaryTree Ins Staged

variable [Extra] [so : Sockets]

section Job

/-- A uniform circuit of size at most `(N + 1) poly` and space at most `(W + 1) poly` does the tasks `t j`; the head
starts and ends on the first cell of the window. -/
@[expose] def CJob (rev : Prop) (Q : QCtx) (N W : Q.par.ι → ℕ) (t : Q.all.ι → CellTask) : Prop :=
  Poly Q.par W ∧ ∃ p, PolyU Q.par p ∧ LJob rev Q (fun _ => 0) (fun _ => 0) N (fun i => ((p i + 2) * (W i + 1) : ℕ))
    (fun i => (p i + 2) * (W i + 1)) t

variable {rev : Prop} {Q Q' : QCtx} {N N' W W' e p q : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞} {t t' : Q.all.ι → CellTask}

private theorem LJob.wider (h : LJob rev Q (fun _ => 0) (fun _ => 0) N S e t) (hW : Poly Q.par W)
    (hp : PolyU Q.par p)
    (hS : ∀ i, S i ≤ ((p i + 2) * (W i + 1) : ℕ)) (he : ∀ i, e i ≤ (p i + 2) * (W i + 1)) :
    LJob rev Q (fun _ => 0) (fun _ => 0) N (fun i => ((p i + 2) * (W i + 1) : ℕ)) (fun i => (p i + 2) * (W i + 1)) t :=
  (h.mono (fun _ => le_rfl) (fun _ => le_rfl) hS).widen (by poly) he

/-- The way back on the trash and the window are at most `(W + 1) poly`. -/
theorem LJob.cjob (h : LJob rev Q (fun _ => 0) (fun _ => 0) N S e t) (hW : Poly Q.par W) (hp : PBd Q.par p)
    (hS : ∀ i, S i ≤ (p i * (W i + 1) : ℕ)) (he : ∀ i, e i ≤ p i * (W i + 1)) : CJob rev Q N W t := by
  obtain ⟨q, hq, le_unary⟩ := h.fine.ok.unary _ hp
  have window i : p i * (W i + 1) ≤ (q i + 2) * (W i + 1) := Nat.mul_le_mul_right _ (le_add_right (le_unary i))
  exact ⟨hW, q, hq, h.wider hW hq (fun i => (hS i).trans (Nat.cast_le.2 (window i))) fun i => (he i).trans (window i)⟩

namespace CJob

theorem fine (h : CJob rev Q N W t) : Q.Fine := have ⟨_, _, _, h⟩ := h; h.fine

theorem congr (h : CJob rev Q N W t) (eq : ∀ j, t j = t' j) : CJob rev Q N W t' := funext eq ▸ h

/-- A rule that holds for every window of at least two cells. -/
theorem imp (h : CJob rev Q N W t) (f : ∀ {S e}, (∀ i, 2 ≤ e i) → LJob rev Q (fun _ => 0) (fun _ => 0) N S e t →
    LJob rev Q (fun _ => 0) (fun _ => 0) N' S e t') : CJob rev Q N' W t' :=
  have ⟨hW, p, hp, h⟩ := h; ⟨hW, p, hp, f (fun _ => by nlinarith) h⟩

/-- Polynomial factors of the size are not counted. -/
theorem absorb (h : CJob rev Q N W t) (hp : PBd Q.par p) (hN : ∀ i, N i ≤ p i * (N' i + 1)) : CJob rev Q N' W t :=
  h.imp fun _ h => h.absorb hp hN

/-- Polynomial factors of the space are not counted. -/
theorem absorbSpace (h : CJob rev Q N W t) (hW' : Poly Q.par W') (hp : PBd Q.par p)
    (hW : ∀ i, W i ≤ p i * (W' i + 1)) : CJob rev Q N W' t := by
  obtain ⟨-, q, hq, h⟩ := h
  have window i : (q i + 2) * (W i + 1) ≤ (q i + 2) * (p i + 1) * (W' i + 1) := by
    have := hW i
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by rw [add_mul]; omega)
  exact h.cjob hW' (by poly) (fun i => Nat.cast_le.2 (window i)) window

theorem mono (h : CJob rev Q N W t) (hN : ∀ i, N i ≤ N' i) (hW' : Poly Q.par W') (hW : ∀ i, W i ≤ W' i) :
    CJob rev Q N' W' t :=
  (h.absorb (.const 1) fun i => (hN i).trans (by omega)).absorbSpace hW' (.const 1) fun i => (hW i).trans (by omega)

theorem via {N W : Q'.par.ι → ℕ} {t : Q'.all.ι → CellTask} (h : CJob rev Q' N W t) (hQ : Q.Fine) {φ₀ φ}
    (hφ : Q.Hom Q' φ₀ φ) : CJob rev Q (fun i => N (φ₀ i)) (fun i => W (φ₀ i)) fun j => t (φ j) :=
  have ⟨hW, _, hp, h⟩ := h; ⟨hW.le hφ.par, _, hp.le hφ.par, h.via hQ hφ⟩

theorem widen (hW : Poly Q.par W) (hq : PolyU Q.par q) (le : ∀ i, p i ≤ q i)
    (h : LJob rev Q (fun _ => 0) (fun _ => 0) N (fun i => ((p i + 2) * (W i + 1) : ℕ))
      (fun i => (p i + 2) * (W i + 1)) t) :
    LJob rev Q (fun _ => 0) (fun _ => 0) N (fun i => ((q i + 2) * (W i + 1) : ℕ)) (fun i => (q i + 2) * (W i + 1)) t :=
  have le i := Nat.mul_le_mul_right (W i + 1) (Nat.add_le_add_right (le i) 2)
  h.wider hW hq (fun i => Nat.cast_le.2 (le i)) le

/-- A rule with two premises. -/
theorem both {t'' : Q.all.ι → CellTask} (h : CJob rev Q N W t) (h' : CJob rev Q N W t')
    (f : ∀ {S e}, LJob rev Q (fun _ => 0) (fun _ => 0) N S e t → LJob rev Q (fun _ => 0) (fun _ => 0) N S e t' →
      LJob rev Q (fun _ => 0) (fun _ => 0) N S e t'') : CJob rev Q N W t'' :=
  have ⟨hW, _, hp, h⟩ := h; have ⟨_, _, hq, h'⟩ := h'
  ⟨hW, _, hp.un_add hq, f (widen hW (hp.un_add hq) (fun _ => Nat.le_add_right ..) h)
    (widen hW (hp.un_add hq) (fun _ => Nat.le_add_left ..) h')⟩

/-- The polynomial does not depend on a further small parameter. -/
theorem unpar {X : Q.par.ι → Type} [∀ i, Enc (X i)] {P : ∀ i, X i → Prop} (hQ : Q.Fine) (hX : Small Q.par X P)
    {N : (Q.extPar X P).par.ι → ℕ} {t : (Q.extPar X P).all.ι → CellTask}
    (h : CJob rev (Q.extPar X P) N (fun x => W x.1) t) (hp : PolyU Q.par p) :
    ∃ q, PolyU Q.par q ∧ (∀ i, p i ≤ q i) ∧ LJob rev (Q.extPar X P) (fun _ => 0) (fun _ => 0) N
      (fun x => ((q x.1 + 2) * (W x.1 + 1) : ℕ)) (fun x => (q x.1 + 2) * (W x.1 + 1)) t := by
  obtain ⟨hW, r, hr, h⟩ := h
  obtain ⟨m, hm, uniform⟩ := hr.bd.of_ext hX
  obtain ⟨q, hq, le_unary⟩ := hQ.ok.unary _ hm
  exact ⟨_, hp.un_add hq, fun _ => Nat.le_add_right .., widen hW (hp.un_add hq).weaken
    (fun x => le_add_left ((uniform x.1 x.2.1 x.2.2).trans (le_unary _))) h⟩

/-- A case distinction on the parameters: only one of the circuits is constructed. -/
theorem cases {R : Q.par.ι → Prop} (hQ : Q.Fine) (hR : Poly Q.par R) (hW : Poly Q.par W)
    (h : CJob rev (Q.extPar (fun _ => Unit) fun i _ => R i) (fun p => N p.1) (fun p => W p.1) fun p => t p.1)
    (h' : CJob rev (Q.extPar (fun _ => Unit) fun i _ => ¬R i) (fun p => N p.1) (fun p => W p.1) fun p => t p.1) :
    CJob rev Q N W t := by
  have unit {P} : Small Q.par (fun _ => Unit) P := ⟨_, .const (leafCount ()), fun _ _ _ => le_rfl⟩
  obtain ⟨p, hp, -, h⟩ := h.unpar hQ unit (.const (UnaryNumber.mk 0))
  obtain ⟨q, hq, le, h'⟩ := h'.unpar hQ unit hp
  exact ⟨hW, q, hq, .cases hQ hR (by poly) (widen hW.weaken hq.weaken (fun x => le x.1) h) h'⟩

end CJob

end Job

/-- A uniform circuit of size at most `(N + 1) poly` and space at most `(W + 1) poly` carries out `C j`. -/
abbrev CStg (Q : QCtx) (rev : Prop) (N W : Q.par.ι → ℕ) {A B : Q.all.ι → Type} (α : ∀ j, Lay (A j))
    (P : ∀ j, A j → Prop) (β : ∀ j, Lay (B j)) (P' : ∀ j, B j → Prop) (C : ∀ j, Staged (A j) (B j)) : Prop :=
  CJob rev Q N W fun j => ⟨α j, P j, β j, P' j, C j⟩

namespace CStg

variable {Q : QCtx} {rev : Prop} {N W n : Q.par.ι → ℕ} {A B K : Q.all.ι → Type} {α : ∀ j, Lay (A j)}
  {β : ∀ j, Lay (B j)} {γ : ∀ j, Lay (K j)} {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} {R : ∀ j, K j → Prop}
  {C : ∀ j, Staged (A j) (B j)}

/-- CONSISTENCY of `CStg` (P01 Proposition 32.15, Corollary 36.5, Lemma 37.15): it excludes no long circuit (`LStg`)
without measurements that starts with an empty trash; if only the size is known, some bound for the space is computed
from the parameters. -/
theorem _root_.QL.LStgX.exists_cstg {S e} (h : LStg Q rev N S e α P β P' C) (hg : ∀ j, (α j).g = 0)
    (quiet : ∀ j, (C j).Quiet) : ∃ W, CStg Q rev N W α P β P' C := by
  obtain ⟨m, l, hm, unf, I⟩ := h.prog
  obtain ⟨W, hW, short⟩ := unf.mute.exists_length_le h.fine.ok.unary
  have muted i := Carries.mute (I i) fun j => quiet j
  have closed : LStg Q rev N (fun i => W i) e α P β P' C :=
    ⟨h.fine, h.win, _, _, hm.add (.const 2), unf.mute, fun i => { muted i with
      box j := ((muted i).box j).close (hg j)
        (mod_cast (short _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) observe_not_mem_mute }⟩
  exact ⟨_, closed.cjob (hW.nat_add h.win) (.const 1) (fun i => Nat.cast_le.2 (by omega)) fun i => by omega⟩

/-- The height of the trash depends on the parameters only. -/
theorem exists_g {C : ∀ j, Staged Unit (B j)} (h : CStg Q rev N W (fun _ => .unit) ⊤ β P' C) :
    ∃ g : Q.par.ι → ℕ, ∀ j, (β j).g = g (Q.π j) :=
  have ⟨_, _, _, h⟩ := h; LStgX.exists_g h (g := fun _ => 0) fun _ => rfl

theorem seq {E : ∀ j, Staged (B j) (K j)} (h : CStg Q rev N W α P β P' C) (h' : CStg Q rev N W β P' γ R E) :
    CStg Q rev N W α P γ R fun j => C j ⨾ E j := h.both h' fun h h' => LStgX.seq h h'

/-- `n` rounds of the sizes `N' i l`, the number being given in binary. -/
theorem iterBig {T : Q.all.ι → ℕ → Type} {τ : ∀ j l, Lay (T j l)} {O : ∀ j l, T j l → Prop}
    {V : ∀ j l, Staged (T j l) (T j (l + 1))} {N' : Q.par.ι → ℕ → ℕ} {C : ∀ j, Staged (A j) (T j 0)} (hn : Poly Q.par n)
    (h₀ : CStg Q rev N W α P (τ · 0) (O · 0) C)
    (hV : CStg (Q.extPar (fun _ => ℕ) fun i l => l < n i) rev (fun p => N' p.1 p.2.1) (fun p => W p.1)
      (fun p => τ p.1 p.2.1) (fun p => O p.1 p.2.1) (fun p => τ p.1 (p.2.1 + 1)) (fun p => O p.1 (p.2.1 + 1))
      fun p => V p.1 p.2.1) :
    CStg Q rev (fun i => N i + ∑ l ∈ Finset.range (n i), (N' i l + 1)) W α P (fun j => τ j (n (Q.π j)))
      (fun j => O j (n (Q.π j))) fun j => C j ⨾ .iter (V j) (n (Q.π j)) := by
  obtain ⟨hW, p, hp, first⟩ := h₀
  obtain ⟨q, hq, le, hV⟩ := hV.unpar first.fine ((Small.nat_le hn).mono fun _ _ => le_of_lt) hp
  have first := CJob.widen hW hq le first
  exact ⟨hW, q, hq, LStgX.seq (first.mono (fun _ => le_rfl) (fun _ => Nat.le_add_right ..) fun _ => le_rfl)
    ((LStgX.iterBig first.fine hn first.win
      (fun j => ⟨LJob.tgt_le first j, LJob.tgt_inj first j⟩) hV).mono
      (fun _ => le_rfl) (fun _ => Nat.le_add_left ..) fun _ => le_rfl)⟩

end CStg

/-- The bits `f` are bits of what `R` keeps. -/
abbrev QCtx.Kept (Q : QCtx) {Y : Q.all.ι → Type} (R : ∀ j, Trial (Y j)) {K : Type} (f : ∀ j, (R j).T → K → Bool) :
    Prop := BitsOf Q.π (fun j => ((R j).amp · ≠ 0)) f fun j => (R j).kept

/-- A uniform circuit of size at most `(N + 1) poly` and space at most `(W + 1) poly` carries out `R j`; the output lies
in the first cell, and all other qubits on the trash; they hold nothing but what `R j` keeps. -/
@[expose]
def CTrial (Q : QCtx) (N W : Q.par.ι → ℕ) {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] (R : ∀ j, Trial (Y j)) : Prop :=
  Small Q.all Y (fun j => (R j).Occurs) ∧ Q.Kept R (fun j t => (enc ((R j).out t)).bitAt) ∧ ∃ γ : ∀ j, Lay (R j).T,
    (∀ j, (γ j).w = 0 ∧ (γ j).InjOn ((R j).amp · ≠ 0)) ∧ Q.Kept R (fun j => (γ j).bits) ∧
      CStg Q False N W (fun _ => .unit) ⊤ (fun j => .mark (R j).out (γ j)) (fun j => ((R j).amp · ≠ 0))
        fun j => (R j).circuit

end QL
