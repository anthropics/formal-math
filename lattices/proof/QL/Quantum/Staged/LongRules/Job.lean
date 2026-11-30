/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Stream.Rules.Moves
public import QL.Quantum.Staged.Carrying.Long
public import QL.Text.Alg.Cost.Rounds

/-! # Uniform long circuits; a program as a further parameter -/

public section

namespace QL

open QL.BinaryTree

variable {Q Q' : QCtx} {T : Type} [Enc T]

/-- A program `k` is a further parameter; `g` is not given to the circuit, and `P` is known. -/
@[expose, reducible] def QCtx.code (Q : QCtx) (G : Type) (P : Q.par.ι → BinaryTree → G → Prop) : QCtx where
  par := (Q.par.ext (fun _ => BinaryTree) fun _ _ => True).pull
    (κ := {p : Q.par.ι × BinaryTree × G // P p.1 p.2.1 p.2.2})
    (fun p => ⟨p.1.1, p.1.2.1, trivial⟩) fun p => Q.par.inp p.1.1 ⫶ p.1.2.1
  all := (Q.all.ext (fun _ => BinaryTree) fun _ _ => True).pull
    (κ := {p : Q.all.ι × BinaryTree × G // P (Q.π p.1) p.2.1 p.2.2})
    (fun p => ⟨p.1.1, p.1.2.1, trivial⟩) fun p => Q.all.inp p.1.1 ⫶ p.1.2.1
  π p := ⟨(Q.π p.1.1, p.1.2), p.2⟩

section
variable (Q) (G : Type) (P : Q.par.ι → BinaryTree → G → Prop)

private theorem QCtx.code_par :
    (Q.code G P).par.Le (Q.par.ext (fun _ => BinaryTree) fun _ _ => True) fun p => ⟨p.1.1, p.1.2.1, trivial⟩ :=
  Ctx.Le.refl.pull .inp

private theorem QCtx.code_all :
    (Q.code G P).all.Le (Q.all.ext (fun _ => BinaryTree) fun _ _ => True) fun p => ⟨p.1.1, p.1.2.1, trivial⟩ :=
  Ctx.Le.refl.pull .inp

/-- The program is not read. -/
theorem QCtx.Hom.weakenCode : (Q.code G P).Hom Q (fun p => p.1.1) fun p => p.1.1 :=
  ⟨fun _ => rfl, (Q.code_par G P).trans Ctx.Le.refl.ext, (Q.code_all G P).trans Ctx.Le.refl.ext⟩

end

theorem QCtx.Fine.code (h : Q.Fine) (G : Type) (P : Q.par.ι → BinaryTree → G → Prop) : (Q.code G P).Fine :=
  have E := h.extPar (fun _ => BinaryTree) fun _ _ => True
  have down := E.ok.down.pull (π := fun p : (Q.code G P).all.ι =>
    (⟨p.1.1, p.1.2.1, trivial⟩ : (Q.extPar (fun _ => BinaryTree) fun _ _ => True).all.ι))
    (inp := (Q.code G P).all.inp) .inp
  have up := (Q.code_all G P).trans E.ok.up
  ⟨⟨fun _ hn =>
      have ⟨_, hm, le⟩ := hn.of_pull
      have ⟨_, hm, le'⟩ := E.ok.unary _ hm
      ⟨_, hm.le (Q.code_par G P), fun p => (le p).trans (le' _)⟩,
    ⟨down.1, down.2⟩, E.ok.inp.le (Q.code_all G P), ⟨up.1, up.2⟩,
    have ⟨_, hl, lt⟩ := E.ok.lg; ⟨_, hl.le (Q.code_par G P), fun _ => lt _⟩⟩, E.short.le (Q.code_par G P)⟩

theorem QCtx.Hom.trans {Q'' : QCtx} {φ₀ φ ρ₀ ρ} (h : Q''.Hom Q' ρ₀ ρ) (h' : Q'.Hom Q φ₀ φ) :
    Q''.Hom Q (fun i => φ₀ (ρ₀ i)) fun j => φ (ρ j) :=
  ⟨fun j => (h'.comm _).trans (congrArg φ₀ (h.comm j)), h.par.trans h'.par, h.all.trans h'.all⟩

/-- A further parameter is computed. -/
theorem QCtx.Hom.toExtPar {φ₀ φ} (h : Q'.Hom Q φ₀ φ) (hQ : Q'.Ok) {P : Q.par.ι → T → Prop} {a : Q'.par.ι → T}
    (ha : Poly Q'.par a) (hP : ∀ i, P (φ₀ i) (a i)) : Q'.Hom (Q.extPar (fun _ => T) P) (fun i => ⟨φ₀ i, a i, hP i⟩)
      fun j => ⟨φ j, a (Q'.π j), show P (Q.π (φ j)) _ from h.comm j ▸ hP _⟩ :=
  have e {i i' x} (h : P i x) (h' : P i' x) (e : i = i') :
      (⟨i, x, h⟩ : (Q.extPar (fun _ => T) P).par.ι) = ⟨i', x, h'⟩ := by subst e; rfl
  ⟨fun j => e _ _ (h.comm j), h.par.cut ha hP, h.all.cut (hQ.poly ha) _⟩

/-- The program is computed. -/
theorem QCtx.Hom.toCode {φ₀ φ} (h : Q'.Hom Q φ₀ φ) (hQ : Q'.Ok) {G : Type} {P : Q.par.ι → BinaryTree → G → Prop}
    {k : Q'.par.ι → BinaryTree} (hk : Poly Q'.par k) (g : Q'.par.ι → G) (hP : ∀ i, P (φ₀ i) (k i) (g i)) :
    Q'.Hom (Q.code G P) (fun i => ⟨(φ₀ i, k i, g i), hP i⟩) fun j => ⟨(φ j, k (Q'.π j), g (Q'.π j)), h.comm j ▸ hP _⟩ :=
  have par := h.par.cut (α := fun _ => BinaryTree) (P := fun _ _ => True) (x := k) hk fun _ => trivial
  have all := h.all.cut (α := fun _ => BinaryTree) (P := fun _ _ => True) (x := fun j => k (Q'.π j))
    (hQ.poly hk) fun _ => trivial
  ⟨fun j => Subtype.ext (Prod.ext (h.comm j) rfl), ⟨par.1, par.2⟩, ⟨all.1, all.2⟩⟩

/-- The program is read off the parameters. -/
theorem QCtx.Hom.code {G : Type} {P : Q.par.ι → BinaryTree → G → Prop} {φ₀ φ} (h : Q'.Hom (Q.code G P) φ₀ φ) :
    Poly Q'.par fun i => (φ₀ i).1.2.1 := Poly.var.le (h.par.trans (QCtx.code_par ..))

/-! ## Uniform long circuits: sizes, inputs, cases, recursion -/

open Matrix Ins

variable [Extra] [so : Sockets]

omit [Extra] [Sockets] in
/-- The number of steps is at most exponential, and a bound for it is computed. -/
theorem Unfolds.exists_length_le {Γ : Ctx} {N q : Γ.ι → ℕ} {l : Γ.ι → List Ins}
    (h : Unfolds Γ (fun _ => 0) (fun _ => 0) N q l) (un : Γ.Unary) : ∃ W, Poly Γ W ∧ ∀ i, (l i).length ≤ W i := by
  obtain ⟨P, m, hP, hm, within⟩ := h.elim
  obtain ⟨z, hz, le⟩ := un _ ((hm.size.max hm.depth).max hP.leafCount)
  refine ⟨_, hz.un_succ.toPoly.nat_pow hz.un_succ, fun i => ?_⟩
  have := le i
  calc _ ≤ leafCount (P i) * (z i + 1) ^ z i :=
        ((within i).mono le_rfl (by omega) le_rfl (by omega) le_rfl le_rfl le_rfl).length_le_pow
    _ ≤ (z i + 1) * (z i + 1) ^ z i := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_succ' ..).symm

/-- The inputs that belong to the parameter `i`. -/
abbrev QCtx.Over (Q : QCtx) (i : Q.par.ι) : Type := {j // Q.π j = i}

/-- The list does the tasks `t j` for the inputs with the parameter `i`. -/
abbrev Carries.At (rev : Prop) (Q : QCtx) (i : Q.par.ι) (l : List Ins) (e : ℕ) (S : ℕ∞) (t : Q.all.ι → CellTask) :
    Prop := Carries rev l e S (fun j : Q.Over i => Q.all.inp j) fun j => t j

/-- A uniform circuit of size `N poly` does the tasks `t j` in a window of `e` cells, the head on the trash going back
by at most `S poly`; if `rev` holds, the inverse steps carry out the inverse circuit. The circuit may call circuits
not yet constructed: these take `H` steps and have the bounds `Z`. -/
structure LJob (rev : Prop) (Q : QCtx) (Z : Q.par.ι → Reach) (H N : Q.par.ι → ℕ) (S : Q.par.ι → ℕ∞) (e : Q.par.ι → ℕ)
    (t : Q.all.ι → CellTask) : Prop where
  fine : Q.Fine
  win : Poly Q.par e
  prog : ∃ (q : Q.par.ι → ℕ) (l : Q.par.ι → List Ins), PBd Q.par q ∧ Unfolds Q.par Z H N q l ∧
    ∀ i, Carries.At rev Q i (l i) (e i) (S i * (q i + (Z i).pace + 1 : ℕ)) t

variable {rev rev' : Prop} {Q Q' : QCtx} {Z : Q.par.ι → Reach} {H H' N N' e e' o n : Q.par.ι → ℕ}
  {S S' : Q.par.ι → ℕ∞} {t t' : Q.all.ι → CellTask}

theorem Carries.grow {l e X} {S : ℕ∞} {inp : X → BinaryTree} {t} {m n : ℕ}
    (h : Carries rev l e (S * (m + 1 : ℕ)) inp t) (le : m ≤ n) : Carries rev l e (S * (n + 1 : ℕ)) inp t :=
  h.mono (by gcongr)

namespace LJob

theorem opened (h : LJob (so := .none) rev Q Z H N S e t) : LJob rev Q Z H N S e t := by
  obtain ⟨fine, win, q, l, hq, u, h⟩ := h
  exact ⟨fine, win, q, l, hq, u, fun i => .opened (h i)⟩

/-- The same tasks, written in another way. -/
theorem retask (h : LJob rev Q Z H N S e t) (eq : ∀ j, t j = t' j) : LJob rev Q Z H N S e t' := funext eq ▸ h

/-- The same steps do more. -/
theorem imp (h : LJob rev Q Z H N S e t) (he : Poly Q.par e')
    (H' : ∀ i l s, Carries.At rev Q i l (e i) s t → Carries.At rev' Q i l (e' i) s t') :
    LJob rev' Q Z H N S e' t' :=
  have ⟨q, l, hq, u, h'⟩ := h.prog
  ⟨h.fine, he, q, l, hq, u, fun i => H' _ _ _ (h' i)⟩

theorem mono (h : LJob rev Q Z H N S e t) (hH : ∀ i, H i ≤ H' i) (hN : ∀ i, N i ≤ N' i) (hS : ∀ i, S i ≤ S' i) :
    LJob rev Q Z H' N' S' e t :=
  have ⟨q, l, hq, u, h'⟩ := h.prog
  ⟨h.fine, h.win, q, l, hq, u.mono hH hN fun _ => le_rfl, fun i => (h' i).mono (by gcongr; exact hS _)⟩

/-- A larger bound for the size. -/
theorem size (h : LJob rev Q Z H N S e t) (le : ∀ i, N i ≤ N' i) : LJob rev Q Z H N' S e t :=
  h.mono (fun _ => le_rfl) le fun _ => le_rfl

/-- A circuit without calls is one with calls. -/
theorem slack (h : LJob rev Q (fun _ => 0) (fun _ => 0) N S e t) : LJob rev Q Z H N S e t :=
  have ⟨q, l, hq, u, h'⟩ := h.prog
  ⟨h.fine, h.win, q, l, hq, u.slack, fun i => (h' i).grow (Nat.le_add_right ..)⟩

/-- Polynomial factors are not counted. -/
theorem absorb {p : Q.par.ι → ℕ} (h : LJob rev Q Z H N S e t) (hp : PBd Q.par p)
    (hN : ∀ i, N i ≤ p i * (N' i + 1)) : LJob rev Q Z H N' S e t :=
  have ⟨_, l, hq, u, h'⟩ := h.prog
  ⟨h.fine, h.win, _, l, (hp.add (.const 1)).mul hq, u.absorb hN,
    fun i => (h' i).grow (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _)⟩

/-- A larger window, for the parameters that occur. -/
theorem widenAt (h : LJob rev Q Z H N S e t) (he : Poly Q.par e') (le : ∀ j, e (Q.π j) ≤ e' (Q.π j)) :
    LJob rev Q Z H N S e' t := h.imp he fun _ _ _ h => h.widen fun j => j.2 ▸ le j

theorem widen (h : LJob rev Q Z H N S e t) (he : Poly Q.par e') (le : ∀ i, e i ≤ e' i) :
    LJob rev Q Z H N S e' t := h.widenAt he fun _ => le _

theorem fit {N' e' : Q.par.ι → ℕ} {p : ℕ} (h : LJob rev Q (fun _ => 0) (fun _ => 0) N' S' e' t)
    (hN : ∀ i, N' i ≤ p) (hS : ∀ i, S' i ≤ S i) (he : Poly Q.par e) (le : ∀ j, e' (Q.π j) ≤ e (Q.π j)) :
    LJob rev Q Z H N S e t :=
  (((h.absorb (N' := N) (.const p) fun i => (hN i).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).mono
    (fun _ => le_rfl) (fun _ => le_rfl) hS).widenAt he le).slack

/-- A fixed short list. -/
theorem skip (hQ : Q.Fine) (he : Poly Q.par e) (h : ∀ i s, Carries.At rev Q i [gates []] (e i) s t) :
    LJob rev Q (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) e t :=
  ⟨hQ, he, _, _, .const 1, .skip, fun _ => h _ _⟩

/-- One circuit after the other. -/
theorem append {t₁ t₂} (h₁ : LJob rev Q Z H N S e t₁) (h₂ : LJob rev Q Z H' N S e t₂)
    (both : ∀ i l l' s, Carries.At rev Q i l (e i) s t₁ → Carries.At rev Q i l' (e i) s t₂ →
      Carries.At rev Q i (l ++ l') (e i) s t) : LJob rev Q Z (fun i => H i + H' i) N S e t :=
  have ⟨_, _, hq, u, h⟩ := h₁.prog
  have ⟨_, _, hq', u', h'⟩ := h₂.prog
  ⟨h₁.fine, h₁.win, _, _, (hq.add hq').add (.const 1), u.seq u',
    fun i => both _ _ _ _ ((h i).grow (by omega)) ((h' i).grow (by omega))⟩

/-- The inverse circuit. -/
theorem reverse (h : LJob rev Q Z H N S' e t')
    (back : ∀ i l (z : ℕ), Carries.At rev Q i l (e i) (S' i * (z + 1 : ℕ)) t' →
      Carries.At rev Q i (adj l) (e i) (S i * (z + 1 : ℕ)) t) : LJob rev Q Z H N S e t :=
  have ⟨_, _, hq, u, h'⟩ := h.prog
  ⟨h.fine, h.win, _, _, hq.add (.const 1), u.adj, fun i => Carries.grow (back _ _ _ (h' i)) (by omega)⟩

/-- P01 Definition A.8: the circuit `𝒞°`, in which the measurements are omitted. -/
theorem mute (h : LJob rev' Q Z H N S e t') (he : Poly Q.par e') (same : ∀ i l s, Carries.At rev' Q i l (e i) s t' →
      Carries.At rev Q i (l.map Ins.mute) (e' i) s t) : LJob rev Q Z H N S e' t :=
  have ⟨_, _, hq, u, h'⟩ := h.prog
  ⟨h.fine, he, _, _, hq.add (.const 2), u.mute, fun i => Carries.grow (same _ _ _ (h' i)) (by omega)⟩

/-- The circuit works `o` cells further to the right. -/
theorem shift (h : LJob rev Q Z H N S e t) (ho : Poly Q.par o)
    (there : ∀ i l s, Carries.At rev Q i l (e i) s t →
      Carries.At rev Q i (l.map (lift 0 (o i))) (o i + e i) s t') : LJob rev Q Z H N S (fun i => o i + e i) t' :=
  have ⟨_, _, hq, u, I⟩ := h.prog
  ⟨h.fine, ho.nat_add h.win, _, _, hq.add (.const 1), u.lift 0 ho, fun i => Carries.grow (there _ _ _ (I i)) (by omega)⟩

/-- P01 Convention A.9, Input: the input is computed by a larger circuit. -/
theorem via {Z : Q'.par.ι → Reach} {H N e : Q'.par.ι → ℕ} {S : Q'.par.ι → ℕ∞} {t : Q'.all.ι → CellTask}
    (h : LJob rev Q' Z H N S e t) (hQ : Q.Fine) {φ₀ φ} (hφ : Q.Hom Q' φ₀ φ) :
    LJob rev Q (fun i => Z (φ₀ i)) (fun i => H (φ₀ i)) (fun i => N (φ₀ i)) (fun i => S (φ₀ i)) (fun i => e (φ₀ i))
      fun j => t (φ j) := by
  obtain ⟨q, l, hq, u, I⟩ := h.prog
  obtain ⟨D, hD, wf, eD⟩ :
      Moves Q id (fun j => tapes [Q.all.inp j]) fun j => tapes [Q.all.inp j, nil, Q'.all.inp (φ j)] :=
    .write hQ.ok (s := 0) (s' := 0) (t := 2) nofun nofun (fun _ => rfl)
      (PolyT.le ⟨hφ.all.inp, h.fine.ok.inp.le hφ.all⟩ (Ctx.Le.refl.pull Computes.inp.hd))
      ((hQ.ok.inp.add hQ.ok.inp).pull _) fun _ => by tapes_rfl
  exact ⟨hQ, h.win.le hφ.par, _, _, (hq.le hφ.par).add (.const 5), (u.le hφ.par).wrap hD, fun i =>
    (((I (φ₀ i)).pull fun j : Q.Over i => ⟨φ j, (hφ.comm j).trans (congrArg φ₀ j.2)⟩).wrap (w := fun _ => nil)
      (wf _) fun ⟨j, e⟩ => e ▸ eD j).grow (by omega)⟩

theorem weaken {D : Q.all.ι → Type} [∀ j, Enc (D j)] {P : ∀ j, D j → Prop} (h : LJob rev Q Z H N S e t)
    (hD : Small Q.all D P) : LJob rev (Q.ext D P) Z H N S e fun p => t p.1 :=
  h.via (h.fine.ext hD) (.weaken Q D P)

theorem weakenPar {X : Q.par.ι → Type} [∀ i, Enc (X i)] {P : ∀ i, X i → Prop} (h : LJob rev Q Z H N S e t) :
    LJob rev (Q.extPar X P) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1) (fun p => S p.1) (fun p => e p.1)
      fun p => t p.1 := h.via (h.fine.extPar X P) (.weakenPar Q X P)

/-- The content of the first cell becomes a part of the input. -/
theorem control {C : Q.all.ι → Type} [∀ j, Enc (C j)] {P : ∀ j, C j → Prop} {t : (Q.ext C P).all.ι → CellTask}
    (hQ : Q.Fine) (hC : Small Q.all C P) (h : LJob rev (Q.ext C P) Z H N S e t)
    (around : ∀ i l s (D : Circ Wire), D.WF → (∀ p : (Q.ext C P).Over i, D.act (.ket (lay (tapes [Q.all.inp p.1.1,
        enc p.1.2.1]))) = .ket (lay (tapes [Q.all.inp p.1.1, enc p.1.2.1, Q.all.inp p.1.1 ⫶ enc p.1.2.1]))) →
      Carries.At rev (Q.ext C P) i l (e i) s t → Carries.At rev Q i ([swap (some 0) 1, gates D] ++
        (l.map (lift 2 1) ++ [gates D.adj, swap (some 0) 1])) (e i + 1) s t') :
    LJob rev Q Z H N S (fun i => e i + 1) t' := by
  obtain ⟨q, l, hq, u, I⟩ := h.prog
  have ok := hQ.ok.ext hC
  obtain ⟨D, hD, wf, eD⟩ : Moves (Q.ext C P) id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, Q.all.inp p.1 ⫶ enc p.2.1] :=
    .write ok (s := 0) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) ⟨.inp, ok.inp⟩ ok.inp fun _ => by tapes_rfl
  exact ⟨hQ, h.win.nat_add (.const 1), _, _, hq.add (.const 9),
      (((Unfolds.swap (some 0)).seq ((u.wrap hD 1).seq (.swap (some 0)))).mono (by simp)
    (fun _ => le_rfl) fun _ => by omega).congr (by simp),
    fun i => Carries.grow (around i _ _ _ (wf i) (fun ⟨p, e⟩ => e ▸ eD p) (I i)) (by omega)⟩

/-- A value is computed on a local tape and becomes a part of the input. -/
theorem extended {C : Q.all.ι → Type} [∀ j, Enc (C j)] {v : ∀ j, C j}
    {t : (Q.ext C fun j c => c = v j).all.ι → CellTask} (hQ : Q.Fine) (hv : Poly Q.all v)
    (h : LJob rev (Q.ext C fun j c => c = v j) Z H N S e t)
    (around : ∀ i l s (D : Circ Wire), D.WF → (∀ j : Q.Over i, D.act (.ket (lay (tapes [Q.all.inp j]))) =
        .ket (lay (tapes [Q.all.inp j, enc (v j), Q.all.inp j ⫶ enc (v j)]))) →
      Carries.At rev (Q.ext C fun j c => c = v j) i l (e i) s t →
      Carries.At rev Q i (gates D :: (l.map (lift 2 0) ++ [gates D.adj])) (e i) s t') : LJob rev Q Z H N S e t' := by
  obtain ⟨q, l, hq, u, I⟩ := h.prog
  have both := hQ.ok.inp.add hv.2
  have m₁ : Moves Q id (fun j => tapes [Q.all.inp j]) fun j => tapes [Q.all.inp j, enc (v j)] :=
    .write hQ.ok (s := 0) (s' := 0) (t := 1) nofun nofun (fun _ => rfl)
      (PolyT.le hv (Ctx.Le.refl.pull Computes.inp.hd)) ((hQ.ok.inp.add hQ.ok.inp).pull _) fun _ => by tapes_rfl
  have m₂ : Moves Q id (fun j => tapes [Q.all.inp j, enc (v j)])
      fun j => tapes [Q.all.inp j, enc (v j), Q.all.inp j ⫶ enc (v j)] :=
    .write hQ.ok (s := 0) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) ⟨.inp, both.pull _⟩ (both.pull _)
      fun _ => by tapes_rfl
  obtain ⟨D, hD, wf, eD⟩ := m₁.trans m₂
  exact ⟨hQ, h.win, _, _, hq.add (.const 5), u.wrap hD,
    fun i => Carries.grow (around i _ _ _ (wf i) (fun ⟨j, e⟩ => e ▸ eD j) (I i)) (by omega)⟩

/-- The further parameter is written on a local tape by the circuit itself. -/
theorem unpar {X : Q.par.ι → Type} [∀ i, Enc (X i)] {R : ∀ i, X i → Prop} {Z : (Q.extPar X R).par.ι → Reach}
    {H N e : (Q.extPar X R).par.ι → ℕ} {S : (Q.extPar X R).par.ι → ℕ∞} {t : ∀ j, X (Q.π j) → CellTask}
    (h : LJob rev (Q.extPar X R) Z H N S e fun p => t p.1 p.2.1) :
    ∃ (q : _ → ℕ) (l : _ → List Ins), PBd (Q.extPar X R).par q ∧ Unfolds (Q.extPar X R).par Z H N q l ∧
      ∀ i, Carries rev (l i) (e i) (S i * (q i + (Z i).pace + 1 : ℕ)) (fun p : (Q.extPar X R).Over i => Q.all.inp p.1.1)
        fun p => t p.1.1 p.1.2.1 := by
  obtain ⟨q, l, hq, u, I⟩ := h.prog
  have ok := h.fine.ok
  have m₁ : Runs (Q.extPar X R).par (Q.extPar X R).π (fun p => .ket (lay (tapes [Q.all.inp p.1])))
      fun p => .ket (lay (tapes [Q.all.inp p.1, enc p.2.1])) :=
    .write (t := 1) (Poly.enc (Poly.var (Γ := Q.par) (α := X))) (fun _ => rfl) fun _ => by tapes_rfl
  have m₂ : Moves (Q.extPar X R) id (fun p => tapes [Q.all.inp p.1, enc p.2.1])
      fun p => tapes [Q.all.inp p.1, enc p.2.1, (Q.extPar X R).all.inp p] :=
    .write ok (s := 0) (s' := 1) (t := 2) nofun nofun (fun _ => rfl) ⟨.inp, ok.inp⟩ ok.inp fun _ => by tapes_rfl
  obtain ⟨D, hD, wf, eD⟩ := m₁.trans m₂
  exact ⟨_, _, hq.add (.const 5), u.wrap hD, fun i => ((I i).wrap (wf _) fun p => p.2 ▸ eD p.1).grow (by omega)⟩

/-- `n` circuits side by side, `o` cells apart. -/
theorem stagger {r : Q.par.ι → ℕ} {v : ∀ j, Fin (n (Q.π j)) → CellTask} (hQ : Q.Fine) (hn : PolyU Q.par n)
    (ho : Poly Q.par o) (hr : Poly Q.par r)
    (h : LJob rev (Q.extPar (fun i => Fin (n i)) fun _ _ => True) (fun p => Z p.1) (fun p => H p.1)
      (fun p => N p.1) (fun p => S p.1) (fun p => e p.1) fun p => v p.1 p.2.1)
    (all : ∀ i (l : Fin (n i) → List Ins) s, (∀ k, Carries rev (l k) (e i) s (fun j : Q.Over i => Q.all.inp j)
      fun j => v j (k.cast (congrArg n j.2.symm))) →
        Carries.At rev Q i (gates [] :: Ins.stagger (o i) (.ofFn l)) (n i * o i + r i) s t) :
    LJob rev Q Z (fun i => n i * H i) (fun i => n i * (N i + 1)) S (fun i => n i * o i + r i) t := by
  obtain ⟨q, l, hq, u, I⟩ := unpar (X := fun i => Fin (n i)) h
  obtain ⟨q', hq', le⟩ := hq.of_ext (PolyEnum.fin hn).small
  refine ⟨hQ, by poly, _, _, hq'.add (.const 2), .stagger (l := fun i k => l ⟨i, k, trivial⟩) hn ho
      (u.mono (fun _ => le_rfl) (fun _ => le_rfl) fun p => le _ _ p.2.2),
    fun i => all i _ _ fun k => Carries.grow (Carries.pull (I ⟨i, k, trivial⟩) fun j : Q.Over i =>
      ⟨⟨j, k.cast (congrArg n j.2.symm), trivial⟩, by obtain ⟨j, rfl⟩ := j; rfl⟩) ?_⟩
  have := le i k trivial
  dsimp only
  omega

/-- A case distinction on the parameters: only one of the circuits is constructed. -/
theorem cases {R : Q.par.ι → Prop} (hQ : Q.Fine) (hR : Poly Q.par R) (he : Poly Q.par e)
    (h : LJob rev (Q.extPar (fun _ => Unit) fun i _ => R i) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => S p.1) (fun p => e p.1) fun p => t p.1)
    (h' : LJob rev (Q.extPar (fun _ => Unit) fun i _ => ¬R i) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => S p.1) (fun p => e p.1) fun p => t p.1) :
    LJob rev Q Z H N S e t := by
  obtain ⟨q, l, hq, u, h⟩ := h.prog
  obtain ⟨q', l', hq', u', h'⟩ := h'.prog
  let Γ := Q.par.ext (fun _ => Unit) fun _ _ => True
  have le (R : Q.par.ι → Prop) : (Γ.sub fun p => R p.1).Le (Q.par.ext (fun _ => Unit) fun i _ => R i)
      fun p : (Γ.sub fun p => R p.1).ι => ⟨p.1.1, (), p.2⟩ := Ctx.Le.refl.ext.sub.cut .unit fun p => p.2
  let Δ := Q.extPar (fun _ => Unit) fun _ _ => True
  let over {R : Q.par.ι → Prop} {p : Γ.ι} (r : R p.1) (j : Δ.Over p) :
      (Q.extPar (fun _ => Unit) fun i _ => R i).Over ⟨p.1, (), r⟩ :=
    ⟨⟨j.1.1, (), by obtain ⟨j, rfl⟩ := j; exact r⟩, by obtain ⟨j, rfl⟩ := j; rfl⟩
  refine LJob.via (Q' := Q.extPar (fun _ => Unit) fun _ _ => True) (Z := fun p => Z p.1) (H := fun p => H p.1)
    (N := fun p => N p.1) (S := fun p => S p.1) (e := fun p => e p.1) (t := fun p => t p.1)
    ⟨hQ.extPar .., he.weaken,
      _, _, (hq.le (le R)).of_sub.max (hq'.le (le fun i => ¬R i)).of_sub,
      .dite (Γ := Γ) hR.weaken ((u.le (le R)).mono (fun _ => le_rfl) (fun _ => le_rfl) fun p => by simp [p.2])
        ((u'.le (le fun i => ¬R i)).mono (fun _ => le_rfl) (fun _ => le_rfl) fun p => by simp [p.2]),
      fun p => ?_⟩ hQ (.cutPar (a := fun _ => ()) hQ.ok .unit fun _ => trivial)
  by_cases r : R p.1 <;> simp only [r, dite_true, dite_false, not_true, not_false_eq_true, Nat.max_zero, Nat.zero_max]
  · exact Carries.pull (h ⟨p.1, (), r⟩) (over r)
  · exact Carries.pull (h' ⟨p.1, (), r⟩) (over (R := fun i => ¬R i) r)

/-- The same member of a family, its number being written in another way. -/
theorem cast {K : Type} (S : Q.par.ι → K → ℕ∞) (e : Q.par.ι → K → ℕ) (t : Q.all.ι → K → CellTask) {f g : Q.par.ι → K}
    (eq : ∀ i, f i = g i) (h : LJob rev Q Z H N (fun i => S i (f i)) (fun i => e i (f i)) fun j => t j (f (Q.π j))) :
    LJob rev Q Z H N (fun i => S i (g i)) (fun i => e i (g i)) fun j => t j (g (Q.π j)) := funext eq ▸ h

end LJob

/-! ## Recursion

The situations are `((i, x), k, z, c)`: the index, the member of the family, the program for the known circuits, their
bounds and their numbers of steps. -/

local macro:max "index% " p:term:max : term => `(($p).1.1.1)
local macro:max "member% " p:term:max : term => `(($p).1.1.2.1)
local macro:max "code% " p:term:max : term => `(($p).1.2.1)
local macro:max "reach% " p:term:max : term => `(($p).1.2.2.1)
local macro:max "steps% " p:term:max : term => `(($p).1.2.2.2)

section
variable {K : Type} [Enc K] (Q rev) (ok : Q.par.ι → K → Prop) (rank : Q.par.ι → K → ℕ) (S : Q.par.ι → K → ℕ∞)
  (e : Q.par.ι → K → ℕ) (t : Q.all.ι → K → CellTask)

/-- The program `k` computes a circuit for `t j x`, with the bounds `z` and at most `c` steps. -/
@[expose] def QCtx.Known (i : Q.par.ι) (x : K) (k : BinaryTree) (z : Reach) (c : ℕ) : Prop :=
  ∃ l, Tm.Within z (.call k (Q.par.inp i ⫶ enc x)) l c ∧
    Carries rev l (e i x) (S i x * (z.pace + 1 : ℕ)) (fun j : Q.Over i => (Q.all.inp j ⫶ enc x) ⫶ k) fun j => t j x

/-- A circuit for `t j x` is to be constructed; those for the `y` of lower rank are known. -/
@[expose, reducible] def QCtx.hole : QCtx :=
  (Q.extPar (fun _ => K) ok).code (Reach × (K → ℕ)) fun p k g =>
    ∀ y, ok p.1 y → rank p.1 y < rank p.1 p.2.1 → Q.Known rev S e t p.1 y k g.1 (g.2 y)

omit [Extra] so in
variable {ok} in
/-- An input over the index of a situation gives an input over the situation. -/
private theorem QCtx.over_code {G : Type} {P : (Q.extPar (fun _ => K) ok).par.ι → BinaryTree → G → Prop}
    (p : ((Q.extPar (fun _ => K) ok).code G P).par.ι) (j : Q.Over (index% p)) :
    ∃ fits known, ((Q.extPar (fun _ => K) ok).code G P).π ⟨(⟨j, member% p, fits⟩, p.1.2), known⟩ = p :=
  have over {i} (e : Q.π j = i) x hx data known : ∃ fits known', ((Q.extPar (fun _ => K) ok).code G P).π
      ⟨(⟨j, x, fits⟩, data), known'⟩ = ⟨(⟨i, x, hx⟩, data), known⟩ := by
    subst e
    exact ⟨hx, known, rfl⟩
  over j.2 _ _ _ p.2

variable {Q rev ok rank S e t}

/-- The call of a known program. -/
private theorem LJob.known {G : Type} {P : (Q.extPar (fun _ => K) ok).par.ι → BinaryTree → G → Prop} (hQ : Q.Fine)
    (he : Poly (Q.par.ext (fun _ => K) ok) fun p => e p.1 p.2.1)
    {m Z : ((Q.extPar (fun _ => K) ok).code G P).par.ι → Reach} {H N : ((Q.extPar (fun _ => K) ok).code G P).par.ι → ℕ}
    (hm : Reach.Bd _ m)
    (h : ∀ p, Q.Known rev S e t (index% p) (member% p) (code% p) ((m p).over (Z p))
      ((N p + 1) * (m p).pace + H p)) :
    LJob rev ((Q.extPar (fun _ => K) ok).code G P) Z H N (fun p => S (index% p) (member% p))
      (fun p => e (index% p) (member% p)) fun p => t (index% p) (member% p) := by
  have fine := (hQ.extPar _ ok).code G P
  have inp : PolyT _ _ := ⟨.inp, fine.short⟩
  refine ⟨fine, he.le (QCtx.Hom.weakenCode (Q.extPar _ ok) G P).par, _, fun p => (h p).choose, hm.pace,
    .call inp.tl inp.hd hm fun p => (h p).choose_spec.1, fun p => ?_⟩
  convert (h p).choose_spec.2.pull fun j : QCtx.Over _ p => ⟨j.1.1.1.1, congrArg (·.1.1.1) j.2⟩ using 2 with j j <;>
    obtain ⟨j, rfl⟩ := j <;> rfl

/-- The call of a known program `k`, at a computed parameter `y` and on a computed input. -/
theorem LJob.call (he : Poly (Q.par.ext (fun _ => K) ok) fun p => e p.1 p.2.1) (hQ : Q'.Fine) (fine : Q.Fine) {φ₀ φ}
    (hφ : Q'.Hom Q φ₀ φ) {y : Q'.par.ι → K} (hy : Poly Q'.par y) {k : Q'.par.ι → BinaryTree} (hk : Poly Q'.par k)
    {z : Q'.par.ι → Reach} {c : Q'.par.ι → ℕ} (h : ∀ i, ok (φ₀ i) (y i))
    (h' : ∀ i, Q.Known rev S e t (φ₀ i) (y i) (k i) (z i) (c i)) :
    LJob rev Q' z c (fun _ => 0) (fun i => S (φ₀ i) (y i)) (fun i => e (φ₀ i) (y i))
      fun j => t (φ j) (y (Q'.π j)) :=
  (known (G := Reach × ℕ) (P := fun p k g => Q.Known rev S e t p.1 p.2.1 k g.1 g.2) (Z := fun p => reach% p)
    (H := fun p => steps% p) (N := fun _ => 0) fine he .zero fun p => by simpa using p.2).via hQ
    ((hφ.toExtPar hQ.ok hy h).toCode hQ.ok hk (fun i => (z i, c i)) h')

/-- A call, at a computed parameter `y` of lower rank and on a computed input `ψ j`. -/
theorem LJob.hole (he : Poly (Q.par.ext (fun _ => K) ok) fun p => e p.1 p.2.1) (hQ : Q'.Fine) {φ₀ φ}
    (hφ : Q'.Hom (Q.hole rev ok rank S e t) φ₀ φ) {ψ : Q'.all.ι → Q.all.ι} (hψ : Q'.all.Le Q.all ψ)
    (comm : ∀ j, Q.π (ψ j) = index% (φ₀ (Q'.π j))) {y : Q'.par.ι → K} (hy : Poly Q'.par y)
    (lt : ∀ i, ok (index% (φ₀ i)) (y i) ∧ rank (index% (φ₀ i)) (y i) < rank (index% (φ₀ i)) (member% (φ₀ i)))
    (fine : Q.Fine) :
    LJob rev Q' (fun i => reach% (φ₀ i)) (fun i => (steps% (φ₀ i)) (y i)) (fun _ => 0)
    (fun i => S (index% (φ₀ i)) (y i))
      (fun i => e (index% (φ₀ i)) (y i)) fun j => t (ψ j) (y (Q'.π j)) :=
  call he hQ fine ⟨comm, (hφ.trans ((QCtx.Hom.weakenCode ..).trans (.weakenPar ..))).par, hψ⟩ hy hφ.code
    (fun i => (lt i).1) fun i => (φ₀ i).2 _ (lt i).1 (lt i).2

/-- Recursion: `N` counts the operations of one member without its calls, `H` the calls, and `N'` all. -/
theorem LJob.fix {N N' : Q.par.ι → K → ℕ} {H : Q.par.ι → K → (K → ℕ) → ℕ} (hQ : Q.Fine)
    (hK : Small Q.par (fun _ => K) ok) (hr : PBd (Q.par.ext (fun _ => K) ok) fun p => rank p.1 p.2.1)
    (body : LJob rev (Q.hole rev ok rank S e t) (fun p => reach% p) (fun p => H (index% p) (member% p) (steps% p))
      (fun p => N (index% p) (member% p)) (fun p => S (index% p) (member% p)) (fun p => e (index% p) (member% p))
      fun p => t (index% p) (member% p))
    (he : Poly (Q.par.ext (fun _ => K) ok) fun p => e p.1 p.2.1)
    (hH : ∀ i x c, ok i x → (N i x + 1) * c + H i x (fun y => (N' i y + 1) * c) ≤ (N' i x + 1) * c) :
    LJob rev (Q.extPar (fun _ => K) ok) (fun _ => 0) (fun _ => 0) (fun p => N' p.1 p.2.1) (fun p => S p.1 p.2.1)
      (fun p => e p.1 p.2.1) fun p => t p.1 p.2.1 := by
  obtain ⟨q, l, hq, ⟨P, m, hP, hm, unf⟩, impl⟩ := body.prog
  obtain ⟨c, s, hs, ev⟩ := hP.1
  have uniform {n} (hn : PBd (Q.hole rev ok rank S e t).par n) :
      ∃ B, PBd Q.par B ∧ ∀ p, code% p = comp (pair snd fst) c → n p ≤ B (index% p) :=
    have ⟨_, hn, le⟩ := hn.of_pull
    have ⟨B, hB, le'⟩ := (hn.le (Ctx.Le.refl.cut (.const (comp (pair snd fst) c)) fun _ => trivial)).of_ext hK
    ⟨B, hB, fun p e => (le p).trans (by rw [e]; exact le' _ _ p.1.1.2.2)⟩
  obtain ⟨A, hA, time⟩ := uniform ((hm.time.max hs).add (.const 6))
  obtain ⟨B, hB, size⟩ := uniform (hm.size.max hP.2)
  obtain ⟨W, hW, width⟩ := uniform hm.width
  obtain ⟨D, hD, depth⟩ := uniform (hm.depth.add (.const 1))
  obtain ⟨Y, hY, stack⟩ := uniform (hm.stack.add hP.2)
  obtain ⟨V, hV, tapes⟩ := uniform hm.tapes
  obtain ⟨R, hR, pace⟩ := uniform (hq.add (.const 1))
  let z i r : Reach := ⟨A i, B i, W i, r * D i, r * Y i, r * V i, r * R i⟩
  have ranked i r : ∀ x, ok i x → rank i x < r →
      Q.Known rev S e t i x (comp (pair snd fst) c) (z i r) ((N' i x + 1) * R i) := by
    induction r with
    | zero => nofun
    | succ r ih =>
      intro x hx lt
      let p : (Q.hole rev ok rank S e t).par.ι := ⟨(⟨i, x, hx⟩, comp (pair snd fst) c, z i r,
        fun y => (N' i y + 1) * R i), fun y hy lt' => ih y hy (by dsimp only at lt'; omega)⟩
      have time : max (m p).time (s p) + 6 ≤ A i := time p rfl
      have size : max (m p).size (leafCount (P p)) ≤ B i := size p rfl
      have one_more {a bound : ℕ} (le : a ≤ bound) : a + r * bound ≤ (r + 1) * bound := by rw [Nat.succ_mul]; omega
      have depth : (m p).depth + r * D i + 1 ≤ (r + 1) * D i :=
        (Nat.add_right_comm ..).trans_le (one_more (depth p rfl))
      have tapes : (m p).tapes + r * V i ≤ (r + 1) * V i := one_more (tapes p rfl)
      have stack : leafCount (P p) + ((m p).stack + r * Y i) ≤ (r + 1) * Y i := by
        have : (m p).stack + leafCount (P p) + r * Y i ≤ (r + 1) * Y i := one_more (stack p rfl)
        omega
      have pace : q p + 1 ≤ R i := pace p rfl
      refine ⟨l p, (Tm.Unf.call (((Eval.snd.pair .fst).comp (ev p)).mono (show _ ≤ A i by omega))
        (le_of_max_le_right size) (le_add_left stack) ((unf p).mono (max_le (by omega) le_rfl)
          (max_le (le_of_max_le_left size) le_rfl) (max_le (width p rfl) le_rfl) le_rfl le_rfl tapes le_rfl)).mono
          le_rfl le_rfl le_rfl depth le_rfl le_rfl
            (le_trans ?_ (hH i x (R i) hx)), ?_⟩
      · have := Nat.mul_le_mul_left (N i x + 1) pace
        rw [Nat.mul_succ] at this
        dsimp only [p] at *
        omega
      · have back : q p + r * R i ≤ (r + 1) * R i := one_more (Nat.le_of_succ_le pace)
        exact Carries.grow ((impl p).pull fun j : Q.Over i => ⟨⟨(⟨j, x, (Q.over_code p j).1⟩, p.1.2),
          (Q.over_code p j).2.1⟩, (Q.over_code p j).2.2⟩) back
  have fine := hQ.extPar _ ok
  have rounds := hr.add (.const 1)
  have bound : Reach.Bd (Q.par.ext (fun _ => K) ok) fun p => z p.1 (rank p.1 p.2.1 + 1) :=
    ⟨hA.weaken, hB.weaken, hW.weaken, rounds.mul hD.weaken, rounds.mul hY.weaken, rounds.mul hV.weaken, rounds.mul
      hR.weaken⟩
  refine (known (G := Unit) (P := fun _ k _ => k = comp (pair snd fst) c) (Z := fun _ => 0) (H := fun _ => 0)
    (N := fun p => N' (index% p) (member% p)) hQ he (bound.le (QCtx.Hom.weakenCode (Q.extPar _ ok) ..).par)
    fun p => ?_).via fine
    (QCtx.Hom.toCode ⟨fun _ => rfl, .refl, .refl⟩ fine.ok (.const _) (fun _ => ()) fun _ => rfl)
  obtain ⟨l, h, h'⟩ := ranked _ _ _ p.1.1.2.2 (Nat.lt_succ_self _)
  rw [show (code% p) = _ from p.2, Reach.over_zero]
  exact ⟨l, h.steps
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), h'⟩

end

section
variable {S : Q.par.ι → ℕ → ℕ∞} {e : Q.par.ι → ℕ → ℕ} {t : Q.all.ι → ℕ → CellTask}

variable (Q rev n S e t) in
/-- A circuit for `t j (l + 1)`, `l < n`, is to be constructed; that for `t j l` is known. -/
@[expose, reducible] def QCtx.succ : QCtx :=
  (Q.round n).code (Reach × ℕ) fun p k g =>
    Q.Known rev (K := UnaryNumber) (fun i l => S i l.n) (fun i l => e i l.n) (fun j l => t j l.n)
      p.1 p.2.1 k g.1 g.2

/-- The call, on a computed input `ψ j`. -/
theorem LJob.pred (he : Poly (Q.par.ext (fun _ => UnaryNumber) fun i l => l.n ≤ n i) fun p => e p.1 p.2.1.n)
    (hQ : Q'.Fine) {φ₀ φ} (hφ : Q'.Hom (Q.succ rev n S e t) φ₀ φ) {ψ : Q'.all.ι → Q.all.ι} (hψ : Q'.all.Le Q.all ψ)
    (comm : ∀ j, Q.π (ψ j) = index% (φ₀ (Q'.π j))) (fine : Q.Fine) :
    LJob rev Q' (fun i => reach% (φ₀ i)) (fun i => steps% (φ₀ i)) (fun _ => 0)
    (fun i => S (index% (φ₀ i)) (member% (φ₀ i)).n)
      (fun i => e (index% (φ₀ i)) (member% (φ₀ i)).n) fun j => t (ψ j) (member% (φ₀ (Q'.π j))).n := by
  have down := hφ.trans (QCtx.Hom.weakenCode ..)
  exact call (K := UnaryNumber) (ok := fun i l => l.n ≤ n i) (S := fun i l => S i l.n) (e := fun i l => e i l.n)
    (t := fun j l => t j l.n) he hQ fine
    ⟨comm, (down.trans (.weakenPar ..)).par, hψ⟩ (Poly.var.le down.par) hφ.code
    (fun i => (φ₀ i).1.1.2.2.le) fun i => (φ₀ i).2

/-- Recursion: the circuit for `l + 1` has `N i l` operations and `w i l` calls of that for `l`. -/
theorem LJob.natRec {N N' w : Q.par.ι → ℕ → ℕ} (hn : PolyU Q.par n)
    (he : Poly (Q.par.ext (fun _ => UnaryNumber) fun i l => l.n ≤ n i) fun p => e p.1 p.2.1.n)
    (zero : LJob rev Q (fun _ => 0) (fun _ => 0) (N' · 0) (S · 0) (e · 0) (t · 0))
    (succ : LJob rev (Q.succ rev n S e t) (fun p => reach% p) (fun p => w (index% p) (member% p).n * (steps% p))
      (fun p => N (index% p) (member% p).n) (fun p => S (index% p) ((member% p).n + 1))
        (fun p => e (index% p) ((member% p).n + 1))
      fun p => t (index% p) ((member% p).n + 1))
    (hN : ∀ i, ∀ l < n i, N i l + 1 + w i l * (N' i l + 1) ≤ N' i (l + 1) + 1) :
    LJob rev Q (fun _ => 0) (fun _ => 0) (fun i => N' i (n i)) (fun i => S i (n i)) (fun i => e i (n i))
      fun j => t j (n (Q.π j)) := by
  have hQ := zero.fine
  let Γ := Q.hole rev (K := UnaryNumber) (fun i l => l.n ≤ n i) (fun _ l => l.n) (fun i l => S i l.n)
    (fun i l => e i l.n) fun j l => t j l.n
  have fine : Γ.Fine := (hQ.extPar ..).code ..
  have down : Γ.Hom (Q.extPar ..) _ _ := .weakenCode ..
  have hl : PolyU Γ.par fun p => (member% p).n := Poly.var.le down.par
  refine (fix (K := UnaryNumber) (ok := fun i l => l.n ≤ n i) (rank := fun _ l => l.n) (S := fun i l => S i l.n)
    (e := fun i l => e i l.n) (t := fun j l => t j l.n)
    (N := fun i l => if l.n = 0 then N' i 0 else N i (l.n - 1)) (N' := fun i l => N' i l.n)
    (H := fun i l c => if l.n = 0 then 0 else w i (l.n - 1) * c ⟨l.n - 1⟩) hQ (.un hn.bd) Poly.var.un_n.bd
    (.cases (R := fun p : Γ.par.ι => (member% p).n = 0) fine hl.toPoly.nat_eq_zero (he.le down.par) ?_ ?_) he
    fun i l c h => ?_).via hQ
      (QCtx.Hom.toExtPar ⟨fun _ => rfl, .refl, .refl⟩ hQ.ok (P := fun i l : _ => UnaryNumber.n l ≤ n i)
        hn fun _ => le_rfl)
  · have one := zero.via (fine.extPar (fun _ => Unit) fun p _ => (member% p).n = 0)
      ((QCtx.Hom.weakenPar ..).trans (down.trans (.weakenPar ..)))
    exact cast (Q := Γ.extPar _ _) (K := ℕ) (fun p => S p.1.1.1.1) (fun p => e p.1.1.1.1) (fun p => t p.1.1.1.1)
      (f := fun _ => 0) (g := fun p => p.1.1.1.2.1.n) (fun p => p.2.2.symm)
      (one.slack.mono (fun _ => le_rfl) (fun p => (ite_eq_left p.2.2).ge) fun _ => le_rfl)
  · have fine := fine.extPar (fun _ => Unit) fun p _ => ¬(member% p).n = 0
    have up := QCtx.Hom.weakenPar Γ (fun _ => Unit) fun p _ => ¬(member% p).n = 0
    have one := succ.via fine (((up.trans (down.trans (.weakenPar ..))).toExtPar fine.ok
      (P := fun i l : _ => UnaryNumber.n l < n i) (by poly)
        fun p => (Nat.sub_one_lt p.2.2).trans_le p.1.1.1.2.2).toCode fine.ok up.code
      (fun p => (p.1.1.2.2.1, p.1.1.2.2.2 ⟨p.1.1.1.2.1.n - 1⟩)) fun p =>
        p.1.2 _ ((Nat.sub_le ..).trans p.1.1.1.2.2) (Nat.sub_one_lt p.2.2))
    exact cast (Q := Γ.extPar _ _) (K := ℕ) (fun p => S p.1.1.1.1) (fun p => e p.1.1.1.1) (fun p => t p.1.1.1.1)
      (f := fun p => p.1.1.1.2.1.n - 1 + 1) (g := fun p => p.1.1.1.2.1.n)
      (fun p => Nat.sub_one_add_one p.2.2)
      (one.mono (fun p => (ite_eq_right p.2.2).ge) (fun p => (ite_eq_right p.2.2).ge) fun _ => le_rfl)
  · obtain ⟨_ | l⟩ := l
    · simp
    · simpa [← Nat.mul_assoc, ← Nat.add_mul] using Nat.mul_le_mul_right c (hN i l h)

end

end QL
