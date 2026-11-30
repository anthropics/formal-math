/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Staged.QStg

/-! # Uniform circuits, stage by stage: a row of registers -/

public section

namespace QL

open QL.BinaryTree Contents

variable {Q : QCtx} {rev : Prop} {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] {P : ∀ j, A j → Prop}
  {P' : ∀ j, B j → Prop} {n : Q.par.ι → ℕ}

private theorem codes_eq {α β : Type} [Enc α] [Enc β] :
    ∀ {l : List α} {l' : List β}, enc l = enc l' ↔ l.map enc = l'.map enc
  | [], [] => by simp
  | [], _ :: _ => ⟨nofun, nofun⟩
  | _ :: _, [] => ⟨nofun, nofun⟩
  | _ :: _, _ :: _ => (cons.injEq ..).to_iff.trans ((and_congr_right' codes_eq).trans (List.cons.injEq ..).to_iff.symm)

private theorem list_inj (h : Q.Occ A P) {j} {l l' : List (A j)} (o : ∀ a ∈ l, P j a) (o' : ∀ a ∈ l', P j a)
    (e : enc l = enc l') : l = l' := by
  induction l generalizing l' with
  | nil =>
    cases l'
    exacts [rfl, nomatch e]
  | cons a l ih =>
    obtain _ | ⟨a', l'⟩ := l'
    · cases e
    rw [List.forall_mem_cons] at o o'
    rw [h.inj j a a' o.1 o'.1 (cons.inj e).1, ih o.2 o'.2 (cons.inj e).2]

theorem QCtx.Occ.list (h : Q.Occ A P) {m : Q.all.ι → ℕ} (hm : PBd Q.all m) :
    Q.Occ (fun j => List (A j)) fun j l => l.length ≤ m j ∧ ∀ a ∈ l, P j a :=
  ⟨h.small.list hm, fun _ _ _ o o' => list_inj h o.2 o'.2⟩

theorem QCtx.Occ.family {J : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] (h : Q.Occ A P) (hQ : Q.Ok)
    (hJ : PolyEnum Q.par J) : Q.Occ (fun j => J (Q.π j) → A j) fun j x => ∀ i, P j (x i) :=
  ⟨.pi (hQ.poly hJ) h.small, fun j _ _ o o' e => funext fun i => h.inj j _ _ (o i) (o' i)
    (cons.inj (List.map_inj_left.1 ((List.map_map ..).symm.trans ((codes_eq.1 e).trans (List.map_map ..))) i
      (Enumeration.complete i))).2⟩

theorem QCtx.Occ.row (h : Q.Occ A P) (hQ : Q.Ok) (hn : PolyU Q.par n) :
    Q.Occ (fun j => Fin (n (Q.π j)) → A j) fun j x => ∀ i, P j (x i) := h.family hQ (.fin hn)

/-- The register is replaced by `f a`, from which `a` is computed. -/
private theorem moves_map [Extra] [Phase] (hQ : Q.Ok) (hA : Small Q.all A P) (hB : Small Q.all B P')
    {f : ∀ j, A j → B j} (hf : Poly (Q.all.ext A P) fun p => f p.1 p.2.1)
    (hg : ∀ {Γ : Ctx} {φ : Γ.ι → (Q.all.ext A P).ι}, (Poly Γ fun i => f _ (φ i).2.1) → Poly Γ fun i => (φ i).2.1)
    (maps : ∀ j a, P j a → P' j (f j a)) : Moves (Q.ext A P) id
      (fun p => tapes [Q.all.inp p.1, enc p.2.1]) fun p => tapes [Q.all.inp p.1, enc (f p.1 p.2.1)] :=
  .map hQ hA hB hf (hg (Γ := (Q.all.ext A P).pull (fun p => p) fun p => Q.all.inp p.1 ⫶ enc (f p.1 p.2.1))
    (φ := fun p => p) ⟨Computes.inp.tl, hf.2.pull _⟩) maps

variable (P P') in
/-- Those that are done, and those that wait. -/
private def Both (j : Q.all.ι) (q : List (B j) × List (A j)) : Prop := (∀ b ∈ q.1, P' j b) ∧ ∀ a ∈ q.2, P j a

variable (P P' n) in
/-- The other members of the row, in the round `l`. -/
private def Others (p : (Q.round n).all.ι) (q : List (B p.1) × List (A p.1)) : Prop :=
  (q.1.length = p.2.1.n ∧ p.2.1.n + 1 + q.2.length = n (Q.π p.1)) ∧ Both P P' p.1 q

/-- The key with the tag determines the index, and the code determines the member. -/
private theorem keyed_injective {X Θ : Type} {L : X → Type} {R : ∀ x, L x → Prop} {key : X → BinaryTree} {τ : X → Θ}
    {code : ∀ x, L x → BinaryTree} (inj : Function.Injective fun x => (key x, τ x))
    (state : ∀ x q q', R x q → R x q' → code x q = code x q' → q = q') :
    Function.Injective fun y : Σ x, {q // R x q} => (key y.1 ⫶ code y.1 y.2.1, τ y.1) := by
  rintro ⟨x, q, o⟩ ⟨x', q', o'⟩ e
  have keys := cons.inj (Prod.mk.inj e).1
  obtain rfl : x = x' := inj (Prod.ext keys.1 (Prod.mk.inj e).2)
  obtain rfl : q = q' := state _ _ _ o o' keys.2
  rfl

/-- Forgetting the second of two conditions on the members is injective. -/
private theorem forget_injective {X : Type} {L : X → Type} {R S : ∀ x, L x → Prop} :
    Function.Injective fun y : Σ x, {q // R x q ∧ S x q} => (⟨y.1, y.2.1, y.2.2.1⟩ : Σ x, {q // R x q}) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩
  rfl

variable {E : ∀ j, ℕ → Staged (A j) (B j)} (hQ : Q.Ok) (hn : PolyU Q.par n) (hA : Q.Occ A P) (hB : Q.Occ B P')
include hQ hn hA hB

private theorem occ_lists : Q.Occ (fun j => List (B j) × List (A j))
    fun j q => (q.1.length ≤ n (Q.π j) ∧ q.2.length ≤ n (Q.π j)) ∧ Both P P' j q :=
  ((hB.list (hQ.pbd hn.bd)).prod (hA.list (hQ.pbd hn.bd))).mono fun _ _ o => ⟨⟨o.1.1, o.2.1⟩, o.1.2, o.2.2⟩

variable [Extra] [Phase]

/-- One member is taken from those that wait and joins those that are done. -/
private theorem staging_round
    (h : QStg (Q.round n) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1 p.2.1.n) :
    Staging (Q.round n).par rev (κ := Σ p, {q // Others P P' n p q}) (fun p => (Q.round n).π p.1)
      (fun p => Q.all.inp p.1.1 ⫶ enc p.2.1) (fun p => E p.1.1 p.1.2.1.n)
      (when (fun p => P p.1.1) fun p a => tapes [Q.all.inp p.1.1, enc (p.2.1.1, a :: p.2.1.2)])
      (when (fun p => P' p.1.1) fun p b => tapes [Q.all.inp p.1.1, enc (p.2.1.1 ++ [b], p.2.1.2)]) := by
  have lists := (occ_lists hQ hn hA hB).le (Q := Q.round n) Ctx.Le.refl.ext
  have others : (Q.round n).Occ _ (Others P P' n) := lists.mono fun _ _ o => ⟨by have := o.1; omega, o.2⟩
  have take := moves_map h.ok (others.prod h.src).small lists.small (f := fun _ x => (x.1.1, x.2 :: x.1.2)) (by poly)
    (fun hv => ((PolyT.hd hv).cons (PolyT.tl hv).tl).cons (PolyT.tl hv).hd) fun _ _ o =>
      ⟨by have := o.1.1; simp; omega, o.1.2.1, List.forall_mem_cons.2 ⟨o.2, o.1.2.2⟩⟩
  have put := moves_map h.ok (others.prod h.tgt).small lists.small (f := fun _ x => (x.1.1 ++ [x.2], x.1.2)) (by poly)
    (fun hv => ((hv.fst.list_dropLast.mk hv.snd).mk (hv.fst.list_reverse.list_head (h := by simp))).congr (by simp))
      fun _ _ o =>
      ⟨by have := o.1.1; simp; omega, List.forall_mem_append.2 ⟨o.1.2.1, by simpa using o.2⟩, o.1.2.2⟩
  have waiting (x : (Q.round n).all.ι → BinaryTree) : (when (fun p : Σ p, {q // Others P P' n p q} => P p.1.1)
      fun p a => tapes [x p.1, enc (p.2.1.1, a :: p.2.1.2)]).Apart fun p => x p.1 ⫶ enc p.2.1 :=
    apart_when (fun _ _ _ _ e => have ⟨finished, rest⟩ := cons.inj (congrFun e 1)
        congrArg₂ cons (congrFun e 0) (congrArg₂ cons finished (cons.inj rest).2))
      fun _ _ _ o o' e => hA.inj _ _ _ o o' (cons.inj (cons.inj (congrFun e 1)).2).1
  have done (x : (Q.round n).all.ι → BinaryTree) : (when (fun p : Σ p, {q // Others P P' n p q} => P' p.1.1)
      fun p b => tapes [x p.1, enc (p.2.1.1 ++ [b], p.2.1.2)]).Apart fun p => x p.1 ⫶ enc p.2.1 := by
    have last {j j'} {l : List (B j)} {l' : List (B j')} {b b'} (e : enc (l ++ [b]) = enc (l' ++ [b'])) :
        enc l = enc l' ∧ enc b = enc b' := by
      simpa only [codes_eq, List.map_append, List.map_singleton, List.append_singleton_inj] using e
    refine apart_when (fun _ _ _ _ e => ?_) fun _ _ _ o o' e => hB.inj _ _ _ o o' (last (cons.inj (congrFun e 1)).1).2
    obtain ⟨finished, rest⟩ := cons.inj (congrFun e 1)
    exact congrArg₂ cons (congrFun e 0) (congrArg₂ cons (last finished).1 rest)
  have inner := QStg.beside (Q := Q.round n) (P := fun p _ => P p.1) (P' := fun p _ => P' p.1)
    (E := fun p _ => E p.1 p.2.1.n) h.ok others (h.weaken others.small)
  have pairs {A : (Q.round n).all.ι → Type} [∀ p, Enc (A p)] {R : ∀ p, A p → Prop} (o : (Q.round n).Occ A R) :
      (when (fun p : Σ p, {q // Others P P' n p q} => R p.1) fun p a =>
        tapes [(Q.round n).all.inp p.1, enc p.2.1 ⫶ enc a]).Apart fun p => (Q.round n).all.inp p.1 ⫶ enc p.2.1 :=
    apart_when (fun _ _ _ _ e => congrArg₂ cons (congrFun e 0) (cons.inj (congrFun e 1)).1)
      fun _ _ _ r r' e => o.inj _ _ _ r r' (cons.inj (congrFun e 1)).2
  refine (inner.around
    (t₀ := fun (p : Σ p, {q // Others P P' n p q}) a => tapes [(Q.round n).all.inp p.1, enc (p.2.1.1, a :: p.2.1.2)])
    (t₁ := fun (p : Σ p, {q // Others P P' n p q}) b => tapes [(Q.round n).all.inp p.1, enc (p.2.1.1 ++ [b], p.2.1.2)])
    (Runs.comp take.symm fun p : Σ p : Σ p, {q // Others P P' n p q}, {a // P p.1.1 a} =>
      ⟨p.1.1, (p.1.2.1, p.2.1), p.1.2.2, p.2.2⟩)
    (Runs.comp put.symm fun p : Σ p : Σ p, {q // Others P P' n p q}, {b // P' p.1.1 b} =>
      ⟨p.1.1, (p.1.2.1, p.2.1), p.1.2.2, p.2.2⟩) (waiting _) (pairs h.src) (pairs h.tgt)
    (done _)).wrap (w := fun p : Σ p, {q // Others P P' n p q} => enc p.1.2.1)
    (Runs.comp (Moves.round h.ok) fun p : (Σ p, {q // Others P P' n p q}) × BinaryTree => (p.1.1, p.2))
    (fun _ _ e e' => congrArg₂ cons e' (cons.inj e).2) (waiting fun p => Q.all.inp p.1) (done fun p => Q.all.inp p.1)

private theorem staging_rounds
    (h : QStg (Q.round n) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1 p.2.1.n) :
    Staging Q.par rev Q.π Q.all.inp (fun j => .each (n (Q.π j)) fun i => E j i)
      (when (fun j x => ∀ i, P j (x i)) fun j x => tapes [Q.all.inp j, enc (([] : List (B j)), List.ofFn x)])
      (when (fun j x => ∀ i, P' j (x i)) fun j x => tapes [Q.all.inp j, enc (List.ofFn x, ([] : List (A j)))]) := by
  let M := when (Both P P') fun j q => tapes [Q.all.inp j, enc q]
  have apart : M.Apart Q.all.inp := apart_when (fun _ _ _ _ e => congrFun e 0) fun _ _ _ o o' e =>
    have ⟨finished, rest⟩ := cons.inj (congrFun e 1)
    Prod.ext (list_inj hB o.1 o'.1 finished) (list_inj hA o.2 o'.2 rest)
  refine (Taped.Stages.rounds (staging_round hQ hn hA hB h) (fun _ => Wired.Off.nil.rounds hn)
    (T := fun _ j x => M j ([], .ofFn x)) (T' := fun _ j x => M j (.ofFn x, []))
      fun _ i D _ hD X Θ φ τ inj => ?_).contents
    (fun _ _ _ => when_congr (by simp [Both]) rfl) fun _ _ _ => when_congr (by simp [Both]) rfl
  let ψ x := (φ x).1
  have hi x : Q.π (ψ x) = i := (φ x).2
  let L := Seats.places (fun j q => (M j q).map lay) ψ τ
  suffices ∀ N : X → ℕ, N = (fun _ => n i) → Compiles _ ((List.range (n i)).flatMap D)
      (fun x => .each (N x) fun l => E (ψ x) l) (fun a => L ⟨a.1, [], .ofFn a.2⟩)
      fun b => L ⟨b.1, .ofFn b.2, []⟩ from this _ (funext fun x => congrArg n (hi x))
  rintro _ rfl
  refine .each (M := L) (apart.lay.inj inj) fun l hl => ?_
  let Y := Σ x, {q // (q.1.length = l ∧ l + 1 + q.2.length = n i) ∧ Both P P' (ψ x) q}
  have round :=
    hD l hl Y Θ (fun y => ⟨⟨⟨ψ y.1, ⟨l⟩, hl.trans_eq (congrArg n (hi y.1).symm)⟩,
      y.2.1, by simpa only [Others, hi] using y.2.2⟩, Sigma.subtype_ext (hi y.1) rfl⟩) (fun y => τ y.1)
    (keyed_injective (code := fun _ q => enc q) inj fun _ _ _ o o' e =>
      apart.state _ _ _ _ (when_eq_some.2 ⟨o.2, rfl⟩) (when_eq_some.2 ⟨o'.2, congrArg (tapes [_, ·]) e.symm⟩))
  refine .occurring (X' := Y) (fun y => ⟨y.1, y.2.1, y.2.2.1⟩) forget_injective ?_ ?_ ?_
  · convert round using 2 with a b
    · exact congrArg (Option.map _ <| Option.map _ ·) (when_congr (by have := a.1.2.2.2; simp_all [Both]) rfl)
    · exact congrArg (Option.map _ <| Option.map _ ·) (when_congr (by have := b.1.2.2.2; simp_all [Both, or_imp]) rfl)
  · refine fun a ha => Option.map_eq_none_iff.2 (Option.map_eq_none_iff.2 (ite_eq_right fun o =>
      ha ⟨⟨a.1.1, a.1.2.1, a.1.2.2, o.1, ?_⟩, rfl⟩))
    exact fun x hx => o.2 x (List.mem_cons_of_mem _ hx)
  · refine fun b hb => Option.map_eq_none_iff.2 (Option.map_eq_none_iff.2 (ite_eq_right fun o =>
      hb ⟨⟨b.1.1, b.1.2.1, b.1.2.2, ?_, o.2⟩, rfl⟩))
    exact fun x hx => o.1 x (List.mem_append_left _ hx)

/-- `E j 0 ⊗ … ⊗ E j (n - 1)` -/
theorem QStg.each (h : QStg (Q.round n) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1 p.2.1.n) :
    QStg Q rev (fun j x => ∀ i, P j (x i)) (fun j x => ∀ i, P' j (x i)) fun j => .each (n (Q.π j)) fun i => E j i := by
  have lists := occ_lists hQ hn hA hB
  have src := hA.row hQ hn
  have tgt := hB.row hQ hn
  have first := moves_map hQ src.small lists.small (f := fun _ x => ([], .ofFn x)) (.mk .nil Poly.var.ofFn_fun)
    (fun hv => .of_ofFn hv.snd) fun _ _ o => by simpa [Both] using o
  have last := moves_map hQ tgt.small lists.small (f := fun _ x => (.ofFn x, [])) (.mk Poly.var.ofFn_fun .nil)
    (fun hv => .of_ofFn hv.fst) fun _ _ o => by simpa [Both] using o
  refine ⟨hQ, src, tgt, (staging_rounds hQ hn hA hB h).around first last src.apart ?_ ?_ tgt.apart⟩
  · exact apart_when (fun _ _ _ _ e => congrFun e 0) fun _ _ _ o o' e => List.ofFn_injective
      (list_inj hA (by simpa using o) (by simpa using o') (cons.inj (congrFun e 1)).2)
  · exact apart_when (fun _ _ _ _ e => congrFun e 0) fun _ _ _ o o' e => List.ofFn_injective
      (list_inj hB (by simpa using o) (by simpa using o') (cons.inj (congrFun e 1)).1)

end QL
