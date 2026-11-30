/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Staged.Taped

/-! # Uniform circuits on tapes, and stage by stage -/

public section

namespace QL

open Matrix Staged

/-! ## Uniform circuits on tapes carry out staged circuits -/

section
variable [Extra]

/-- Circuits on tapes; nothing is hidden. -/
@[expose, reducible] noncomputable def Taped.short [Phase] (I : Type) : Taped I where
  P := Circ Wire
  E := PUnit
  H _ := Unit
  good _ _ := True
  ops _ _ := Gate.ops Wire False
  twice _ _ l := by simp only [Gate.run_ops, Gate.adj_ops, Circ.act_adj_adj]
  list _ D := D
  append := (· ++ ·)
  list_append _ _ _ := rfl
  adj := Circ.adj
  list_adj _ _ _ := rfl
  seat _ y _ := y
  blank _ := ()
  seat_inj _ _ _ _ _ e := ⟨e, rfl⟩
  wire _ := id
  wire_inj _ := Function.injective_id
  bit _ _ _ _ _ := rfl
  row _ _ _ row := row.map Lined.keeps_id
  small := id
  plain_small _ _ _ g _ := Acts.Plain.plain g
  run_small _ _ _ _ _ _ run _ := by rwa [Gate.run_ops]
  undo_small _ _ _ wf ψ := by simp only [Gate.run_ops, Gate.adj_ops, id, wf.act_adj_act]
  moved t D := D.on (Wire.tapes t)
  hom_moved _ _ _ t inj := ⟨_, _, _, (Gate.moved (kept := ⊥) (kept' := ⊥) (Wire.tapes_injective inj)
    (Lined.keeps_tapes t) (fun _ => .rfl) id).hom, fun _ => List.map_eq_flatMap, fun _ _ _ => rfl⟩

/-- Uniform circuits that write on no tape with `spared`. -/
@[expose] def Wired.Off [Allowed] [Phase] (Γ : Ctx) (spared : ℕ → Prop) (D : Γ.ι → Circ Wire) : Prop :=
  Wired Γ D ∧ (∀ i, (D i).WF) ∧ ∀ i, ∀ γ ∈ D i, ∀ w ∈ γ.targets, ¬spared w.tape

/-- A uniform circuit carries out `C k`, from the contents `T` of the tapes to `T'`. -/
abbrev Staging [Allowed] [Phase] (Γ : Ctx) (rev : Prop) {κ : Type} (φ : κ → Γ.ι) (key : κ → BinaryTree)
    {A B : κ → Type} (C : ∀ k, Staged (A k) (B k)) (T : Contents A) (T' : Contents B) (spared : ℕ → Prop := ⊥) : Prop :=
  (Taped.short Γ.ι).Stages (Wired.Off Γ spared) rev (fun _ => φ) (fun _ => key) (fun _ => C) (fun _ => T)
    (fun _ _ _ => ())
    (fun _ => T') fun _ _ _ => ()

omit [Extra] in
theorem Wired.nil {Γ : Ctx} : Wired Γ fun _ => [] := ⟨.nil, .rows 0 (.const 0) (.const 0) (by simp [Circ.wires])⟩

variable [Phase] {Γ Δ : Ctx} {rev : Prop} {κ : Type} {φ : κ → Γ.ι} {key : κ → BinaryTree} {A B : κ → Type}
  {C : ∀ k, Staged (A k) (B k)} {T : Contents A} {T' : Contents B}
  {D D' : Γ.ι → Circ Wire}

namespace Wired.Off

omit [Extra] in
theorem of [Allowed] (wired : Wired Γ D) (wf : ∀ i, (D i).WF) : Wired.Off Γ ⊥ D := ⟨wired, wf, fun _ _ _ _ _ => id⟩

theorem nil : Wired.Off Γ ⊥ fun _ => [] := of .nil fun _ => Circ.wf_nil

theorem append (h : Wired.Off Γ ⊥ D) (h' : Wired.Off Γ ⊥ D') : Wired.Off Γ ⊥ fun i => D i ++ D' i :=
  of (h.1.append h'.1) fun i => Circ.wf_append.2 ⟨h.2.1 i, h'.2.1 i⟩

theorem moved (h : Wired.Off Γ ⊥ D) {s t : ℕ} (hst : s ≠ t ∧ s < 4 ∧ t < 4) :
    Wired.Off Γ (fun n => n < 4 ∧ n ≠ s ∧ n ≠ t) fun i => (D i).on (Wire.tapes (retape s t)) := by
  refine ⟨h.1.tapes hst.2.1 hst.2.2, fun i => (h.2.1 i).on (Wire.tapes_injective (retape_injective hst)),
    fun i => List.forall_mem_map.2 fun γ _ w hw => ?_⟩
  obtain ⟨⟨x, _⟩, -, rfl⟩ := List.mem_map.1 (γ.targets_map _ ▸ hw)
  simp only [Wire.tapes]
  grind

theorem wraps : (Taped.short Γ.ι).Wraps (Wired.Off Γ ⊥) (Wired.Off Γ ⊥) where
  moved hst h := of (h.moved hst).1 (h.moved hst).2.1
  around h wired wf wired' wf' := (of wired wf).append (h.append (of wired' wf'))
  undoing h wired wf := of (wired.undoing h.1) ((of wired wf).append (h.append (of wired.adj fun i => (wf i).adj))).2.1

theorem rounds {n : Γ.ι → ℕ} (hn : PolyU Γ n) {G} (h₀ : Wired.Off Γ ⊥ D)
    (h : Wired.Off (Γ.ext (fun _ => UnaryNumber) fun i l => l.n < n i) ⊥ G) : ∃ D', Wired.Off Γ ⊥ D' ∧ ∀
      (_ : PUnit.{2}) i,
      D' i = D i ++ (List.range (n i)).flatMap fun l => if hl : l < n i then G ⟨i, ⟨l⟩, hl⟩ else [] :=
  have ⟨_, hD, wired, wf⟩ := h.1.rounds hn h.2.1
  ⟨_, h₀.append (of wired wf), fun _ i => congrArg _ (List.flatMap_congr fun l hl => by simp [← hD, List.mem_range.1
    hl])⟩

end Wired.Off

theorem Seats.Apart.short (h : T.Apart key) (b) : (Taped.short Γ.ι).Apart (b := b) key T fun _ _ => () :=
  .intro h.key fun _ _ _ _ e e' _ => h.state _ _ _ _ e e'

namespace Staging

/-- The gates, and what they carry out. -/
theorem exists_gates {_ : Allowed} (h : Staging Γ rev φ key C T T') : ∃ D, Wired Γ D ∧ (∀ i, (D i).WF) ∧ ∀ i,
    (Gate.ops Wire False).Enacts rev (D i) (X := {k // φ k = i}) (key ·) (C ·) (fun k a => (T k a).map lay)
      fun k b => (T' k b).map lay := Exists.imp (fun _ h => ⟨h.1.1, h.1.2.1, fun i => h.2 ⟨⟩ i trivial⟩) h

theorem of_gates {_ : Allowed} (wired : Wired Γ D) (wf : ∀ i, (D i).WF) (h : ∀ i,
    (Gate.ops Wire False).Enacts rev (D i) (X := {k // φ k = i}) (key ·) (C ·) (fun k a => (T k a).map lay)
      fun k b => (T' k b).map lay) : Staging Γ rev φ key C T T' := ⟨D, .of wired wf, fun _ i _ => h i⟩

theorem _root_.QL.Seats.Apart.lay (h : T.Apart key) : Seats.Apart key fun k a => (T k a).map lay :=
  h.short (Γ := Ctx.of Unit) ⟨⟩

/-- `C` is carried out before `E` and undone after it; its gates are written once. -/
theorem undoing {E : ∀ k, Staged (B k) (B k)} (h : Staging Γ True φ key C T T') (h' : Staging Γ rev φ key E T' T') :
    Staging Γ rev φ key (fun k => C k ⨾ (E k ⨾ (C k).adj)) T T :=
  have ⟨_, p, w, c⟩ := h.exists_gates; have ⟨_, p', w', c'⟩ := h'.exists_gates
  of_gates (p.undoing p') (fun i => Circ.wf_append.2 ⟨w i, Circ.wf_append.2 ⟨w' i, (w i).adj⟩⟩) fun i =>
    ((c i).forget fun _ => trivial).seq
      ((c' i).seq (((c i).adj ((Taped.short Γ.ι).twice ⟨⟩ i)).forget fun _ => trivial))

/-- The parameters are computed from other parameters. -/
theorem via (h : Staging Γ rev φ key C T T') {g : Δ.ι → Γ.ι} (hg : Δ.Le Γ g) {φ' : κ → Δ.ι} (e : ∀ k, φ k = g (φ' k)) :
    Staging Δ rev φ' key C T T' :=
  Taped.Stages.via h (fun _ => e) fun _ m => .of (m.1.le hg) fun _ => m.2.1 _

/-- The tape `s` holds the tree `v a`; the others hold the same for basis states that are alike. -/
theorem only {v : ∀ k, A k → BinaryTree} {alike : ∀ k, A k → A k → Prop} (s : ℕ) (apart : T.Apart key)
    (h : ∀ k a, ∀ u ∈ T k a, u s = v k a)
    (others : ∀ k a a', alike k a a' → ∀ u ∈ T k a, ∀ u' ∈ T k a', ∀ n ≠ s, u n = u' n) :
    Staging Γ rev φ key (fun k => .only (fun a => (v k a).bitAt) (alike k)) T T := by
  refine of_gates .nil (fun _ => Circ.wf_nil) fun i X Θ ψ τ inj => .only ⟨rfl, (apart.lay.comp _).inj inj, ?_, ?_⟩
  · rintro ⟨n, m⟩
    refine (em (n = s)).imp (fun one => ⟨([], m), fun a _ hy => ?_⟩) ?_
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans hy)
      simp [lay, one, h _ _ u hu, BinaryTree.bitAt, BinaryTree.subtree]
    · rintro other _ _ (⟨_, _, ⟨⟩⟩ | ⟨_, _, near⟩) _ hy _ hy'
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans hy)
      obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans hy')
      simp only [Gate.bit_ops, id, Function.comp, lay, others _ _ _ near u hu u' hu' n other]
  · rintro _ _ (⟨_, _, ⟨⟩⟩ | _) _ hy _ hy'
    obtain ⟨u, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨u', -, rfl⟩ := Option.map_eq_some_iff.1 hy'
    exact ⟨rfl, trivial⟩

/-- The second tape, on which no gate writes, holds `v a` before and `v' b` after the circuit. -/
theorem guarded {spared} (h : Staging Γ rev φ key C T T' spared) (second : spared 1) {v : ∀ k, A k → BinaryTree}
    {v' : ∀ k, B k → BinaryTree} (held : ∀ k a, ∀ u ∈ T k a, u 1 = v k a) (held' : ∀ k b, ∀ u ∈ T' k b, u 1 = v' k b) :
    Staging Γ rev φ key (fun k => .guarded (v k) (v' k) (C k)) T T' := by
  have guards {D} (off : Wired.Off Γ spared D) {A : κ → Type} {T : Contents A} {v : ∀ k, A k → BinaryTree}
      (held : ∀ k a, ∀ u ∈ T k a, u 1 = v k a) i {X Θ : Type} (ψ : X → {k // φ k = i}) (τ : X → Θ) :
      ((Gate.ops Wire False).hardware Θ rev).guards (D i) (fun a : Σ x, A (ψ x) => v _ a.2)
        (Seats.places (fun (k : {k // φ k = i}) a => (T k a).map lay) ψ τ) := by
    rintro _ ⟨⟩
    refine ⟨fun n => some ⟨1, n⟩, none, ⟨Lined.straight_of fun _ => ⟨rfl, rfl⟩, nofun⟩,
      fun _ _ _ e e' => by simpa using e.trans e'.symm, ?_, fun ⟨x, a⟩ _ hy => ?_⟩
    · rintro n _ ⟨⟩ γ hγ hit
      exact off.2.2 i γ hγ _ hit second
    · obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans hy)
      exact fun n _ => congrArg (·.prefixCode.getD n false) (held _ _ u hu)
  exact h.imp (fun _ m => .of m.1 m.2.1) fun _ _ i m h X Θ ψ τ inj =>
    .guarded (h X Θ ψ τ inj) (guards m held i ψ τ) (guards m held' i ψ τ)

end Staging

end

/-! ## Uniform circuits, stage by stage (P01 Definition A.8, Convention A.9, Fact A.10 (a))

`QStg Q rev P P' C`: a uniform family of unitary circuits carries out the staged circuit `C j` on the basis states with
`P j`, which are held in their encodings; afterward only basis states with `P' j` occur. If `rev` holds, the inverse
family carries out the inverse circuit. -/

open QL.BinaryTree

section When

variable {Γ : Ctx} {rev : Prop} {κ : Type} {φ : κ → Γ.ι} {key : κ → BinaryTree} {A B : κ → Type} {P : ∀ k, A k → Prop}
  {P' : ∀ k, B k → Prop} {t t₀ : ∀ k, A k → ℕ → BinaryTree} {t' t₁ : ∀ k, B k → ℕ → BinaryTree}
  {C : ∀ k, Staged (A k) (B k)}

open Classical in
/-- The basis states with `P` occur, and the tapes hold `t`. -/
@[expose] noncomputable def Contents.when (P : ∀ k, A k → Prop) (t : ∀ k, A k → ℕ → BinaryTree) : Contents A :=
  fun k a => if P k a then some (t k a) else none

namespace Contents

theorem when_eq_some {k a u} : when P t k a = some u ↔ P k a ∧ t k a = u := by simp [when]

theorem isSome_when {k a} : (when P t k a).isSome ↔ P k a := by simp [when]

theorem map_when {k a} {f : (ℕ → BinaryTree) → ℕ → BinaryTree} (e : f (t k a) = t₀ k a) :
    (when P t k a).map f = when P t₀ k a := by
  simp only [when, ← e]; split <;> rfl

theorem when_congr {κ' : Type} {A' : κ' → Type} {R : ∀ k, A' k → Prop} {u : ∀ k, A' k → ℕ → BinaryTree} {k a k' a'}
    (h : P k a ↔ R k' a') (e : t k a = u k' a') : when P t k a = when R u k' a' := by
  simp only [when, e]
  congr 1
  exact propext h

theorem apart_when (keys : ∀ k a k' a', t k a = t k' a' → key k = key k')
    (states : ∀ k a a', P k a → P k a' → t k a = t k a' → a = a') : (when P t).Apart key :=
  ⟨fun _ _ _ _ _ h h' => keys _ _ _ _ ((when_eq_some.1 h).2.trans (when_eq_some.1 h').2.symm), fun _ _ _ _ h h' =>
    states _ _ _ (when_eq_some.1 h).1 (when_eq_some.1 h').1 ((when_eq_some.1 h).2.trans (when_eq_some.1 h').2.symm)⟩

end Contents

open Contents

variable [Phase]

/-- A uniform circuit takes the basis state `a` to `f a`; if `rev` holds, what occurs afterward is the image. -/
theorem Staging.map [Extra] {f : ∀ k, A k → B k} (maps : ∀ k a, P k a → P' k (f k a))
    (runs : Runs Γ (κ := Σ k, {a // P k a}) (fun p => φ p.1) (fun p => .ket (lay (t p.1 p.2)))
      fun p => .ket (lay (t' p.1 (f p.1 p.2)))) (apart : (when P' t').Apart key)
    (back : rev → (when P t).Apart key ∧ ∀ k b, P' k b → ∃ a, P k a ∧ ∀ a', f k a' = b ↔ a' = a) :
    Staging Γ rev φ key (fun k => .map (f k)) (when P t) (when P' t') := by
  obtain ⟨D, wired, wf, run⟩ := runs
  refine .of_gates wired wf fun i => .map ⟨fun k a _ hy => ?_, fun g _ => Acts.Plain.plain g, apart.lay.comp _, fun r =>
    ⟨(Taped.short Γ.ι).undo_small ⟨⟩ i (wf i), (back r).1.lay.comp _, fun k b => by
      simpa only [Option.isSome_map, isSome_when] using (back r).2 k b⟩⟩
  obtain ⟨_, hu, rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨o, rfl⟩ := when_eq_some.1 hu
  exact ⟨_, congrArg _ (when_eq_some.2 ⟨maps _ a o, rfl⟩), by simpa only [Gate.run_ops, k.2] using run ⟨k, a, o⟩⟩

private theorem shifts [Extra]
    (runs : Runs Γ (κ := Σ k, {a // P k a}) (fun p => φ p.1) (fun p => .ket (lay (t₀ p.1 p.2)))
      fun p => .ket (lay (t p.1 p.2))) (a₀ : rev → (when P t₀).Apart key) (a : (when P t).Apart key) :
    (Taped.short Γ.ι).Shifting rev (fun _ => φ) (fun _ => key) (fun _ _ _ => ()) (fun _ => when P t₀)
      fun _ => when P t :=
  runs.imp fun _ m => ⟨m.1, m.2.1, fun _ k a _ hv =>
    have ⟨o, e⟩ := when_eq_some.1 hv; ⟨_, when_eq_some.2 ⟨o, rfl⟩, e ▸ m.2.2 ⟨k, a, o⟩⟩, a.short,
    fun r b => ⟨(a₀ r).short b, by simp [isSome_when]⟩⟩

/-- The registers are moved before and after. -/
theorem Staging.around [Extra] (h : Staging Γ rev φ key C (when P t) (when P' t'))
    (first : Runs Γ (κ := Σ k, {a // P k a}) (fun p => φ p.1) (fun p => .ket (lay (t₀ p.1 p.2)))
      fun p => .ket (lay (t p.1 p.2)))
    (last : Runs Γ (κ := Σ k, {b // P' k b}) (fun p => φ p.1) (fun p => .ket (lay (t₁ p.1 p.2)))
      fun p => .ket (lay (t' p.1 p.2)))
    (a₀ : (when P t₀).Apart key) (a : (when P t).Apart key) (a' : (when P' t').Apart key)
    (a₁ : (when P' t₁).Apart key) : Staging Γ rev φ key C (when P t₀) (when P' t₁) :=
  .shifted Wired.Off.wraps h (shifts first (fun _ => a₀) a) (shifts last.symm (fun _ => a') a₁)

/-- One circuit `m` runs first and is undone afterward; it is written once. -/
theorem Staging.between [Extra] (h : Staging Γ rev φ key C (when P t) (when P' t')) {μ : Type} {ψ : μ → Γ.ι}
    {u u' : μ → Amp Wire} (m : Runs Γ ψ u u') (uses : ∀ {w}, Runs (Γ.on w) ψ u u' →
      Runs (Γ.on w) (κ := Σ k, {a // P k a}) (fun p => φ p.1) (fun p => .ket (lay (t₀ p.1 p.2)))
        (fun p => .ket (lay (t p.1 p.2))) ∧
      Runs (Γ.on w) (κ := Σ k, {b // P' k b}) (fun p => φ p.1) (fun p => .ket (lay (t₁ p.1 p.2)))
        fun p => .ket (lay (t' p.1 p.2)))
    (a₀ : (when P t₀).Apart key) (a : (when P t).Apart key) (a' : (when P' t').Apart key)
    (a₁ : (when P' t₁).Apart key) : Staging Γ rev φ key C (when P t₀) (when P' t₁) :=
  have ⟨D, wired, wf, acts⟩ := m
  have held : Runs (Γ.holding fun i => enc (D i)) ψ u u' := ⟨D, ⟨wired.1.held, (wired.le .holding).2⟩, wf, acts⟩
  ((h.via .holding fun _ => rfl).around (uses held).1 (uses held).2 a₀ a a' a₁).via
    (.on (Computes.inp.cons wired.1.computes)) fun _ => rfl

open Classical in
/-- The codes `v a` of the basis states with `P`. -/
@[expose] noncomputable def Codes.ite {E : Type 1} (P : ∀ k, A k → Prop) (v : ∀ k, A k → BinaryTree) :
    Codes (E := E) fun _ => A := fun _ k a => if P k a then some (v k a) else none

omit [Phase] in
theorem Codes.ite_on {E : Type 1} {v : ∀ k, A k → BinaryTree} (u : κ → BinaryTree → ℕ → BinaryTree) :
    (Codes.ite (E := E) P v).on (fun _ => u) = fun _ => when P fun k a => u k (v k a) := funext₃ fun _ _ _ => by
  unfold when Codes.on Codes.ite; split <;> rfl

/-- `Taped.Stages.wrap` for circuits. -/
theorem Staging.wrap [Extra] {x y w key' : κ → BinaryTree} {v : ∀ k, A k → BinaryTree} {v' : ∀ k, B k → BinaryTree}
    (h : Staging Γ rev φ key C (when P fun k a => tapes [y k, v k a]) (when P' fun k b => tapes [y k, v' k b]))
    (m : Runs Γ (κ := κ × BinaryTree) (fun p => φ p.1) (fun p => .ket (lay (tapes [x p.1, p.2])))
      fun p => .ket (lay (tapes [x p.1, p.2, w p.1, y p.1])))
    (keys : ∀ k k', key k = key k' → x k = x k' → key' k = key' k')
    (a : (when P fun k a => tapes [x k, v k a]).Apart key') (a' : (when P' fun k b => tapes [x k, v' k b]).Apart key') :
    Staging Γ rev φ key' C (when P fun k a => tapes [x k, v k a]) (when P' fun k b => tapes [x k, v' k b]) := by
  have := Taped.Stages.wrap Wired.Off.wraps (α := .ite P v) (β := .ite P' v') (j := fun _ k => k) (key := fun _ => key)
    (key' := fun _ => key') (η := fun _ _ _ => ()) (η' := fun _ _ _ => ()) (C := fun _ => C) (rev := rev) (m := m)
    (hj := fun _ _ => rfl) (keys := fun _ => keys)
  simp only [Codes.ite_on] at this
  exact this h a.short a'.short

end When

variable {Q Q' : QCtx} {rev : Prop} {A B C D : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (C j)]
  [∀ j, Enc (D j)]

/-- The basis states with `P j` are held by polynomially many qubits, in different ways. -/
structure QCtx.Occ (Q : QCtx) (A : Q.all.ι → Type) [∀ j, Enc (A j)] (P : ∀ j, A j → Prop) : Prop where
  small : Small Q.all A P
  inj : ∀ j a a', P j a → P j a' → enc a = enc a' → a = a'

/-- The input lies on the first tape, the register on the second. -/
noncomputable abbrev QCtx.held (Q : QCtx) {A : Q.all.ι → Type} [∀ j, Enc (A j)] (P : ∀ j, A j → Prop) : Contents A :=
  .when P fun j a => tapes [Q.all.inp j, enc a]

namespace QCtx.Occ

variable {P P₁ : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop}

theorem of_small [∀ j, Enc.Injective (A j)] (h : Small Q.all A P) : Q.Occ A P :=
  ⟨h, fun _ _ _ _ _ e => Enc.Injective.inj e⟩

theorem apart (h : Q.Occ A P) {x : Q.all.ι → BinaryTree} :
    (Contents.when P fun j a => tapes [x j, enc a]).Apart x :=
  Contents.apart_when (fun _ _ _ _ e => congrFun e 0) fun _ _ _ p p' e => h.inj _ _ _ p p' (congrFun e 1)

theorem mono (h : Q.Occ A P) (le : ∀ j a, P₁ j a → P j a) : Q.Occ A P₁ :=
  ⟨h.small.mono le, fun _ _ _ p p' => h.inj _ _ _ (le _ _ p) (le _ _ p')⟩

theorem le {A : Q'.all.ι → Type} [∀ j, Enc (A j)] {P : ∀ j, A j → Prop} (h : Q'.Occ A P) {φ : Q.all.ι → Q'.all.ι}
    (hφ : Q.all.Le Q'.all φ) : Q.Occ (fun j => A (φ j)) fun j => P (φ j) := ⟨h.small.le hφ, fun _ => h.inj _⟩

theorem weaken (h : Q.Occ A P) : (Q.ext B P').Occ (fun p => A p.1) fun p => P p.1 := h.le Ctx.Le.refl.ext

theorem sigma {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] {R : ∀ j, C j → Prop} {P : ∀ j c, A j c → Prop}
    (hC : Q.Occ C R) (h : (Q.ext C R).Occ (fun p => A p.1 p.2.1) fun p => P p.1 p.2.1) :
    Q.Occ (fun j => Σ c, A j c) fun j x => R j x.1 ∧ P j x.1 x.2 := by
  obtain ⟨_, hm, le⟩ := h.small
  obtain ⟨_, hm, le'⟩ := hm.of_ext hC.small
  obtain ⟨_, hc, le''⟩ := hC.small
  refine ⟨.of_le (hc.add hm) fun j p o => Nat.add_le_add (le'' j p.1 o.1) ((le ⟨j, p.1, o.1⟩ p.2 o.2).trans (le' ..)),
    ?_⟩
  rintro j ⟨c, a⟩ ⟨c', a'⟩ o o' e
  obtain rfl := hC.inj j c c' o.1 o'.1 (cons.inj e).1
  exact congrArg _ (h.inj ⟨j, c, o.1⟩ a a' o.2 o'.2 (cons.inj e).2)

theorem prod (h : Q.Occ A P) (h' : Q.Occ B P') : Q.Occ (fun j => A j × B j) fun j x => P j x.1 ∧ P' j x.2 :=
  ⟨h.small.prod h'.small, fun _ _ _ o o' e =>
    Prod.ext (h.inj _ _ _ o.1 o'.1 (cons.inj e).1) (h'.inj _ _ _ o.2 o'.2 (cons.inj e).2)⟩

theorem unit : Q.Occ (fun _ => Unit) fun _ _ => True := ⟨QCtx.Reg.unit, fun _ _ _ _ _ _ => rfl⟩

/-- One bound for the registers of all rounds. -/
theorem _root_.QL.Small.rounds_le (hQ : Q.Ok) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n) {S : Q.all.ι → ℕ → Type}
    [∀ j l, Enc (S j l)] {P : ∀ j l, S j l → Prop} (h₀ : Small Q.all (S · 0) (P · 0))
    (h : Small (Q.round n).all (fun p => S p.1 (p.2.1.n + 1)) fun p => P p.1 (p.2.1.n + 1)) :
    Q.all.Bdd fun j m => ∀ l ≤ n (Q.π j), ∀ s, P j l s → leafCount s ≤ m := by
  obtain ⟨_, h0, le₀⟩ := h₀
  obtain ⟨_, hm, le⟩ := h
  obtain ⟨_, hm, le'⟩ := hm.of_ext (.of_le (hQ.pbd hn.bd) fun _ l hl => (size_ofUnary l.n).trans_le hl)
  refine ⟨_, h0.add hm, fun j => ?_⟩
  rintro (_ | l) hl s occurs
  exacts [(le₀ j s occurs).trans (Nat.le_add_right ..),
    ((le ⟨j, ⟨l⟩, hl⟩ s occurs).trans (le' ..)).trans (Nat.le_add_left ..)]

/-- The register after `n` rounds. -/
theorem rounds (hQ : Q.Ok) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n) {S : Q.all.ι → ℕ → Type} [∀ j l, Enc (S j l)]
    {P : ∀ j l, S j l → Prop} (h₀ : Q.Occ (S · 0) (P · 0))
    (h : (Q.round n).Occ (fun p => S p.1 (p.2.1.n + 1)) fun p => P p.1 (p.2.1.n + 1)) :
    Q.Occ (fun j => S j (n (Q.π j))) fun j => P j (n (Q.π j)) :=
  have ⟨_, hm, le⟩ := Small.rounds_le hQ hn h₀.small h.small
  have inj j : ∀ l ≤ n (Q.π j), ∀ a a', P j l a → P j l a' → enc a = enc a' → a = a'
    | 0, _ => h₀.inj j
    | l + 1, hl => h.inj ⟨j, ⟨l⟩, hl⟩
  ⟨.of_le hm fun j => le j _ le_rfl, fun j => inj j _ le_rfl⟩

end QCtx.Occ

theorem Moves.of_inverse [Extra] [Phase] {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} (hQ : Q.Ok) (hA : Small Q.all A P)
    (hB : Small Q.all B P') {f : ∀ j, A j → B j} (g : ∀ j, B j → A j) (hf : Poly (Q.all.ext A P) fun p => f p.1 p.2.1)
    (hg : Poly (Q.all.ext B fun j b => ∃ a, P j a ∧ f j a = b) fun p => g p.1 p.2.1)
    (gf : ∀ j a, P j a → g j (f j a) = a) (maps : ∀ j a, P j a → P' j (f j a)) : Moves (Q.ext A P) id
      (fun p => tapes [Q.all.inp p.1, enc p.2.1]) fun p => tapes [Q.all.inp p.1, enc (f p.1 p.2.1)] :=
  .map hQ hA hB hf (PolyT.congr (PolyT.le hg ((Ctx.Le.refl.ext.cut hf fun p => ⟨_, p.2.2, rfl⟩).pull (π := fun p => p)
    .inp)) fun p => congrArg enc (gf _ _ p.2.2)) maps

/-- A uniform unitary circuit carries out `E j`. -/
structure QStg [Extra] [al : Allowed] [Phase] (Q : QCtx) (rev : Prop) {A B : Q.all.ι → Type} [∀ j, Enc (A j)]
    [∀ j, Enc (B j)] (P : ∀ j, A j → Prop) (P' : ∀ j, B j → Prop) (E : ∀ j, Staged (A j) (B j)) : Prop where
  ok : Q.Ok
  src : Q.Occ A P
  tgt : Q.Occ B P'
  built : Staging Q.par rev Q.π Q.all.inp E (Q.held P) (Q.held P')

theorem QStg.le [Extra] {al al' : Allowed} [Phase] {Q : QCtx} {rev} {A B : Q.all.ι → Type} [∀ j, Enc (A j)]
    [∀ j, Enc (B j)] {P P'} {E : ∀ j, Staged (A j) (B j)} (h : QStg (al := al) Q rev P P' E)
      (le : ∀ f b, al.ok f b → al'.ok f b) :
    QStg (al := al') Q rev P P' E := by
  obtain ⟨ok, src, tgt, D, m, run⟩ := h
  exact ⟨ok, src, tgt, D, .of m.1 fun i => (m.2.1 i).le le, run⟩

/-- A uniform family of unitary circuits, built from the parameters in polynomial time, reads its input from the input
register and applies `U j`; ancillas begin and end in `|0⟩`, and basis states are held in their codes, which are
injective (P01 Convention A.9: Input, Distances, Registers). -/
@[expose] def QOp [Extra] [Phase] (Q : QCtx) {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)]
    (U : ∀ j, Matrix (B j) (A j) ℂ) : Prop := QStg Q False ⊤ ⊤ fun j => .step (U j)

/-- A uniform unitary circuit maps `|0⟩` to `ψ j ⊗ |0⟩`. -/
abbrev QState [Extra] [Phase] (Q : QCtx) {A : Q.all.ι → Type} [∀ j, Enc (A j)] (ψ : ∀ j, A j → ℂ) : Prop :=
  QOp Q fun j => replicateCol Unit (ψ j)

namespace QStg

variable [Extra] [Phase] {P P₁ : ∀ j, A j → Prop} {P' P₁' : ∀ j, B j → Prop} {P'' : ∀ j, C j → Prop}
  {E E₁ : ∀ j, Staged (A j) (B j)} {E' : ∀ j, Staged (B j) (C j)}

theorem congr (h : QStg Q rev P P' E) (e : ∀ j, E j = E₁ j) : QStg Q rev P P' E₁ := funext e ▸ h

theorem iff (h : QStg Q rev P P' E) (src : ∀ j a, P j a ↔ P₁ j a) (tgt : ∀ j b, P' j b ↔ P₁' j b) :
    QStg Q rev P₁ P₁' E := by
  obtain rfl : P = P₁ := funext₂ fun j a => propext (src j a)
  obtain rfl : P' = P₁' := funext₂ fun j b => propext (tgt j b)
  exact h

/-- The segments together apply the operator of the circuit. -/
theorem fused (h : QStg Q rev P P' E) {U : ∀ j, Matrix (B j) (A j) ℂ} (e : ∀ j, (E j).mat = U j) :
    QStg Q rev P P' fun j => .step (U j) :=
  funext e ▸ ⟨h.ok, h.src, h.tgt, h.built.fuse⟩

theorem oneWay {_ : Allowed} (h : QStg Q True P P' E) : QStg Q rev P P' E :=
  ⟨h.ok, h.src, h.tgt, h.built.forget fun _ => trivial⟩

theorem seq (h : QStg Q rev P P' E) (h' : QStg Q rev P' P'' E') : QStg Q rev P P'' fun j => E j ⨾ E' j :=
  ⟨h.ok, h.src, h'.tgt, h.built.seq h'.built fun _ _ => .append⟩

/-- The inverse circuit. -/
theorem adj (h : QStg Q True P P' E) : QStg Q rev P' P fun j => (E j).adj :=
  oneWay ⟨h.ok, h.tgt, h.src, h.built.adj fun _ m => .of m.1.adj fun i => (m.2.1 i).adj⟩

/-- `E` is carried out before `V` and undone after it. -/
theorem undoing {V : ∀ j, Staged (B j) (B j)} (h : QStg Q True P P' E) (h' : QStg Q rev P' P' V) :
    QStg Q rev P P fun j => E j ⨾ (V j ⨾ (E j).adj) := ⟨h.ok, h.src, h.src, h.built.undoing h'.built⟩

private theorem runs_refl {Γ : Ctx} {κ : Type} {φ : κ → Γ.ι} {ψ : κ → Amp Wire} : Runs Γ φ ψ ψ :=
  ⟨_, .nil, fun _ => Circ.wf_nil, fun _ => rfl⟩

/-- A value stands at the left end of the encoding of the register. -/
theorem holds (hQ : Q.Ok) (hA : Q.Occ A P) {v : ∀ j, A j → BinaryTree} (path : List Bool)
    (h : ∀ j a, P j a → (enc a).part? path = some (v j a)) (left : ∀ b ∈ path, b = false := by decide) :
    QStg Q rev P P fun j => .holds (v j) :=
  ⟨hQ, hA, hA, .holds Wired.Off.nil (fun _ _ => rfl) path.length hA.apart.short fun _ j a _ hu =>
    have ⟨o, e⟩ := Contents.when_eq_some.1 hu; e ▸ BinaryTree.At.of_part? (h j a o) left⟩

/-- A value is written in front of the register, held, and erased again. -/
theorem holdsCopy (hQ : Q.Ok) (hA : Q.Occ A P) {v : ∀ j, A j → BinaryTree}
    (hv : PolyT (Q.all.ext A P) fun p => v p.1 p.2.1) : QStg Q rev P P fun j => .holds (v j) := by
  let f j (a : A j) := v j a ⫶ enc a
  have hf : Poly (Q.all.ext A P) fun p => f p.1 p.2.1 := hv.cons Poly.var
  have back : PolyT ((Q.all.ext A P).pull (fun p => p) fun p => Q.all.inp p.1 ⫶ f p.1 p.2.1) fun p => enc p.2.1 :=
    ⟨Computes.inp.tl.tl, Poly.var.2.pull _⟩
  have copy := Moves.map (f := f) hQ hA.small (hA.small.image hf) hf back fun _ a o => ⟨a, o, rfl⟩
  have apart : (Contents.when P fun j a => tapes [Q.all.inp j, f j a]).Apart Q.all.inp :=
    Contents.apart_when (fun _ _ _ _ e => congrFun e 0) fun j _ _ o o' e =>
      hA.inj j _ _ o o' (BinaryTree.cons.inj (congrFun e 1)).2
  refine ⟨hQ, hA, hA, Staging.between (.holds Wired.Off.nil (fun _ _ => rfl) 1 apart.short fun _ j a _ hu => ?_) copy
    (fun m => ⟨m, m⟩) hA.apart apart apart hA.apart⟩
  obtain ⟨-, rfl⟩ := Contents.when_eq_some.1 hu
  exact .of_part? (path := [false]) rfl

/-- Nothing is left but the encoding of the register. -/
theorem clean (hQ : Q.Ok) (hA : Q.Occ A P) {v : ∀ j, A j → BinaryTree} (h : ∀ j a, P j a → enc a = v j a) :
    QStg Q rev P P fun j => .clean (v j) :=
  ⟨hQ, hA, hA, Staging.only 1 hA.apart (fun j a _ hu => have ⟨o, e⟩ := Contents.when_eq_some.1 hu; e ▸ h j a o)
    fun _ _ _ _ _ hu _ hu' => by
    rw [← (Contents.when_eq_some.1 hu).2, ← (Contents.when_eq_some.1 hu').2]
    rintro (_ | _ | _) other <;> simp_all [tapes]⟩

/-- After the circuit nothing is left but the encoding of the register. -/
theorem cleaned (h : QStg Q rev P P' E) : QStg Q rev P P' fun j => E j ⨾ .clean enc :=
  h.seq (clean h.ok h.tgt fun _ _ _ => rfl)

/-- … and before it. -/
theorem fromClean (h : QStg Q rev P P' E) : QStg Q rev P P' fun j => .clean enc ⨾ E j :=
  (clean h.ok h.src fun _ _ _ => rfl).seq h

/-- P01 Fact A.10 (a), the second assertion for uniform circuits: `|a⟩ ↦ |f a⟩`, where `f` and a left inverse `g` are
computed in polynomial time. -/
theorem map (hQ : Q.Ok) (hA : Q.Occ A P) (hB : Q.Occ B P') {f : ∀ j, A j → B j} (g : ∀ j, B j → A j)
    (hf : Poly (Q.all.ext A P) fun p => f p.1 p.2.1)
    (hg : Poly (Q.all.ext B fun j b => ∃ a, P j a ∧ f j a = b) fun p => g p.1 p.2.1)
    (gf : ∀ j a, P j a → g j (f j a) = a) (maps : ∀ j a, P j a → P' j (f j a))
    (back : rev → ∀ j b, P' j b → ∃ a, P j a ∧ ∀ a', f j a' = b ↔ a' = a) : QStg Q rev P P' fun j => .map (f j) :=
  ⟨hQ, hA, hB,
    Staging.map maps (Moves.of_inverse hQ hA.small hB.small g hf hg gf maps) hB.apart fun r => ⟨hA.apart, back r⟩⟩

/-- Blank qubits. -/
theorem blank (hQ : Q.Ok) {n : Q.all.ι → ℕ} (hn : PolyU Q.all n) :
    QStg Q False ⊤ ⊤ fun j => .map fun (_ : Unit) (_ : Fin (n j)) => false :=
  map hQ .unit (.of_small (QCtx.Reg.pi (.fin hn) .bool)) (fun _ _ => ()) (.lam (.fin hn.weaken) (.const _)) (.const _)
    (fun _ _ _ => rfl) (fun _ _ _ => trivial) nofun

/-- The circuit on fresh qubits. -/
theorem onZero [∀ j, Zero (A j)] (h : QStg Q False ⊤ P' E) (zero : Poly Q.all fun j => (0 : A j)) :
    QStg Q False ⊤ P' fun j => .map (fun _ : Unit => 0) ⨾ E j :=
  .seq (.map h.ok .unit h.src (fun _ _ => ()) zero.weaken (.const ()) (fun _ _ _ => rfl) (fun _ _ _ => trivial) nofun) h

/-- A bijection. -/
theorem equiv (hQ : Q.Ok) (hA : Q.Occ A P) {f : ∀ j, A j → B j} (g : ∀ j, B j → A j)
    (hB : Q.Occ B fun j b => P j (g j b)) (hf : Poly (Q.all.ext A P) fun p => f p.1 p.2.1)
    (hg : Poly (Q.all.ext B fun j b => P j (g j b)) fun p => g p.1 p.2.1) (gf : ∀ j a, g j (f j a) = a)
    (fg : ∀ j b, f j (g j b) = b) :
    QStg Q rev P (fun j b => P j (g j b)) fun j => .map (f j) :=
  map hQ hA hB g hf (hg.extMono fun j _ ⟨a, o, e⟩ => by rwa [← e, gf]) (fun j a _ => gf j a)
    (fun j a o => by rwa [gf]) fun _ j b o => ⟨_, o, fun a => ⟨fun e => by rw [← e, gf], fun e => by rw [e, fg]⟩⟩

/-- The same encodings, read as members of another type: no gate is needed. -/
theorem recast (hQ : Q.Ok) (hA : Q.Occ A P) (hB : Q.Occ B P') {f : ∀ j, A j → B j}
    (same : ∀ j a, P j a → enc (f j a) = enc a) (maps : ∀ j a, P j a → P' j (f j a))
    (back : rev → ∀ j b, P' j b → ∃ a, P j a ∧ ∀ a', f j a' = b ↔ a' = a) : QStg Q rev P P' fun j => .map (f j) :=
  ⟨hQ, hA, hB, Staging.map maps (runs_refl.congr fun p => by rw [same _ _ p.2.2]) hB.apart
    fun r => ⟨hA.apart, back r⟩⟩

/-- What the gates do to the basis states. -/
theorem impl [∀ j, Fintype (B j)] (h : QStg Q rev ⊤ P' E) :
    ∃ G, Wired Q.par G ∧ (∀ i, (G i).WF) ∧ ∀ j, Impl (G (Q.π j)) (Q.all.inp j) (E j).mat := by
  obtain ⟨G, wired, wf, c⟩ := h.built.exists_gates
  refine ⟨G, wired, wf, fun j a => ?_⟩
  obtain ⟨F, z, supp, places, run⟩ := (Acts.fuse_forward
    (c _ Unit Unit (fun _ => ⟨j, rfl⟩) id fun _ _ _ => rfl)).run () a ((), lay (tapes [Q.all.inp j, enc a]))
    (by simp [Seats.places, Contents.when])
  beta_reduce at supp places run
  rw [Gate.run_ops] at run
  refine run.trans ((Finset.sum_congr rfl fun b hb => ?_).trans (Finset.sum_subset F.subset_univ fun b _ hb => ?_))
  · obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans (places b hb))
    rw [← (Prod.mk.inj e).2, ← (Contents.when_eq_some.1 ht).2]
  · rw [not_not.1 (mt (supp b) hb), zero_smul]

section Step

variable [∀ j, Fintype (B j)] {U : ∀ j, Matrix (B j) (A j) ℂ}

/-- Gates that apply `U j`. -/
theorem _root_.QL.QOp.intro (hQ : Q.Ok) (hA : Q.Occ A ⊤) (hB : Q.Occ B ⊤) {G : Q.par.ι → Circ Wire}
    (wired : Wired Q.par G) (wf : ∀ i, (G i).WF) (impl : ∀ j, Impl (G (Q.π j)) (Q.all.inp j) (U j)) : QOp Q U := by
  refine ⟨hQ, hA, hB, Staging.of_gates wired wf fun i X Θ ψ τ sep =>
    .step ⟨⟨(hB.apart.lay.comp _).inj sep, fun x a y hy => ?_, by unmeasured⟩, nofun⟩⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans hy)
  obtain ⟨-, rfl⟩ := Contents.when_eq_some.1 ht
  refine ⟨.univ, fun b => lay (tapes [Q.all.inp (ψ x), enc b]), by simp, by simp [Seats.places, Contents.when], ?_⟩
  simpa [Gate.run_ops, (ψ x).2] using impl (ψ x) a

/-- The matrix form. -/
theorem qop [∀ j, Enc.Injective (B j)] (h : QStg Q rev ⊤ P' E) (hB : Q.Reg B) : QOp Q fun j => (E j).mat :=
  have ⟨_, wired, wf, impl⟩ := h.impl
  .intro h.ok h.src (.of_small hB) wired wf impl

omit [∀ j, Fintype (B j)] in
/-- A printed step. -/
theorem step (h : QOp Q U) : QStg Q False ⊤ ⊤ fun j => .step (U j) := h

/-- A printed step that is unitary and takes the basis states with `P` to those with `P'`. -/
theorem unitaryOn [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] (h : QOp Q U) (hU : ∀ j, U j * (U j)ᴴ = 1)
    (keeps : ∀ j a b, U j b a ≠ 0 → (P j a ↔ P' j b)) : QStg Q rev P P' fun j => .step (U j) := by
  have hA : Q.Occ A P := h.src.mono fun _ _ _ => trivial
  have hB : Q.Occ B P' := h.tgt.mono fun _ _ _ => trivial
  obtain ⟨G, wired, wf, impl⟩ := h.impl
  simp only [mat_step] at impl
  refine ⟨h.ok, hA, hB, Staging.of_gates wired wf fun i X Θ ψ τ sep =>
    .step ⟨⟨(hB.apart.lay.comp _).inj sep, fun x a y hy => ?_, by unmeasured⟩,
    fun _ => ⟨(hA.apart.lay.comp _).inj sep, fun x b y hy => ?_, by unmeasured⟩⟩⟩
  all_goals
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 ((Option.map_map ..).symm.trans hy)
    obtain ⟨occurs, rfl⟩ := Contents.when_eq_some.1 ht
  · refine ⟨Finset.univ.filter (U (ψ x) · a ≠ 0), fun b => lay (tapes [Q.all.inp (ψ x), enc b]), by simp,
      fun b hb => by simp [Seats.places, Contents.when, (keeps _ a b (by simpa using hb)).1 occurs], ?_⟩
    rw [Finset.sum_filter_of_ne fun _ _ => left_ne_zero_of_smul]
    simpa [Gate.run_ops, (ψ x).2] using impl (ψ x) a
  · refine ⟨Finset.univ.filter (U (ψ x) b · ≠ 0), fun a => lay (tapes [Q.all.inp (ψ x), enc a]), by simp,
      fun a ha => by simp [Seats.places, Contents.when, (keeps _ a b (by simpa using ha)).2 occurs], ?_⟩
    have back : (G i).act (∑ a, (U (ψ x))ᴴ a b • Amp.ket (lay (tapes [Q.all.inp (ψ x), enc a]))) =
        .ket (lay (tapes [Q.all.inp (ψ x), enc b])) := by
      simp only [map_sum, map_smul, ← (ψ x).2, impl (ψ x) _, Finset.smul_sum, smul_smul, mul_comm ((U (ψ x))ᴴ _ _)]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← mul_apply, hU]
      simp [one_apply]
    rw [Finset.sum_filter_of_ne fun _ _ ne => by simpa using left_ne_zero_of_smul ne, Gate.run_ops, Gate.adj_ops,
      Function.comp_apply, ← back, (wf i).act_adj_act]

/-- A printed step that is unitary. -/
theorem unitary [∀ j, Fintype (A j)] [∀ j, DecidableEq (B j)] (h : QOp Q U) (hU : ∀ j, U j * (U j)ᴴ = 1) :
    QStg Q rev ⊤ ⊤ fun j => .step (U j) := unitaryOn h hU fun _ _ _ _ => .rfl

end Step

/-- P01 Convention A.9, Input: the input is computed by a larger circuit. -/
theorem via {A B : Q'.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop}
    {E : ∀ j, Staged (A j) (B j)} (h : QStg Q' rev P P' E) (hQ : Q.Ok) {φ₀ φ} (H : Q.Hom Q' φ₀ φ) :
    QStg Q rev (fun j => P (φ j)) (fun j => P' (φ j)) fun j => E (φ j) :=
  have src := h.src.le H.all
  have tgt := h.tgt.le H.all
  ⟨hQ, src, tgt, (Staging.via (h.built.comp fun _ => φ) H.par H.comm).wrap (w := fun _ => nil)
    (Moves.input hQ ⟨H.all.inp, h.ok.inp.le H.all⟩) (fun _ _ _ => id) src.apart tgt.apart⟩

theorem weaken (h : QStg Q rev P P' E) {R : ∀ j, C j → Prop} (hC : Small Q.all C R) :
    QStg (Q.ext C R) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1 := h.via (h.ok.ext hC) (.weaken Q C R)

theorem weakenPar (h : QStg Q rev P P' E) {α : Q.par.ι → Type} [∀ i, Enc (α i)] {R : ∀ i, α i → Prop} :
    QStg (Q.extPar α R) rev (fun p => P p.1) (fun p => P' p.1) fun p => E p.1 :=
  h.via (h.ok.extPar α R) (.weakenPar Q α R)

section Control

variable {A B : ∀ j, C j → Type} [∀ j c, Enc (A j c)] [∀ j c, Enc (B j c)] {R : ∀ j, C j → Prop}
  {P : ∀ j c, A j c → Prop} {P' : ∀ j c, B j c → Prop} {E : ∀ j c, Staged (A j c) (B j c)} (hQ : Q.Ok) (hC : Q.Occ C R)
  (h : QStg (Q.ext C R) rev (fun p => P p.1 p.2.1) (fun p => P' p.1 p.2.1) fun p => E p.1 p.2.1)
include hQ hC h

/-- A part of the input lies in the register, beside the part on which the circuit acts. -/
theorem beside : Staging Q.par rev (Q.ext C R).π (Q.ext C R).all.inp (fun p => E p.1 p.2.1)
    (.when (fun p => P p.1 p.2.1) fun p a => tapes [Q.all.inp p.1, enc p.2.1 ⫶ enc a])
    (.when (fun p => P' p.1 p.2.1) fun p b => tapes [Q.all.inp p.1, enc p.2.1 ⫶ enc b]) := by
  have facts {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] {P : ∀ j c, A j c → Prop}
      (o : (Q.ext C R).Occ (fun p => A p.1 p.2.1) fun p => P p.1 p.2.1) :
      let α : Codes (E := PUnit) _ := .ite (fun p : (Q.ext C R).all.ι => P p.1 p.2.1) fun _ => enc
      (Taped.short Q.par.ι).Coded (fun _ _ _ => ()) α ∧ Small Q.all (fun _ => BinaryTree) fun i v =>
        ∃ b k a v', k.1 = i ∧ α b k a = some v' ∧ enc k.2.1 ⫶ v' = v := by
    obtain ⟨_, hm, le⟩ := (hC.sigma o).small
    simp only [Taped.Coded, Codes.ite, Option.ite_none_right_eq_some, Option.some.injEq]
    refine ⟨fun _ _ _ _ _ p p' _ => o.inj _ _ _ p.1 p'.1 (p.2.trans p'.2.symm), .of_le hm ?_⟩
    rintro _ _ ⟨_, k, a, _, rfl, ⟨occurs, rfl⟩, rfl⟩
    exact le _ ⟨_, a⟩ ⟨k.2.2, occurs⟩
  have := Taped.Stages.beside (rev := rev) (C := fun _ (p : (Q.ext C R).all.ι) => E p.1 p.2.1) Wired.Off.wraps hQ
    (facts h.src).1
    (facts h.tgt).1 (facts h.src).2 (facts h.tgt).2
  simp only [Codes.ite_on] at this
  exact this h.built

/-- P01 Convention A.9, Superposition: a part of the input is the content of a register. -/
theorem ctl :
    QStg Q rev (fun j x => R j x.1 ∧ P j x.1 x.2) (fun j x => R j x.1 ∧ P' j x.1 x.2) fun j => .ctl (E j) := by
  refine ⟨hQ, hC.sigma h.src, hC.sigma h.tgt, .ctl (R := fun _ => R) (key' := fun _ => (Q.ext C R).all.inp) ?_
    (fun _ _ _ e => (cons.inj e).1) (fun _ j c c' e => Subtype.ext (hC.inj j _ _ c.2 c'.2 (cons.inj e).2))
    (fun _ _ _ _ o => by simp [Contents.when, o]) fun _ _ _ _ o => by simp [Contents.when, o]⟩
  exact (beside hQ hC h).contents (fun _ p _ => Contents.when_congr (and_iff_right p.2.2).symm rfl)
    fun _ p _ => Contents.when_congr (and_iff_right p.2.2).symm rfl

/-- P01 Convention A.9, Classical computations: the control stays on a tape on which no gate writes. -/
theorem heldBy :
    QStg Q rev (fun j x => R j x.1 ∧ P j x.1 x.2) (fun j x => R j x.1 ∧ P' j x.1 x.2) fun j => .heldBy (E j) := by
  have far := h.built.onTapes (s := 2) (t := 3) (by simp) (key' := fun _ => (Q.ext C R).all.inp)
    (S := fun _ p => tapes [Q.all.inp p.1, enc p.2.1]) (fun _ _ _ e _ => e) fun _ m => m.moved (by simp)
  let t {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] j (x : Σ c, A j c) :=
    tapes [Q.all.inp j, enc x.1, Q.all.inp j ⫶ enc x.1, enc x.2]
  have spread {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] {P : ∀ j, (Σ c, A j c) → Prop} (o : Q.Occ _ P) :
      (Contents.when P t).Apart Q.all.inp := Contents.apart_when (fun _ _ _ _ e => congrFun e 0)
    fun _ _ _ p p' e => o.inj _ _ _ p p' (congrArg₂ cons (congrFun e 1) (congrFun e 3))
  have src := hC.sigma h.src
  have tgt := hC.sigma h.tgt
  have places {A : ∀ j, C j → Type} [∀ j c, Enc (A j c)] {P : ∀ j c, A j c → Prop} (p : (Q.ext C R).all.ι) a :
      ((Q.ext C R).held (fun p => P p.1 p.2.1) p a).map (retaped 2 3 (tapes [Q.all.inp p.1, enc p.2.1])) =
      Contents.when (fun j (x : Σ c, A j c) => R j x.1 ∧ P j x.1 x.2) t p.1 ⟨p.2.1, a⟩ :=
    (Contents.map_when (t₀ := fun p a => t p.1 ⟨p.2.1, a⟩) (by unfold retaped; tapes_rfl)).trans
      (Contents.when_congr (and_iff_right p.2.2).symm rfl)
  have block := Taped.Stages.ctl (R := fun _ => R) (key := fun _ => Q.all.inp) (η := fun _ _ _ => ())
    (η' := fun _ _ _ => ()) (far.contents (fun _ => places) fun _ => places) (fun _ _ _ e => (cons.inj e).1)
    (fun _ j c c' e => Subtype.ext (hC.inj j _ _ c.2 c'.2 (cons.inj e).2))
    (fun _ _ _ _ o => by simp [Contents.when, o]) fun _ _ _ _ o => by simp [Contents.when, o]
  exact ⟨hQ, src, tgt, (Staging.guarded block (by simp) (v := fun _ x => enc x.1) (v' := fun _ x => enc x.1)
    (fun _ _ _ hu => congrFun (Contents.when_eq_some.1 hu).2.symm 1) fun _ _ _ hu =>
      congrFun (Contents.when_eq_some.1 hu).2.symm 1).around (Moves.spread hQ src.small) (Moves.spread hQ tgt.small)
      src.apart (spread src) (spread tgt) tgt.apart⟩

end Control

section Pairs

variable {R : ∀ j, C j → Prop} {E : ∀ j, C j → Staged (A j) (B j)} {P : ∀ j, C j → A j → Prop}
  {P' : ∀ j, C j → B j → Prop} (hQ : Q.Ok) (hC : Q.Occ C R)
  (h : QStg (Q.ext C R) rev (fun p => P p.1 p.2.1) (fun p => P' p.1 p.2.1) fun p => E p.1 p.2.1)
include hC

omit [Phase] [∀ j, Enc (B j)] [Extra] in
private theorem occ_pair (o : (Q.ext C R).Occ (fun p => A p.1) fun p => P p.1 p.2.1) :
    Q.Occ (fun j => C j × A j) (fun j x => R j x.1 ∧ P j x.1 x.2) ∧
    Q.Occ (fun j => A j × C j) fun j x => R j x.2 ∧ P j x.2 x.1 := by
  obtain ⟨⟨_, hm, le⟩, inj⟩ := hC.sigma (A := fun j _ => A j) o
  have inj j (c c' : C j) (a a' : A j) (r : R j c ∧ P j c a) (r' : R j c' ∧ P j c' a') (e : enc c = enc c')
      (e' : enc a = enc a') : c = c' ∧ a = a' := by
    simpa using inj j ⟨c, a⟩ ⟨c', a'⟩ r r' (congrArg₂ cons e e')
  exact ⟨⟨.of_le hm fun j x r => le j ⟨x.1, x.2⟩ r,
      fun j _ _ r r' e => Prod.ext_iff.2 (inj j _ _ _ _ r r' (cons.inj e).1 (cons.inj e).2)⟩,
    .of_le hm fun j x r => (Nat.add_comm ..).trans_le (le j ⟨x.2, x.1⟩ r),
      fun j _ _ r r' e => Prod.ext_iff.2 (inj j _ _ _ _ r r' (cons.inj e).2 (cons.inj e).1).symm⟩

include hQ h

/-- The second register, controlled by the first. -/
theorem onSnd : QStg Q rev (fun j x => R j x.1 ∧ P j x.1 x.2) (fun j x => R j x.1 ∧ P' j x.1 x.2)
    fun j => onSnd (E j) :=
  have c := ctl (A := fun j _ => A j) (B := fun j _ => B j) hQ hC h
  (recast hQ (occ_pair hC h.src).1 c.src (fun _ _ _ => rfl) (fun _ _ => id) fun _ _ b o =>
    ⟨(b.1, b.2), o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩).seq (c.seq
      (recast hQ c.tgt (occ_pair hC h.tgt).1 (fun _ _ _ => rfl) (fun _ _ => id) fun _ _ b o =>
        ⟨⟨b.1, b.2⟩, o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩))

/-- The same, the first register being used only as a control. -/
theorem controlled : QStg Q rev (fun j x => R j x.1 ∧ P j x.1 x.2) (fun j x => R j x.1 ∧ P' j x.1 x.2)
    fun j => controlled (E j) :=
  have c := heldBy (A := fun j _ => A j) (B := fun j _ => B j) hQ hC h
  (recast hQ (occ_pair hC h.src).1 c.src (fun _ _ _ => rfl) (fun _ _ => id) fun _ _ b o =>
    ⟨(b.1, b.2), o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩).seq (c.seq
      (recast hQ c.tgt (occ_pair hC h.tgt).1 (fun _ _ _ => rfl) (fun _ _ => id) fun _ _ b o =>
        ⟨⟨b.1, b.2⟩, o, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩))

/-- The first register, controlled by the second. -/
theorem onFst : QStg Q rev (fun j x => R j x.2 ∧ P j x.2 x.1) (fun j x => R j x.2 ∧ P' j x.2 x.1)
    fun j => onFst (E j) :=
  have c := ctl (A := fun j _ => A j) (B := fun j _ => B j) hQ hC h
  (equiv hQ (occ_pair hC h.src).2 (f := fun j x => (⟨x.2, x.1⟩ : Σ _ : C j, A j)) (fun _ x => (x.2, x.1)) c.src
    (by poly) (by poly) (fun _ _ => rfl)
    fun _ _ => rfl).seq (c.seq (equiv hQ c.tgt (f := fun _ x => (x.2, x.1)) (fun _ x => ⟨x.2, x.1⟩)
      (occ_pair hC h.tgt).2 (by poly) (by poly) (fun _ _ => rfl) fun _ _ => rfl))

end Pairs

/-- Two circuits side by side. -/
theorem tensor {R : ∀ j, C j → Prop} {R' : ∀ j, D j → Prop} {F : ∀ j, Staged (C j) (D j)} (h : QStg Q rev P P' E)
    (h' : QStg Q rev R R' F) : QStg Q rev (fun j x => P j x.1 ∧ R j x.2) (fun j x => P' j x.1 ∧ R' j x.2)
      fun j => tensor (E j) (F j) := by
  have first := onFst (E := fun j _ => E j) (P := fun j _ => P j) (P' := fun j _ => P' j) h.ok h'.src
    (h.weaken h'.src.small)
  simp only [and_comm (a := R _ _)] at first
  exact first.seq (onSnd (E := fun j _ => F j) (P := fun j _ => R j) (P' := fun j _ => R' j) h.ok h.tgt
    (h'.weaken h.tgt.small))

/-- The circuits for `V j 0, V j 1, …, V j (n - 1)` follow that for `W j 0`. -/
theorem chain {n : Q.par.ι → ℕ} {S : Q.all.ι → ℕ → Type} [∀ j l, Enc (S j l)] {R : ∀ j l, S j l → Prop}
    {W : ∀ j l, Staged (A j) (S j l)} {V : ∀ j l, Staged (S j l) (S j (l + 1))} (hn : PolyU Q.par n)
    (hW : ∀ j l, W j (l + 1) = W j l ⨾ V j l) (h₀ : QStg Q rev P (R · 0) (W · 0))
    (hV : QStg (Q.round n) rev (fun p => R p.1 p.2.1.n) (fun p => R p.1 (p.2.1.n + 1)) fun p => V p.1 p.2.1.n) :
    QStg Q rev P (fun j => R j (n (Q.π j))) fun j => W j (n (Q.π j)) :=
  ⟨h₀.ok, h₀.src, .rounds h₀.ok hn h₀.tgt hV.tgt, .chain (fun _ => hW) (σ := fun _ j l => Q.held (R · l) j)
    (ζ := fun _ _ _ _ => ()) h₀.built
    (hV.built.wrap (x := fun p : (Q.round n).all.ι => Q.all.inp p.1) (w := fun p => enc p.2.1) (Moves.round hV.ok)
      (fun _ _ _ => id) hV.src.apart
      hV.tgt.apart) fun _ _ => Wired.Off.rounds hn⟩

/-- The circuits for `V j 0, V j 1, …, V j (n - 1)` one after the other. -/
theorem iter {n : Q.par.ι → ℕ} {S : Q.all.ι → ℕ → Type} [∀ j l, Enc (S j l)] {P : ∀ j l, S j l → Prop}
    {V : ∀ j l, Staged (S j l) (S j (l + 1))} (hQ : Q.Ok) (hn : PolyU Q.par n) (h₀ : Q.Occ (S · 0) (P · 0))
    (hV : QStg (Q.round n) rev (fun p => P p.1 p.2.1.n) (fun p => P p.1 (p.2.1.n + 1)) fun p => V p.1 p.2.1.n) :
    QStg Q rev (P · 0) (fun j => P j (n (Q.π j))) fun j => .iter (V j) (n (Q.π j)) :=
  chain (W := fun j => .iter (V j)) hn (fun _ _ => rfl)
    (recast hQ h₀ h₀ (fun _ _ _ => rfl) (fun _ _ => id) fun _ _ b o => ⟨b, o, fun _ => .rfl⟩) hV

/-- Basis states of amplitude zero do not occur. -/
theorem settled (h : QStg Q False P P' E) :
    QStg Q False P (fun j b => P' j b ∧ ∃ a, P j a ∧ (E j).mat b a ≠ 0) fun j => .settled (E j) :=
  ⟨h.ok, h.src, h.tgt.mono fun _ _ => And.left, h.built.settled (fun _ _ _ => (em _).imp
      (fun o => (ite_eq_left o).trans (ite_eq_left o.1).symm) fun o => ite_eq_right o) fun _ _ a _ o ne o' =>
    Contents.isSome_when.2 ⟨Contents.isSome_when.1 o', a, Contents.isSome_when.1 o, ne⟩⟩

end QStg

end QL
