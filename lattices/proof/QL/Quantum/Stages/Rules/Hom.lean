/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Acts
import QL.Comb.Fun

/-! # One hardware carries out the operations of another; a list carries out a circuit between seated basis states -/

public section

namespace QL

open Function Acts Staged

variable {G G' Λ Λ' ι κ Γ X Rest : Type} {rev : Prop} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)}

/-! ## Maps of operations -/

/-- Each operation `g` with `ok g` is carried out by the list `f g`; beside `θ` the basis state `y` is `view θ y`.
Moves to other wires and registers, lowering of gates and words over other gates are cases. -/
structure Acts.Hom (O : Acts G Λ ι) (O' : Acts G' Λ' κ) (rev : Prop) (ok : G → Prop) (f : G → List G')
    (view : Rest → Λ → Λ') (wire : ι → κ) : Prop extends O.Sees O' view wire where
  act : ∀ g, ok g → ∀ θ ψ, O'.run (f g) (push (view θ) ψ) = push (view θ) (O.act g ψ)
  back : rev → ∀ g, ok g → ∀ θ ψ, O'.run (O'.adj (f g)) (push (view θ) ψ) = push (view θ) (O.run (O.inv g) ψ)
  plain : ∀ g, ok g → O.plain g → ∀ g' ∈ f g, O'.plain g'
  plain_back : rev → ∀ g, ok g → (∀ g' ∈ O.inv g, O.plain g') → ∀ g' ∈ O'.adj (f g), O'.plain g'
  /-- measurements are marked or deferred -/
  observes : ∀ l r, O.observes l r → O'.observes (l.flatMap f) (fun n => (r n).map wire) ∨ O'.Plain ∧ O'.defers
  defers : O.defers → O'.defers
  writes : ∀ c' ∈ O'.writes, ∃ c ∈ O.writes, ∀ g, ok g → ∀ g' ∈ f g, ∀ w, c' g' (wire w) → c g w

variable {O : Acts G Λ ι} {O' : Acts G' Λ' κ} {ok : G → Prop} {f : G → List G'} {view : Rest → Λ → Λ'} {wire : ι → κ}
  {l : List G}

namespace Acts.Hom

/-- On hardware without measurements. -/
theorem lax [O'.Plain] [O'.Defers] (sees : O.Sees O' view wire)
    (act : ∀ g, ok g → ∀ θ ψ, O'.run (f g) (push (view θ) ψ) = push (view θ) (O.act g ψ))
    (back : rev → ∀ g, ok g → ∀ θ ψ, O'.run (O'.adj (f g)) (push (view θ) ψ) = push (view θ) (O.run (O.inv g) ψ))
    (writes : ∀ c' ∈ O'.writes, ∃ c ∈ O.writes, ∀ g, ok g → ∀ g' ∈ f g, ∀ w, c' g' (wire w) → c g w := by nofun) :
    O.Hom O' rev ok f view wire :=
  ⟨sees, act, back, fun _ _ _ g _ => Plain.plain g, fun _ _ _ _ g _ => Plain.plain g,
    fun _ _ _ => .inr ⟨‹_›, Defers.defers⟩, fun _ => Defers.defers, writes⟩

/-- Less may lie beside. -/
theorem comp {R : Type} (M : O.Hom O' rev ok f view wire) (g : R → Rest) :
    O.Hom O' rev ok f (fun θ => view (g θ)) wire :=
  { M with
    inj _ _ := M.inj _ _
    bit _ := M.bit _
    other _ := M.other _
    rest _ := M.rest _
    act γ ok _ := M.act γ ok _
    back r γ ok _ := M.back r γ ok _ }

/-- The inverses are carried out as the operations are. -/
theorem back_of_inv (act : ∀ g, ok g → ∀ θ ψ, O'.run (f g) (push (view θ) ψ) = push (view θ) (O.act g ψ)) {g}
    (all : ∀ g' ∈ O.inv g, ok g') (inv : O'.adj (f g) = (O.inv g).flatMap f) (θ ψ) :
    O'.run (O'.adj (f g)) (push (view θ) ψ) = push (view θ) (O.run (O.inv g) ψ) :=
  inv ▸ run_flatMap (act · · θ) all ψ

@[inherit_doc back_of_inv]
theorem lax_of_inv [O'.Plain] [O'.Defers] (sees : O.Sees O' view wire)
    (act : ∀ g, ok g → ∀ θ ψ, O'.run (f g) (push (view θ) ψ) = push (view θ) (O.act g ψ))
    (inv : ∀ g, ok g → (∀ g' ∈ O.inv g, ok g') ∧ O'.adj (f g) = (O.inv g).flatMap f)
    (blind : O'.writes = none := by rfl) : O.Hom O' rev ok f view wire :=
  lax sees act (fun _ g hg => back_of_inv act (inv g hg).1 (inv g hg).2) fun _ hc => nomatch blind ▸ hc

/-- The inverses undo the operations on both sides. -/
theorem back_of_undo {g l'} {v : Λ → Λ'} (act : ∀ ψ, O'.run l' (push v ψ) = push v (O.act g ψ))
    (undo : ∀ χ, O'.run (O'.adj l') (O'.run l' χ) = χ) (redo : ∀ ψ, O.act g (O.run (O.inv g) ψ) = ψ) (ψ) :
    O'.run (O'.adj l') (push v ψ) = push v (O.run (O.inv g) ψ) := by
  conv_lhs => rw [← redo ψ, ← act, undo]

variable (M : O.Hom O' rev ok f view wire) (hl : ∀ g ∈ l, ok g) {Θ : Type} {out : Θ → Rest} {tag : Θ → Γ}
  (tells : Tells view out tag) {lay : Layout (Θ × Λ) A} {lay' : Layout (Θ × Λ) B} {U : ∀ x, Matrix (B x) (A x) ℂ}
include M hl

private theorem run_adj (r : rev) (θ ψ) :
    O'.run (O'.adj (l.flatMap f)) (push (view θ) ψ) = push (view θ) (O.run (O.adj l) ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.forall_mem_cons] at hl
    rw [List.flatMap_cons, adj_append, run_append, ih hl.2, M.back r g hl.1, ← List.singleton_append, adj_append,
      run_append]
    simp [Acts.adj]

include tells

private theorem forth {strict strict' : Prop} (h : O.Applies l U lay lay' strict) (le : strict' → strict ∨ O'.Plain) :
    O'.Applies (l.flatMap f) U (fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2))
      (fun b => (lay' b).map fun y => (tag y.1, view (out y.1) y.2)) strict' :=
  M.toSees.applies tells h (fun θ => run_flatMap (M.act · · θ) hl)
    (fun plain => List.forall_mem_flatMap.2 fun g hg => M.plain g (hl g hg) (plain g hg)) le

theorem applies (h : (O.hardware Θ rev).applies l U lay lay') : (O'.hardware Γ rev).applies (l.flatMap f) U
    (fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2))
    fun b => (lay' b).map fun y => (tag y.1, view (out y.1) y.2) := by
  refine ⟨M.forth hl tells h.1 .inl, fun r => M.toSees.applies tells (h.2 r) (M.run_adj hl r) fun plain g' hg' => ?_⟩
  obtain ⟨g₁, mem, inv⟩ := List.mem_flatMap.1 hg'
  obtain ⟨g, hg, own⟩ := List.mem_flatMap.1 (List.mem_reverse.1 mem)
  exact M.plain_back r g (hl g hg) (fun g₂ h₂ => plain g₂ (List.mem_flatMap.2 ⟨g, List.mem_reverse.2 hg, h₂⟩)) g'
    (List.mem_flatMap.2 ⟨g₁, List.mem_reverse.2 own, inv⟩)

end Acts.Hom

/-- The list that carries out each operation carries out the circuit. -/
theorem Compiles.hom {Θ : Type} {lay : Layout (Θ × Λ) A} {lay'} (h : Compiles (O.hardware Θ rev) l C lay lay')
    (M : O.Hom O' rev ok f view wire) (hl : ∀ g ∈ l, ok g) (out : Θ → Rest) (tag : Θ → Γ)
    (tells : Tells view out tag) : Compiles (O'.hardware Γ rev) (l.flatMap f) C
      (fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2))
      fun b => (lay' b).map fun y => (tag y.1, view (out y.1) y.2) :=
  h.replace (H' := O'.hardware Γ rev) (f := (·.flatMap f)) (ok := fun p => ∀ g ∈ p, ok g) hl
    (fun _ _ => List.forall_mem_append.1) (fun _ _ => List.flatMap_append) (M.applies · tells)
    (fun h => h.1 ▸ M.toSees.shows tells h) (fun h => h.1 ▸ M.toSees.leaves tells h) id
    (.inr fun hp h => .measured (h.elim (.inl <| ·.imp M.defers (M.applies hp tells))
      fun ⟨forth, idle, r, marks, read⟩ => (M.observes _ r marks).symm.imp
        (fun lax => ⟨lax.2, M.forth hp tells idle fun _ => .inr lax.1, (forth · |>.elim)⟩)
        fun marks => ⟨forth, M.forth hp tells idle .inl, _, marks, M.toSees.spells read⟩))
    (guards := fun hp h => M.toSees.guards h fun c' hc' => (M.writes c' hc').imp fun _ hc =>
      ⟨hc.1, List.forall_mem_flatMap.2 fun g hg g' hg' w hit => ⟨g, hg, hc.2 g (hp g hg) g' hg' w hit⟩⟩)

/-- Nothing lies beside. -/
theorem Compiles.fixed {v : Λ → Λ'} {lay : Layout (Γ × Λ) A} {lay'} (h : Compiles (O.hardware Γ rev) l C lay lay')
    (M : O.Hom O' rev ok f (fun _ : Unit => v) wire) (hl : ∀ g ∈ l, ok g) : Compiles (O'.hardware Γ rev) (l.flatMap f) C
      (fun a => (lay a).map (Prod.map id v)) fun b => (lay' b).map (Prod.map id v) :=
  h.hom M hl (fun _ => ()) id fun _ _ _ => id

/-- Each operation stands for itself. -/
theorem Compiles.same {O' : Acts G Λ ι} {lay : Layout (Γ × Λ) A} {lay'} (h : Compiles (O.hardware Γ rev) l C lay lay')
    (M : O.Hom O' rev ⊤ ([·]) (fun _ : Unit => id) id) : Compiles (O'.hardware Γ rev) l C lay lay' := by
  simpa using h.fixed M fun _ _ => trivial

theorem extend_eq_extend {α : Type} {e : ι → κ} (he : e.Injective) {y y' : ι → α} {θ θ' : κ → α}
    (h : extend e y θ = extend e y' θ') : (extend e · θ) = (extend e · θ') ∧ y = y' :=
  ⟨funext fun _ => he.extend_eq (fun _ => he.extend_apply ..) fun k hk => by
    simpa [extend_apply' _ _ _ (not_exists.2 hk)] using (congrFun h k).symm,
  funext fun i => by simpa [he.extend_apply] using congrFun h (e i)⟩

theorem eq_of_extend_eq {α : Type} {e : ι → κ} {y y' : ι → α} {θ θ' : κ → α} (h : extend e y θ = extend e y' θ') :
    ∀ w ∉ Set.range e, θ w = θ' w := fun w hw => by simpa [extend_apply' _ _ _ hw] using congrFun h w

/-- Operations on the wires `ι` are moved along `e` to operations on the wires `κ`. -/
structure Ops.Moved (O : Ops G ι) (O' : Ops G' κ) (m : G → G') (e : ι → κ) : Prop where
  inj : e.Injective
  bit : O.bit = id := by rfl
  bit' : O'.bit = id := by rfl
  rest : O'.rest = ⊤ := by rfl
  rows : ∀ r, O.row r → O'.row fun n => (r n).map e
  act : ∀ g y ψ, O'.act (m g) (push (extend e · y) ψ) = push (extend e · y) (O.act g ψ)
  inv : ∀ g, O'.run (O'.inv (m g)) = O'.run ((O.inv g).map m) ∧
    ((∀ g' ∈ O.inv g, O.plain g') → ∀ g' ∈ O'.inv (m g), O'.plain g')
  plain : ∀ g, O.plain g → O'.plain (m g)
  observes : ∀ l r, O.observes l r → O'.observes (l.map m) fun n => (r n).map e
  defers : O.defers → O'.defers
  writes : ∀ c' ∈ O'.writes, ∃ c ∈ O.writes, ∀ g w, c' (m g) (e w) → c g w

/-- Beside lies what the other wires hold. -/
theorem Ops.Moved.hom {O : Ops G ι} {O' : Ops G' κ} {m e} (M : O.Moved O' m e) :
    O.Hom O' rev ⊤ (fun g => [m g]) (fun θ y => extend e y θ) e :=
  have back g : O'.adj [m g] = O'.inv (m g) := List.append_nil _
  { inj _ _ _ _ := extend_eq_extend M.inj
    wires := M.inj
    bit := by simp [M.bit, M.bit', M.inj.extend_apply]
    rows := M.rows
    other _ j off _ _ _ := by simp [M.bit', extend_apply' _ _ j off]
    rest := by simp [M.rest]
    act g _ := M.act g
    back _ g _ θ ψ := by
      rw [back, (M.inv g).1, List.map_eq_flatMap]
      exact run_flatMap (ok := ⊤) (fun g _ => M.act g θ) (fun _ _ => trivial) ψ
    plain g _ plain := List.forall_mem_singleton.2 (M.plain g plain)
    plain_back _ g _ := back g ▸ (M.inv g).2
    observes l r marks := .inl (List.map_eq_flatMap ▸ M.observes l r marks)
    defers := M.defers
    writes c' hc' := (M.writes c' hc').imp fun _ hc => ⟨hc.1, fun g _ => List.forall_mem_singleton.2 (hc.2 g)⟩ }

/-! ## One judgment for all lists of operations -/

/-- The basis states that occur, and where they lie. -/
abbrev Seats {X : Type} (Λ : Type) (A : X → Type) : Type := ∀ x, A x → Option Λ

/-- The places of a family of members with the tags `τ`. -/
@[expose] def Seats.places {X' Θ : Type} (s : Seats Λ A) (ψ : X' → X) (τ : X' → Θ) :
    Layout (Θ × Λ) fun x => A (ψ x) := fun a => (s _ a.2).map (τ a.1, ·)

/-- The list carries out `C x`, for all families of members that differ in their keys or in what lies elsewhere. -/
@[expose] def Acts.Enacts (O : Acts G Λ ι) (rev : Prop) (l : List G) {K : Type} (key : X → K)
    (C : ∀ x, Staged (A x) (B x))
    (s : Seats Λ A) (s' : Seats Λ B) : Prop :=
  ∀ (X' Θ : Type) (ψ : X' → X) (τ : X' → Θ), (Injective fun x => (key (ψ x), τ x)) →
    Compiles (O.hardware Θ rev) l (fun x => C (ψ x)) (s.places ψ τ) (s'.places ψ τ)

/-- The seats determine the key and the basis state. -/
structure Seats.Apart {K : Type} (key : X → K) (s : Seats Λ A) : Prop where
  key : ∀ k a k' a' t, s k a = some t → s k' a' = some t → key k = key k'
  state : ∀ k a a' t, s k a = some t → s k a' = some t → a = a'

theorem Seats.Apart.inj {K X' Θ : Type} {key : X → K} {s : Seats Λ A} (h : s.Apart key) {ψ : X' → X} {τ : X' → Θ}
    (inj : Injective fun x => (key (ψ x), τ x)) : QL.Apart (s.places ψ τ) := by
  rintro ⟨x, a⟩ ⟨x', a'⟩ y e e'
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨t', ht', same⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨tag, rfl⟩ := Prod.mk.inj same
  obtain rfl : x = x' := inj (Prod.ext (h.key _ _ _ _ _ ht ht') tag.symm)
  exact congrArg _ (h.state _ _ _ _ ht ht')

theorem Seats.Apart.comp {K Y : Type} {key : X → K} {s : Seats Λ A} (h : s.Apart key) (f : Y → X) :
    Apart (fun y => key (f y)) fun y => s (f y) := ⟨fun _ _ _ _ => h.key _ _ _ _, fun _ => h.state _⟩

/-- The list takes the basis state `a` to `f a`; if `rev` holds, what occurs afterward is the image. -/
structure Seats.Moves (O : Acts G Λ ι) (rev : Prop) (l : List G) {K : Type} (key : X → K) (f : ∀ k, A k → B k)
    (s : Seats Λ A) (s' : Seats Λ B) : Prop where
  run : ∀ k a, ∀ y ∈ s k a, ∃ z, s' k (f k a) = some z ∧ O.run l (Amp.ket y) = Amp.ket z
  plain : ∀ g ∈ l, O.plain g
  apart : s'.Apart key
  back : rev → (∀ ψ, O.run (O.adj l) (O.run l ψ) = ψ) ∧ s.Apart key ∧
    ∀ k b, (s' k b).isSome → ∃ a, (s k a).isSome ∧ ∀ a', f k a' = b ↔ a' = a

open Classical in
private theorem Seats.Moves.applies {K Y Θ : Type} {key : X → K} {f : ∀ k, A k → B k} {s s'}
    (h : Moves O rev l key f s s') {U : ∀ k, Matrix (B k) (A k) ℂ} (hU : ∀ k b a, U k b a = if b = f k a then 1 else 0)
    {ψ : Y → X} {τ : Y → Θ} (inj : Injective fun x => (key (ψ x), τ x)) :
    (O.hardware Θ rev).applies l (fun x => U (ψ x)) (s.places ψ τ) (s'.places ψ τ) := by
  have run x a y (hy : y ∈ s.places ψ τ ⟨x, a⟩) :
      ∃ z, s'.places ψ τ ⟨x, f _ a⟩ = some (y.1, z) ∧ O.run l (Amp.ket y.2) = Amp.ket z := by
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact (h.run _ a t ht).imp fun _ => .imp_left (congrArg (Option.map _))
  exact ⟨.map (fun _ _ _ _ => hU ..) (h.apart.inj inj) run fun _ _ _ => h.plain, fun r =>
    .unmap (fun _ _ _ => hU ..) ((h.back r).2.1.inj inj) run (h.back r).1
      (fun _ => by simpa [places] using (h.back r).2.2 _) fun _ _ _ => plain_adj h.plain⟩

namespace Acts.Enacts
variable {K K' : Type} {key : X → K} {l' : List G} {B' : X → Type} {s s₀ : Seats Λ A} {s' s₁ : Seats Λ B}
  {s'' : Seats Λ B'} {C' : ∀ x, Staged (B x) (B' x)}

theorem map {f : ∀ k, A k → B k} (h : Seats.Moves O rev l key f s s') :
    O.Enacts rev l key (fun k => .map (f k)) s s' := fun _ _ _ _ inj => .step (h.applies (fun _ _ _ => rfl) inj)

open Classical in
/-- The basis states are moved before and after. -/
theorem around {l'' : List G} (h : O.Enacts rev l key C s s')
    (first : Seats.Moves O rev l' key (fun _ => id) s₀ s) (last : Seats.Moves O rev l'' key (fun _ => id) s' s₁) :
    O.Enacts rev (l' ++ (l ++ l'')) key C s₀ s₁ := fun _ _ ψ τ inj =>
  .before (first.applies (U := fun _ => 1) (fun _ _ _ => by rw [Matrix.one_apply]; congr) inj)
    (.after (h _ _ ψ τ inj) (last.applies (U := fun _ => 1) (fun _ _ _ => by rw [Matrix.one_apply]; congr) inj))

theorem forget {rev' : Prop} (h : O.Enacts rev' l key C s s') (imp : rev → rev') : O.Enacts rev l key C s s' :=
  fun _ _ ψ τ inj => (h _ _ ψ τ inj).forget imp

/-- The segments together apply the operator of the circuit. -/
theorem fuse [O.Plain] (twice : ∀ l, O.run (O.adj (O.adj l)) = O.run l) (h : O.Enacts rev l key C s s') :
    O.Enacts rev l key (fun k => .step (C k).mat) s s' := fun _ _ ψ τ inj => .step ((h _ _ ψ τ inj).fuse twice)

/-- The registers are given other names; no operation is needed. -/
theorem relabel (e : ∀ k, A k ≃ B k) (apart : s.Apart key) (same : ∀ k a, s' k (e k a) = s k a) :
    O.Enacts rev [] key (fun k => .map (e k)) s s' := fun _ _ ψ _ inj =>
  .relabel (fun x => e (ψ x)) (apart.inj inj) fun _ _ => congrArg (Option.map _) (same ..)

/-- The circuit between two changes of names. -/
theorem renamed {A₀ B₀ : X → Type} {s₀ : Seats Λ A₀} {s₁ : Seats Λ B₀} (e : ∀ k, A₀ k ≃ A k) (e' : ∀ k, B k ≃ B₀ k)
    (apart : s₀.Apart key) (apart' : s₁.Apart key)
    (h : O.Enacts rev l key C (fun k a => s₀ k ((e k).symm a)) fun k b => s₁ k (e' k b)) :
    O.Enacts rev l key (fun k => .map (e k) ⨾ C k ⨾ .map (e' k)) s₀ s₁ := fun _ _ ψ τ inj =>
  .renamed (fun x => e (ψ x)) (fun x => e' (ψ x)) (apart.inj inj) (apart'.inj inj) (h _ _ ψ τ inj)

/-- The wires of the row `r` hold `v a`. -/
theorem holds {v : ∀ k, A k → BinaryTree} {r : ℕ → Option ι} (row : O.row r) (once : QL.Apart r) (apart : s.Apart key)
    (held : ∀ k a, ∀ y ∈ s k a, ∀ i < (v k a).prefixCode.length,
      (r i).elim false (O.bit y) = (v k a).prefixCode.getD i false) :
    O.Enacts rev [] key (fun k => .holds (v k)) s s := by
  refine fun _ _ _ _ inj => .holds ⟨rfl, apart.inj inj, r, none, ⟨row, nofun⟩, once, fun a _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact held _ _ y hy'

/-- Basis states of amplitude zero do not occur. -/
theorem settled (h : O.Enacts False l key C s s') (part : ∀ k b, s₁ k b = s' k b ∨ s₁ k b = none)
    (reached : ∀ k a b, (s k a).isSome → (C k).mat b a ≠ 0 → (s' k b).isSome → (s₁ k b).isSome) :
    O.Enacts False l key (fun k => .settled (C k)) s s₁ := fun _ _ ψ τ inj =>
  .settled id (h _ _ ψ τ inj) (fun _ => .inl rfl)
    (fun b => (part _ b.2).imp (congrArg (Option.map _)) (congrArg (Option.map _))) fun x a b ne occ => by
    have next := (h _ _ ψ τ inj).onward Acts.onward x a b ne occ
    simp only [Seats.places, Option.isSome_map] at next occ ⊢
    exact reached _ a b occ ne next

/-- The lists for `V k 0`, `V k 1`, … follow the list for `W k 0`. -/
theorem chain {S : X → ℕ → Type} {W : ∀ k m, Staged (A k) (S k m)} {V : ∀ k m, Staged (S k m) (S k (m + 1))}
    (next : ∀ k m, W k (m + 1) = W k m ⨾ V k m) {σ : ∀ k m, S k m → Option Λ} {D : ℕ → List G} {n : ℕ} {N : X → ℕ}
    (hN : ∀ k, N k = n) (h₀ : O.Enacts rev l key (W · 0) s (σ · 0))
    (h : ∀ m < n, O.Enacts rev (D m) key (V · m) (σ · m) (σ · (m + 1))) :
    O.Enacts rev (l ++ (List.range n).flatMap D) key (fun k => W k (N k)) s fun k => σ k (N k) := by
  obtain rfl : N = fun _ => n := funext hN
  clear hN
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, next]
    exact fun _ _ ψ τ inj => (ih (fun m hm => h m (by omega)) _ _ ψ τ inj).seq (h n n.lt_succ_self _ _ ψ τ inj)

theorem seats (h : O.Enacts rev l key C s s') (e : ∀ k a, s k a = s₀ k a) (e' : ∀ k b, s' k b = s₁ k b) :
    O.Enacts rev l key C s₀ s₁ := (funext₂ e : s = s₀) ▸ (funext₂ e' : s' = s₁) ▸ h

theorem seq (h : O.Enacts rev l key C s s') (h' : O.Enacts rev l' key C' s' s'') :
    O.Enacts rev (l ++ l') key (fun k => C k ⨾ C' k) s s'' := fun _ _ ψ τ inj => (h _ _ ψ τ inj).seq (h' _ _ ψ τ inj)

theorem adj (twice : ∀ l, O.run (O.adj (O.adj l)) = O.run l) (h : O.Enacts True l key C s s') :
    O.Enacts True (O.adj l) key (fun k => (C k).adj) s' s := fun _ _ ψ τ inj => (h _ _ ψ τ inj).adj twice

theorem comp {Y : Type} (h : O.Enacts rev l key C s s') (f : Y → X) :
    O.Enacts rev l (fun k => key (f k)) (fun k => C (f k)) (fun k => s (f k)) fun k => s' (f k) :=
  fun _ _ ψ => h _ _ (f ∘ ψ)

/-- The control is a part of the key. -/
theorem ctl {M : X → Type} {A B : ∀ k, M k → Type} {C : ∀ k c, Staged (A k c) (B k c)} {R : ∀ k, M k → Prop}
    {s : Seats Λ fun k => Σ c, A k c} {s' : Seats Λ fun k => Σ c, B k c} {key' : (Σ k, {c // R k c}) → K'}
    (h : O.Enacts rev l (X := Σ k, {c // R k c}) key' (fun p => C p.1 p.2) (fun p a => s p.1 ⟨p.2, a⟩)
      fun p b => s' p.1 ⟨p.2, b⟩)
    (keys : ∀ p p', key' p = key' p' → key p.1 = key p'.1) (ctls : ∀ k c c', key' ⟨k, c⟩ = key' ⟨k, c'⟩ → c = c')
    (hs : ∀ k c a, ¬R k c → s k ⟨c, a⟩ = none) (hs' : ∀ k c b, ¬R k c → s' k ⟨c, b⟩ = none) :
    O.Enacts rev l key (fun k => .ctl (C k)) s s' := by
  refine fun X' Θ ψ τ inj => .ctl (.occurring (X' := Σ x, {c // R (ψ x) c}) (fun y => ⟨y.1, y.2⟩) ?_
    (h (Σ x, {c // R (ψ x) c}) Θ (fun y => ⟨ψ y.1, y.2⟩) (fun y => τ y.1) ?_) ?_ ?_)
  · rintro ⟨x, c, _⟩ ⟨x', c', _⟩ ⟨⟩
    rfl
  · rintro ⟨x, c⟩ ⟨x', c'⟩ e
    obtain rfl : x = x' := inj (Prod.ext (keys _ _ (congrArg Prod.fst e)) (Prod.mk.inj e).2)
    rw [ctls _ c c' (congrArg Prod.fst e)]
  · exact fun a ha => by simp [Seats.places, hs _ _ _ fun hp => ha ⟨⟨a.1.1, a.1.2, hp⟩, rfl⟩]
  · exact fun b hb => by simp [Seats.places, hs' _ _ _ fun hp => hb ⟨⟨b.1.1, b.1.2, hp⟩, rfl⟩]

/-- On other hardware; what lies beside, `out y`, and the old key determine the new key. -/
theorem hom (h : O.Enacts rev l key C s s')
    (M : O.Hom O' rev ok f view wire) (hl : ∀ g ∈ l, ok g) {key' : X → K'} (out : X → Rest)
    (apart : ∀ y y', key y = key y' → view (out y) = view (out y') → key' y = key' y') :
    O'.Enacts rev (l.flatMap f) key' C (fun y a => (s y a).map (view (out y)))
      fun y b => (s' y b).map (view (out y)) := by
  intro Y Θ ψ τ inj
  let seen y : Set.range view := ⟨view (out (ψ y)), _, rfl⟩
  have same (v : Set.range view) : view v.2.choose = v := v.2.choose_spec
  convert (h Y _ ψ (fun x => (τ x, seen x)) fun x y same => ?_).hom M hl (·.2.2.choose) Prod.fst fun θ θ' views tags =>
    Prod.ext tags (Subtype.ext ((same _).symm.trans (views.trans (same _)))) using 2
  · simp [Seats.places, Function.comp_def, same, seen]
  · simp [Seats.places, Function.comp_def, same, seen]
  · obtain ⟨keys, tags, rests⟩ : _ ∧ τ x = τ y ∧ _ := by simpa [seen] using same
    exact inj (Prod.ext (apart _ _ keys (Subtype.mk.inj rests)) tags)

/-- The frame rule: the list on other wires; the remaining wires hold `out y`, which with the old key determines the
new key. -/
theorem frame {O : Ops G ι} {O' : Ops G' κ} {m e} {s : Seats (ι → Bool) A} {s' : Seats (ι → Bool) B}
    (h : O.Enacts rev l key C s s') (M : O.Moved O' m e) {key' : X → K'} (out : X → κ → Bool)
    (apart : ∀ y y', key y = key y' → (∀ w ∉ Set.range e, out y w = out y' w) → key' y = key' y') :
    O'.Enacts rev (l.map m) key' C (fun y a => (s y a).map (extend e · (out y)))
      fun y b => (s' y b).map (extend e · (out y)) :=
  List.map_eq_flatMap ▸ h.hom M.hom (fun _ _ => trivial) out fun y y' keys rests =>
    apart y y' keys (eq_of_extend_eq (congrFun rests fun _ => false))

end Acts.Enacts

end QL
