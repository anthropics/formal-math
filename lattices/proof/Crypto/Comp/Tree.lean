/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Order.Filter.Finite
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Filter.Defs

/-! # Interaction trees

A tree over a signature (names, each with a query and an answer type) returns a result, or asks a name a query and
continues on the answer. `Path` lists the events on the way to a result, `All` says that every
path ends and satisfies a predicate, `Rel` relates two trees that ask the same queries. -/

namespace Crypto

universe u v w

/-- A signature of queries: the names, and each name's query and answer types. -/
public structure ITree.Sig : Type 1 where
  /-- the names -/
  Ω : Type
  /-- a name's queries -/
  In : Ω → Type
  /-- a name's answers -/
  Out : Ω → Type

/-- An interaction tree: return a result, or ask name `o` the query `q` and continue. -/
public inductive ITree (S : ITree.Sig) (L : Type u) : Type u where
  | done (out : L)
  | ask (o : S.Ω) (q : S.In o) (k : S.Out o → ITree S L)

namespace ITree

variable {S : Sig} {α : Type u} {β : Type v} {γ : Type w}

/-! ## The monad -/

/-- Apply `f` to the results. -/
@[expose] public def map (f : α → β) : ITree S α → ITree S β
  | done l => done (f l)
  | ask o q k => ask o q fun a => (k a).map f

/-- `t`, then the tree its result selects. -/
@[expose] public def bind : ITree S α → (α → ITree S β) → ITree S β
  | done l, f => f l
  | ask o q k, f => ask o q fun a => (k a).bind f

@[simp] public theorem map_done (f : α → β) (a : α) : (done a : ITree S α).map f = done (f a) := (rfl)

@[simp] public theorem ite_done (c : Prop) [Decidable c] (a b : α) :
    (if c then done a else done b : ITree S α) = done (if c then a else b) := (apply_ite _ _ _ _).symm

public theorem dite_done (c : Prop) [Decidable c] (a : c → α) (b : ¬c → α) :
    (if h : c then done (a h) else done (b h) : ITree S α) = done (if h : c then a h else b h) := (apply_dite ..).symm

@[simp] public theorem map_ask (f : α → β) (o : S.Ω) (q : S.In o) (k : S.Out o → ITree S α) :
    (ask o q k).map f = ask o q fun r => (k r).map f := (rfl)

@[simp] public theorem done_bind (a : α) (f : α → ITree S β) : (done a).bind f = f a := (rfl)

@[simp] public theorem ask_bind (o : S.Ω) (q : S.In o) (k : S.Out o → ITree S α) (f : α → ITree S β) :
    (ask o q k).bind f = ask o q fun r => (k r).bind f := (rfl)

@[simp] public theorem bind_done_comp (t : ITree S α) (f : α → β) : (t.bind fun a => done (f a)) = t.map f := by
  induction t <;> simp [*]

@[simp] public theorem map_id' (t : ITree S α) : (t.map fun a => a) = t := by induction t <;> simp [*]

@[simp] public theorem map_id (t : ITree S α) : t.map id = t := t.map_id'

@[simp] public theorem bind_done (t : ITree S α) : t.bind done = t := by induction t <;> simp [*]

@[simp] public theorem bind_assoc (t : ITree S α) (f : α → ITree S β) (g : β → ITree S γ) :
    (t.bind f).bind g = t.bind fun a => (f a).bind g := by
  induction t <;> simp [*]

@[simp] public theorem map_bind (t : ITree S α) (f : α → ITree S β) (g : β → γ) :
    (t.bind f).map g = t.bind fun a => (f a).map g := by
  induction t <;> simp [*]

@[simp] public theorem bind_map (t : ITree S α) (f : α → β) (g : β → ITree S γ) :
    (t.map f).bind g = t.bind fun a => g (f a) := by
  induction t <;> simp [*]

@[simp] public theorem map_map (t : ITree S α) (f : α → β) (g : β → γ) : (t.map f).map g = t.map fun a => g (f a) := by
  induction t <;> simp [*]

/-! ## Paths -/

/-- An event on a path: the name asked, the query, the answer. -/
public structure Event (S : Sig) : Type where
  name : S.Ω
  query : S.In name
  answer : S.Out name

/-- The tree returns `a` after the events `es` (earliest first). -/
public inductive Path : ITree S α → List (Event S) → α → Prop where
  | done (a : α) : Path (done a) [] a
  | ask {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} (r : S.Out o) {es : List (Event S)} {a : α} :
      Path (k r) es a → Path (ask o q k) (⟨o, q, r⟩ :: es) a

/-- Every path ends in a result, and `Φ` holds of its events and its result. -/
public inductive All : ITree S α → (List (Event S) → α → Prop) → Prop where
  | done {a : α} {Φ : List (Event S) → α → Prop} : Φ [] a → All (done a) Φ
  | ask {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} {Φ : List (Event S) → α → Prop} :
      Nonempty (S.Out o) → (∀ r, All (k r) fun es => Φ (⟨o, q, r⟩ :: es)) → All (ask o q k) Φ

/-- Every path ends in a result: no query is without answers. -/
public abbrev Total (t : ITree S α) : Prop := t.All fun _ _ => True

variable {t : ITree S α} {Φ Ψ : List (Event S) → α → Prop}

@[simp] public theorem path_done {a b : α} {es : List (Event S)} : (done a).Path es b ↔ es = [] ∧ b = a :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => h ▸ h' ▸ .done _⟩

@[simp] public theorem path_ask {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} {es : List (Event S)} {a : α} :
    (ask o q k).Path es a ↔ ∃ r es', es = ⟨o, q, r⟩ :: es' ∧ (k r).Path es' a :=
  ⟨fun h => by cases h; exact ⟨_, _, rfl, ‹_›⟩, fun ⟨r, _, e, h⟩ => e ▸ .ask r h⟩

public theorem path_bind {f : α → ITree S β} {es : List (Event S)} {b : β} :
    (t.bind f).Path es b ↔ ∃ es₁ a es₂, t.Path es₁ a ∧ (f a).Path es₂ b ∧ es = es₁ ++ es₂ := by
  induction t generalizing es with
  | done a => simp
  | ask o q k ih =>
    simp only [ask_bind, path_ask, ih]
    constructor
    · rintro ⟨r, _, rfl, es₁, a, es₂, h₁, h₂, rfl⟩; exact ⟨_, a, es₂, ⟨r, es₁, rfl, h₁⟩, h₂, rfl⟩
    · rintro ⟨_, a, es₂, ⟨r, es₁, rfl, h₁⟩, h₂, rfl⟩; exact ⟨r, _, rfl, es₁, a, es₂, h₁, h₂, rfl⟩

public theorem path_map {f : α → β} {es : List (Event S)} {b : β} :
    (t.map f).Path es b ↔ ∃ a, t.Path es a ∧ b = f a := by
  simp [← bind_done_comp, path_bind]

@[simp] public theorem all_done {a : α} : (done a).All Φ ↔ Φ [] a := ⟨fun | .done h => h, .done⟩

@[simp] public theorem all_ask {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} :
    (ask o q k).All Φ ↔ Nonempty (S.Out o) ∧ ∀ r, (k r).All fun es => Φ (⟨o, q, r⟩ :: es) :=
  ⟨fun | .ask h h' => ⟨h, h'⟩, fun h => .ask h.1 h.2⟩

public theorem All.result {a : α} (h : All (.done a) Φ) : Φ [] a := all_done.1 h

public theorem All.nonempty {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} (h : All (.ask o q k) Φ) :
    Nonempty (S.Out o) :=
  (all_ask.1 h).1

public theorem All.next {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} (h : All (.ask o q k) Φ) (r : S.Out o) :
    (k r).All fun es => Φ (⟨o, q, r⟩ :: es) :=
  (all_ask.1 h).2 r

public theorem All.path (h : t.All Φ) {es : List (Event S)} {a : α} (p : t.Path es a) : Φ es a := by
  induction h generalizing es with
  | done h => cases p; exact h
  | ask _ _ ih => cases p with | ask r p => exact ih r p

/-- A tree on which some predicate always holds satisfies every predicate true of its paths. -/
public theorem All.of_path (h : t.All Φ) (hp : ∀ es a, t.Path es a → Ψ es a) : t.All Ψ := by
  induction h generalizing Ψ with
  | done => exact .done (hp _ _ (.done _))
  | ask h _ ih => exact .ask h fun r => ih r fun _ _ p => hp _ _ (.ask r p)

public theorem All.total (h : t.All Φ) : t.Total := h.of_path fun _ _ _ => trivial

public theorem All.mono (h : t.All Φ) (hi : ∀ es a, Φ es a → Ψ es a) : t.All Ψ :=
  h.of_path fun _ _ p => hi _ _ (h.path p)

public theorem All.and (h : t.All Φ) (h' : t.All Ψ) : t.All fun es a => Φ es a ∧ Ψ es a :=
  h.of_path fun _ _ p => ⟨h.path p, h'.path p⟩

public theorem all_bind {f : α → ITree S β} {Φ : List (Event S) → β → Prop} :
    (t.bind f).All Φ ↔ t.All fun es a => (f a).All fun es' => Φ (es ++ es') := by
  induction t generalizing Φ <;> simp [*]

@[simp] public theorem all_map {f : α → β} {Φ : List (Event S) → β → Prop} :
    (t.map f).All Φ ↔ t.All fun es a => Φ es (f a) := by
  induction t generalizing Φ <;> simp [*]

/-- A total tree has a path. -/
public theorem All.exists_path (h : t.All Φ) : ∃ es a, t.Path es a := by
  induction h with
  | done => exact ⟨_, _, .done _⟩
  | ask h _ ih => obtain ⟨r⟩ := h; obtain ⟨_, a, p⟩ := ih r; exact ⟨_, a, .ask r p⟩

public theorem All.exists (h : t.All Φ) : ∃ es a, Φ es a :=
  have ⟨es, a, p⟩ := h.exists_path
  ⟨es, a, h.path p⟩

/-- Only the continuations of results that are reached matter. -/
public theorem bind_congr_path {f g : α → ITree S β} (h : ∀ es a, t.Path es a → f a = g a) : t.bind f = t.bind g := by
  induction t with
  | done => exact h _ _ (.done _)
  | ask e q k ih => exact congrArg (ask e q) (funext fun r => ih r fun _ _ p => h _ _ (.ask r p))

/-- With finitely many answers per query, `All` commutes with `∀ᶠ`. -/
public theorem All.eventually [∀ o, Finite (S.Out o)] {ι : Type*} {F : Filter ι} {Φ : ι → List (Event S) → α → Prop}
    (h : t.All fun es a => ∀ᶠ i in F, Φ i es a) : ∀ᶠ i in F, t.All (Φ i) := by
  induction t generalizing Φ with
  | done => exact h.result.mono fun _ => .done
  | ask _ _ _ ih => exact (Filter.eventually_all.2 fun r => ih r (h.next r)).mono fun _ => .ask h.nonempty

/-! ## Trees of the same shape -/

/-- The trees ask the same queries, and their results after the same answers are related. -/
public inductive Rel (R : α → β → Prop) : ITree S α → ITree S β → Prop where
  | done {a : α} {b : β} : R a b → Rel R (done a) (done b)
  | ask {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} {l : S.Out o → ITree S β} :
      (∀ r, Rel R (k r) (l r)) → Rel R (ask o q k) (ask o q l)

variable {R R' : α → β → Prop} {s : ITree S β}

@[simp] public theorem rel_done {a : α} {b : β} : Rel (S := S) R (done a) (done b) ↔ R a b :=
  ⟨fun | .done h => h, .done⟩

@[simp] public theorem rel_ask {o : S.Ω} {q : S.In o} {k : S.Out o → ITree S α} {l : S.Out o → ITree S β} :
    Rel R (ask o q k) (ask o q l) ↔ ∀ r, Rel R (k r) (l r) :=
  ⟨fun | .ask h => h, .ask⟩

/-- The relation may be replaced by any that holds of related results on a common path. -/
public theorem Rel.of_path (h : Rel R t s) (hp : ∀ es a b, t.Path es a → s.Path es b → R a b → R' a b) :
    Rel R' t s := by
  induction h with
  | done h => exact .done (hp _ _ _ (.done _) (.done _) h)
  | ask _ ih => exact .ask fun r => ih r fun _ _ _ p p' => hp _ _ _ (.ask r p) (.ask r p')

public theorem Rel.mono (h : Rel R t s) (hi : ∀ a b, R a b → R' a b) : Rel R' t s :=
  h.of_path fun _ _ _ _ _ => hi _ _

public theorem Rel.refl {R : α → α → Prop} (h : ∀ a, R a a) (t : ITree S α) : Rel R t t := by
  induction t <;> simp [*]

public theorem Rel.flip (h : Rel R t s) : Rel (fun b a => R a b) s t := by
  induction h <;> simp [*]

public theorem Rel.trans {R₂ : β → γ → Prop} {u : ITree S γ} (h : Rel R t s) (h₂ : Rel R₂ s u) :
    Rel (fun a c => ∃ b, R a b ∧ R₂ b c) t u := by
  induction h generalizing u with
  | done h => cases h₂; exact .done ⟨_, h, ‹_›⟩
  | ask _ ih => cases h₂ with | ask h₂ => exact .ask fun r => ih r (h₂ r)

@[simp] public theorem rel_eq {s : ITree S α} : Rel (· = ·) t s ↔ t = s :=
  ⟨fun h => by induction h with | done h => rw [h] | ask _ ih => rw [funext ih], fun h => h ▸ .refl (fun _ => rfl) t⟩

public theorem Rel.bind {α' : Type w} {β' : Type*} {R₂ : α' → β' → Prop} {f : α → ITree S α'} {g : β → ITree S β'}
    (h : Rel R t s) (hf : ∀ a b, R a b → Rel R₂ (f a) (g b)) : Rel R₂ (t.bind f) (s.bind g) := by
  induction h with
  | done h => exact hf _ _ h
  | ask _ ih => exact .ask ih

@[simp] public theorem rel_map_left {f : γ → α} {t : ITree S γ} :
    Rel R (t.map f) s ↔ Rel (fun c b => R (f c) b) t s := by
  induction t generalizing s with
  | done => exact ⟨fun | .done h => .done h, fun | .done h => .done h⟩
  | ask _ _ _ ih =>
    exact ⟨fun | .ask h => .ask fun r => (ih r).1 (h r), fun | .ask h => .ask fun r => (ih r).2 (h r)⟩

@[simp] public theorem rel_map_right {f : γ → β} {s : ITree S γ} :
    Rel R t (s.map f) ↔ Rel (fun a c => R a (f c)) t s :=
  ⟨fun h => (rel_map_left.1 h.flip).flip, fun h => (rel_map_left.2 h.flip).flip⟩

public theorem Rel.map_eq {f : α → γ} {g : β → γ} (h : Rel (fun a b => f a = g b) t s) : t.map f = s.map g :=
  rel_eq.1 (rel_map_left.2 (rel_map_right.2 h))

public theorem rel_map (f : α → β) (t : ITree S α) : Rel (fun a b => f a = b) t (t.map f) :=
  rel_map_right.2 (.refl (R := fun a c => f a = f c) (fun _ => rfl) t)

public theorem Rel.path (h : Rel R t s) {es : List (Event S)} {a : α} (p : t.Path es a) :
    ∃ b, s.Path es b ∧ R a b := by
  induction h generalizing es with
  | done h => cases p; exact ⟨_, .done _, h⟩
  | ask _ ih => cases p with | ask r p => obtain ⟨b, p', h⟩ := ih r p; exact ⟨b, .ask r p', h⟩

/-- A predicate on all paths passes to a related tree. -/
public theorem Rel.all (h : Rel R t s) {Ψ : List (Event S) → β → Prop} (hs : s.All Ψ) :
    t.All fun es a => ∃ b, R a b ∧ Ψ es b := by
  induction h generalizing Ψ with
  | done h => exact .done ⟨_, h, hs.result⟩
  | ask _ ih => cases hs with | ask h hs => exact .ask h fun r => ih r (hs r)

public theorem Rel.total (h : Rel R t s) (hs : s.Total) : t.Total := (h.all hs).total

/-- A tree that has all paths of a total tree has its shape. -/
public theorem Rel.of_all (h : s.All fun es b => ∃ a, t.Path es a ∧ R a b) : Rel R t s := by
  induction s generalizing t with
  | done => obtain ⟨_, p, r⟩ := h.result; cases p; exact .done r
  | ask o q k ih =>
    obtain ⟨_, _, p⟩ := h.exists_path
    cases p with | ask r p =>
    obtain ⟨_, p', -⟩ := h.path (.ask r p)
    cases p'
    exact .ask fun r => ih r ((h.next r).mono fun _ _ ⟨a, p, r⟩ => ⟨a, by cases p; assumption, r⟩)

/-- A total tree is determined by its paths. -/
public theorem eq_of_path {s : ITree S α} (ht : t.Total) (h : ∀ es a, t.Path es a → s.Path es a) : t = s :=
  (rel_eq.1 (.of_all (ht.of_path fun _ a p => ⟨a, h _ _ p, rfl⟩))).symm

/-! ## Budgets along paths -/

/-- On every path, ended or not, the weights of the queries add up to at most `b`. -/
@[expose] public def Within {B : Type} [LE B] [Sub B] : ITree S α → ((o : S.Ω) → S.In o → B) → B → Prop
  | done _, _, _ => True
  | ask o q k, w, b => w o q ≤ b ∧ ∀ a, (k a).Within w (b - w o q)

@[simp] public theorem within_map {B : Type} [LE B] [Sub B] {w : (o : S.Ω) → S.In o → B} {f : α → β} {b : B} :
    (t.map f).Within w b ↔ t.Within w b := by
  induction t generalizing b <;> simp [Within, *]

public theorem Within.mono {w : (o : S.Ω) → S.In o → ℕ} {m n : ℕ} (h : t.Within w m) (hmn : m ≤ n) : t.Within w n := by
  induction t generalizing m n with
  | done => trivial
  | ask o q k ih => exact ⟨h.1.trans hmn, fun a => ih a (h.2 a) (Nat.sub_le_sub_right hmn _)⟩

public theorem Within.bind {w : (o : S.Ω) → S.In o → ℕ} {f : α → ITree S β} {m n : ℕ} (h : t.Within w m)
    (hf : ∀ a, (f a).Within w n) : (t.bind f).Within w (m + n) := by
  induction t generalizing m with
  | done a => exact (hf a).mono (Nat.le_add_left ..)
  | ask o q k ih => exact ⟨h.1.trans (Nat.le_add_right ..), fun a => Nat.sub_add_comm h.1 ▸ ih a (h.2 a)⟩

end ITree

end Crypto
