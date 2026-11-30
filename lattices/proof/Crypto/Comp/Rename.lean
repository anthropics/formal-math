/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Basic
public import Crypto.Comp.Placement

/-! # Renaming the qubits and the oracles of a computation -/

namespace Crypto.Comp

open ITree

universe u v

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {α : Type u} {β : Type v}

/-! ## Qubits -/

/-- A query with qubit `j` renamed `ρ j`. -/
@[expose] public def renameQuery (ρ : ℕ → ℕ) : (e : Eff Ω Ξ) → Θ.effects.In e → Θ.effects.In e
  | .qcall _, q | .gate _, q => fun j => ρ (q j)
  | .measure, q => ρ q
  | .call _, q | .idle _, q | .alloc, q | .free, q | .abort, q => q

/-- The computation with qubit `j` renamed `ρ j`. -/
@[expose] public def rename (ρ : ℕ → ℕ) : Comp Θ α → Comp Θ α
  | .done a => .done a
  | .ask e q k => .ask e (renameQuery ρ e q) fun r => rename ρ (k r)

/-- A computation on `w` qubits run on `win 0, …, win (w - 1)`, allocating from `top` up. -/
public abbrev place (win : ℕ → ℕ) (w top : ℕ) : Comp Θ α → Comp Θ α := rename (placement win w top)

/-- A computation on `k + n` qubits run on `k` new qubits followed by the `n` in use. -/
@[expose] public def withFresh (k n : ℕ) (t : Comp Θ α) : Comp Θ α :=
  withQubits k (rename (exchange n k) t)

@[simp] public theorem rename_done (ρ : ℕ → ℕ) (a : α) : rename ρ (.done a : Comp Θ α) = .done a := rfl

@[simp] public theorem rename_ask (ρ : ℕ → ℕ) (e : Eff Ω Ξ) (q : Θ.effects.In e) (k : Θ.effects.Out e → Comp Θ α) :
    rename ρ (.ask e q k) = .ask e (renameQuery ρ e q) fun r => rename ρ (k r) := rfl

@[simp] public theorem rename_id (t : Comp Θ α) : rename id t = t := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [renameQuery, ih]

@[simp] public theorem place_zero (win : ℕ → ℕ) (t : Comp Θ α) : place win 0 0 t = t := by
  rw [place, placement_zero, rename_id]

public theorem place_var (w : ℕ) (g : ℕ → ℕ) (t : Comp Θ α) :
    place (fun j => if j < w then j else g j) w w t = t := by
  rw [place, placement_congr (win' := id) fun j h => by exact ite_eq_left h, placement_id, rename_id]

@[simp] public theorem rename_call (ρ : ℕ → ℕ) (o : Ω) (q : BitVec (Θ.inW o)) (f : BitVec (Θ.outW o) → Comp Θ α) :
    rename ρ (.ask (.call o) q f) = .ask (.call o) q fun x => rename ρ (f x) := rfl

@[simp] public theorem rename_rename (ρ σ : ℕ → ℕ) (t : Comp Θ α) : rename ρ (rename σ t) = rename (ρ ∘ σ) t := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [renameQuery, ih]

@[simp] public theorem rename_bind (ρ : ℕ → ℕ) (t : Comp Θ α) (f : α → Comp Θ β) :
    rename ρ (t.bind f) = (rename ρ t).bind fun a => rename ρ (f a) := by
  induction t <;> simp [*]

@[simp] public theorem rename_map (ρ : ℕ → ℕ) (t : Comp Θ α) (f : α → β) :
    rename ρ (t.map f) = (rename ρ t).map f := by
  induction t <;> simp [*]

@[simp] public theorem rename_alloc (ρ : ℕ → ℕ) (n : ℕ) : rename ρ (alloc n : Comp Θ Unit) = alloc n := by
  unfold alloc; split <;> rfl

@[simp] public theorem rename_free (ρ : ℕ → ℕ) (n : ℕ) : rename ρ (free n : Comp Θ Unit) = free n := by
  unfold free; split <;> rfl

public theorem rename_withQubits (ρ : ℕ → ℕ) (k : ℕ) (t : Comp Θ α) :
    rename ρ (withQubits k t) = withQubits k (rename ρ t) := by
  simp [withQubits]

/-- New wires where there were none. -/
public theorem withFresh_zero {k : ℕ} {t : Comp Θ α} : withFresh k 0 t = withQubits k t := by
  rw [withFresh, zero_exchange, rename_id]

/-- A trace with qubit `j` renamed `ρ j`. -/
@[expose] public def Trace.rename (ρ : ℕ → ℕ) (es : Trace Θ) : Trace Θ :=
  es.map fun e => ⟨e.name, renameQuery ρ e.name e.query, e.answer⟩

public theorem Trace.rename_append (ρ : ℕ → ℕ) (es es' : Trace Θ) :
    Trace.rename ρ (es ++ es') = Trace.rename ρ es ++ Trace.rename ρ es' :=
  List.map_append

@[simp] public theorem all_rename {ρ : ℕ → ℕ} {t : Comp Θ α} {Φ : Trace Θ → α → Prop} :
    (rename ρ t).All Φ ↔ t.All fun es => Φ (Trace.rename ρ es) := by
  induction t generalizing Φ <;> simp [Trace.rename, *]

public theorem path_rename {ρ : ℕ → ℕ} {t : Comp Θ α} {es : Trace Θ} {a : α} :
    (rename ρ t).Path es a ↔ ∃ es', t.Path es' a ∧ es = Trace.rename ρ es' := by
  induction t generalizing es with
  | done => exact ⟨fun | .done _ => ⟨_, .done _, rfl⟩, fun ⟨_, p, e⟩ => by cases p; exact e ▸ .done _⟩
  | ask e q k ih =>
    simp only [rename_ask, path_ask, ih]
    constructor
    · rintro ⟨r, _, rfl, es', p, rfl⟩; exact ⟨_, ⟨r, es', rfl, p⟩, rfl⟩
    · rintro ⟨_, ⟨r, es', rfl, p⟩, rfl⟩; exact ⟨r, _, rfl, es', p, rfl⟩

public theorem _root_.Crypto.ITree.Rel.rename {R : α → β → Prop} {t : Comp Θ α} {s : Comp Θ β} (h : Rel R t s)
    (ρ : ℕ → ℕ) : Rel R (t.rename ρ) (s.rename ρ) := by
  induction h <;> simp [*]

/-! ## Oracles -/

/-- The computation calling `φ o` where it called `o`. -/
@[expose] public def mapNames (φ : Θ.Hom Θ') : Comp Θ α → Comp Θ' α
  | .done a => .done a
  | .ask (.call o) q k =>
      .ask (.call (φ.call o)) (q.cast (φ.inW_eq o)) fun r => mapNames φ (k (r.cast (φ.outW_eq o).symm))
  | .ask (.qcall o) q k => .ask (.qcall (φ.qcall o)) (fun j => q (j.cast (φ.block_eq o).symm)) fun r => mapNames φ (k r)
  | .ask (.idle o) q k => .ask (.idle (φ.qcall o)) q fun r => mapNames φ (k r)
  | .ask (.gate g) q k => .ask (.gate g) q fun r => mapNames φ (k r)
  | .ask .measure q k => .ask .measure q fun r => mapNames φ (k r)
  | .ask .alloc q k => .ask .alloc q fun r => mapNames φ (k r)
  | .ask .free q k => .ask .free q fun r => mapNames φ (k r)
  | .ask .abort _ _ => abort

@[simp] public theorem mapNames_done (φ : Θ.Hom Θ') (a : α) : mapNames φ (.done a) = .done a := rfl

@[simp] public theorem mapNames_bind (φ : Θ.Hom Θ') (t : Comp Θ α) (f : α → Comp Θ β) :
    mapNames φ (t.bind f) = (mapNames φ t).bind fun a => mapNames φ (f a) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> exact congrArg (ask _ _) (funext fun r => by first | exact ih _ | exact r.elim)

@[simp] public theorem mapNames_map (φ : Θ.Hom Θ') (t : Comp Θ α) (f : α → β) :
    mapNames φ (t.map f) = (mapNames φ t).map f := by
  simp [← bind_done_comp]

@[simp] public theorem mapNames_alloc (φ : Θ.Hom Θ') (n : ℕ) : mapNames φ (alloc n) = alloc n := by
  unfold alloc; split <;> rfl

@[simp] public theorem mapNames_free (φ : Θ.Hom Θ') (n : ℕ) : mapNames φ (free n) = free n := by
  unfold free; split <;> rfl

public theorem mapNames_rename (φ : Θ.Hom Θ') (ρ : ℕ → ℕ) (t : Comp Θ α) :
    mapNames φ (rename ρ t) = rename ρ (mapNames φ t) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> exact congrArg (ask _ _) (funext fun r => by first | exact ih _ | exact r.elim)

public theorem all_mapNames {φ : Θ.Hom Θ'} {t : Comp Θ α} {Φ : α → Prop} :
    ((mapNames φ t).All fun _ => Φ) ↔ t.All fun _ => Φ := by
  induction t with
  | done => simp [mapNames]
  | ask e q k ih =>
    cases e <;> simp only [mapNames, all_ask, ih]
    case call o =>
      exact ⟨fun h => ⟨⟨0⟩, fun r => by simpa using h.2 (r.cast (φ.outW_eq o))⟩, fun h => ⟨⟨0⟩, fun _ => h.2 _⟩⟩
    case abort => simp

public theorem _root_.Crypto.ITree.Rel.mapNames {R : α → β → Prop} {t : Comp Θ α} {s : Comp Θ β} (h : Rel R t s)
    (φ : Θ.Hom Θ') : Rel R (t.mapNames φ) (s.mapNames φ) := by
  induction h with
  | done h => exact .done h
  | @ask e _ _ _ _ ih => cases e <;> exact .ask fun _ => by first | exact ih _ | contradiction

end Crypto.Comp
