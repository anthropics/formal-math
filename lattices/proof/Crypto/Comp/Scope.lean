/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Rename

/-! # Discipline in the use of qubits -/

namespace Crypto.Comp

open ITree

universe u v

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {α : Type u} {β : Type v}

/-- From `top` qubits: distinct positions in use, never fewer than `w` qubits, `w` at the end. -/
@[expose] public def ScopedFrom (w : ℕ) : (top : ℕ) → Comp Θ α → Prop
  | top, .done _ => top = w
  | top, .ask (.qcall _) q k | top, .ask (.gate _) q k =>
      (∀ j, q j < top) ∧ Function.Injective q ∧ ScopedFrom w top (k ())
  | top, .ask .measure q k => q < top ∧ ∀ r, ScopedFrom w top (k r)
  | top, .ask .alloc n k => ScopedFrom w (top + n) (k ())
  | top, .ask .free n k => w + n ≤ top ∧ ScopedFrom w (top - n) (k ())
  | top, .ask (.call _) _ k => ∀ r, ScopedFrom w top (k r)
  | top, .ask (.idle _) _ k => ScopedFrom w top (k ())
  | _, .ask .abort _ _ => True

/-- A computation on `w` qubits, which discards exactly what it allocates. -/
public abbrev Scoped (w : ℕ) (t : Comp Θ α) : Prop := ScopedFrom w w t

@[simp] public theorem scopedFrom_done {w top : ℕ} {a : α} : ScopedFrom w top (.done a : Comp Θ α) ↔ top = w := .rfl

/-- The qubits in use after an effect. -/
@[expose, simp] public def topAfter (top : ℕ) : (e : Eff Ω Ξ) → Θ.effects.In e → ℕ
  | .alloc, n => top + n
  | .free, n => top - n
  | .call _, _ | .qcall _, _ | .idle _, _ | .gate _, _ | .measure, _ | .abort, _ => top

public theorem ScopedFrom.next {w top : ℕ} {e q} {k : Θ.effects.Out e → Comp Θ α} (h : ScopedFrom w top (.ask e q k))
    (r : Θ.effects.Out e) : ScopedFrom w (topAfter top e q) (k r) := by
  cases e
  exacts [h r, h.2.2, h, h.2.2, h.2 r, h, h.2, r.elim]

/-- A computation scoped down to `w`, followed on each path by one scoped from `w` down to `v`. -/
public theorem ScopedFrom.bind_of_path {v w top : ℕ} {t : Comp Θ α} {f : α → Comp Θ β} (hv : v ≤ w)
    (h : ScopedFrom w top t) (hf : ∀ es a, t.Path es a → ScopedFrom v w (f a)) : ScopedFrom v top (t.bind f) := by
  induction t generalizing top with
  | done a => exact h ▸ hf _ a (.done a)
  | ask e q k ih =>
    replace ih r {top} h := ih r (top := top) h fun _ _ p => hf _ _ (.ask r p)
    cases e with
    | qcall | gate => exact ⟨h.1, h.2.1, ih _ h.2.2⟩
    | measure => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | free => exact ⟨by have := h.1; omega, ih _ h.2⟩
    | call => exact fun r => ih r (h r)
    | alloc | idle => exact ih _ h
    | abort => trivial

public theorem ScopedFrom.bind {v w top : ℕ} {t : Comp Θ α} {f : α → Comp Θ β} (hv : v ≤ w) (h : ScopedFrom w top t)
    (hf : ∀ a, ScopedFrom v w (f a)) : ScopedFrom v top (t.bind f) :=
  h.bind_of_path hv fun _ a _ => hf a

public theorem Scoped.bind {w : ℕ} {t : Comp Θ α} {f : α → Comp Θ β} (h : Scoped w t) (hf : ∀ a, Scoped w (f a)) :
    Scoped w (t.bind f) :=
  ScopedFrom.bind le_rfl h hf

@[simp] public theorem scopedFrom_map {w top : ℕ} {t : Comp Θ α} {f : α → β} :
    ScopedFrom w top (t.map f) ↔ ScopedFrom w top t := by
  induction t generalizing top with
  | done => rfl
  | ask e q k ih => cases e <;> simp [ScopedFrom, ih]

public theorem ScopedFrom.rename {w top d : ℕ} {ρ : ℕ → ℕ} {t : Comp Θ α} (hρ : IsPlacement w top ρ)
    (h : ScopedFrom w (w + d) t) : ScopedFrom top (top + d) (rename ρ t) := by
  induction t generalizing d with
  | done a => simpa using h
  | ask e q k ih =>
    cases e with
    | qcall | gate => exact ⟨fun j => hρ.lt_add (h.1 j), hρ.injective.comp h.2.1, ih _ h.2.2⟩
    | measure => exact ⟨hρ.lt_add h.1, fun r => ih r (h.2 r)⟩
    | free =>
      have hq : q ≤ d := Nat.le_of_add_le_add_left h.1
      exact ⟨Nat.add_le_add_left hq _, Nat.add_sub_assoc hq _ ▸ ih _ (Nat.add_sub_assoc hq _ ▸ h.2)⟩
    | call => exact fun r => ih r (h r)
    | alloc => exact (Nat.add_assoc top d q ▸ ih () (d := d + q) (Nat.add_assoc w d q ▸ h) :)
    | idle => exact ih _ h
    | abort => trivial

public theorem Scoped.rename {w top : ℕ} {ρ : ℕ → ℕ} {t : Comp Θ α} (hρ : IsPlacement w top ρ) (h : Scoped w t) :
    Scoped top (rename ρ t) :=
  ScopedFrom.rename (d := 0) hρ h

public theorem Scoped.withQubits {w n : ℕ} {t : Comp Θ α} (h : Scoped (w + n) t) : Scoped w (withQubits n t) := by
  unfold Comp.withQubits alloc free; split
  · subst n; simpa using h
  · exact ScopedFrom.bind (t := t) (Nat.le_add_right w n) h fun a => ⟨le_rfl, by simp⟩

public theorem ScopedFrom.mapNames {w top : ℕ} {t : Comp Θ α} (φ : Θ.Hom Θ') (h : ScopedFrom w top t) :
    ScopedFrom w top (mapNames φ t) := by
  induction t generalizing top with
  | done a => exact h
  | ask e q k ih =>
    cases e with
    | qcall => exact ⟨fun _ => h.1 _, h.2.1.comp (Fin.cast_injective _), ih _ h.2.2⟩
    | gate => exact ⟨h.1, h.2.1, ih _ h.2.2⟩
    | measure => exact ⟨h.1, fun r => ih r (h.2 r)⟩
    | free => exact ⟨h.1, ih _ h.2⟩
    | call => exact fun r => ih _ (h _)
    | alloc | idle => exact ih _ h
    | abort => trivial

/-! ## Classical computations -/

/-- A computation that does not touch qubits. -/
@[expose] public def Classical : Comp Θ α → Prop
  | .done _ => True
  | .ask (.call _) _ k => ∀ r, Classical (k r)
  | .ask (.idle _) _ k => Classical (k ())
  | .ask .abort _ _ => True
  | .ask .. => False

@[simp] public theorem classical_done (a : α) : Classical (.done a : Comp Θ α) := trivial

public theorem classical_bind {t : Comp Θ α} {f : α → Comp Θ β} :
    Classical (t.bind f) ↔ Classical t ∧ ∀ es a, t.Path es a → Classical (f a) := by
  induction t with
  | done => simp
  | ask e q k ih =>
    have paths : (∀ es a, (ask e q k).Path es a → Classical (f a)) ↔ ∀ r es a, (k r).Path es a → Classical (f a) :=
      ⟨fun h r _ _ p => h _ _ (.ask r p), fun h _ _ p => have ⟨r, _, _, p⟩ := path_ask.1 p; h r _ _ p⟩
    rw [paths]
    cases e
    case call => exact (forall_congr' ih).trans forall_and
    case idle => exact (ih ()).trans (and_congr_right' ⟨fun h _ => h, (· ())⟩)
    case abort => exact iff_of_true trivial ⟨trivial, nofun⟩
    all_goals exact iff_of_false id And.left

public theorem Classical.bind {t : Comp Θ α} {f : α → Comp Θ β} (h : Classical t) (hf : ∀ a, Classical (f a)) :
    Classical (t.bind f) :=
  classical_bind.2 ⟨h, fun _ a _ => hf a⟩

@[simp] public theorem classical_map {t : Comp Θ α} {f : α → β} : Classical (t.map f) ↔ Classical t := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [Classical, ih]

public theorem Classical.scoped {t : Comp Θ α} (h : Classical t) (w : ℕ) : Scoped w t := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> first | exact h.elim | exact fun r => ih r (h r) | exact ih _ h | trivial

public theorem Classical.rename_eq {t : Comp Θ α} (h : Classical t) (ρ : ℕ → ℕ) : rename ρ t = t := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp_all [Classical, renameQuery]

public theorem Classical.mapNames {t : Comp Θ α} (h : Classical t) (φ : Θ.Hom Θ') : Classical (mapNames φ t) := by
  induction t with
  | done => trivial
  | ask e q k ih => cases e <;> first | exact h.elim | exact fun r => ih _ (h _) | exact ih _ h | trivial

public theorem _root_.Crypto.ITree.Rel.classical_iff {R : α → β → Prop} {t : Comp Θ α} {s : Comp Θ β} (h : Rel R t s) :
    t.Classical ↔ s.Classical := by
  induction h with
  | done => rfl
  | @ask e _ _ _ _ ih => cases e <;> simp [Comp.Classical, ih]

end Crypto.Comp
