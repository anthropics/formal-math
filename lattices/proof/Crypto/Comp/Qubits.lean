/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate

/-! # How many qubits a computation uses -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ : Type} {α β : Type*} {Θ : QSig Ω Ξ} {N : ℕ∞} {top : ℕ} {t : Comp Θ α}

/-- With `top` qubits in use at the start, never more than `N` are in use. -/
@[expose] public def QubitsWithin (N : ℕ∞) : (top : ℕ) → Comp Θ α → Prop
  | top, .done _ => top ≤ N
  | top, .ask e q k => top ≤ N ∧ ∀ r, QubitsWithin N (topAfter top e q) (k r)

public theorem QubitsWithin.le (h : QubitsWithin N top t) : top ≤ N := by cases t; exacts [h, h.1]

public theorem QubitsWithin.mono {N' : ℕ∞} (h : QubitsWithin N top t) (hN : N ≤ N') : QubitsWithin N' top t := by
  induction t generalizing top with
  | done => exact h.trans hN
  | ask _ _ _ ih => exact ⟨h.1.trans hN, fun r => ih r (h.2 r)⟩

@[simp] public theorem qubitsWithin_map {f : α → β} : QubitsWithin N top (t.map f) ↔ QubitsWithin N top t := by
  induction t generalizing top <;> simp [QubitsWithin, *]

@[simp] public theorem qubitsWithin_rename {ρ : ℕ → ℕ} : QubitsWithin N top (rename ρ t) ↔ QubitsWithin N top t := by
  induction t generalizing top with
  | done => rfl
  | ask e _ _ ih => cases e <;> simp [QubitsWithin, renameQuery, ih]

public theorem QubitsWithin.mapNames {Ω' Ξ' : Type} {Θ' : QSig Ω' Ξ'} (h : QubitsWithin N top t) (φ : Θ.Hom Θ') :
    QubitsWithin N top (mapNames φ t) := by
  induction t generalizing top with
  | done => exact h
  | ask e _ _ ih => cases e <;> first | exact ⟨h.1, fun r => ih _ (h.2 _)⟩ | exact ⟨h.1, nofun⟩

public theorem Classical.qubitsWithin (h : Classical t) (hN : top ≤ N) : QubitsWithin N top t := by
  induction t with
  | done => exact hN
  | ask e _ _ ih => cases e <;> simp_all [Classical, QubitsWithin]

public theorem ScopedFrom.qubitsWithin_bind {w : ℕ} {f : α → Comp Θ β} (hs : ScopedFrom w top t)
    (h : QubitsWithin N top t) (hf : ∀ a, QubitsWithin N w (f a)) : QubitsWithin N top (t.bind f) := by
  induction t generalizing top with
  | done a => exact hs ▸ hf a
  | ask e q k ih => exact ⟨h.1, fun r => ih r (hs.next r) (h.2 r)⟩

public theorem QubitsWithin.bind_leaf {f : α → Comp Θ β} (h : QubitsWithin N top t)
    (hf : ∀ a top, (top : ℕ) ≤ N → QubitsWithin N top (f a)) : QubitsWithin N top (t.bind f) := by
  induction t generalizing top with
  | done a => exact hf a top h
  | ask e q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

public theorem _root_.Crypto.ITree.Rel.qubitsWithin {R : α → β → Prop} {u : Comp Θ β} (h : Rel R t u)
    (hu : QubitsWithin N top u) : QubitsWithin N top t := by
  induction h generalizing top with
  | done => exact hu
  | ask _ ih => exact ⟨hu.1, fun a => ih a (hu.2 a)⟩

/-- Only the qubits above those a computation starts with count. -/
public theorem ScopedFrom.qubitsWithin_shift {w e a : ℕ} (hs : ScopedFrom w (w + e) t)
    (h : QubitsWithin ↑(w + a) (w + e) t) (v : ℕ) :
    QubitsWithin ↑(v + a) (v + e) t := by
  have le {e} (h : ((w + e : ℕ) : ℕ∞) ≤ ↑(w + a)) : ((v + e : ℕ) : ℕ∞) ≤ ↑(v + a) := by norm_cast at *; omega
  induction t generalizing e with
  | done => exact le h
  | ask x q k ih =>
    refine ⟨le h.1, fun r => ?_⟩
    cases x
    case alloc => simpa [Nat.add_assoc] using ih r (Nat.add_assoc .. ▸ hs) (Nat.add_assoc .. ▸ h.2 r)
    case free =>
      have hq := Nat.le_of_add_le_add_left hs.1
      simpa [Nat.add_sub_assoc hq] using ih r (Nat.add_sub_assoc hq w ▸ hs.2) (Nat.add_sub_assoc hq w ▸ h.2 r)
    all_goals exact ih r (hs.next r) (h.2 r)

public theorem QubitsWithin.anti {top' : ℕ} (h : QubitsWithin N top t) (le : top' ≤ top) : QubitsWithin N top' t := by
  induction t generalizing top top' with
  | done => exact (Nat.cast_le.2 le).trans h
  | ask e q k ih => exact ⟨(Nat.cast_le.2 le).trans h.1, fun r => ih r (h.2 r) (by cases e <;> simp <;> omega)⟩

/-- A computation that returns the qubits it takes, on any qubits, then the rest. -/
theorem ScopedFrom.qubitsWithin_rename_bind {w e v : ℕ} {ρ : ℕ → ℕ} {f : α → Comp Θ β} (hs : ScopedFrom w (w + e) t)
    (h : QubitsWithin N (v + e) t) (hf : ∀ a, QubitsWithin N v (f a)) :
    QubitsWithin N (v + e) ((Comp.rename ρ t).bind f) := by
  induction t generalizing e with
  | done a =>
    obtain rfl : e = 0 := by simpa [ScopedFrom] using hs
    exact hf a
  | ask x q k ih =>
    cases x <;> refine ⟨h.1, fun r => ?_⟩
    case alloc => exact (ih r (Nat.add_assoc .. ▸ hs) (Nat.add_assoc .. ▸ h.2 r)).anti (Nat.add_assoc ..).le
    case free =>
      have hq := Nat.le_of_add_le_add_left hs.1
      refine .anti (ih r (Nat.add_sub_assoc hq w ▸ hs.2) (Nat.add_sub_assoc hq v ▸ h.2 r)) ?_
      exact (Nat.add_sub_assoc hq v).le
    all_goals exact ih r (hs.next r) (h.2 r)

public theorem QubitsWithin.withQubits {k : ℕ} (hs : Scoped (top + k) t) (h : QubitsWithin N (top + k) t) :
    QubitsWithin N top (withQubits k t) := by
  have le : (top : ℕ∞) ≤ N := le_trans (by simp) h.le
  unfold Comp.withQubits alloc free; split
  · subst k; simpa using h
  · exact ⟨le, fun _ => hs.qubitsWithin_bind h fun _ => ⟨h.le, fun _ => by simpa [QubitsWithin]⟩⟩

/-- The handler adds its own qubits and the `e` more that an answer may take. -/
public theorem QubitsWithin.simulate {Ω' Ξ' α σ : Type} {Θ' : QSig Ω' Ξ'} {H : Handler Θ Θ' σ} {e : ℕ} (hH : H.Scoped)
    (call : ∀ o q s, QubitsWithin ↑(H.own + e) H.own (H.call o q s))
    (qcall : ∀ o s, QubitsWithin ↑(Θ.block o + H.own + e) (Θ.block o + H.own) (H.qcall o s)) {t : Comp Θ α}
    (ht : QubitsWithin N top t) (s : σ) (silent : H.Silent := by exact fun _ _ => rfl) :
    QubitsWithin (N + ↑(H.own + e)) (top + H.own) (simulate H top t s) := by
  have room {top : ℕ} (h : (top : ℕ∞) ≤ N) : ((top + H.own + e : ℕ) : ℕ∞) ≤ N + ↑(H.own + e) := by
    rw [Nat.add_assoc, Nat.cast_add]; gcongr
  have le {top : ℕ} (h : (top : ℕ∞) ≤ N) : ((top + H.own : ℕ) : ℕ∞) ≤ N + ↑(H.own + e) :=
    le_trans (Nat.cast_le.2 (Nat.le_add_right ..)) (room h)
  induction t generalizing top s with
  | done => exact le ht
  | ask x q k ih =>
    have answer {β w ρ f} {u : Comp Θ' β} (sc : Scoped w u) (fits : QubitsWithin ↑(w + e) w u) :=
      ScopedFrom.qubitsWithin_rename_bind (e := 0) (ρ := ρ) (f := f) (β := α × σ) sc
        ((ScopedFrom.qubitsWithin_shift (e := 0) sc fits (top + H.own)).mono (room ht.1))
    cases x
    case call o => exact answer (hH.call ..) (call ..) fun r => ih _ (ht.2 _) _
    case qcall o => exact answer (hH.qcall ..) (qcall ..) fun r => ih _ (ht.2 ()) _
    case idle o => exact silent.simulate_idle .. ▸ ih () (ht.2 ()) s
    case abort => exact ⟨le ht.1, nofun⟩
    case alloc => exact ⟨le ht.1, fun r => (Nat.add_right_comm top q H.own ▸ ih r (ht.2 r) s :)⟩
    case free => exact ⟨le ht.1, fun r => (ih r (ht.2 r) s).anti (by simp; omega)⟩
    all_goals exact ⟨le ht.1, fun r => ih r (ht.2 r) s⟩

end Crypto.Comp
