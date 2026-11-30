/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Scope

/-! # Answering oracle calls by computations

A handler answers each name by a stateful computation over other names; `simulate` runs a computation under it. -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' Ω'' Ξ'' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {Θ'' : QSig Ω'' Ξ''} {α β σ τ : Type}

/-- Answers to the names of `Θ` by computations over `Θ'` with state `σ` and `own` qubits. -/
public structure Handler (Θ : QSig Ω Ξ) (Θ' : QSig Ω' Ξ') (σ : Type) : Type where
  /-- how many qubits it keeps between calls -/
  own : ℕ := 0
  /-- a classical call: a computation on the `own` qubits -/
  call : (o : Ω) → BitVec (Θ.inW o) → σ → Comp Θ' (BitVec (Θ.outW o) × σ)
  /-- a coherent call: a computation on the query's block followed by the `own` qubits -/
  qcall : Ξ → σ → Comp Θ' σ
  /-- a coherent call on an ill-formed block: a computation on the `own` qubits; a host that hands the name on makes an
  idle call itself -/
  idle : Ξ → σ → Comp Θ' σ := fun _ => .done

/-! The handler's qubits come first: a computation on `w` qubits becomes one on `w + H.own`, qubit `j` being renamed
`j + H.own`. -/

/-- A computation with `top` qubits in use, its calls answered by `H` from the state `s`. -/
@[expose] public def simulate (H : Handler Θ Θ' σ) : (top : ℕ) → Comp Θ α → σ → Comp Θ' (α × σ)
  | _, .done a, s => .done (a, s)
  | top, .ask (.call o) q k, s =>
      (place id H.own (top + H.own) (H.call o q s)).bind fun r => simulate H top (k r.1) r.2
  | top, .ask (.qcall o) q k, s =>
      (place (blockWindow q H.own) (Θ.block o + H.own) (top + H.own) (H.qcall o s)).bind fun s' =>
        simulate H top (k ()) s'
  | top, .ask (.idle o) _ k, s =>
      (place id H.own (top + H.own) (H.idle o s)).bind fun s' => simulate H top (k ()) s'
  | top, .ask (.gate g) q k, s => .ask (.gate g) (fun j => q j + H.own) fun r => simulate H top (k r) s
  | top, .ask .measure q k, s => .ask .measure (q + H.own) fun r => simulate H top (k r) s
  | top, .ask .alloc n k, s => .ask .alloc n fun r => simulate H (top + n) (k r) s
  | top, .ask .free n k, s => .ask .free n fun r => simulate H (top - n) (k r) s
  | _, .ask .abort _ _, _ => abort

/-- Idle calls are dropped. -/
public abbrev Handler.Silent (H : Handler Θ Θ' σ) : Prop := ∀ o s, H.idle o s = .done s

/-- Each answer is a computation on the qubits it is given. -/
public structure Handler.Scoped (H : Handler Θ Θ' σ) : Prop where
  call : ∀ o q s, Comp.Scoped H.own (H.call o q s)
  qcall : ∀ o s, Comp.Scoped (Θ.block o + H.own) (H.qcall o s)
  idle : ∀ o s, Comp.Scoped H.own (H.idle o s) := by exact fun _ _ => rfl

variable {H : Handler Θ Θ' σ}

@[simp] public theorem simulate_done (top : ℕ) (a : α) (s : σ) : simulate H top (.done a) s = .done (a, s) := rfl

/-- Where the caller has no qubit, an answer stands as it is. -/
public theorem simulate_call (o q) (k : _ → Comp Θ α) (s : σ) :
    simulate H 0 (.ask (.call o) q k) s = (H.call o q s).bind fun r => simulate H 0 (k r.1) r.2 := by
  simp only [simulate, place, Nat.zero_add, placement_id, rename_id]

public theorem Handler.Silent.simulate_idle (h : H.Silent) (top : ℕ) (o : Ξ) (k : Unit → Comp Θ α) (s : σ) :
    simulate H top (.ask (.idle o) () k) s = simulate H top (k ()) s := by
  rw [simulate, h]; rfl

@[simp] public theorem simulate_map (top : ℕ) (t : Comp Θ α) (f : α → β) (s : σ) :
    simulate H top (t.map f) s = (simulate H top t s).map fun r => (f r.1, r.2) := by
  induction t generalizing top s with
  | done => rfl
  | ask e q k ih => cases e <;> simp [simulate, ih]

public theorem ScopedFrom.simulate_bind {w top : ℕ} {t : Comp Θ α} (h : ScopedFrom w top t) (f : α → Comp Θ β) (s : σ) :
    simulate H top (t.bind f) s = (simulate H top t s).bind fun r => simulate H w (f r.1) r.2 := by
  induction t generalizing top s with
  | done => exact h ▸ rfl
  | ask e q k ih =>
    replace ih r := ih r (h.next r)
    cases e <;> simp only [topAfter] at ih <;> simp [simulate, ih]

public theorem simulate_bind {w : ℕ} {t : Comp Θ α} (h : Scoped w t) (f : α → Comp Θ β) (s : σ) :
    simulate H w (t.bind f) s = (simulate H w t s).bind fun r => simulate H w (f r.1) r.2 :=
  ScopedFrom.simulate_bind h f s

/-! ## Paths and invariants -/

/-- An invariant of the handler's state, kept on every path of every answer, holds at the end. -/
public theorem all_simulate {I : σ → Prop} {Φ : α → Prop} (call : ∀ o q s, I s → (H.call o q s).All fun _ r => I r.2)
    (qcall : ∀ o s, I s → (H.qcall o s).All fun _ => I) {t : Comp Θ α} (ht : t.All fun _ => Φ) (top : ℕ) {s : σ}
    (hs : I s) (idle : ∀ o s, I s → (H.idle o s).All fun _ => I := by exact fun _ _ h => .done h) :
    (simulate H top t s).All fun _ r => Φ r.1 ∧ I r.2 := by
  induction t generalizing top s with
  | done => exact .done ⟨ht.result, hs⟩
  | ask e q k ih =>
    cases e <;> simp only [simulate, all_bind, all_rename]
    case call o => exact (call o q s hs).mono fun _ r h => ih _ (ht.next _) _ h
    case qcall o => exact (qcall o s hs).mono fun _ r h => ih _ (ht.next _) _ h
    case idle o => exact (idle o s hs).mono fun _ r h => ih _ (ht.next _) _ h
    case abort => exact (not_all_abort _ ht).elim
    all_goals exact .ask ht.nonempty fun r => ih r (ht.next r) _ hs

/-- A path of the simulation depends on one path of what is simulated. -/
public theorem path_simulate {top s es x} {t : Comp Θ α} (p : (simulate H top t s).Path es x) :
    ∃ es', t.Path es' x.1 ∧ ∀ {β : Type} {u : Comp Θ β} {b}, u.Path es' b → (simulate H top u s).Path es (b, x.2) := by
  induction t generalizing top s es with
  | done => cases p; exact ⟨_, .done _, fun q => by cases q; exact .done _⟩
  | ask e q k ih =>
    cases e <;> simp only [simulate] at p
    case call | qcall | idle =>
      obtain ⟨_, y, _, p₁, p₂, rfl⟩ := path_bind.1 p
      obtain ⟨_, p', h⟩ := ih _ p₂
      exact ⟨_, .ask _ p', fun q => by cases q; exact path_bind.2 ⟨_, y, _, p₁, h ‹_›, rfl⟩⟩
    case abort => exact (not_path_abort p).elim
    all_goals
      cases p with | ask r p =>
      obtain ⟨_, p', h⟩ := ih _ p
      exact ⟨_, .ask _ p', fun q => by cases q; exact .ask r (h ‹_›)⟩

/-- Induction along a path of the simulation: `Φ s l l' s'` relates the events `l` of what is simulated to the events
`l'` of the simulation, from the state `s` to `s'`. -/
public theorem path_simulate_induction {Φ : σ → Trace Θ → Trace Θ' → σ → Prop} (nil : ∀ s, Φ s [] [] s)
    (call : ∀ o q s es r, (H.call o q s).Path es r → ∀ ρ l l' s', Φ r.2 l l' s' →
      Φ s (⟨.call o, q, r.1⟩ :: l) (Trace.rename ρ es ++ l') s')
    (qcall : ∀ o q s es r, (H.qcall o s).Path es r → ∀ ρ l l' s', Φ r l l' s' →
      Φ s (⟨.qcall o, q, ()⟩ :: l) (Trace.rename ρ es ++ l') s')
    (idle : ∀ o s es r, (H.idle o s).Path es r → ∀ ρ l l' s', Φ r l l' s' →
      Φ s (⟨.idle o, (), ()⟩ :: l) (Trace.rename ρ es ++ l') s')
    (qubits : ∀ e e' s l l' s', e.name.OnQubits → e'.name.OnQubits → Φ s l l' s' → Φ s (e :: l) (e' :: l') s')
    {top s es x} {t : Comp Θ α} (p : (simulate H top t s).Path es x) : ∃ es', t.Path es' x.1 ∧ Φ s es' es x.2 := by
  induction t generalizing top s es with
  | done => cases p; exact ⟨_, .done _, nil _⟩
  | ask e q k ih =>
    cases e <;> simp only [simulate, path_bind, path_rename] at p
    case call | qcall | idle =>
      obtain ⟨_, _, _, ⟨_, answer, rfl⟩, rest, rfl⟩ := p
      refine (ih _ rest).elim fun _ ⟨p', h⟩ => ⟨_, .ask _ p', ?_⟩
      first | exact call _ _ _ _ _ answer _ _ _ _ h | exact qcall _ _ _ _ _ answer _ _ _ _ h
            | exact idle _ _ _ _ answer _ _ _ _ h
    case abort => exact (not_path_abort p).elim
    all_goals
      cases p with | ask r rest =>
      exact (ih _ rest).elim fun _ ⟨p', h⟩ => ⟨_, .ask _ p', qubits _ _ _ _ _ _ trivial trivial h⟩

/-- What each answer keeps holds at the end of each path. -/
public theorem invariant_simulate {J : σ → Prop} (call : ∀ o q s es x, J s → (H.call o q s).Path es x → J x.2)
    (qcall : ∀ o s es x, J s → (H.qcall o s).Path es x → J x) (idle : ∀ o s es x, J s → (H.idle o s).Path es x → J x)
    {top s es x} {t : Comp Θ α} (start : J s) (p : (simulate H top t s).Path es x) : J x.2 :=
  (path_simulate_induction (Φ := fun s _ _ s' => J s → J s') (fun _ => id)
    (fun _ _ _ _ _ p _ _ _ _ h hs => h (call _ _ _ _ _ hs p)) (fun _ _ _ _ _ p _ _ _ _ h hs => h (qcall _ _ _ _ hs p))
    (fun _ _ _ _ p _ _ _ _ h hs => h (idle _ _ _ _ hs p)) (fun _ _ _ _ _ _ _ _ => id) p).elim fun _ h => h.2 start

/-! ## Qubits -/

public theorem ScopedFrom.simulate (hH : H.Scoped) {w top : ℕ} {t : Comp Θ α} (hw : w ≤ top) (h : ScopedFrom w top t)
    (s : σ) : ScopedFrom (w + H.own) (top + H.own) (simulate H top t s) := by
  induction t generalizing top s with
  | done => exact congrArg (· + H.own) h
  | ask e q k ih =>
    have hw' := Nat.add_le_add_right hw H.own
    cases e with
    | call o => exact .bind hw' ((hH.call o q s).rename (isPlacement_own _ top)) fun r => ih _ hw (h _) _
    | qcall o =>
      exact .bind hw' ((hH.qcall o s).rename (isPlacement_blockWindow h.1 h.2.1 _)) fun r => ih _ hw h.2.2 _
    | idle o => exact .bind hw' ((hH.idle o s).rename (isPlacement_own _ top)) fun r => ih _ hw h _
    | gate =>
      exact ⟨fun j => Nat.add_lt_add_right (h.1 j) _, fun _ _ e => h.2.1 (Nat.add_right_cancel e), ih _ hw h.2.2 _⟩
    | measure => exact ⟨Nat.add_lt_add_right h.1 _, fun r => ih r hw (h.2 r) _⟩
    | alloc => exact (Nat.add_right_comm top q H.own ▸ ih () (Nat.le_add_right_of_le hw) h s :)
    | free =>
      have hq : w + (q : ℕ) ≤ top := h.1
      exact ⟨by omega, (Nat.sub_add_comm (Nat.le_of_add_left_le hq) ▸ ih () (Nat.le_sub_of_add_le hq) h.2 s :)⟩
    | abort => trivial

public theorem Scoped.simulate (hH : H.Scoped) {w : ℕ} {t : Comp Θ α} (h : Scoped w t) (s : σ) :
    Scoped (w + H.own) (simulate H w t s) :=
  ScopedFrom.simulate hH le_rfl h s

theorem ScopedFrom.simulate_rename {w top d : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ (w + i) = top + i) {t : Comp Θ α}
    (h : ScopedFrom w (w + d) t) (s : σ) :
    Comp.simulate H (top + d) (Comp.rename ρ t) s = Comp.rename (liftAbove H.own ρ) (Comp.simulate H (w + d) t s) := by
  induction t generalizing d s with
  | done => rfl
  | ask e q k ih =>
    have hd (i : ℕ) : ρ (w + d + i) = top + d + i := by rw [Nat.add_assoc, hρ, Nat.add_assoc]
    cases e <;> simp only [rename_ask, renameQuery, Comp.simulate, rename_bind, rename_rename, liftAbove_add,
      liftAbove_comp_placement hd]
    case call | idle =>
      rw [placement_congr (win := liftAbove H.own ρ ∘ id) (win' := id) fun j hj => ite_eq_left hj]
      exact congrArg _ (funext fun r => ih _ (h.next _) _)
    case qcall o =>
      rw [placement_congr (win := _ ∘ _) (win' := blockWindow (fun j => ρ (q j)) H.own) fun j hj => ?_]
      · exact congrArg _ (funext fun r => ih _ h.2.2 _)
      · simp only [Function.comp, blockWindow]; split
        · exact liftAbove_add ..
        · exact ite_eq_left (by omega)
    case gate => exact congrArg _ (funext fun r => ih _ h.2.2 _)
    case measure => exact congrArg _ (funext fun r => ih _ (h.2 _) _)
    case alloc =>
      simp only [Nat.add_assoc]
      exact congrArg _ (funext fun r => ih _ (by rw [← Nat.add_assoc]; exact h) _)
    case free =>
      have hq : q ≤ d := Nat.le_of_add_le_add_left h.1
      simp only [Nat.add_sub_assoc hq]
      exact congrArg _ (funext fun r => ih _ (Nat.add_sub_assoc hq w ▸ h.2 :) _)
    case abort => exact (ask_abort ..).symm

/-- Simulation commutes with moving the computation. -/
public theorem simulate_rename {w top : ℕ} {ρ : ℕ → ℕ} (hρ : ∀ i, ρ (w + i) = top + i) {t : Comp Θ α} (h : Scoped w t)
    (s : σ) : simulate H top (rename ρ t) s = rename (liftAbove H.own ρ) (simulate H w t s) :=
  ScopedFrom.simulate_rename (d := 0) hρ h s

/-! ## Simulation and renamed oracles -/

/-- `G` answering `o` as it answers `φ o`. -/
@[expose] public def Handler.comap (G : Handler Θ' Θ'' τ) (φ : Θ.Hom Θ') : Handler Θ Θ'' τ where
  own := G.own
  call o q s := (G.call (φ.call o) (q.cast (φ.inW_eq o)) s).map fun r => (r.1.cast (φ.outW_eq o).symm, r.2)
  qcall o := G.qcall (φ.qcall o)
  idle o := G.idle (φ.qcall o)

/-- `H` calling `φ o` where it called `o`. -/
@[expose] public def Handler.mapNames (H : Handler Θ Θ' σ) (φ : Θ'.Hom Θ'') : Handler Θ Θ'' σ where
  own := H.own
  call o q s := Comp.mapNames φ (H.call o q s)
  qcall o s := Comp.mapNames φ (H.qcall o s)
  idle o s := Comp.mapNames φ (H.idle o s)

public theorem simulate_mapNames (G : Handler Θ' Θ'' τ) (φ : Θ.Hom Θ') (top : ℕ) (t : Comp Θ α) (u : τ) :
    simulate G top (mapNames φ t) u = simulate (G.comap φ) top t u := by
  induction t generalizing top u with
  | done => rfl
  | ask e q k ih =>
    cases e <;> simp only [mapNames, simulate, Handler.comap, rename_map, bind_map, ih]
    case qcall o =>
      rw [blockWindow_cast, ← φ.block_eq o]

public theorem mapNames_simulate (φ : Θ'.Hom Θ'') (top : ℕ) (t : Comp Θ α) (s : σ) :
    mapNames φ (simulate H top t s) = simulate (H.mapNames φ) top t s := by
  induction t generalizing top s with
  | done => rfl
  | ask e q k ih => cases e <;> simp [mapNames, simulate, Handler.mapNames, mapNames_rename, ih]

end Crypto.Comp
