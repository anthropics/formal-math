/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Lifts
public import Crypto.World.Value

/-! # Couplings of closed computations

`Coupled w R s t` lifts a relation `R` on results to computations on `w` qubits: wherever they are placed,
continuations ordered on related results give ordered values. `Deferred` generalizes it to a left side that reads a
value drawn in advance and a right side that postpones the draw. Both are congruences for `bind` and `simulate`. -/

namespace Crypto.Comp

open ITree Quantum Matrix

variable {α β α' β' σ τ X Y : Type} {n w : ℕ}

/-- On `n` qubits `s` is worth at most `t`. -/
@[expose] public def ValLe (n : ℕ) (s t : Comp world ℝ) : Prop := ∀ ψ : Ket n, s.val ψ ≤ t.val ψ

public theorem val_neg (t : Comp world ℝ) (ψ : Ket n) : val (t.map (-·)) ψ = -t.val ψ := by
  simpa using val_map_const_mul t (-1) id ψ

public theorem ValLe.neg {s t : Comp world ℝ} : ValLe n (t.map (-·)) (s.map (-·)) ↔ ValLe n s t := by
  simp [ValLe, val_neg]

/-! ## Deferred sampling -/

/-- `s` reads a value drawn by `D u`, `t` postpones the draw; `R a u' b` leaves `D u'` to draw. -/
@[expose] public def Deferred (D : Y → Comp world X) (w : ℕ) (R : α → Y → β → Prop) (u : Y) (s : X → Comp world α)
    (t : Comp world β) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → ∀ (k : X → α → Comp world ℝ) (l : β → Comp world ℝ),
    (∀ a u' b, R a u' b → ValLe top ((D u').bind (k · a)) (l b)) →
      ValLe top ((D u).bind fun x => (rename ρ (s x)).bind (k x)) ((rename ρ t).bind l)

namespace Deferred

variable {D : Y → Comp world X} {R : α → Y → β → Prop} {u : Y} {s : X → Comp world α} {t : Comp world β}

public theorem done {a : α} {b : β} (h : R a u b) : Deferred D w R u (fun _ => .done a) (.done b) :=
  fun _ _ _ _ _ hk => hk a u b h

public theorem mono {R' : α → Y → β → Prop} (h : Deferred D w R u s t) (hR : ∀ a u b, R a u b → R' a u b) :
    Deferred D w R' u s t :=
  fun top ρ hρ k l hk => h top ρ hρ k l fun a u b r => hk a u b (hR a u b r)

public theorem bind {R' : α' → Y → β' → Prop} {f : X → α → Comp world α'} {g : β → Comp world β'}
    (h : Deferred D w R u s t) (hf : ∀ a u b, R a u b → Deferred D w R' u (f · a) (g b)) :
    Deferred D w R' u (fun x => (s x).bind (f x)) (t.bind g) := fun top ρ hρ k l hk => by
  simpa only [rename_bind, ITree.bind_assoc] using h top ρ hρ _ _ fun a u b r => hf a u b r top ρ hρ k l hk

public theorem map {R' : α' → Y → β' → Prop} {f : α → α'} {g : β → β'}
    (h : Deferred D w (fun a u b => R' (f a) u (g b)) u s t) : Deferred D w R' u (fun x => (s x).map f) (t.map g) := by
  simpa using h.bind (f := fun _ a => .done (f a)) (g := fun b => .done (g b)) fun _ _ _ => done

public theorem val_le (h : Deferred D w R u s t) {k : X → α → Comp world ℝ} {l : β → Comp world ℝ}
    (hk : ∀ a u' b, R a u' b → ValLe w ((D u').bind (k · a)) (l b)) :
    ValLe w ((D u).bind fun x => (s x).bind (k x)) (t.bind l) := by
  simpa only [rename_id] using h w id (isPlacement_id w) k l hk

public theorem val_eq (h : Deferred D w R u s t) {k : X → α → Comp world ℝ} {l : β → Comp world ℝ}
    (hk : ∀ a u' b, R a u' b → ∀ ψ : Ket w, val ((D u').bind (k · a)) ψ = val (l b) ψ) (ψ : Ket w) :
    val ((D u).bind fun x => (s x).bind (k x)) ψ = val (t.bind l) ψ := by
  refine le_antisymm (h.val_le (fun a u b r ψ => (hk a u b r ψ).le) ψ) (ValLe.neg.1 ?_ ψ)
  simp only [map_bind]
  exact h.val_le fun a u b r => map_bind .. ▸ ValLe.neg.2 fun ψ => (hk a u b r ψ).ge

theorem iff_lifts : Deferred D w R u s t ↔ Lifts (fun _ => True) (fun u n f => ValLe n ((D u).bind f)) w R u s t :=
  ⟨fun h top ρ hρ k l _ _ => h top ρ hρ k l, fun h top ρ hρ k l => h top ρ hρ k l (fun _ _ => trivial) fun _ => trivial⟩

/-- Simulation by such handlers; the invariant may read what is left of the computation. -/
public theorem simulate (hD : ∀ u, (D u).Classical) {Ω Ξ : Type} {Θ : QSig Ω Ξ} {H : X → Handler Θ world σ}
    {G : Handler Θ world τ} (I : Comp Θ α → σ → Y → τ → Prop) (own : ∀ x, (H x).own = G.own)
    (call : ∀ o q k s u s', I (.ask (.call o) q k) s u s' → Deferred D G.own
      (fun a u b => a.1 = b.1 ∧ I (k a.1) a.2 u b.2) u (fun x => (H x).call o q s) (G.call o q s'))
    (qcall : ∀ o q k s u s', I (.ask (.qcall o) q k) s u s' → Deferred D (Θ.block o + G.own)
      (I (k ())) u (fun x => (H x).qcall o s) (G.qcall o s'))
    (step : ∀ e q k s u s', (∀ o, e ≠ .call o) → (∀ o, e ≠ .qcall o) → I (.ask e q k) s u s' → ∀ r, I (k r) s u s')
    {t : Comp Θ α} (ht : Scoped w t) {s : σ} {s' : τ} (hs : I t s u s')
    (silent : (∀ x, (H x).Silent) ∧ G.Silent := by exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    Deferred D (w + G.own) (fun a u b => a.1 = b.1 ∧ I (.done a.1) a.2 u b.2) u (fun x => simulate (H x) w t s)
      (simulate G w t s') :=
  -- An effect does not read the drawn value.
  iff_lifts.2 <| .simulate (fun _ _ _ => trivial)
    (fun u _ e q k _ h ψ => ((hD u).val_comm (perform e q) k ψ).trans_le (val_ask_mono h ψ)) I own
    (fun o q k s u s' h => iff_lifts.1 (call o q k s u s' h)) (fun o q k s u s' h => iff_lifts.1 (qcall o q k s u s' h))
    step ht hs silent

end Deferred

/-! ## Couplings -/

/-- Under every placement, continuations ordered on `R`-related results give ordered values. -/
@[expose] public def Coupled (w : ℕ) (R : α → β → Prop) (s : Comp world α) (t : Comp world β) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → ∀ (k : α → Comp world ℝ) (l : β → Comp world ℝ),
    (∀ a b, R a b → ValLe top (k a) (l b)) → ValLe top ((rename ρ s).bind k) ((rename ρ t).bind l)

namespace Coupled

variable {R : α → β → Prop} {s : Comp world α} {t : Comp world β}

/-- A coupling is deferred sampling with nothing to draw. -/
theorem iff_deferred : Coupled w R s t ↔ Deferred (fun _ : Unit => .done ()) w (fun a _ => R a) () (fun _ => s) t :=
  ⟨fun h top ρ hρ k l hk => h top ρ hρ (k ()) l fun a => hk a (),
    fun h top ρ hρ k l hk => h top ρ hρ (fun _ => k) l fun a _ => hk a⟩

public theorem done {a : α} {b : β} (h : R a b) : Coupled w R (.done a) (.done b) := fun _ _ _ _ _ hk => hk a b h

public theorem mono {R' : α → β → Prop} (h : Coupled w R s t) (hR : ∀ a b, R a b → R' a b) : Coupled w R' s t :=
  fun top ρ hρ k l hk => h top ρ hρ k l fun a b r => hk a b (hR a b r)

public theorem symm (h : Coupled w R s t) : Coupled w (fun b a => R a b) t s := fun top ρ hρ l k hk =>
  ValLe.neg.1 <| by simpa only [map_bind] using h top ρ hρ _ _ fun a b r => ValLe.neg.2 (hk b a r)

public theorem map {R' : α' → β' → Prop} {f : α → α'} {g : β → β'} (h : Coupled w (fun a b => R' (f a) (g b)) s t) :
    Coupled w R' (s.map f) (t.map g) :=
  iff_deferred.2 (iff_deferred.1 h).map

public theorem val_bind_le (h : Coupled w R s t) {k : α → Comp world ℝ} {l : β → Comp world ℝ}
    (hk : ∀ a b, R a b → ValLe w (k a) (l b)) : ValLe w (s.bind k) (t.bind l) :=
  (iff_deferred.1 h).val_le (k := fun _ => k) fun a _ => hk a

public theorem val_le (h : Coupled w R s t) {f : α → ℝ} {g : β → ℝ} (hf : ∀ a b, R a b → f a ≤ g b) (ψ : Ket w) :
    val (s.map f) ψ ≤ val (t.map g) ψ := by
  simpa using h.val_bind_le (k := fun a => .done (f a)) (l := fun b => .done (g b))
    (fun a b r ψ => mul_le_mul_of_nonneg_right (hf a b r) (nsq_nonneg ψ)) ψ

public theorem val_eq (h : Coupled w R s t) {f : α → ℝ} {g : β → ℝ} (hf : ∀ a b, R a b → f a = g b) (ψ : Ket w) :
    val (s.map f) ψ = val (t.map g) ψ :=
  le_antisymm (h.val_le (fun a b r => (hf a b r).le) ψ) (h.symm.val_le (fun b a r => (hf a b r).ge) ψ)

/-- Computations of the same shape. -/
public theorem of_rel (h : Rel R s t) (hs : Scoped w s) : Coupled w R s t := by
  intro top ρ hρ k l hk
  replace hs : ScopedFrom top top _ := hs.rename hρ
  replace h := h.rename ρ
  generalize Comp.rename ρ s = s, Comp.rename ρ t = t at h hs
  suffices ∀ n, ScopedFrom top n s → ValLe n (s.bind k) (t.bind l) from this top hs
  clear hs
  induction h with
  | done r => rintro _ rfl; exact hk _ _ r
  | ask _ ih => exact fun n h => val_ask_mono fun r => ih r _ (h.next r)

public theorem refl (hs : Scoped w s) : Coupled w Eq s s := of_rel (rel_eq.2 rfl) hs

public theorem sample [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {μ : Distribution α} {ν : Distribution β}
    (h : ∀ (f : α → ℝ) (g : β → ℝ), (∀ a b, R a b → f a ≤ g b) → Ex μ f ≤ Ex ν g) : Coupled w R (sample μ) (sample ν) :=
  fun _ _ _ _ _ hk ψ => by simpa only [rename_sample, val_sample] using h _ _ fun a b r => hk a b r ψ

/-- Simulation by coupled handlers; the invariant may read what is left of the computation. -/
public theorem simulate_of_invariant {Ω Ξ : Type} {Θ : QSig Ω Ξ} {H : Handler Θ world σ} {G : Handler Θ world τ}
    (I : Comp Θ α → σ → τ → Prop) (own : H.own = G.own)
    (call : ∀ o q k s s', I (.ask (.call o) q k) s s' →
      Coupled G.own (fun a b => a.1 = b.1 ∧ I (k a.1) a.2 b.2) (H.call o q s) (G.call o q s'))
    (qcall : ∀ o q k s s', I (.ask (.qcall o) q k) s s' →
      Coupled (Θ.block o + G.own) (I (k ())) (H.qcall o s) (G.qcall o s'))
    (step : ∀ e q k s s', (∀ o, e ≠ .call o) → (∀ o, e ≠ .qcall o) → I (.ask e q k) s s' → ∀ r, I (k r) s s')
    {t : Comp Θ α} (ht : Scoped w t) {s : σ} {s' : τ} (hs : I t s s')
    (silent : H.Silent ∧ G.Silent := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩) :
    Coupled (w + G.own) (fun a b => a.1 = b.1 ∧ I (.done a.1) a.2 b.2) (simulate H w t s) (simulate G w t s') :=
  iff_deferred.2 <| Deferred.simulate (fun _ => classical_done _) (fun t s _ => I t s) (fun _ => own)
    (fun o q k s _ s' h => iff_deferred.1 (call o q k s s' h))
    (fun o q k s _ s' h => iff_deferred.1 (qcall o q k s s' h)) (fun e q k s _ => step e q k s) ht hs
    (silent.imp_left fun h _ => h)

end Coupled

/-- A computation that does not read the drawn value leaves the draw pending. -/
public theorem Deferred.of_coupled {D : Y → Comp world X} (hD : ∀ u, (D u).Classical) {R : α → Y → β → Prop} {u : Y}
    {s : Comp world α} {t : Comp world β} (h : Coupled w (fun a => R a u) s t) : Deferred D w R u (fun _ => s) t :=
  fun top ρ hρ k l hk ψ => ((hD u).val_comm _ k ψ).trans_le (h top ρ hρ _ l (fun a => hk a u) ψ)

/-- From related states the handlers give coupled answers. -/
public structure Handler.Coupled {Ω Ξ : Type} {Θ : QSig Ω Ξ} (S : σ → τ → Prop) (H : Handler Θ world σ)
    (G : Handler Θ world τ) : Prop where
  own : H.own = G.own
  call : ∀ o q s u, S s u → Comp.Coupled G.own (fun a b => a.1 = b.1 ∧ S a.2 b.2) (H.call o q s) (G.call o q u)
  qcall : ∀ o s u, S s u → Comp.Coupled (Θ.block o + G.own) S (H.qcall o s) (G.qcall o u)
  silent : H.Silent ∧ G.Silent := by exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩

public theorem Coupled.simulate {Ω Ξ : Type} {Θ : QSig Ω Ξ} {S : σ → τ → Prop} {H : Handler Θ world σ}
    {G : Handler Θ world τ} (h : H.Coupled S G) {t : Comp Θ α} (ht : Scoped w t) {s : σ} {u : τ} (hs : S s u) :
    Coupled (w + G.own) (fun a b => a.1 = b.1 ∧ S a.2 b.2) (simulate H w t s) (simulate G w t u) :=
  simulate_of_invariant (fun _ => S) h.own (fun o q _ => h.call o q) (fun o _ _ => h.qcall o)
    (fun _ _ _ _ _ _ _ h _ => h) ht hs h.silent

end Crypto.Comp
