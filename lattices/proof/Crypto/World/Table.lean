/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Loop
public import Crypto.World.Coupling
import Crypto.Probability.Uniform

/-! # Eager and lazy sampling of a table

A uniform table `ι → β` drawn in advance may be sampled entry by entry, when an entry is first read. The entries read so
far are a record `ι → Option β`, which the lazy side may forget if no entry is read twice (a coin tape). Repeated
uniform draws make a uniform vector. -/

namespace Crypto.Comp

open ITree Quantum

variable {ι β α γ : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] {w : ℕ}

omit [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] in
/-- The table `T` with the recorded values `ρ` forced onto it. -/
@[expose] public def force (ρ : ι → Option β) (T : ι → β) : ι → β := fun i => (ρ i).getD (T i)

omit [Fintype ι] [Fintype β] [Nonempty β] in
theorem force_update {ρ : ι → Option β} {i : ι} (hρ : ρ i = none) (T : ι → β) (b : β) :
    force ρ (Function.update T i b) = force (Function.update ρ i (some b)) T := by
  funext j
  obtain rfl | h := eq_or_ne j i
  exacts [by simp [force, hρ], by simp [force, Function.update_of_ne h]]

/-- A uniform table extending the record `ρ`. -/
@[expose] public noncomputable def table (ρ : ι → Option β) : Comp world (ι → β) :=
  (sample (uniform (ι → β))).map (force ρ)

public theorem classical_table (ρ : ι → Option β) : (table ρ).Classical := classical_map.2 (classical_sample _)

public theorem val_table (ρ : ι → Option β) (k : (ι → β) → Comp world ℝ) {n : ℕ} (ψ : Ket n) :
    val ((table ρ).bind k) ψ = Ex (uniform (ι → β)) fun T => val (k (force ρ T)) ψ := by
  rw [table, bind_map, val_sample]

namespace Deferred

variable {ρ : ι → Option β} {i : ι}

/-- The first read of an entry is a fresh draw. -/
public theorem read_fresh {R : α → (ι → Option β) → γ → Prop} {f : β → (ι → β) → Comp world α} {g : β → Comp world γ}
    (hρ : ρ i = none) (h : ∀ b, Deferred table w R (Function.update ρ i (some b)) (f b) (g b)) :
    Deferred table w R ρ (fun T => f (T i) T) ((sample (uniform β)).bind g) := by
  intro top π hπ k l hk ψ
  rw [val_table, Ex_uniform_resample i, Ex_comm, rename_bind, rename_sample, ITree.bind_assoc, val_sample]
  refine Ex_mono _ fun b => le_of_eq_of_le ?_ (h b top π hπ k l hk ψ)
  simp [val_table, force_update hρ, show ∀ T, force (Function.update ρ i (some b)) T i = b by simp [force]]

variable {R : α → (ι → Option β) → γ → Prop} {s : (ι → β) → Comp world α} {t : Comp world γ}

/-- Eager sampling is lazy sampling; in the payoff the unread entries are averaged out. -/
public theorem Ex_val_eq (h : Deferred table w R (fun _ => none) s t) {f : (ι → β) → α → ℝ} {g : γ → ℝ}
    (hf : ∀ a ρ c, R a ρ c → Ex (uniform (ι → β)) (fun T => f (force ρ T) a) = g c) (ψ : Ket w) :
    Ex (uniform (ι → β)) (fun T => val ((s T).map (f T)) ψ) = val (t.map g) ψ := by
  have := h.val_eq (k := fun T a => .done (f T a)) (l := fun c => .done (g c))
    (fun a ρ c r ψ => by simp only [val_table, val_done, ← hf a ρ c r, mul_comm _ (nsq ψ), Ex_const_mul]) ψ
  simp only [val_table, bind_done_comp] at this
  exact this

/-- A handler that reads a tape at a growing counter is simulated by one that draws afresh. -/
theorem simulate_tape {Ω Ξ σ τ : Type} {Θ : QSig Ω Ξ} {n : ℕ} {H : (Fin n → β) → Handler Θ world σ}
    {G : Handler Θ world τ} (cnt : σ → ℕ) (I : Comp Θ α → σ → τ → Prop) (own : ∀ T, (H T).own = G.own)
    (call : ∀ o q k s s', I (.ask (.call o) q k) s s' →
      (∃ u, (∀ T, (H T).call o q s = u) ∧
        Coupled G.own (fun a b => a.1 = b.1 ∧ I (k a.1) a.2 b.2 ∧ cnt s ≤ cnt a.2) u (G.call o q s')) ∨
      ∃ (h : cnt s < n) (f g : β → _), (∀ T, (H T).call o q s = f (T ⟨_, h⟩)) ∧
        G.call o q s' = (sample (uniform β)).bind g ∧
        ∀ b, Coupled G.own (fun a c => a.1 = c.1 ∧ I (k a.1) a.2 c.2 ∧ cnt s < cnt a.2) (f b) (g b))
    (qcall : ∀ o q k s s', I (.ask (.qcall o) q k) s s' → ∃ u, (∀ T, (H T).qcall o s = u) ∧
      Coupled (Θ.block o + G.own) (fun a b => I (k ()) a b ∧ cnt s ≤ cnt a) u (G.qcall o s'))
    (step : ∀ e q k s s', (∀ o, e ≠ .call o) → (∀ o, e ≠ .qcall o) → I (.ask e q k) s s' → ∀ r, I (k r) s s')
    {t : Comp Θ α} (ht : Scoped w t) {s : σ} {s' : τ} (hs : I t s s')
    (silent : (∀ T, (H T).Silent) ∧ G.Silent := by exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    Deferred table (w + G.own) (fun a _ b => a.1 = b.1 ∧ I (.done a.1) a.2 b.2) (fun _ => none)
      (fun T => Comp.simulate (H T) w t s) (Comp.simulate G w t s') := by
  refine (Deferred.simulate classical_table (fun t s ρ s' => I t s s' ∧ ∀ j : Fin n, cnt s ≤ j → ρ j = none) own
    (fun o q k s ρ s' ⟨h, hρ⟩ => ?_) (fun o q k s ρ s' ⟨h, hρ⟩ => ?_)
    (fun e q k s ρ s' h₁ h₂ ⟨h, hρ⟩ r => ⟨step e q k s s' h₁ h₂ h r, hρ⟩) ht ⟨hs, fun _ _ => rfl⟩ silent).mono
      fun _ _ _ h => ⟨h.1, h.2.1⟩
  · obtain ⟨u, e, h⟩ | ⟨lt, f, g, e, e', h⟩ := call o q k s s' h <;> simp only [e]
    · exact .of_coupled classical_table (h.mono fun _ _ h => ⟨h.1, h.2.1, fun j hj => hρ j (h.2.2.trans hj)⟩)
    · rw [e']
      refine .read_fresh (f := fun b _ => f b) (hρ _ le_rfl) fun b => .of_coupled classical_table
        ((h b).mono fun _ _ h => ⟨h.1, h.2.1, fun j hj => ?_⟩)
      rw [Function.update_of_ne (Fin.ne_of_val_ne (h.2.2.trans_le hj).ne'), hρ j (h.2.2.le.trans hj)]
  · obtain ⟨u, e, h⟩ := qcall o q k s s' h
    simp only [e]
    exact .of_coupled classical_table (h.mono fun _ _ h => ⟨h.1, fun j hj => hρ j (h.2.trans hj)⟩)

/-- The name `coin` answered from a tape no shorter than the number of calls. -/
public theorem simulate_coins {Ω Ξ σ τ : Type} [DecidableEq Ω] {Θ : QSig Ω Ξ} {n : ℕ} {coin : Ω}
    {H : (Fin n → β) → Handler Θ world σ} {G : Handler Θ world τ} (cnt : σ → ℕ) (S : σ → τ → Prop)
    (own : ∀ T, (H T).own = G.own)
    (tape : ∀ q s s', S s s' → ∀ h : cnt s < n, ∃ f g : β → _, (∀ T, (H T).call coin q s = .done (f (T ⟨_, h⟩))) ∧
      G.call coin q s' = (sample (uniform β)).map g ∧
      ∀ b, (f b).1 = (g b).1 ∧ S (f b).2 (g b).2 ∧ cnt (f b).2 = cnt s + 1)
    (call : ∀ o ≠ coin, ∀ q s s', S s s' → ∃ u, (∀ T, (H T).call o q s = u) ∧
      Coupled G.own (fun a b => a.1 = b.1 ∧ S a.2 b.2 ∧ cnt a.2 = cnt s) u (G.call o q s'))
    (qcall : ∀ o s s', S s s' → ∃ u, (∀ T, (H T).qcall o s = u) ∧
      Coupled (Θ.block o + G.own) (fun a b => S a b ∧ cnt a = cnt s) u (G.qcall o s'))
    {t : Comp Θ α} (ht : Scoped w t) {b : ℕ} (hb : t.CallsWithin (fun _ => 1) b) {s : σ} {s' : τ}
    (hs : S s s') (hn : cnt s + b ≤ n)
    (silent : (∀ T, (H T).Silent) ∧ G.Silent := by exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    Deferred table (w + G.own) (fun a _ b => a.1 = b.1 ∧ S a.2 b.2) (fun _ => none)
      (fun T => Comp.simulate (H T) w t s) (Comp.simulate G w t s') := by
  refine (simulate_tape cnt (fun (t : Comp Θ α) s s' => S s s' ∧
      ∃ b, t.CallsWithin (fun _ => 1) b ∧ cnt s + b ≤ n) own ?_ ?_
    (fun e q k s s' _ _ ⟨hS, b, hb, hn⟩ r => ⟨hS, _, hb.2 r, by omega⟩) ht ⟨hs, b, hb, hn⟩ silent).mono
      fun _ _ _ h => ⟨h.1, h.2.1⟩
  · rintro o q k s s' ⟨hS, b, ⟨(hb : 1 ≤ b), hk⟩, hn⟩
    by_cases ho : o = coin
    · subst ho
      obtain ⟨f, g, e, e', h⟩ := tape q s s' hS (by omega)
      exact .inr ⟨_, fun x => .done (f x), fun x => .done (g x), e, e'.trans (bind_done_comp ..).symm, fun x =>
        .done ⟨(h x).1, ⟨(h x).2.1, b - 1, hk _, by have := (h x).2.2; omega⟩, by have := (h x).2.2; omega⟩⟩
    · obtain ⟨u, e, h⟩ := call o ho q s s' hS
      exact .inl ⟨u, e, h.mono fun _ _ h => ⟨h.1, ⟨h.2.1, b - 1, hk _, by omega⟩, h.2.2.ge⟩⟩
  · rintro o q k s s' ⟨hS, b, ⟨-, hk⟩, hn⟩
    obtain ⟨u, e, h⟩ := qcall o s s' hS
    exact ⟨u, e, h.mono fun _ _ h => ⟨⟨h.1, b - 1, hk (), by omega⟩, h.2.ge⟩⟩

end Deferred

/-! ## A vector drawn entry by entry -/

/-- If `t` is answered by a uniform value, `n` runs of `t` are answered by a uniform vector. -/
public theorem val_simulate_replicateM {Ω Ξ σ α : Type} [Fintype α] [Nonempty α] {Θ : QSig Ω Ξ}
    {A : Handler Θ world σ} {t : Comp Θ α} (ht : t.Classical) {top m : ℕ} {s : σ} {ψ : Ket m}
    (h : ∀ k, val ((simulate A top t s).bind k) ψ = Ex (uniform α) fun x => val (k (x, s)) ψ) (n : ℕ) (k) :
    val ((simulate A top (replicateM t n) s).bind k) ψ = Ex (uniform (Fin n → α)) fun x => val (k (x, s)) ψ := by
  induction n with
  | zero => rw [Ex_congr _ fun c => congrArg (fun c => val (k (c, s)) ψ) (Subsingleton.elim c nofun), Ex_const]; rfl
  | succ n ih =>
    rw [replicateM, simulate_bind ((classical_replicateM ht n).scoped top), ITree.bind_assoc, ih,
      ← Ex_uniform_bijective (K := ℝ) (Fin.snocEquiv fun _ => α).bijective, Ex_uniform_prod, Ex_comm]
    exact Ex_congr _ fun c => by simp [simulate_map, h, Fin.snocEquiv]

end Crypto.Comp
