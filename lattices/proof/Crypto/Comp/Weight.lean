/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Comp.Simulate
public import Crypto.Comp.Trace

/-! # Weights and simulation

`weigh` returns the weight of the path with the result; it is carried along `simulate`. -/

namespace Crypto.Comp

open ITree

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {α σ : Type}

/-! ## A computation that also returns the weight of its path -/

variable {β : Type} {p : Eff Ω Ξ → ℕ}

/-- The computation returning, with its result, `m` plus the weight of the path. -/
@[expose] public def weigh (p : Eff Ω Ξ → ℕ) : (m : ℕ) → Comp Θ α → Comp Θ (α × ℕ)
  | m, .done a => .done (a, m)
  | m, .ask e q k => .ask e q fun r => weigh p (m + p e) (k r)

@[simp] public theorem weigh_done (m : ℕ) (a : α) : weigh p m (.done a : Comp Θ α) = .done (a, m) := rfl

@[simp] public theorem weigh_ask (m : ℕ) (e : Eff Ω Ξ) (q : Θ.effects.In e) (k : Θ.effects.Out e → Comp Θ α) :
    weigh p m (.ask e q k) = .ask e q fun r => weigh p (m + p e) (k r) := rfl

@[simp] public theorem weigh_bind (m : ℕ) (t : Comp Θ α) (f : α → Comp Θ β) :
    weigh p m (t.bind f) = (weigh p m t).bind fun r => weigh p r.2 (f r.1) := by
  induction t generalizing m <;> simp [*]

@[simp] public theorem weigh_map (m : ℕ) (t : Comp Θ α) (f : α → β) :
    weigh p m (t.map f) = (weigh p m t).map fun r => (f r.1, r.2) := by
  induction t generalizing m <;> simp [*]

@[simp] public theorem weigh_rename (m : ℕ) (ρ : ℕ → ℕ) (t : Comp Θ α) :
    weigh p m (rename ρ t) = rename ρ (weigh p m t) := by
  induction t generalizing m <;> simp [*]

public theorem weigh_mapNames {φ : Θ.Hom Θ'} {c : Prices Ω Ξ} {c' : Prices Ω' Ξ'}
    (price : ∀ o, c' (o.map φ.call φ.qcall) = c o) (m : ℕ) (t : Comp Θ α) :
    weigh (Eff.charge c') m (mapNames φ t) = mapNames φ (weigh (Eff.charge c) m t) := by
  have call o : c' (.inl (φ.call o)) = c (.inl o) := price (.inl o)
  have qcall o : c' (.inr (φ.qcall o)) = c (.inr o) := price (.inr o)
  induction t generalizing m with
  | done => rfl
  | ask e q k ih =>
    cases e <;> simp only [mapNames, weigh_ask, Eff.charge, call, qcall, ih]
    exact congrArg (ask _ _) (funext nofun)

@[simp] public theorem map_fst_weigh (m : ℕ) (t : Comp Θ α) : (weigh p m t).map Prod.fst = t := by
  induction t generalizing m <;> simp [*]

public theorem all_weigh {m : ℕ} {t : Comp Θ α} {Φ : α → Prop} :
    ((weigh p m t).All fun _ r => Φ r.1) ↔ t.All fun _ => Φ := by
  induction t generalizing m <;> simp [*]

public theorem path_weigh {m : ℕ} {t : Comp Θ α} {es : Trace Θ} {r : α × ℕ} :
    (weigh p m t).Path es r ↔ t.Path es r.1 ∧ r.2 = m + es.weight p := by
  induction t generalizing m es with
  | done a => simp only [weigh_done, path_done, Prod.ext_iff, and_assoc]; exact and_congr_right fun e => by simp [e]
  | ask e q k ih =>
    simp only [weigh_ask, path_ask, ih]
    exact ⟨fun ⟨r, _, e, h, h'⟩ => ⟨⟨r, _, e, h⟩, by simp [e, h', Nat.add_assoc]⟩,
      fun ⟨⟨r, _, e, h⟩, h'⟩ => ⟨r, _, e, h, by simp [e, h', Nat.add_assoc]⟩⟩

/-- A computation and the same with its weight. -/
public theorem rel_weigh (p : Eff Ω Ξ → ℕ) (m : ℕ) (t : Comp Θ α) :
    ITree.Rel (fun a r => a = r.1 ∧ ∃ es, t.Path es a ∧ r.2 = m + Trace.weight p es) t (weigh p m t) :=
  (rel_map_right.1 (rel_eq.2 (map_fst_weigh m t).symm)).of_path fun es _ _ path weighed e =>
    ⟨e, es, path, (path_weigh.1 weighed).2⟩

public theorem _root_.Crypto.ITree.Rel.weigh {R : α → β → Prop} {t : Comp Θ α} {s : Comp Θ β} (h : ITree.Rel R t s)
    (m : ℕ) : ITree.Rel (fun a b => R a.1 b.1 ∧ a.2 = b.2) (weigh p m t) (weigh p m s) := by
  induction h generalizing m with
  | done h => exact .done ⟨h, rfl⟩
  | ask _ ih => exact .ask fun r => ih r _

/-- The handler that also adds up the weight of the effects of its answers. -/
@[expose] public def Handler.weigh (p : Eff Ω' Ξ' → ℕ) (H : Handler Θ Θ' σ) : Handler Θ Θ' (σ × ℕ) where
  own := H.own
  call o q s := (Comp.weigh p s.2 (H.call o q s.1)).map fun r => (r.1.1, r.1.2, r.2)
  qcall o s := Comp.weigh p s.2 (H.qcall o s.1)
  idle o s := Comp.weigh p s.2 (H.idle o s.1)

@[simp] public theorem weigh_alloc (c : Prices Ω Ξ) (m n : ℕ) :
    weigh (Eff.charge c) m (alloc n : Comp Θ Unit) = (alloc n).map fun _ => ((), m) := by
  unfold alloc; split <;> rfl

@[simp] public theorem weigh_free (c : Prices Ω Ξ) (m n : ℕ) :
    weigh (Eff.charge c) m (free n : Comp Θ Unit) = (free n).map fun _ => ((), m) := by
  unfold free; split <;> rfl

public theorem weigh_count_zero (m : ℕ) (t : Comp Θ α) : weigh (Eff.count 0) m t = t.map (·, m) := by
  induction t with
  | done => rfl
  | ask e q k ih => cases e <;> simp [Eff.count, ih]

public theorem weigh_simulate {p : Eff Ω' Ξ' → ℕ} (hp : Eff.OnNames p) (H : Handler Θ Θ' σ) (top : ℕ) (t : Comp Θ α)
    (s : σ) (m : ℕ) : weigh p m (simulate H top t s) =
      (simulate (H.weigh p) top t (s, m)).map fun r => ((r.1, r.2.1), r.2.2) := by
  induction t generalizing top s m with
  | done => rfl
  | ask e q k ih => cases e <;> simp [simulate, Handler.weigh, ih] <;> rw [hp _ (by trivial), Nat.add_zero]

public theorem weigh_withQubits (c : Prices Ω Ξ) (m k : ℕ) (t : Comp Θ α) :
    weigh (Eff.count c) m (withQubits k t) = withQubits k (weigh (Eff.count c) m t) := by
  unfold withQubits alloc free; split <;> simp [Eff.count]

/-- The handler that also adds up the prices `c` of the names it answers. -/
@[expose, simps] public def Handler.tally (c : Prices Ω Ξ) (H : Handler Θ Θ' σ) : Handler Θ Θ' (σ × ℕ) where
  own := H.own
  call o q s := (H.call o q s.1).map fun r => (r.1, r.2, s.2 + c (.inl o))
  qcall o s := (H.qcall o s.1).map fun r => (r, s.2 + c (.inr o))
  idle o s := (H.idle o s.1).map (·, s.2)

section
variable (c : Prices Ω Ξ) (H : Handler Θ Θ' σ) (top : ℕ) (t : Comp Θ α) (s : σ) (m : ℕ)

public theorem simulate_tally :
    (simulate (H.tally c) top t (s, m)).map (fun r => (r.1, r.2.1)) = simulate H top t s := by
  induction t generalizing top s m with
  | done => rfl
  | ask e q k ih => cases e <;> simp [simulate, ih]

public theorem simulate_tally_weigh : simulate (H.tally c) top (weigh (Eff.count c) m t) (s, m) =
    (simulate (H.tally c) top t (s, m)).map fun r => ((r.1, r.2.2), r.2) := by
  induction t generalizing top s m with
  | done => rfl
  | ask e q k ih => cases e <;> simp [simulate, Eff.count, ih]

/-- The tally is the weight of the calls, and nothing else changes. -/
public theorem rel_tally : Rel (fun x y => y = (x.1.1, x.2.1) ∧ x.1.2 = x.2.2)
    (simulate (H.tally c) top (weigh (Eff.count c) m t) (s, m)) (simulate H top t s) := by
  rw [simulate_tally_weigh, ← simulate_tally c H top t s m, rel_map_left, rel_map_right]
  exact .refl (fun _ => ⟨rfl, rfl⟩) _

end

end Crypto.Comp
