/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Carried

/-! # Two structures side by side; texts that are put together -/

public section

open scoped ENNReal

namespace QL.Keeper

open Alg

variable {S D D₀ : Interface} {σ σ₀ α : Type} {δ : Keeper D σ} {δ₀ : Keeper D₀ σ₀}
  {pre : D.Query → σ → Prop} {pre₀ : D₀.Query → σ₀ → Prop} {ans : AllowedAnswers S}
  {h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)} {R : σ₀ → σ → Prop} {k : ℕ}

variable {D' D₀' : Interface} {σ' σ₀' : Type} {δ' : Keeper D' σ'} {pre' : D'.Query → σ' → Prop}

/-- Both structures. -/
@[expose] def add (δ : Keeper D σ) (δ' : Keeper D' σ') : Keeper (D ⊞ D') (σ × σ')
  | .inl q, s => ((δ q s.1).1, (δ q s.1).2, s.2)
  | .inr q, s => ((δ' q s.2).1, s.1, (δ' q s.2).2)

/-- The conditions for both. -/
@[expose] def both (pre : D.Query → σ → Prop) (pre' : D'.Query → σ' → Prop) : (D ⊞ D').Query → σ × σ' → Prop
  | .inl q, s => pre q s.1
  | .inr q, s => pre' q s.2

/-- The text uses the first of two structures. -/
@[expose] def _root_.QL.Alg.first (t : Alg (S ⊞ D) α) : Alg (S ⊞ (D ⊞ D')) α :=
  t.subst (carry fun q => ask (S := S ⊞ (D ⊞ D')) (.inr (.inl q)))

/-- The text uses the second of two structures. -/
@[expose] def _root_.QL.Alg.second (t : Alg (S ⊞ D') α) : Alg (S ⊞ (D ⊞ D')) α :=
  t.subst (carry fun q => ask (S := S ⊞ (D ⊞ D')) (.inr (.inr q)))

theorem _root_.QL.subst_first (t : Alg (S ⊞ D) α)
    (h : ∀ q : (D ⊞ D').Query, Alg (S ⊞ D₀) ((D ⊞ D').Answer q)) :
    t.first.subst (carry h) = t.subst (carry fun q => h (.inl q)) :=
  (subst_subst ..).trans (congrArg (t.subst ·) (funext fun q => by cases q <;> rfl))

theorem _root_.QL.subst_second (t : Alg (S ⊞ D') α)
    (h : ∀ q : (D ⊞ D').Query, Alg (S ⊞ D₀) ((D ⊞ D').Answer q)) :
    t.second.subst (carry h) = t.subst (carry fun q => h (.inr q)) :=
  (subst_subst ..).trans (congrArg (t.subst ·) (funext fun q => by cases q <;> rfl))

theorem Runs.first {t : Alg (S ⊞ D) α} {s a s' n} (h : δ.Runs pre t s a s' n) (r : σ') :
    (δ.add δ').Runs (both pre pre') t.first (s, r) a (s', r) n :=
  h.carry (φ := (·, r)) fun q _ _ p => .ask (D := D ⊞ D') (q := .inl q) p

theorem Runs.second {t : Alg (S ⊞ D') α} {s a s' n} (h : δ'.Runs pre' t s a s' n) (r : σ) :
    (δ.add δ').Runs (both pre pre') t.second (r, s) a (r, s') n :=
  h.carry (φ := (r, ·)) fun q _ _ p => .ask (D := D ⊞ D') (q := .inr q) p

/-- The texts for the operations of both structures. -/
@[expose] def pair (h : ∀ q : D.Query, Alg (S ⊞ D₀) (D.Answer q)) (h' : ∀ q : D'.Query, Alg (S ⊞ D₀') (D'.Answer q)) :
    ∀ q : (D ⊞ D').Query, Alg (S ⊞ (D₀ ⊞ D₀')) ((D ⊞ D').Answer q)
  | .inl q => (h q).first
  | .inr q => (h' q).second

theorem Carried.add {δ₀' : Keeper D₀' σ₀'} {pre₀' h' R'} (H : δ.Carried pre δ₀ pre₀ h R k)
    (H' : δ'.Carried pre' δ₀' pre₀' h' R' k) : (δ.add δ').Carried (both pre pre') (δ₀.add δ₀') (both pre₀ pre₀')
      (pair h h') (fun s₀ s => R s₀.1 s.1 ∧ R' s₀.2 s.2) k := by
  rintro (q | q) ⟨s₀, r₀⟩ ⟨s, r⟩ ⟨rel, rel'⟩ p
  · obtain ⟨_, run, next⟩ := H q s₀ s rel p
    exact ⟨_, run.first r₀, next, rel'⟩
  · obtain ⟨_, run, next⟩ := H' q r₀ r rel' p
    exact ⟨_, run.second s₀, rel, next⟩

/-! ## The meaning of texts that are put together -/

variable {t : Alg (S ⊞ D) α} {s : σ}

theorem kept_inl (t : Alg S α) : Same ans ((t.inl : Alg (S ⊞ D) α).withState δ s) (t.bind fun a => .pure (a, s)) := by
  induction t with
  | pure | ask | note => exact .refl
  | bind t k ih ih' =>
    exact (ih.bind fun _ _ => .refl).trans fun ω _ E x f m hE =>
      ((Same.refl (t := t)).bind fun a _ => ih' a) ω _ E x f m hE
  | loop b y ih =>
    refine .loop (·, s) (·, s) fun y _ => ((ih y).bind fun _ _ => .refl).trans (Same.assoc.trans (.bind .refl ?_))
    rintro (_ | _) - <;> exact .pure_bind

end QL.Keeper
