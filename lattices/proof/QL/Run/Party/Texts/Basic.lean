/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Course
public import QL.Run.Party.Eff.Adversary

/-! # Texts that record their steps: the rules of efficiency -/

public section

namespace QL

open Cryptography Process

/-- The text is carried out in polynomial time, its records included. -/
abbrev EffT (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (S i)) (t : ∀ i, Text (S i) (β i)) : Prop :=
  EffI Γ ex (fun i => (ans i).add ⊤) t

/-- The text puts no queries and is carried out exactly, in polynomial time. -/
abbrev ExactText (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Text silent (β i)) : Prop :=
  EffT Γ exact (fun _ => ⊤) t

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {α β γ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] {ex : Γ.ι → Bool} {ans : ∀ i, AllowedAnswers (S i)}
  {ans' : ∀ i, AllowedAnswers (S' i)}

theorem EffI.of_empty {_ : ∀ i, Enc (γ i)} {t : ∀ i, Process (S i) (γ i)} (h : Γ.ι → False) : EffI Γ ex ans t :=
  .of_runs (Feas.of_empty h)

namespace EffI

private theorem record {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {v : Γ.ι → BinaryTree} (h : Poly Γ v) :
    EffI Γ ex A fun i => .query (S := S i ⊞ markSig) (.inr (v i)) :=
  query (Poly.sigEnc_inr (S' := fun _ => markSig) h) .unit

@[poly] theorem step {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {a : ∀ i, α i} {l : List ℕ} (h : Poly Γ a) :
    EffI Γ ex A fun i => .step l (a i) :=
  have given : EffI (Γ.ext α fun _ _ => True) (fun p => ex p.1) (fun p => A p.1) fun p => .step l p.2.1 :=
    (record (by poly)).bind (ret Poly.var.weaken)
  given.le (Ctx.Le.refl.cut h fun _ => trivial)

@[poly] theorem sample {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {K : ∀ i, PMF (α i)} {l : List ℕ} (h : Eff Γ ex K) :
    EffI Γ ex A fun i => .sample l (K i) := (lift h).bind (step .var)

@[poly] theorem put {A : ∀ i, AllowedAnswers (S i ⊞ markSig)} {q : ∀ i, (S i).Query}
    (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (hs : Small Γ (fun i => (S i).Answer (q i)) fun i => A i (.inl (q i))) :
    EffI Γ ex A fun i => .put (q i) :=
  query (Poly.sigEnc_inl h) hs

variable {t : ∀ i, Text (S i) (β i)}

@[poly] theorem given {A : ∀ i, Process (S i) (β i)} (h : EffI Γ ex ans A) : EffT Γ ex ans fun i => (A i).given := h.inl

@[poly] theorem inside {t : ∀ i, Text silent (β i)} (h : EffT Γ ex (fun _ => ⊤) t) :
    EffT Γ ex ans fun i => (t i).inside := by
  refine subst_exact (fun _ q => q.isRight) h (fun _ => ?_) (fun _ => ?_) ?_
  · rintro (⟨⟨⟩⟩ | v) -
    rfl
  · rintro (⟨⟨⟩⟩ | v) - a -
    trivial
  · exact .reply_cases (.of_empty fun p => p.2.1.elim) (record Poly.query)

/-- The records are left out. -/
theorem party (h : EffT Γ ex ans t)
    (small : Small (Γ.query S fun i q => (t i).Asked ((ans i).add ⊤) (.inl q)) (fun p => (S p.1).Answer p.2.1)
      fun p => ans p.1 p.2.1) : EffI Γ ex ans fun i => (t i).party := by
  refine (subst_exact (fun i => (t i).Asked ((ans i).add ⊤)) h (fun _ _ => id) (fun i => ?_)
    (.reply_cases (.query Poly.query small) (.ret .unit))).congr fun i => (party_eq_subst _).symm
  rintro (q | v) - a out
  exacts [out_query.1 out, trivial]

theorem law {t : ∀ i, Text silent (β i)} (h : EffT Γ ex (fun _ => ⊤) t) : Eff Γ ex fun i => (t i).law :=
  (Eff.of_silent (h.party ⟨_, .const 0, fun p => p.2.1.elim⟩)).congr fun _ => (law_eq_call _).symm

theorem answered [Γ.Metered] {h : ∀ i q, Text (S' i) ((S i).Answer q)} (ok : ∀ i, (S i).Query → Prop)
    (ht : EffT Γ ex ans t) (hok : ∀ i q, (t i).Asked ((ans i).add ⊤) (.inl q) → ok i q)
    (sure : ∀ i q, ok i q → ∀ a, (h i q).CanReturn ((ans' i).add ⊤) a → ans i q a)
    (hh : EffT (Γ.query S ok) (fun p => ex p.1) (fun p => ans' p.1) fun p => h p.1 p.2.1) :
    EffT Γ ex ans' fun i => (t i).answered (h i) := by
  refine subst (fun i => Sum.elim (ok i) ⊤) ht (fun i => ?_) (fun i => ?_) (reply_cases hh (record Poly.query))
  · rintro (q | v) o
    exacts [hok i q o, trivial]
  · rintro (q | v) o a out
    exacts [sure i q o a out, trivial]

end EffI

end QL
