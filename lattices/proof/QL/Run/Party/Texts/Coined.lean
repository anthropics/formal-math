/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Noting
public import QL.Text.Alg.Compare.Loops
import QL.Run.Texts.Course
public import QL.Run.Party.Texts.AsText
public import QL.Run.Party.Texts.Basic

/-! # An efficient text over laws is carried out, records included, by an efficient algorithm with coins -/

public section

namespace QL

open Cryptography Process Alg

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] {ex : Γ.ι → Bool}
  {ans : ∀ i, AllowedAnswers (S i)}

/-- A text that draws fair bits only, as an algorithm with coins. -/
theorem Cryptography.Runs.brisk_noting {u : ∀ i, Text (S i) (β i)} (h : Cryptography.Runs Γ (fun i => (ans i).add ⊤) u)
    (hs : Small (Γ.query S fun i q => (u i).Asked ((ans i).add ⊤) (.inl q)) (fun p => (S p.1).Answer p.2.1)
      fun p => ans p.1 p.2.1) :
    Brisk Γ (fun i => (ans i).coins) fun i => (u i).text.subst noting := by
  obtain ⟨n, -, fair⟩ := h.exists_fair
  have brisk := h.brisk_text (Small.query_add (S' := fun _ => markSig) (A := fun i => (S i ⊞ markSig).Answer)
    (Q := fun i => (ans i).add ⊤) hs .unit)
  refine brisk.subst (.reply_cases ?coin (.reply_cases ?query ?record)) ?_ ?_
  case coin =>
    refine .ask (Poly.sigEnc_inl Poly.query) (.of_le (.const 6) ?_)
    rintro ⟨i, m, o⟩ (a : Fin m → Bool) -
    obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩, -⟩ := (fair i).asked_text o
    change ((BinaryTree.nil ⫶ enc (a 0)) ⫶ .nil).size ≤ 6
    cases a 0 <;> simp
  case query =>
    refine .ask (Poly.sigEnc_inr Poly.query) (hs.le (.query_mono fun i q o => ?_))
    obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩, o⟩ := (fair i).asked_text o
    exact o
  case record => exact Feas.tick.bind (.note Poly.query.weaken)
  · rintro i (n | q | v) - a o
    exacts [trivial, o, trivial]
  · rintro i (n | q | v) <;> trivial

/-- An efficient text as an algorithm with coins, which carries it out also for fewer answers. -/
theorem EffT.exists_coined {t : ∀ i, Text (S i) (β i)} (h : EffT Γ ex ans t)
    (hs : Small (Γ.query S fun i => (t i).party.Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1)
    {L : Γ.ι → ℕ} (hL : PolyU Γ L) :
    ∃ a : ∀ i, Alg (coinSig ⊞ S i) (β i), Brisk Γ (fun i => (ans i).coins) a ∧
      ∀ i, (t i).Coined (ans i) (err (ex i) (L i)) (a i) ∧
        ∀ ans₁ : AllowedAnswers (S i), (∀ q a, ans₁ q a → ans i q a) →
          Carries ans₁ (err (ex i) (L i)) (a i) (t i).party := by
  obtain ⟨u, hu, near⟩ := h.prec .refl hL
  obtain ⟨n, -, fair⟩ := hu.exists_fair
  choose v unfolds close coined using fun i => (fair i).exists_coined (near i)
  exact ⟨_, (Cryptography.Runs.of_unfolds hu unfolds).brisk_noting
    (hs.le (.query_mono fun i q o => asked_party.2 ((close i).asked _ o))), coined⟩

end QL
