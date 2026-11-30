/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Course
import QL.Run.Party.Texts.Unfold
import QL.Prob.Uniform.Coins
import QL.Prob.Test.Planted
public import QL.Run.Party.Eff.Laws

/-! # Efficient parties and samplers as texts -/

public section

open scoped ENNReal

namespace QL

open Cryptography Process Alg QL.BinaryTree

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] {ex : Γ.ι → Bool}
  {ans : ∀ i, AllowedAnswers (S i)}

/-- The text of a party carries out every party that is near, also for fewer answers. -/
theorem Cryptography.Runs.carries_text {u : ∀ i, Process (S i) (β i)} (h : Cryptography.Runs Γ ans u) (i) {ε}
    {t : Process (S i) (β i)} (H : Process.Near (ans i) ε (u i) t) {ans₁ : AllowedAnswers (S i)}
    (e : ∀ q a, ans₁ q a → ans i q a) :
    Carries ans₁ ε (u i).text t :=
  have ⟨_, _, fair⟩ := h.exists_fair
  ((fair i).anti e).carries (H.anti e)

/-- An efficient party as a text. -/
theorem EffI.exists_text {u : ∀ i, Process (S i) (β i)} (h : EffI Γ ex ans u)
    (hs : Small (Γ.query S fun i => (u i).Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1)
    {L : Γ.ι → ℕ} (hL : PolyU Γ L) :
    ∃ t : ∀ i, Alg (coinSig ⊞ S i) (β i), Brisk Γ (fun i => (ans i).coins) t ∧
      ∀ i, Carries (ans i) (err (ex i) (L i)) (t i) (u i) :=
  have ⟨_, hu, H⟩ := h.prec .refl hL
  ⟨_, hu.brisk_text (hs.le (.query_mono fun i => (H i).asked)), fun i => hu.carries_text i (H i) fun _ _ => id⟩

/-- Fair coins, and the oracles `K`. -/
private noncomputable def coinLaw {S : Interface} (K : ∀ q, PMF (S.Answer q)) :
    ∀ q : (coinSig ⊞ S).Query, PMF ((coinSig ⊞ S).Answer q)
  | .inl n => PMF.uniformOfFintype (Fin n → Bool)
  | .inr q => K q

private theorem add_one {S : Interface} (K : ∀ q, PMF (S.Answer q)) : Laws.fair.add (.one K) = .one (coinLaw K) := by
  funext q; cases q <;> rfl

theorem Eff.exists_text {K : ∀ i, PMF (β i)} (h : Eff Γ ex K) {L : Γ.ι → ℕ} (hL : PolyU Γ L) :
    ∃ (t : ∀ i, Alg coinSig (β i)) (μ : ∀ i, PMF (β i)), Brisk Γ (fun _ => ⊤) t ∧ ∀ i, (t i).Dist .fair (μ i) ∧
      (t i).Sure ⊤ (· ∈ (K i).support) ∧ (μ i).totalVariation (K i) ≤ err (ex i) (L i) := by
  obtain ⟨t, ht, carries⟩ := EffI.exists_text h ⟨_, .const 0, fun p => p.2.1.elim⟩ hL
  obtain ⟨E, hE, events⟩ := ht.events
  choose μ dist near using fun i => (carries i).dist (fun q : Empty => q.elim) nofun
  refine ⟨fun i => (t i).answer fun q : Empty => q.elim, μ,
    Feas.brisk (ht.feas.answer (h := fun _ (q : Empty) => q.elim) (.of_empty fun p => p.2.1.elim) nofun)
      ⟨E, hE, fun i => ?_⟩, fun i => ⟨?_,
      Sure.answer_asked (ans' := ⊤) (fun a o => out_lift.1 ((carries i).out a o)) nofun, by simpa using near i⟩⟩
  · refine (wp_subst ..).trans_le ((wp_mono_fn (Laws.good_top ..) le_rfl ?_).trans (events i))
    rintro (q | ⟨⟨⟩⟩) - f
    exact le_rfl
  · refine Law.subst (add_one _ ▸ dist i) ?_
    rintro (q | ⟨⟨⟩⟩) -
    exact .ask rfl

end QL
