/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Long.Closings.Opens

/-! # Las Vegas programs whose expected number of calls is not polynomial -/

public section

namespace QL

/-- The calls of a Las Vegas text are answered; `p E` bounds its expected number of calls and rounds. -/
theorem Served.subst_many {S : Interface} [InterfaceCode S] {ok : S.Query → Prop} {ans : ℕ → AllowedAnswers S}
    {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ} {Γ : Ctx} {M' W' : Γ.ι → ℝ} {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {u : ∀ i, Alg S (β i)} {ans₀ : AllowedAnswers S} {L : Laws S} {E p : Γ.ι → ℕ} (h : Served ok ans t M W)
    (ref : StandsFor runLaws.ans runLaws t ans₀ L ok) (sub : ∀ c q a, ans c q a → ans₀ q a)
    (feas : ∀ c, Feas Γ (fun _ => ans c) u) (hp : PBd Γ p) (events : ∀ i, (u i).events L ≤ (p i * E i : ℕ))
    (asks : ∀ i, (u i).Asks ans₀ fun q => ok q ∧ M q ≤ p i * M' i ∧ W q ≤ p i * W' i) :
    TimedMany Γ (fun i => (u i).subst t) E M' W' :=
  have ⟨h₁, ⟨_, hT, le⟩, h₃⟩ := h.subst_parts runLaws_subset ref.laws ref.wp sub feas hp asks
  ⟨h₁, ⟨_, hT.mul hp, fun i => (le i).trans (by rw [mul_assoc, Nat.cast_mul]; gcongr; exact events i)⟩, h₃⟩

end QL
