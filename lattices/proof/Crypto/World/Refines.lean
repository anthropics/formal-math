/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Value
public import Crypto.Comp.Refines

/-! # A refinement is worth at most what it refines -/

namespace Crypto.Comp.Refines

open ITree Quantum

variable {Ω Ξ α β σ : Type} {Θ : QSig Ω Ξ} {R : α → β → Prop} {t : Comp Θ α} {t' : Comp Θ β}

public theorem val_le {t : Comp world α} {t' : Comp world β} (h : Refines R t t') {f : α → ℝ} {g : β → ℝ}
    (pos : ∀ b, 0 ≤ g b) (le : ∀ a b, R a b → f a ≤ g b) {n : ℕ} (ψ : Ket n) : val (t.map f) ψ ≤ val (t'.map g) ψ := by
  induction t generalizing t' n with
  | done a =>
    obtain ⟨b, p, r⟩ := h _ _ (.done a)
    cases p
    exact mul_le_mul_of_nonneg_right (le _ _ r) (nsq_nonneg ψ)
  | ask e q k ih =>
    rcases h.of_ask with dead | ⟨l, rfl, hk⟩
    · exact ((val_map_mono (g := fun _ => 0) (fun _ _ p => (dead _ _ p).elim) ψ).trans_eq (val_map_zero ..)).trans
        (val_map_nonneg (fun _ _ _ => pos _) ψ)
    · exact val_ask_mono (fun r => ih r (hk r)) ψ

/-- The same under any handler. -/
public theorem val_simulate_le (h : Refines R t t')
    (H : Handler Θ world σ) (top : ℕ) (s : σ) {f : α → ℝ} {g : β → ℝ} (pos : ∀ b, 0 ≤ g b)
    (le : ∀ a b, R a b → f a ≤ g b) {n : ℕ} (ψ : Ket n) :
    val ((Comp.simulate H top t s).map fun r => f r.1) ψ ≤ val ((Comp.simulate H top t' s).map fun r => g r.1) ψ :=
  (h.simulate H top s).val_le (fun _ => pos _) (fun _ _ r => le _ _ r.1) ψ

end Crypto.Comp.Refines
