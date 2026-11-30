/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Laws
public import QL.Text.Party.Supplied
public import QL.Text.Party.Pi

/-! # Descent along a ladder of laws

A pool holds `N` samples for each shape. The pool of a level is drawn with the help of the pool of the level above. -/

public section

namespace QL.Cryptography.Process

section
variable {S : Interface} {σ : Type} {h : ℕ} {f : ℕ → σ → Process S σ}

variable (h f) in
/-- From the level `h` down to the level `0`; `f i` passes from the level `i + 1` to the level `i`. -/
abbrev down (s : σ) : Process S σ := iter (fun j => f (h - 1 - j)) s h

theorem asked_down {ans s y} {P : σ → Prop} (start : P s) (kept : ∀ i s s', (f i s).CanReturn ans s' → P s')
    (asked : (down h f s).Asked ans y) : ∃ i < h, ∃ s, P s ∧ (f i s).Asked ans y := by
  obtain ⟨j, hj, s', reached, asked⟩ := asked_iter asked
  exact ⟨_, by omega, s', out_iter (fun _ => P) start (fun _ _ _ _ _ => kept _ _ _) reached, asked⟩

theorem tv_down_le {K} {ν : ℕ → PMF σ} {ε : ℝ} (μ : PMF σ)
    (step : ∀ i < h, ((ν (i + 1)).bind fun s => (f i s).call K).totalVariation (ν i) ≤ ε) :
    (μ.bind fun s => (down h f s).call K).totalVariation (ν 0) ≤ μ.totalVariation (ν h) + h * ε := by
  simpa using tv_iter_le (K := K) (ν := fun j => ν (h - j)) (f := fun j => f (h - 1 - j)) μ h fun j hj => by
    rw [show h - (j + 1) = h - 1 - j by omega, show h - j = h - 1 - j + 1 by omega]
    exact step _ (by omega)

end

variable {S : Interface} {X A : Type} [Fintype X] [DecidableEq X] [Enumeration X] {N h : ℕ}
  {draw : ℕ → (X → List A) → X → Process S A}

variable (N h draw) in
/-- `draw i ξ x` is a sample of the shape `x` at the level `i`, given the pool `ξ` of the level `i + 1`. -/
noncomputable abbrev descend (ξ : X → List A) : Process S (X → List A) :=
  down h (fun i ξ => pi fun x => times N (draw i ξ x)) ξ

omit [Fintype X] in
/-- The queries of the descent are those of the draws, for pools of the right size. -/
theorem asked_descend {ans ξ y} (full : ∀ x, (ξ x).length = N) (asked : (descend N h draw ξ).Asked ans y) :
    ∃ i < h, ∃ ξ : X → List A, (∀ x, (ξ x).length = N) ∧ ∃ x, (draw i ξ x).Asked ans y :=
  have ⟨i, hi, ζ, full, asked⟩ := asked_down full (fun _ _ _ out x => (out_times (out_pi out x)).1) asked
  ⟨i, hi, ζ, full, (asked_pi asked).imp fun _ => asked_times⟩

/-- The errors of the first pool and of all draws add up. -/
theorem tv_descend_le {K} {μ : X → PMF A} {ν : ℕ → X → PMF A} {η ε : ℝ}
    (start : ∀ x, (μ x).totalVariation (ν h x) ≤ η)
    (step : ∀ i < h, ∀ x, ((PMF.pool N (ν (i + 1))).expectation fun ξ =>
      ((draw i ξ x).call K).totalVariation (ν i x)) ≤ ε) :
    ((PMF.pool N μ).bind fun ξ => (descend N h draw ξ).call K).totalVariation (.pool N (ν 0)) ≤
      Fintype.card X * (N * η) + h * (Fintype.card X * (N * ε)) := by
  refine (tv_down_le (ν := fun i => .pool N (ν i)) _ fun i hi => ?_).trans
    (add_le_add_left (PMF.tv_pool_le start N) _)
  simp only [call_pi, call_times]
  exact (PMF.tv_bind_le_ex ..).trans (PMF.ex_tv_pi_le _ _ fun x => (PMF.ex_tv_samples_le ..).trans
    (mul_le_mul_of_nonneg_left (step i hi x) N.cast_nonneg))

end QL.Cryptography.Process
