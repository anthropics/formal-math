/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Pmf.Resample
public import QL.Prob.Test.Advantage

/-! # Independent samples that are replaced one at a time

The hybrids `mixed`, and the reduction `plant` that puts its sample at one place and draws the others. -/

public section

namespace QL.Cryptography.Ind

variable {A J β : Type} [Fintype J] {r : J → ℕ} {X Y : J → PMF β} {k : ℕ} {a : J}

variable (r X Y k) in
/-- Independent samples; those of rank below `k` come from `Y`, the others from `X`. -/
@[expose] noncomputable def mixed : PMF (J → β) := PMF.pi fun j => if r j < k then Y j else X j

theorem mixed_zero : mixed r X Y 0 = PMF.pi X := by simp [mixed]

theorem mixed_of_lt (h : ∀ j, r j < k) : mixed r X Y k = PMF.pi Y := by simp [mixed, h]

variable [DecidableEq J]

/-- The sample of rank `k` is drawn again from `X` … -/
theorem mixed_eq (h : ∀ j, r j = k ↔ j = a) :
    mixed r X Y k = (mixed r X Y k).bind fun f => (X a).map (Function.update f a) := by
  rw [mixed, ← PMF.pi_update_eq_bind_map]
  exact congrArg _ (funext fun j => by grind)

/-- … or from `Y`. -/
theorem mixed_succ_eq (h : ∀ j, r j = k ↔ j = a) :
    mixed r X Y (k + 1) = (mixed r X Y k).bind fun f => (Y a).map (Function.update f a) := by
  rw [mixed, mixed, ← PMF.pi_update_eq_bind_map]
  exact congrArg _ (funext fun j => by grind)

variable (r X Y a) in
/-- The place `a` holds `b`; the samples of lower rank come from `Y`, the others from `X`. -/
@[expose] noncomputable def planted (b : β) : PMF (J → β) :=
  PMF.pi fun j => if j = a then .pure b else if r j < r a then Y j else X j

theorem planted_eq (b : β) : planted r X Y a b = (mixed r X Y (r a)).map (Function.update · a b) := by
  rw [mixed, ← PMF.pi_update_pure]
  exact congrArg _ (funext fun j => by rw [Function.update_apply])

theorem bind_planted (ν : PMF β) :
    ν.bind (planted r X Y a) = (mixed r X Y (r a)).bind fun f => ν.map (Function.update f a) := by
  simp only [funext planted_eq]
  exact PMF.bind_comm ..

theorem bind_planted_left (hr : r.Injective) : (X a).bind (planted r X Y a) = mixed r X Y (r a) :=
  (bind_planted _).trans (mixed_eq fun _ => hr.eq_iff).symm

theorem bind_planted_right (hr : r.Injective) : (Y a).bind (planted r X Y a) = mixed r X Y (r a + 1) :=
  (bind_planted _).trans (mixed_succ_eq fun _ => hr.eq_iff).symm

/-! ### Samples with a common part -/

variable (μ : PMF A) (X Y : A → J → PMF β)

variable (r k) in
omit [DecidableEq J] in
/-- The common part `c` is drawn from `μ`, then the samples from `X c` and `Y c`. -/
@[expose] noncomputable def common : PMF (A × (J → β)) := μ.bind fun c => (mixed r (X c) (Y c) k).map (c, ·)

variable (r a) in
/-- The reduction for the place `a` is given the common part and one sample. -/
@[expose] noncomputable def plant (p : A × β) : PMF (A × (J → β)) := (planted r (X p.1) (Y p.1) a p.2).map (p.1, ·)

omit [DecidableEq J] in
theorem common_zero : common r 0 μ X Y = μ.bind fun c => (PMF.pi (X c)).map (c, ·) := by simp only [common, mixed_zero]

omit [DecidableEq J] in
theorem common_of_lt (h : ∀ j, r j < k) : common r k μ X Y = μ.bind fun c => (PMF.pi (Y c)).map (c, ·) := by
  simp only [common, mixed_of_lt h]

theorem bind_plant_left (hr : r.Injective) :
    (μ.bind fun c => (X c a).map (c, ·)).bind (plant r a X Y) = common r (r a) μ X Y := by
  simp only [common, plant, PMF.bind_bind, PMF.bind_map, Function.comp_def, ← PMF.map_bind, bind_planted_left hr]

theorem bind_plant_right (hr : r.Injective) :
    (μ.bind fun c => (Y c a).map (c, ·)).bind (plant r a X Y) = common r (r a + 1) μ X Y := by
  simp only [common, plant, PMF.bind_bind, PMF.bind_map, Function.comp_def, ← PMF.map_bind, bind_planted_right hr]

end QL.Cryptography.Ind
