/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Pi

/-! # Independent samples, some of which are fixed, drawn first, or drawn anew -/

public section

namespace PMF

open Function

variable {α β ι : Type*} [Fintype ι] (μ : ι → PMF α)

theorem map_pi_ite (D : ι → Prop) [DecidablePred D] (a : ι → α) :
    ((pi μ).map fun b i => if D i then a i else b i) = pi fun i => if D i then pure (a i) else μ i := by
  rw [map_pi μ fun i b => if D i then a i else b]
  congr with i : 1
  split_ifs <;> simp only [pmf]

/-- Only the sample of index `i` depends on what is drawn first. -/
theorem bind_pi_single (ν : PMF β) {f : β → ι → PMF α} {g : ι → PMF α} (i : ι)
    (h : ∀ b j, j ≠ i → f b j = g j) (hi : (ν.bind fun b => f b i) = g i) : (ν.bind fun b => pi (f b)) = pi g := by
  classical
  ext x
  have others (b) : ∏ j ∈ Finset.univ.erase i, f b j (x j) = ∏ j ∈ Finset.univ.erase i, g j (x j) :=
    Finset.prod_congr rfl fun j hj => by rw [h b j (Finset.ne_of_mem_erase hj)]
  simp only [bind_apply, pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), others, ← hi, ← mul_assoc,
    ENNReal.tsum_mul_right]

variable [DecidableEq ι] (r : ι)

/-- One of independent samples is drawn first. -/
theorem bind_pi_update (ν : PMF α) : (ν.bind fun v => pi (update μ r (pure v))) = pi (update μ r ν) :=
  bind_pi_single ν r (by simp +contextual) (by simp)

theorem pi_update_pure (v : α) : pi (update μ r (pure v)) = (pi μ).map (update · r v) := by
  simpa only [← update_apply] using (map_pi_ite μ (· = r) fun _ => v).symm

theorem pi_update (ν : PMF α) : pi (update μ r ν) = ν.bind fun v => (pi μ).map (update · r v) := by
  simp only [← bind_pi_update μ r ν, pi_update_pure]

theorem pi_update_eq_bind_map (ν : PMF α) : pi (update μ r ν) = (pi μ).bind fun x => ν.map (update x r) :=
  (pi_update ..).trans (bind_map_comm ..)

theorem pi_eq_bind_pure : pi μ = (μ r).bind fun v => pi (update μ r (pure v)) := by
  rw [bind_pi_update, update_eq_self]

theorem pi_eq_bind_update : pi μ = (μ r).bind fun v => (pi μ).map (update · r v) := by
  rw [← pi_update, update_eq_self]

theorem pi_eq_bind_map_update : pi μ = (pi μ).bind fun x => (μ r).map (update x r) := by
  rw [← pi_update_eq_bind_map, update_eq_self]

end PMF
