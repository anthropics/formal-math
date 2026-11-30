/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.MapM
import QL.Comb.List.Blocks

/-! # Lists of independent samples -/

public section

namespace PMF

variable {α β : Type} (μ : PMF α) {m n : ℕ} {l : List α}

theorem mapM_const (l : List β) : (l.mapM fun _ => μ) = μ.samples l.length := mapM_eq_pi ..

theorem samples_eq_mapM (n : ℕ) : μ.samples n = (List.replicate n ()).mapM fun _ => μ := by simp [mapM_const]

@[pmf] theorem samples_zero : μ.samples 0 = pure [] := μ.samples_eq_mapM 0

@[pmf] theorem samples_succ (n : ℕ) : μ.samples (n + 1) = μ.bind fun a => (μ.samples n).map (a :: ·) := by
  simp only [samples_eq_mapM, List.replicate_succ, mapM_cons]

theorem samples_add (m n : ℕ) : μ.samples (m + n) = (μ.samples m).bind fun u => (μ.samples n).map (u ++ ·) := by
  simp only [samples_eq_mapM, List.replicate_add, mapM_append]

theorem map_samples (f : α → β) (n : ℕ) : (μ.samples n).map (List.map f) = (μ.map f).samples n := by
  simp only [samples_eq_mapM, map_mapM]

theorem mem_support_samples {μ : PMF α} : l ∈ (μ.samples n).support ↔ l.length = n ∧ ∀ a ∈ l, a ∈ μ.support := by
  induction n generalizing l <;> cases l <;> simp [pmf, *, -mem_support_iff, and_left_comm]

theorem length_of_mem_support_samples {μ : PMF α} {m l} (h : l ∈ (μ.samples m).support) : l.length = m :=
  (mem_support_samples.1 h).1

theorem samples_map_headD (N : ℕ) (a : α) : (μ.samples (N + 1)).map (·.headD a) = μ := by simp [pmf]

end PMF
