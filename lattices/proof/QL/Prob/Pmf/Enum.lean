/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Samples
public import QL.Comb.Enum

/-! # Independent samples along an enumeration -/

public section

open QL

namespace PMF

variable {ι β : Type} [Fintype ι] [Enumeration ι]

theorem mapM_eq_map_pi (κ : ι → PMF β) :
    ((Enumeration.list : List ι).mapM κ : PMF (List β)) = (pi κ).map fun x => Enumeration.list.map x := by
  have e : (Enumeration.list : List ι) = List.ofFn (Enumeration.equiv ι) := (List.ofFn_get _).symm
  have reindex : (pi fun k => κ (Enumeration.equiv ι k)) = _ :=
    (map_pi_injective κ (Enumeration.equiv ι).injective).symm
  rw [e, mapM_ofFn, reindex, map_comp]
  exact congrArg₂ PMF.map (funext fun x => by simp [List.map_ofFn, Function.comp_def]) rfl

/-- The same for a function of index and sample. -/
theorem mapM_enum {α : ι → Type} (μ : ∀ j, PMF (α j)) (φ : ∀ j, α j → β) :
    (Enumeration.list.mapM fun j => (μ j).map (φ j)) =
      (pi μ).map fun x => Enumeration.list.map fun j => φ j (x j) := by
  rw [mapM_eq_map_pi, ← map_pi, map_comp]
  rfl

end PMF
