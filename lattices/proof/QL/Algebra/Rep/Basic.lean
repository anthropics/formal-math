/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Maschke
public import QL.Tactic.Small

/-! # Representations of groups: invariant subspaces, the theorems of Schur and Burnside -/

public section

namespace QL

open Module Representation

variable {H k V : Type*} [Group H] [Field k] [AddCommGroup V] [Module k V]

/-- Irreducibility in terms of invariant subspaces. -/
theorem isIrreducible_iff {H : Type*} [Monoid H] (ρ : Representation k H V) :
    ρ.IsIrreducible ↔ Nontrivial V ∧
      ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    refine ⟨?_, fun W hW => ?_⟩
    · rw [← Submodule.nontrivial_iff k]
      exact Subrepresentation.toSubmodule_injective (ρ := ρ).nontrivial
    · exact (eq_bot_or_eq_top (⟨W, hW⟩ : Subrepresentation ρ)).imp
        (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
  · rintro ⟨_, h⟩
    have : Nontrivial (Subrepresentation ρ) :=
      ⟨⊥, ⊤, fun e => bot_ne_top (congrArg Subrepresentation.toSubmodule e)⟩
    exact ⟨fun W => (h W.1 W.2).imp (fun e => Subrepresentation.ext e)
      fun e => Subrepresentation.ext e⟩

/-- Schur's lemma. -/
theorem exists_eq_smul_one {H : Type*} [Monoid H] [IsAlgClosed k] [FiniteDimensional k V] (ρ : Representation k H V)
    [ρ.IsIrreducible] (T : End k V) (hT : ∀ g, T * ρ g = ρ g * T) : ∃ c : k, T = c • 1 := by
  obtain ⟨c, hc⟩ := (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ)).2 ⟨T, hT⟩
  exact ⟨c, (congrArg IntertwiningMap.toLinearMap hc).symm⟩

theorem asAlgebraHom_mem_span {H : Type*} [Monoid H] (ρ : Representation k H V) (a : MonoidAlgebra k H) :
    ρ.asAlgebraHom a ∈ Submodule.span k (Set.range ρ) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => exact Submodule.subset_span ⟨g, (ρ.asAlgebraHom_of g).symm⟩
  | add a b ha hb => exact map_add ρ.asAlgebraHom a b ▸ add_mem ha hb
  | smul c a ha => exact map_smul ρ.asAlgebraHom c a ▸ Submodule.smul_mem _ c ha

/-- Burnside's theorem. -/
theorem mem_span_range {H : Type*} [Monoid H] [IsAlgClosed k] [FiniteDimensional k V] (ρ : Representation k H V)
    [ρ.IsIrreducible] (T : End k V) : T ∈ Submodule.span k (Set.range ρ) := by
  classical
  let f : End (End (MonoidAlgebra k H) ρ.asModule) ρ.asModule :=
    { (T : ρ.asModule →ₗ[k] ρ.asModule) with
      map_smul' e v := by
        obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 e
        exact T.map_smul c v }
  obtain ⟨a, ha⟩ := jacobson_density f (Finset.univ.image (finBasis k ρ.asModule))
  rw [show T = ρ.asAlgebraHom a from (finBasis k ρ.asModule).ext fun i => ha _ (by simp)]
  exact asAlgebraHom_mem_span ρ a

end QL
