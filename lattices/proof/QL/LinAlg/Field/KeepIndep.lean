/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Spans
public import QL.Comb.List.Grow
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import QL.Comb.List.Family

/-! # The members of a list whose vectors are not in the span of the vectors before them -/

public section

namespace QL

open Submodule

variable {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] {v : κ → V} {l : List κ} {a : κ}

open Classical in
theorem keepIndep_eq_keepNew : keepIndep K v l = keepNew (fun L j => v j ∈ span K (v '' {k | k ∈ L})) l := rfl

private theorem keepIndep_spec : LinearIndepOn K v {k | k ∈ keepIndep K v l} ∧ (keepIndep K v l).Nodup ∧
    span K (v '' {k | k ∈ keepIndep K v l}) = span K (v '' {k | k ∈ l}) := by
  classical
  refine keepNew_induction (P := fun u L => LinearIndepOn K v {k | k ∈ L} ∧ L.Nodup ∧
    span K (v '' {k | k ∈ L}) = span K (v '' {k | k ∈ u})) (by simp) (fun u x L _ h old => ⟨h.1, h.2.1, ?_⟩)
    fun u x L _ h new => ⟨List.setOfPred_mem_concat L x ▸ h.1.insert new, ?_, ?_⟩
  · rw [List.setOfPred_mem_concat, Set.image_insert_eq, span_insert, ← h.2.2, ← span_insert, span_insert_eq_span old]
  · exact List.concat_eq_append ▸ h.2.1.concat fun mem => new (subset_span ⟨x, mem, rfl⟩)
  · simp only [List.setOfPred_mem_concat, Set.image_insert_eq, span_insert, h.2.2]

open Classical in
theorem keepIndep_sublist : (keepIndep K v l).Sublist l := keepNew_sublist

open Classical in
theorem keepIndep_prefix {u : List κ} (h : u <+: l) : keepIndep K v u <+: keepIndep K v l := keepNew_prefix h

theorem linearIndepOn_keepIndep : LinearIndepOn K v {k | k ∈ keepIndep K v l} := keepIndep_spec.1

theorem nodup_keepIndep : (keepIndep K v l).Nodup := keepIndep_spec.2.1

theorem span_keepIndep : span K (v '' {k | k ∈ keepIndep K v l}) = span K (v '' {k | k ∈ l}) := keepIndep_spec.2.2

open Classical in
theorem keepIndep_concat : keepIndep K v (l ++ [a]) =
    if v a ∈ span K (v '' {k | k ∈ l}) then keepIndep K v l else keepIndep K v l ++ [a] := by
  rw [← span_keepIndep]
  exact keepNew_concat

theorem mem_keepIndep {u w : List κ} (nodup : (u ++ a :: w).Nodup) :
    a ∈ keepIndep K v (u ++ a :: w) ↔ v a ∉ span K (v '' {k | k ∈ u}) := by
  classical
  induction w using List.reverseRecOn with
  | nil =>
    have new : a ∉ keepIndep K v u := fun mem => by have := keepIndep_sublist.subset mem; grind
    rw [keepIndep_concat]
    split_ifs <;> simp [*]
  | append_singleton w x ih =>
    rw [← ih (by grind), ← List.cons_append, ← List.append_assoc, keepIndep_concat]
    split_ifs
    · rfl
    · grind

end QL
