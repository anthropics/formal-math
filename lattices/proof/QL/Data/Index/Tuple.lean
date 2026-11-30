/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Fun

/-! # Polynomial time: tuples -/

public section

namespace QL

namespace Poly

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {n m : Γ.ι → ℕ}
  {f : ∀ i, Fin (n i) → α i} {g : ∀ i, Fin (n i + 1) → α i} {a : ∀ i, α i}

/-- A function from the list of its values, if their number is known. -/
theorem of_ofFn' (hn : PolyU Γ n) (hf : Poly Γ fun i => List.ofFn (f i)) : Poly Γ f :=
  pairs.1 <| ((PolyEnum.fin hn).list_zip hf).congr fun _ => by
    simp [List.ofFn_eq_map, List.zip_eq_zipWith, Enumeration.list, List.zipWith_map_right]

theorem of_ofFn (hf : Poly Γ fun i => List.ofFn (f i)) : Poly Γ f := of_ofFn' (hf.un_length.congr fun _ => by simp) hf

@[poly]
theorem fin_cons (ha : Poly Γ a) (hf : Poly Γ f) : Poly Γ fun i => (Fin.cons (a i) (f i) : Fin (n i + 1) → α i) := by
  have bound : PBd Γ fun i => 3 * leafCount (f i) + leafCount (a i) := by poly
  refine (of_ofFn ((ha.cons hf.ofFn_fun).congr fun _ => by simp)).resize (bound.of_le fun i => ?_)
  exact leafCount_fin_succ_le (f i) (by simp [QL.leafCount, add_comm])

@[poly] theorem vecCons (ha : Poly Γ a) (hf : Poly Γ f) : Poly Γ fun i => Matrix.vecCons (a i) (f i) := fin_cons ha hf

@[poly] theorem vecEmpty : Poly Γ fun i => (Matrix.vecEmpty : Fin 0 → α i) := nil (α := α)

@[poly]
theorem fin_snoc (hf : Poly Γ f) (ha : Poly Γ a) : Poly Γ fun i => (Fin.snoc (f i) (a i) : Fin (n i + 1) → α i) := by
  have bound : PBd Γ fun i => 3 * leafCount (f i) + leafCount (a i) := by poly
  have values i : List.ofFn (Fin.snoc (f i) (a i) : Fin (n i + 1) → α i) = (List.ofFn (f i)).concat (a i) := by
    rw [List.ofFn_succ']
    simp
  refine (of_ofFn ((hf.ofFn_fun.list_concat ha).congr fun i => (values i).symm)).resize (bound.of_le fun i => ?_)
  refine leafCount_fin_succ_le (f i) ?_
  rw [values]
  simp [leafCount_list]

@[poly] theorem fin_tail (hg : Poly Γ g) : Poly Γ fun i => Fin.tail (α := fun _ => α i) (g i) := by
  have values i : (List.ofFn (g i)).tail = List.ofFn (Fin.tail (α := fun _ => α i) (g i)) := by
    rw [List.ofFn_succ]
    rfl
  exact (of_ofFn (hg.ofFn_fun.list_tail.congr values)).resize
    (hg.leafCount.of_le fun i => leafCount_fin_pred_le (g i) (values i ▸ List.tail_sublist _))

@[poly] theorem fin_init (hg : Poly Γ g) : Poly Γ fun i => Fin.init (α := fun _ => α i) (g i) := by
  have values i : (List.ofFn (g i)).dropLast = List.ofFn (Fin.init (α := fun _ => α i) (g i)) := by
    rw [List.ofFn_succ', List.concat_eq_append, List.dropLast_concat]
    rfl
  exact (of_ofFn (hg.ofFn_fun.list_dropLast.congr values)).resize
    (hg.leafCount.of_le fun i => leafCount_fin_pred_le (g i) (values i ▸ List.dropLast_sublist _))

@[poly] theorem fin_append {g : ∀ i, Fin (m i) → α i} (hf : Poly Γ f) (hg : Poly Γ g) :
    Poly Γ fun i => Fin.append (f i) (g i) :=
  (of_ofFn ((hf.ofFn_fun.list_append hg.ofFn_fun).congr fun _ => (List.ofFn_fin_append ..).symm)).resize
    (((PBd.const 7).mul (hf.leafCount.add hg.leafCount)).of_le fun _ => leafCount_fin_append_le ..)

/-- A list as a function on its positions. -/
@[poly] theorem list_get {l : ∀ i, List (α i)} (hl : Poly Γ l) : Poly Γ fun i => (l i).get :=
  of_ofFn <| hl.congr fun _ => (List.ofFn_get _).symm

end Poly

end QL
