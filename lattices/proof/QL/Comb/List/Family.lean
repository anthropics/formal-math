/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Set.List
public import Mathlib.Data.List.OfFn
public import QL.Tactic.Small
import QL.Comb.Fun

/-! # A list as a set and as a family

A list `l` of data and a map `f` give the set `f '' {x | x ∈ l}` and the family `f ∘ l.get`. -/

public section

namespace List

variable {α β V : Type*} (f : α → V) (l l' : List α)

/-! ## The set of the members -/

theorem setOfPred_mem_append : {x | x ∈ l ++ l'} = {x | x ∈ l} ∪ {x | x ∈ l'} := Set.ext fun _ => mem_append

theorem setOfPred_mem_concat (a : α) : {x | x ∈ l ++ [a]} = insert a {x | x ∈ l} := Set.ext (by simp [or_comm])

theorem setOfPred_mem_reverse : {x | x ∈ l.reverse} = {x | x ∈ l} := Set.ext fun _ => mem_reverse

theorem setOfPred_mem_map : {y | y ∈ l.map f} = f '' {x | x ∈ l} := Set.ext fun _ => mem_map

theorem setOfPred_mem_ofFn {r : ℕ} (c : Fin r → α) : {x | x ∈ ofFn c} = Set.range c := Set.ext fun _ => mem_ofFn

theorem setOfPred_mem_take (i : ℕ) : {x | x ∈ l.take i} = l.get '' {j | j.1 < i} :=
  Set.ext fun _ => mem_take_iff_getElem.trans
    ⟨fun ⟨j, hj, e⟩ => ⟨⟨j, (lt_min_iff.1 hj).2⟩, (lt_min_iff.1 hj).1, e⟩, fun ⟨j, hj, e⟩ => ⟨j, lt_min hj j.2, e⟩⟩

/-! ## The family of the members -/

theorem range_comp_get : Set.range (f ∘ l.get) = f '' {x | x ∈ l} := by rw [Set.range_comp, Set.range_list_get]

theorem comp_get_ofFn {r : ℕ} (c : Fin r → α) : f ∘ (ofFn c).get = (f ∘ c) ∘ Fin.cast length_ofFn :=
  funext fun i => congrArg f (get_ofFn c i)

theorem comp_get_map (g : β → α) (l : List β) : f ∘ (l.map g).get = (f ∘ g ∘ l.get) ∘ Fin.cast (length_map g) :=
  funext fun _ => congrArg f (getElem_map g)

theorem comp_get_take (i : ℕ) : f ∘ (l.take i).get = (f ∘ l.get) ∘ Fin.castLE (length_take_le' ..) :=
  funext fun _ => congrArg f getElem_take

theorem comp_get_concat (x : α) :
    f ∘ (l ++ [x]).get = (Fin.snoc (f ∘ l.get) (f x) : Fin (l.length + 1) → V) ∘ Fin.cast (by simp) := by
  funext j
  obtain ⟨i, rfl⟩ : ∃ i : Fin (l.length + 1), j = i.cast (by simp) := ⟨j.cast (by simp), rfl⟩
  induction i using Fin.lastCases <;> simp

theorem setOfPred_mem_take_ofFn {r : ℕ} (c : Fin r → α) (i : ℕ) : {x | x ∈ (ofFn c).take i} = c '' {j | j.1 < i} := by
  rw [setOfPred_mem_take, show (ofFn c).get = _ from comp_get_ofFn id c, Fin.image_comp_cast, Function.id_comp]

end List
