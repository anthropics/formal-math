/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.Enum
import QL.Comb.List.Basic

/-! # The list of the functions with a property, built index by index -/

public section

namespace QL

open Classical List Function

variable {ι : Type} {κ : ι → Type} [∀ j, Enumeration (κ j)] (P : (∀ j, κ j) → Prop)

/-- All changes at `j` that have the property `P`. -/
@[expose] noncomputable def piStep (S : List (∀ j, κ j)) (j : ι) : List (∀ j, κ j) :=
  (S.flatMap fun g => (Enumeration.list : List (κ j)).map (update g j)).filter P

/-- All changes of `g` at the indices in `l`. -/
@[expose] noncomputable def piChanges (l : List ι) (g : ∀ j, κ j) : List (∀ j, κ j) :=
  (l.pi fun _ => Enumeration.list).map fun f j => if h : j ∈ l then f j h else g j

private theorem piChanges_cons {a : ι} {l : List ι} (ha : a ∉ l) (g : ∀ j, κ j) :
    piChanges (a :: l) g = ((Enumeration.list : List (κ a)).map (update g a)).flatMap (piChanges l) := by
  simp only [piChanges, pi_cons, map_flatMap, flatMap_map, map_map]
  refine flatMap_congr fun b _ => map_congr_left fun f _ => funext fun j => ?_
  obtain rfl | ne := eq_or_ne j a
  · simp [ha, Pi.cons_def]
  · simp [ne, Pi.cons_def]

/-- Members without the property `P` may be dropped first if none of their changes has it. -/
private theorem filter_flatMap_filter {δ : Type} {P : δ → Prop} {S : List δ} {t : δ → List δ}
    (h : ∀ g ∈ S, ∀ f ∈ t g, P f → P g) : ((S.filter P).flatMap t).filter P = (S.flatMap t).filter P := by
  induction S with
  | nil => rfl
  | cons g S ih =>
    rw [flatMap_cons, filter_append, ← ih fun g hg => h g (mem_cons_of_mem _ hg)]
    by_cases hg : P g
    · simp [hg]
    · have none_left : (t g).filter P = [] := by simpa using fun f hf hP => hg (h g mem_cons_self f hf hP)
      simp [hg, none_left]

/-- Index by index one finds all changes with `P`, if `P` passes to the initial pieces. -/
theorem foldl_piStep {l : List ι} (hl : l.Nodup) {S : List (∀ j, κ j)}
    (h : ∀ f, P f → ∀ g ∈ S, (∀ j ∉ l, f j = g j) → ∀ u, u <+: l → P fun j => if j ∈ u then f j else g j) :
    l.foldl (piStep P) (S.filter P) = (S.flatMap (piChanges l)).filter P := by
  induction l generalizing S with
  | nil => simp [show piChanges [] = fun g : ∀ j, κ j => [g] from rfl]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := nodup_cons.1 hl
    rw [foldl_cons, piStep, ih hl]
    · rw [flatMap_assoc, ← funext (piChanges_cons ha)]
      refine filter_flatMap_filter fun g hg f hf hP => ?_
      obtain ⟨f, -, rfl⟩ := mem_map.1 hf
      simpa using h _ hP g hg (fun j hj => dite_eq_right hj) [] nil_prefix
    · simp only [mem_flatMap, mem_map]
      rintro f hf _ ⟨g, hg, b, -, rfl⟩ agree u hu
      have agree_g j (hj : j ∉ a :: l) : f j = g j := by
        rw [mem_cons, not_or] at hj
        rw [agree j hj.2, update_of_ne hj.1]
      convert h f hf g (mem_of_mem_filter hg) agree_g (a :: u) (by simpa) using 2 with j
      obtain rfl | ne := eq_or_ne j a
      · simp [agree j ha]
      · simp [ne]

theorem nodup_piStep {S : List (∀ j, κ j)} {j : ι} {a : κ j} (h : S.Nodup) (e : ∀ g ∈ S, g j = a) :
    (piStep P S j).Nodup :=
  (nodup_flatMap_of_key (update · j a) h (fun g _ => Enumeration.nodup.map (update_injective g j)) fun g hg =>
    forall_mem_map.2 fun _ _ => by simp [← e g hg]).filter _

end QL
