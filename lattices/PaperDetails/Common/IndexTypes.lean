/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.List.Pi
public import Mathlib.Data.List.Sublists

/-! The order in which functions and subsets are written. -/

public section

namespace QL

open Classical in
/-- The functions with values in index types, in the order of `List.pi`. -/
noncomputable instance instEnumerationForall {ι : Type} {κ : ι → Type} [Enumeration ι] [∀ j, Enumeration (κ j)] :
    Enumeration (∀ j, κ j) where
  list := (List.pi Enumeration.list fun _ => Enumeration.list).map fun f j => f j (Enumeration.complete j)
  nodup := by
    refine .map (fun f g h => funext₂ fun j _ => congrFun h j) ?_
    rw [← Multiset.coe_nodup, ← Multiset.pi_coe]
    exact .pi Enumeration.nodup fun _ _ => Enumeration.nodup
  complete f := List.mem_map.2 ⟨fun j _ => f j, (List.mem_pi ..).2 (by simp), rfl⟩

open Classical in
/-- The sets of indices, in the order of `List.sublists'`; those with `c` elements (`Set.powersetCard`) are a
subtype. -/
noncomputable instance instEnumerationFinset {ι : Type} [Enumeration ι] : Enumeration (Finset ι) where
  list := (Enumeration.list : List ι).sublists'.map List.toFinset
  nodup := (List.nodup_sublists'.2 Enumeration.nodup).map_on fun u hu v hv h => by
    rw [List.mem_sublists'] at hu hv
    exact (List.Nodup.perm_iff_eq_of_sublist Enumeration.nodup hu hv).1
      (List.perm_of_nodup_nodup_toFinset_eq (Enumeration.nodup.sublist hu) (Enumeration.nodup.sublist hv) h)
  complete s := List.mem_map.2 ⟨Enumeration.list.filter (· ∈ s), List.mem_sublists'.2 List.filter_sublist, by ext; simp⟩

end QL
