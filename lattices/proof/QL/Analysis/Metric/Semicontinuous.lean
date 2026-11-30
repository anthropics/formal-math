/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import QL.Tactic.Small

/-! # Series of semicontinuous functions -/

public section

open Filter Topology

/-- A series of nonnegative upper semicontinuous functions with a summable majorant is upper semicontinuous: up to a
small tail of the majorant it is a finite sum. -/
theorem upperSemicontinuousOn_tsum {α ι : Type*} [TopologicalSpace α] {s : Set α} {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i, UpperSemicontinuousOn (f i) s) (hg : Summable g) (nonneg : ∀ i, ∀ x ∈ s, 0 ≤ f i x)
    (le : ∀ i, ∀ x ∈ s, f i x ≤ g i) : UpperSemicontinuousOn (fun x => ∑' i, f i x) s := by
  classical
  have summable {x} (hx : x ∈ s) : Summable (f · x) := hg.of_nonneg_of_le (nonneg · x hx) (le · x hx)
  intro x hx y hy
  obtain ⟨t, small⟩ : ∃ t : Finset ι, ∑' i : {i // i ∉ t}, g i < y - ∑' i, f i x :=
    ((tendsto_tsum_compl_atTop_zero g).eventually (gt_mem_nhds (sub_pos.2 hy))).exists
  have part_lt : ∑ i ∈ t, f i x < y - ∑' i : {i // i ∉ t}, g i := by
    linarith [(summable hx).sum_le_tsum t fun i _ => nonneg i x hx]
  filter_upwards [upperSemicontinuousOn_sum (fun i _ => hf i) x hx _ part_lt, self_mem_nhdsWithin] with z near hz
  have tail_le : ∑' i : {i // i ∉ t}, f i z ≤ ∑' i : {i // i ∉ t}, g i :=
    ((summable hz).subtype _).tsum_le_tsum (fun i => le i z hz) (hg.subtype _)
  linarith [(summable hz).sum_add_tsum_subtype_compl t]
