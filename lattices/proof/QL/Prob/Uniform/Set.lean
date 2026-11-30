/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Uniform

/-! # The law `uniformOnSet`, which is defined for every set -/

public section

open Finset
open scoped ENNReal

namespace PMF

variable {α β ι σ τ : Type*} [Nonempty α] [Nonempty β] {s : Finset α} {t : Finset β}

theorem uniformOnSet_congr [Membership α σ] [Membership α τ] {S : σ} {T : τ} (h : ∀ a, a ∈ S ↔ a ∈ T) :
    uniformOnSet S = uniformOnSet T := by
  unfold uniformOnSet
  congr! <;> exact Set.ext h

theorem uniformOnSet_eq (h : s.Nonempty) : uniformOnSet s = uniformOfFinset s h := by
  rw [uniformOnSet, dite_eq_left ⟨s.finite_toSet, h⟩]
  congr
  ext
  simp

theorem uniformOnSet_of_forall [Fintype α] [Membership α σ] {S : σ} (h : ∀ a, a ∈ S) :
    uniformOnSet S = uniformOfFintype α :=
  (uniformOnSet_congr (by simp [h])).trans (uniformOnSet_eq univ_nonempty)

theorem uniformOnSet_apply [DecidableEq α] (h : s.Nonempty) (a : α) :
    uniformOnSet s a = if a ∈ s then (#s : ℝ≥0∞)⁻¹ else 0 := by
  rw [uniformOnSet_eq h, uniformOfFinset_apply]
  congr

theorem real_uniformOnSet [DecidableEq α] (h : s.Nonempty) (a : α) :
    (uniformOnSet s).real a = if a ∈ s then (#s : ℝ)⁻¹ else 0 := by
  rw [real, uniformOnSet_apply h]
  split <;> simp

theorem real_uniformOnSet_of_finite [Membership α σ] {S : σ} (fin : {a | a ∈ S}.Finite) (h : ∃ a, a ∈ S) (a : α) :
    (uniformOnSet S).real a = {a | a ∈ S}.indicator (fun _ => ({a | a ∈ S}.ncard : ℝ)⁻¹) a := by
  classical
  rw [uniformOnSet_congr (T := fin.toFinset) (by simp), real_uniformOnSet (fin.toFinset_nonempty.2 h),
    Set.ncard_eq_toFinset_card _ fin]
  simp [Set.indicator_apply]

theorem support_uniformOnSet (h : s.Nonempty) : (uniformOnSet s).support = s := by
  rw [uniformOnSet_eq h, support_uniformOfFinset]

theorem mem_support_uniformOnSet (h : s.Nonempty) {a : α} : a ∈ (uniformOnSet s).support ↔ a ∈ s := by
  rw [support_uniformOnSet h, mem_coe]

theorem ex_uniformOnSet (h : s.Nonempty) (f : α → ℝ) : (uniformOnSet s).expectation f = (∑ a ∈ s, f a) / #s := by
  rw [uniformOnSet_eq h, ex_uniformOfFinset, expect_eq_sum_div_card]

theorem pr_uniformOnSet (h : s.Nonempty) (A : Set α) [DecidablePred (· ∈ A)] :
    (uniformOnSet s).prob A = #(s.filter (· ∈ A)) / #s := by
  rw [← sum_boole, ← ex_uniformOnSet h, ex_boole, Set.ofPred_mem_eq]

theorem map_uniformOnSet_of_finite [Membership α σ] [Membership β τ] {S : σ} {T : τ} (fin : {a | a ∈ S}.Finite)
    (h : ∃ a, a ∈ S) {f : α → β} (hf : Set.BijOn f {a | a ∈ S} {b | b ∈ T}) :
    (uniformOnSet S).map f = uniformOnSet T := by
  rw [uniformOnSet, uniformOnSet, dite_eq_left ⟨fin, h⟩, dite_eq_left ⟨hf.image_eq ▸ fin.image f, hf.mapsTo.nonempty h⟩]
  exact map_uniformOfFinset_of_bijOn _ _ (by simpa)

theorem map_uniformOnSet_of_bijOn (hs : s.Nonempty) {f : α → β} (hf : Set.BijOn f s t) :
    (uniformOnSet s).map f = uniformOnSet t :=
  map_uniformOnSet_of_finite s.finite_toSet hs hf

theorem map_uniform_of_injective [Fintype α] {f : α → β} (hf : f.Injective) :
    (uniformOfFintype α).map f = uniformOnSet (Set.range f) := by
  rw [← uniformOnSet_of_forall Set.mem_univ, ← Set.image_univ]
  exact map_uniformOnSet_of_finite (S := Set.univ) Set.finite_univ Set.univ_nonempty hf.injOn.bijOn_image

theorem uniformOnSet_eq_map [Membership α σ] (S : σ) [Fintype {a // a ∈ S}] [Nonempty {a // a ∈ S}] :
    uniformOnSet S = (uniformOfFintype {a // a ∈ S}).map (↑) :=
  ((map_uniform_of_injective Subtype.val_injective).trans (uniformOnSet_congr (by simp))).symm

theorem pi_uniformOnSet [Fintype ι] [DecidableEq ι] {s : ι → Finset α} (h : ∀ i, (s i).Nonempty) :
    (pi fun i => uniformOnSet (s i)) = uniformOnSet (Fintype.piFinset s) := by
  simp only [uniformOnSet_eq (h _), uniformOnSet_eq (Fintype.piFinset_nonempty.2 h), pi_uniformOfFinset h]

/-- A uniform `a ∈ s` and a uniform `b` among the `N` partners of `a` form a uniform pair. -/
theorem bind_uniformOnSet [DecidableEq α] [DecidableEq β] (hs : s.Nonempty) (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] {N : ℕ} (hN : 0 < N) (h : ∀ a ∈ s, #(t.filter (r a)) = N) :
    ((uniformOnSet s).bind fun a => (uniformOnSet (t.filter (r a))).map (a, ·)) =
      uniformOnSet ((s ×ˢ t).filter fun p => r p.1 p.2) := by
  have card : #((s ×ˢ t).filter fun p => r p.1 p.2) = #s * N := by
    rw [card_filter, sum_product, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun a ha => (card_filter ..).symm.trans (h a ha)
  have ne : ((s ×ˢ t).filter fun p => r p.1 p.2).Nonempty := card_pos.1 (card ▸ Nat.mul_pos hs.card_pos hN)
  ext ⟨a, b⟩
  rw [bind_map_prod_apply, uniformOnSet_apply hs, uniformOnSet_apply ne, card]
  by_cases ha : a ∈ s
  · rw [uniformOnSet_apply (card_pos.1 (h a ha ▸ hN)), h a ha, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
    simp [ha]
  · simp [ha]

end PMF
