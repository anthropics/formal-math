/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.HBD17.Basic
public import QL.Data.Sets.Closure
public import QL.Run.Texts.Course
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.Algebra.Order.Star.Real
public import QLStatement.Cited.Text.Groups.HBD17Split

/-! # Coherent configurations (Sections 2.3 to 2.5 of [HBD17]) and the Design Lemma -/

public noncomputable section

namespace QL.Bab16

open Finset Equiv
open scoped Pointwise Sets

variable {U : Type} {k l : ℕ} {V : Finset U}

section
variable {t a : Fin k → U} {u v z : U}

theorem mem_tuples : t ∈ tuples V k ↔ ∀ i, t i ∈ V := Fintype.mem_piFinset

theorem card_tuples : #(tuples V k) = #V ^ k := by simp [tuples]

private theorem comp_mem_tuples (ht : t ∈ tuples V k) (τ : Fin l → Fin k) : t ∘ τ ∈ tuples V l :=
  mem_tuples.2 fun _ => mem_tuples.1 ht _

private theorem update_mem_tuples (ht : t ∈ tuples V k) (i : Fin k) (hz : z ∈ V) : Function.update t i z ∈ tuples V k :=
  mem_tuples.2 ((Function.forall_update_iff t fun _ u => u ∈ V).2 ⟨hz, fun _ _ => mem_tuples.1 ht _⟩)

private theorem pair_mem_tuples (hu : u ∈ V) (hv : v ∈ V) : ![u, v] ∈ tuples V 2 := by simp [mem_tuples, hu, hv]

@[canonical] theorem tuples_smul [DecidableEq U] {H : Type} [Group H] [MulAction H U] (g : H) :
    tuples (g • V) k = g • tuples V k := by
  ext
  simp [tuples, ← inv_smul_mem_iff]

private theorem pad_mem_tuples (ha : a ∈ tuples V k) (l : ℕ) (hu : u ∈ V) (hv : v ∈ V) : pad a l u v ∈ tuples V k := by
  refine mem_tuples.2 fun i => ?_
  unfold pad
  split_ifs
  exacts [mem_tuples.1 ha i, hu, hv]

private theorem pad_comp_pad {s : Fin k → U} (head : ∀ i : Fin k, i < l → s i = a i) (i j : Fin k) :
    s ∘ pad id l i j = pad a l (s i) (s j) := by
  funext m
  simp only [pad, Function.comp]
  split_ifs with hm
  exacts [head m hm, rfl, rfl]

/-- A tuple that begins with the members of `S`. -/
theorem exists_head {S : Finset U} (hS : S ⊆ V) (card : #S ≤ k) (hu : u ∈ V) :
    ∃ a ∈ tuples V k, (∀ i : Fin k, i < #S → a i ∈ S) ∧ ∀ s ∈ S, ∃ i : Fin k, i < #S ∧ a i = s := by
  let a : Fin k → U := fun i => if hi : i < #S then S.equivFin.symm ⟨i, hi⟩ else u
  have head (i : Fin k) (hi : i < #S) : a i ∈ S := by simp [a, hi]
  refine ⟨a, mem_tuples.2 fun i => ?_, head, fun s hs => ⟨(S.equivFin ⟨s, hs⟩).castLE card, ?_, ?_⟩⟩
  · by_cases hi : i < #S
    · exact hS (head i hi)
    · simpa [a, hi] using hu
  all_goals simp [a]

/-- A change of one entry of `s ∘ τ` comes from a change of one entry of `s`. -/
private theorem exists_update_comp (τ : Fin k → Fin k) (j : Fin k) : ∃ (i : Fin k) (τ' : Fin k → Fin k),
    ∀ (s : Fin k → U) (z : U), Function.update (s ∘ τ) j z = Function.update s i z ∘ τ' := by
  by_cases inj : τ.Injective
  · exact ⟨τ j, τ, fun s z => (Function.update_comp_eq_of_injective s inj j z).symm⟩
  · obtain ⟨i, missed⟩ := not_forall.1 (mt Finite.injective_iff_surjective.2 inj)
    refine ⟨i, Function.update τ j i, fun s z => funext fun m => ?_⟩
    by_cases hm : m = j
    · simp [hm]
    · simp [hm, Function.update_of_ne fun e : τ m = i => missed ⟨m, e⟩]

end

/-! ## Configurations -/

private theorem exists_factor {α : Type} {S : Finset α} {c c' : α → ℕ}
    (h : ∀ s ∈ S, ∀ t ∈ S, c s = c t → c' s = c' t) : ∃ η : ℕ → ℕ, ∀ s ∈ S, c' s = η (c s) := by
  have through : Function.FactorsThrough (fun s : S => c' s) fun s : S => c s := fun s t => h _ s.2 _ t.2
  obtain ⟨η, hη⟩ := (Function.factorsThrough_iff _).1 through
  exact ⟨η, fun s hs => congrFun hη ⟨s, hs⟩⟩

/-- A `k`-ary configuration on `V` (Definition 2.5). -/
structure Config (V : Finset U) (c : (Fin k → U) → ℕ) : Prop where
  pattern : ∀ s ∈ tuples V k, ∀ t ∈ tuples V k, c s = c t → ∀ i j, s i = s j ↔ t i = t j
  comp : ∀ s ∈ tuples V k, ∀ t ∈ tuples V k, c s = c t → ∀ τ : Fin k → Fin k, c (s ∘ τ) = c (t ∘ τ)

/-- A `k`-ary coherent configuration on `V` (Definition 2.8). -/
structure Coherent (V : Finset U) (c : (Fin k → U) → ℕ) : Prop extends Config V c where
  around_eq : ∀ s ∈ tuples V k, ∀ t ∈ tuples V k, c s = c t → around V c s = around V c t

private theorem Config.exists_factor {c : (Fin k → U) → ℕ} (h : Config V c) (τ : Fin k → Fin k) :
    ∃ η : ℕ → ℕ, ∀ s ∈ tuples V k, c (s ∘ τ) = η (c s) :=
  Bab16.exists_factor fun s hs t ht e => h.comp s hs t ht e τ

/-- What is read off the colors of the tuples `x_j(z)` is counted by `around`. -/
private theorem map_eq_of_around_eq {β : Type} {c : (Fin k → U) → ℕ} {s t : Fin k → U}
    (e : around V c s = around V c t) (η : (Fin k → ℕ) → β) {φ ψ : U → β}
    (hφ : ∀ z ∈ V, φ z = η fun j => c (Function.update s j z))
    (hψ : ∀ z ∈ V, ψ z = η fun j => c (Function.update t j z)) : V.1.map φ = V.1.map ψ :=
  calc V.1.map φ = (around V c s).map η := by rw [around, Multiset.map_map, Multiset.map_congr rfl hφ]; rfl
    _ = (around V c t).map η := by rw [e]
    _ = V.1.map ψ := by rw [around, Multiset.map_map, Multiset.map_congr rfl hψ]; rfl

/-- A classical coherent configuration on `V`. -/
structure IsCC (V : Finset U) (c : U → U → ℕ) : Prop where
  diag : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, c u v = c w w → u = v
  swap : ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, c u v = c u' v' → c v u = c v' u'
  left : ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, c u v = c u' v' → c u u = c u' u'
  paths : ∀ u ∈ V, ∀ v ∈ V, ∀ u' ∈ V, ∀ v' ∈ V, c u v = c u' v' →
    (V.1.map fun z => (c u z, c z v)) = V.1.map fun z => (c u' z, c z v')

/-- The color class of the vertex `w`. -/
@[expose] def colorClass (V : Finset U) (c : U → U → ℕ) (w : U) : Finset U := V.filter fun v => c v v = c w w

section
variable {c : U → U → ℕ} {u v w : U}

theorem mem_colorClass : v ∈ colorClass V c w ↔ v ∈ V ∧ c v v = c w w := mem_filter

theorem colorClass_subset : colorClass V c w ⊆ V := filter_subset ..

theorem colorClass_hom : ∀ u ∈ colorClass V c w, ∀ v ∈ colorClass V c w, c u u = c v v := fun _ hu _ hv =>
  (mem_colorClass.1 hu).2.trans (mem_colorClass.1 hv).2.symm

theorem mem_colorClass_of_eq (hu : u ∈ V) (hv : v ∈ colorClass V c w) (e : c u u = c v v) : u ∈ colorClass V c w :=
  mem_colorClass.2 ⟨hu, e.trans (mem_colorClass.1 hv).2⟩

/-- Two classes with more points than `V` are one class. -/
theorem colorClass_eq (big : #V < #(colorClass V c v) + #(colorClass V c w)) : colorClass V c v = colorClass V c w := by
  classical
  obtain ⟨z, hz⟩ := inter_nonempty_of_card_lt_card_add_card colorClass_subset colorClass_subset big
  simp only [colorClass, ← (mem_filter.1 (mem_inter.1 hz).1).2, ← (mem_filter.1 (mem_inter.1 hz).2).2]

/-- Sums of intersection numbers. -/
theorem IsCC.card_colors (h : IsCC V c) {u' v' : U} (hu : u ∈ V) (hv : v ∈ V) (hu' : u' ∈ V) (hv' : v' ∈ V)
    (e : c u v = c u' v') (P : ℕ × ℕ → Prop) [DecidablePred P] :
    #(V.filter fun z => P (c u z, c z v)) = #(V.filter fun z => P (c u' z, c z v')) := by
  simpa [Multiset.countP_map, Finset.card, filter_val] using
    congrArg (Multiset.countP P) (h.paths u hu v hv u' hu' v' hv' e)

theorem IsCC.count (h : IsCC V c) (u : U) (hu : u ∈ V) (v : U) (hv : v ∈ V) (u' : U) (hu' : u' ∈ V) (v' : U)
    (hv' : v' ∈ V) (e : c u v = c u' v') (i j : ℕ) :
    #(V.filter fun z => c u z = i ∧ c z v = j) = #(V.filter fun z => c u' z = i ∧ c z v' = j) :=
  h.card_colors hu hv hu' hv' e fun p => p.1 = i ∧ p.2 = j

/-- Exercise 2.12. -/
theorem IsCC.colorClass (h : IsCC V c) (w : U) : IsCC (colorClass V c w) c where
  diag u hu v hv x hx := h.diag u (colorClass_subset hu) v (colorClass_subset hv) x (colorClass_subset hx)
  swap u hu v hv u' hu' v' hv' :=
    h.swap u (colorClass_subset hu) v (colorClass_subset hv) u' (colorClass_subset hu') v' (colorClass_subset hv')
  left u hu _ _ u' hu' _ _ _ := colorClass_hom u hu u' hu'
  paths u hu v hv u' hu' v' hv' e := by
    have source : ∀ p ∈ V ×ˢ V, ∀ q ∈ V ×ˢ V, c p.1 p.2 = c q.1 q.2 → c p.1 p.1 = c q.1 q.1 := by
      simp only [mem_product]
      exact fun p hp q hq => h.left _ hp.1 _ hp.2 _ hq.1 _ hq.2
    obtain ⟨η, hη⟩ := exists_factor source
    have inside (u v : U) (hv : v ∈ V) : ((Bab16.colorClass V c w).1.map fun z => (c u z, c z v)) =
        (V.1.map fun z => (c u z, c z v)).filter fun p => η p.2 = c w w := by
      rw [Multiset.filter_map, Bab16.colorClass, filter_val]
      refine congrArg _ (Multiset.filter_congr fun z hz => ?_)
      rw [hη (z, v) (mk_mem_product hz hv)]
      rfl
    rw [inside u v (colorClass_subset hv), inside u' v' (colorClass_subset hv'),
      h.paths u (colorClass_subset hu) v (colorClass_subset hv) u' (colorClass_subset hu') v' (colorClass_subset hv') e]

end

theorem slice_smul {H : Type} [Group H] [MulAction H U] {c c' : (Fin k → U) → ℕ} (g : H) (h : ∀ t, c' (g • t) = c t)
    (a : Fin k → U) (l : ℕ) (u v : U) : slice c' (g • a) l (g • u) (g • v) = slice c a l u v := by
  rw [slice, slice, ← h]
  congr 1
  ext i
  simp [pad, apply_ite (g • ·)]

/-- Exercises 2.11 and 2.13. -/
theorem Coherent.isCC_slice {c : (Fin k → U) → ℕ} {a : Fin k → U} (h : Coherent V c) (ha : a ∈ tuples V k)
    (hl : l + 1 < k) : IsCC V (slice c a l) := by
  let first : Fin k := ⟨l, by omega⟩
  let second : Fin k := ⟨l + 1, hl⟩
  have at_first (u v : U) : pad a l u v first = u := by simp [pad, first]
  have at_second (u v : U) : pad a l u v second = v := by simp [pad, second]
  have pick (u v : U) (i j : Fin k) : pad a l u v ∘ pad id l i j = pad a l (pad a l u v i) (pad a l u v j) :=
    pad_comp_pad (fun m hm => ite_eq_left hm) i j
  constructor
  · intro u hu v hv w hw e
    simpa only [at_first, at_second, iff_true] using
      h.pattern _ (pad_mem_tuples ha l hu hv) _ (pad_mem_tuples ha l hw hw) e first second
  · intro u hu v hv u' hu' v' hv' e
    simpa only [pick, at_first, at_second] using!
      h.comp _ (pad_mem_tuples ha l hu hv) _ (pad_mem_tuples ha l hu' hv') e (pad id l second first)
  · intro u hu v hv u' hu' v' hv' e
    simpa only [pick, at_first] using!
      h.comp _ (pad_mem_tuples ha l hu hv) _ (pad_mem_tuples ha l hu' hv') e (pad id l first first)
  · intro u hu v hv u' hu' v' hv' e
    obtain ⟨η, hη⟩ := h.exists_factor (pad id l first second)
    have update_first (u v z : U) : Function.update (pad a l u v) first z = pad a l z v := by
      funext i
      simp only [pad, first, Function.update_apply, Fin.ext_iff]
      split_ifs <;> simp_all
    have update_second (u v z : U) : Function.update (pad a l u v) second z ∘ pad id l first second = pad a l u z := by
      rw [pad_comp_pad (a := a) fun m hm => by simp [pad, hm, Function.update_of_ne (show m ≠ second by grind)]]
      simp [Function.update_of_ne (show first ≠ second by grind), at_first]
    have path (u v z : U) (hu : u ∈ V) (hv : v ∈ V) (hz : z ∈ V) : (slice c a l u z, slice c a l z v) =
        (η (c (Function.update (pad a l u v) second z)), c (Function.update (pad a l u v) first z)) := by
      rw [← hη _ (update_mem_tuples (pad_mem_tuples ha l hu hv) _ hz), update_second, update_first, slice, slice]
    exact map_eq_of_around_eq (h.around_eq _ (pad_mem_tuples ha l hu hv) _ (pad_mem_tuples ha l hu' hv') e)
      (fun r => (η (r second), r first)) (fun z => path u v z hu hv) fun z => path u' v' z hu' hv'

/-! ## The refinement of Weisfeiler and Leman -/

section
variable {α α' β : Type} {S : Finset α} {S' : Finset α'} {f : α → β} {f' : α' → β} {x y : α}

private theorem image_equiv [DecidableEq β] (e : α ≃ α') (hS : ∀ x, e x ∈ S' ↔ x ∈ S) (hf : ∀ x ∈ S, f' (e x) = f x) :
    S'.image f' = S.image f := by
  ext a
  simp only [mem_image, e.surjective.exists, hS]
  exact exists_congr fun x => and_congr_right fun hx => by rw [hf x hx]

variable [DecidableEq α] [Enc β]

private theorem indexer_eq_iff [Enc.Injective β] (hx : x ∈ S) (hy : y ∈ S) :
    indexer S f x = indexer S f y ↔ f x = f y := by
  have strict {x y : α} (hx : x ∈ S) (hy : y ∈ S) (lt : enc (f x) < enc (f y)) : indexer S f x < indexer S f y := by
    rw [indexer, indexer, ite_eq_left hx, ite_eq_left hy]
    exact card_filter_key_lt (key := id) (mem_image_of_mem _ hx) lt
  refine ⟨fun h => ?_, fun h => by rw [indexer, indexer, ite_eq_left hx, ite_eq_left hy, h]⟩
  obtain lt | eq | gt := lt_trichotomy (enc (f x)) (enc (f y))
  exacts [absurd h (strict hx hy lt).ne, enc_inj.1 eq, absurd h (strict hy hx gt).ne']

private theorem indexer_le : indexer S f x ≤ #S := by
  unfold indexer
  split_ifs
  exacts [(card_filter_le ..).trans card_image_le, Nat.zero_le _]

/-- The numbering is canonical (Exercise B.9). -/
private theorem indexer_equiv [DecidableEq α'] (e : α ≃ α') (hS : ∀ x, e x ∈ S' ↔ x ∈ S)
    (hf : ∀ x ∈ S, f' (e x) = f x) (x : α) : indexer S' f' (e x) = indexer S f x := by
  rw [indexer, indexer, image_equiv (f := fun y => enc (f y)) e hS fun y hy => by rw [hf y hy]]
  exact ite_congr (propext (hS x)) (fun hx => by rw [hf x hx]) fun _ => rfl

end

variable [DecidableEq U]

/-- The functors `F₂` and `F₃` (Algorithm 3) together: a coherent refinement of `c`. Colors are numbered by their ranks;
the value is `0` outside `V^k`. -/
@[expose] def refinement (V : Finset U) (c : (Fin k → U) → ℕ) : (Fin k → U) → ℕ :=
  (refineStep V)^[#V ^ k - #((tuples V k).image (config V c))] (config V c)

section
variable {c c' : (Fin k → U) → ℕ} {s t : Fin k → U}

private theorem config_eq_iff (hs : s ∈ tuples V k) (ht : t ∈ tuples V k) :
    config V c s = config V c t ↔ (∀ i j, s i = s j ↔ t i = t j) ∧ ∀ τ : Fin k → Fin k, c (s ∘ τ) = c (t ∘ τ) := by
  simp [config, indexer_eq_iff hs ht, funext_iff]

private theorem config_config : Config V (config V c) where
  pattern _ hs _ ht e := ((config_eq_iff hs ht).1 e).1
  comp _ hs _ ht e τ := by
    obtain ⟨pattern, colors⟩ := (config_eq_iff hs ht).1 e
    exact (config_eq_iff (comp_mem_tuples hs τ) (comp_mem_tuples ht τ)).2
      ⟨fun _ _ => pattern _ _, fun φ => colors (τ ∘ φ)⟩

private theorem refineStep_eq_iff (hs : s ∈ tuples V k) (ht : t ∈ tuples V k) :
    refineStep V c s = refineStep V c t ↔ c s = c t ∧ around V c s = around V c t := by
  simp [refineStep, indexer_eq_iff hs ht]

/-- A round of Algorithm 3 turns a configuration into a configuration. -/
private theorem Config.refineStep (h : Config V c) : Config V (refineStep V c) where
  pattern s hs t ht e := h.pattern s hs t ht ((refineStep_eq_iff hs ht).1 e).1
  comp s hs t ht e τ := by
    obtain ⟨same_color, same_around⟩ := (refineStep_eq_iff hs ht).1 e
    refine (refineStep_eq_iff (comp_mem_tuples hs τ) (comp_mem_tuples ht τ)).2 ⟨h.comp s hs t ht same_color τ, ?_⟩
    choose i τ' update_comp using exists_update_comp (U := U) τ
    choose η hη using h.exists_factor
    have read (s : Fin k → U) (hs : s ∈ tuples V k) (z : U) (hz : z ∈ V) :
        (fun j => c (Function.update (s ∘ τ) j z)) = fun j => η (τ' j) (c (Function.update s (i j) z)) :=
      funext fun j => by rw [update_comp, hη _ _ (update_mem_tuples hs _ hz)]
    exact map_eq_of_around_eq same_around (fun r j => η (τ' j) (r (i j))) (read s hs) (read t ht)

/-- Once the coloring is coherent, no refinement takes place. -/
private theorem Coherent.refineStep (h : Coherent V c) : Coherent V (refineStep V c) := by
  refine ⟨h.toConfig.refineStep, fun s hs t ht e => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, ∀ s ∈ tuples V k, Bab16.refineStep V c s = η (c s) :=
    exists_factor fun s hs t ht e => (refineStep_eq_iff hs ht).2 ⟨e, h.around_eq s hs t ht e⟩
  refine map_eq_of_around_eq ((refineStep_eq_iff hs ht).1 e).2 (η ∘ ·) (fun z hz => ?_) fun z hz => ?_
  · exact funext fun j => hη _ (update_mem_tuples hs j hz)
  · exact funext fun j => hη _ (update_mem_tuples ht j hz)

/-- If a round gives no more colors, the old coloring is already coherent. -/
private theorem Config.coherent_or_lt (h : Config V c) :
    Coherent V c ∨ #((tuples V k).image c) < #((tuples V k).image (Bab16.refineStep V c)) := by
  obtain ⟨η, hη⟩ : ∃ η : ℕ → ℕ, ∀ s ∈ tuples V k, c s = η (Bab16.refineStep V c s) :=
    Bab16.exists_factor fun s hs t ht e => ((refineStep_eq_iff hs ht).1 e).1
  have old_colors : (tuples V k).image c = ((tuples V k).image (Bab16.refineStep V c)).image η := by
    rw [image_image]
    exact image_congr hη
  rw [old_colors]
  refine card_image_le.eq_or_lt.imp_left fun no_more => ⟨h, fun s hs t ht e => ?_⟩
  have same_new : Bab16.refineStep V c s = Bab16.refineStep V c t := by
    refine card_image_iff.1 no_more (mem_image_of_mem _ hs) (mem_image_of_mem _ ht) ?_
    rw [← hη s hs, ← hη t ht, e]
  exact ((refineStep_eq_iff hs ht).1 same_new).2

private theorem Config.iterate (h : Config V c) (n : ℕ) : Config V ((Bab16.refineStep V)^[n] c) :=
  Function.Iterate.rec _ h (fun _ => Config.refineStep) n

private theorem Config.coherent_iterate_or_le (h : Config V c) (n : ℕ) : Coherent V ((Bab16.refineStep V)^[n] c) ∨
    #((tuples V k).image c) + n ≤ #((tuples V k).image ((Bab16.refineStep V)^[n] c)) := by
  induction n with
  | zero => exact .inr le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with coherent | le
    · exact .inl coherent.refineStep
    · exact (h.iterate n).coherent_or_lt.imp Coherent.refineStep (by omega)

/-- Exercise B.8 (a): the coloring can be refined at most `|V|^k - r` times. -/
theorem coherent_refinement : Coherent V (refinement V c) := by
  refine (config_config.coherent_iterate_or_le _).elim id fun le => ?_
  have all_colors : #(tuples V k) ≤ #((tuples V k).image (refinement V c)) := by
    rw [card_tuples, refinement]
    omega
  have discrete : Set.InjOn (refinement V c) (tuples V k) := card_image_iff.1 (card_image_le.antisymm all_colors)
  exact ⟨config_config.iterate _, fun s hs t ht e => by rw [discrete hs ht e]⟩

theorem refinement_refines (hs : s ∈ tuples V k) (ht : t ∈ tuples V k) (h : refinement V c s = refinement V c t) :
    c s = c t := by
  refine ((config_eq_iff hs ht).1 ?_).2 id
  unfold refinement at h
  generalize #V ^ k - _ = n at h
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    exact ih ((refineStep_eq_iff hs ht).1 h).1

/-- The colors of all rounds are ranks. -/
private theorem iterate_rank (n : ℕ) : (refineStep V)^[n] (config V c) t ≤ #(tuples V k) ∧
    (t ∉ tuples V k → (refineStep V)^[n] (config V c) t = 0) := by
  cases n with
  | zero => exact ⟨indexer_le, fun out => ite_eq_right out⟩
  | succ n => exact Function.iterate_succ_apply' .. ▸ ⟨indexer_le, fun out => ite_eq_right out⟩

theorem color_of [Enc U] (ht : t ∈ tuples V k) : (Table.of V c).color t = c t := by
  rw [Table.color, Table.of, List.lookup_graph c (mem_elems.2 ht), Option.getD_some]

private theorem color_iterate [Enc U] (n : ℕ) :
    (Table.of V ((refineStep V)^[n] (config V c))).color = (refineStep V)^[n] (config V c) := by
  funext t
  by_cases ht : t ∈ tuples V k
  · exact color_of ht
  · rw [(iterate_rank n).2 ht, Table.color, List.lookup_eq_none_iff.2, Option.getD_none]
    simpa [Table.of] using ht

theorem color_refinement [Enc U] : (Table.of V (refinement V c)).color = refinement V c := color_iterate _

/-- The refinement is canonical (Exercises B.9 and B.10). -/
theorem refinement_smul {H : Type} [Group H] [MulAction H U] (g : H) (h : ∀ t ∈ tuples V k, c' (g • t) = c t)
    (t : Fin k → U) : refinement (g • V) c' (g • t) = refinement V c t := by
  have mem (t : Fin k → U) : MulAction.toPerm g t ∈ tuples (g • V) k ↔ t ∈ tuples V k := by simp [tuples_smul]
  have start (t : Fin k → U) : config (g • V) c' (g • t) = config V c t := by
    refine indexer_equiv (MulAction.toPerm g) mem (fun x hx => Prod.ext (by simp) ?_) t
    exact funext fun φ => h _ (comp_mem_tuples hx φ)
  have points : (g • V).1 = V.1.map (g • ·) := image_val_of_injOn (MulAction.injective g).injOn
  rw [refinement, refinement, card_smul_finset, image_equiv (MulAction.toPerm g) mem fun t _ => start t]
  generalize #V ^ k - _ = n
  induction n generalizing t with
  | zero => exact start t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine indexer_equiv (MulAction.toPerm g) mem (fun x _ => Prod.ext (ih x) ?_) t
    rw [around, around, points, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => funext fun j => ?_
    rw [← ih]
    exact congrArg _ (Function.comp_update (g • ·) x j z).symm

theorem refinement_congr (h : ∀ t ∈ tuples V k, c' t = c t) : refinement V c' = refinement V c :=
  funext fun t => by simpa using refinement_smul (1 : Perm U) (by simpa using h) t

end

/-- The binary case. -/
@[expose] def refinement₂ (V : Finset U) (c : U → U → ℕ) (u v : U) : ℕ :=
  refinement V (fun t : Fin 2 → U => c (t 0) (t 1)) ![u, v]

theorem isCC_refinement₂ {c : U → U → ℕ} : IsCC V (refinement₂ V c) := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · constructor <;> simp
  have skeleton : refinement₂ V c = slice (refinement V fun t : Fin 2 → U => c (t 0) (t 1)) ![p, p] 0 := by
    funext u v
    refine congrArg (refinement V _) (funext fun i => ?_)
    fin_cases i <;> rfl
  exact skeleton ▸ coherent_refinement.isCC_slice (pair_mem_tuples hp hp) one_lt_two

theorem refinement₂_refines {c : U → U → ℕ} {u v u' v' : U} (hu : u ∈ V) (hv : v ∈ V) (hu' : u' ∈ V) (hv' : v' ∈ V)
    (h : refinement₂ V c u v = refinement₂ V c u' v') : c u v = c u' v' :=
  refinement_refines (pair_mem_tuples hu hv) (pair_mem_tuples hu' hv') h

theorem refinement₂_smul {H : Type} [Group H] [MulAction H U] {c c' : U → U → ℕ} (g : H)
    (h : ∀ u ∈ V, ∀ v ∈ V, c' (g • u) (g • v) = c u v) (u v : U) :
    refinement₂ (g • V) c' (g • u) (g • v) = refinement₂ V c u v := by
  have pair : ![g • u, g • v] = g • ![u, v] := (Matrix.smul_vec2 ..).symm
  rw [refinement₂, refinement₂, pair]
  exact refinement_smul g (fun t ht => h _ (mem_tuples.1 ht 0) _ (mem_tuples.1 ht 1)) _

/-! ## Twins -/

section
variable {c c' : (Fin k → U) → ℕ} {u v w : U} {t : Fin k → U}

private theorem swap_mem_tuples (hu : u ∈ V) (hv : v ∈ V) (ht : t ∈ tuples V k) : swap u v ∘ t ∈ tuples V k := by
  refine mem_tuples.2 fun i => ?_
  rw [Function.comp_apply, swap_apply_def]
  split_ifs
  exacts [hv, hu, mem_tuples.1 ht i]

theorem Twin.refl (u : U) : Twin V c u u := fun _ _ => by simp

theorem Twin.symm (h : Twin V c u v) : Twin V c v u := fun t ht => swap_comm u v ▸ h t ht

theorem Twin.trans (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V) (h : Twin V c u v) (h' : Twin V c v w) : Twin V c u w := by
  obtain rfl | huv := eq_or_ne u v
  · exact h'
  obtain rfl | huw := eq_or_ne u w
  · exact .refl u
  intro t ht
  calc c (swap u w ∘ t) = c (swap v w ∘ swap u v ∘ swap v w ∘ t) := by
        rw [swap_comm, ← swap_mul_swap_mul_swap huv huw]
        rfl
    _ = c (swap u v ∘ swap v w ∘ t) := h' _ (swap_mem_tuples hu hv (swap_mem_tuples hv hw ht))
    _ = c (swap v w ∘ t) := h _ (swap_mem_tuples hv hw ht)
    _ = c t := h' _ ht

private theorem bigTwin_eq (hu : u ∈ bigTwin V c) : bigTwin V c = V.filter (Twin V c u) := by
  obtain ⟨huV, large⟩ := mem_filter.1 hu
  refine filter_large_eq (cl := fun u => V.filter (Twin V c u)) (P := fun n => 2 * #V < 3 * n)
    (fun _ => filter_subset ..) (fun u hu => mem_filter.2 ⟨hu, .refl u⟩) (fun u hu v hv => ?_) (by omega) huV large
  obtain ⟨hv, twin⟩ := mem_filter.1 hv
  exact filter_congr fun w hw => ⟨twin.trans hu hv hw, twin.symm.trans hv hu hw⟩

theorem twin_of_mem_bigTwin (hu : u ∈ bigTwin V c) (hv : v ∈ bigTwin V c) : Twin V c u v :=
  (mem_filter.1 (bigTwin_eq hu ▸ hv)).2

theorem card_bigTwin (h : (bigTwin V c).Nonempty) : 2 * #V < 3 * #(bigTwin V c) := by
  obtain ⟨u, hu⟩ := h
  rw [bigTwin_eq hu]
  exact (mem_filter.1 hu).2

private theorem mem_bigTwin {C : Finset U} (hu : u ∈ V) (hC : C ⊆ V) (large : 2 * #V < 3 * #C)
    (twins : ∀ v ∈ C, Twin V c u v) : u ∈ bigTwin V c := by
  refine mem_filter.2 ⟨hu, large.trans_le ?_⟩
  gcongr
  exact fun v hv => mem_filter.2 ⟨hC hv, twins v hv⟩

/-- If all members of `C` are twins, every permutation of `C` is an automorphism. -/
theorem eq_of_twins {C : Finset U} (hC : C ⊆ V) (h : ∀ u ∈ C, ∀ v ∈ C, Twin V c u v) (π : Perm U)
    (hπ : ∀ u, π u ≠ u → u ∈ C) (ht : t ∈ tuples V k) : c (π ∘ t) = c t := by
  have product := mem_closure_swaps (r := fun u v => u ∈ C ∧ v ∈ C) (C.finite_toSet.subset hπ)
    fun u moved => ⟨hπ u moved, hπ _ (π.injective.ne moved)⟩
  clear hπ
  suffices π ∘ t ∈ tuples V k ∧ c (π ∘ t) = c t from this.2
  induction product using Subgroup.closure_induction_left with
  | one => exact ⟨ht, rfl⟩
  | mul_left _ hσ π _ ih | inv_mul_cancel _ hσ π _ ih =>
    obtain ⟨u, v, -, ⟨hu, hv⟩, rfl⟩ := hσ
    exact ⟨swap_mem_tuples (hC hu) (hC hv) ih.1, (h u hu v hv _ ih.1).trans ih.2⟩

theorem bigTwin_smul {H : Type} [Group H] [MulAction H U] (g : H) (h : ∀ t ∈ tuples V k, c' (g • t) = c t) :
    bigTwin (g • V) c' = g • bigTwin V c := by
  have swap_smul (u v : U) (t : Fin k → U) : swap (g • u) (g • v) ∘ (g • t) = g • (swap u v ∘ t) :=
    funext fun i => (MulAction.injective g).swap_apply u v (t i)
  simp only [bigTwin, Twin, swap_smul, canonical]
  refine filter_congr fun u hu => iff_of_eq (congrArg (_ < 3 * #·) (filter_congr fun v hv => ?_))
  exact forall₂_congr fun t ht => by rw [h _ (swap_mem_tuples hu hv ht), h _ ht]

theorem bigTwin_congr (h : ∀ t ∈ tuples V k, c' t = c t) : bigTwin V c' = bigTwin V c := by
  simpa using bigTwin_smul (c := c) (c' := c') (1 : Perm U) (by simpa using h)

theorem bigTwin_refinement (h : bigTwin V c = ∅) : bigTwin V (refinement V c) = ∅ := by
  refine eq_empty_of_forall_notMem fun u hu => notMem_empty u ?_
  obtain ⟨huV, large⟩ := mem_filter.1 hu
  refine h ▸ mem_bigTwin huV (filter_subset ..) large fun v hv t ht => ?_
  obtain ⟨hvV, twin⟩ := mem_filter.1 hv
  exact refinement_refines (swap_mem_tuples huV hvV ht) ht (twin t ht)

end

/-! ## The Design Lemma (Section 5.1 of [HBD17]) -/

/-- [HBD17, Proposition 2.19], Fisher's inequality, degenerate designs included: the points are the members of `C`, the
blocks are indexed by `B`; every point lies in `r` blocks, every pair in `lam` blocks; one block `x` is neither empty
nor complete. -/
theorem fisher {α β : Type} {C : Finset α} {B : Finset β} (R : β → α → Prop) [∀ b y, Decidable (R b y)] {r lam : ℕ}
    (hr : ∀ y ∈ C, #(B.filter fun b => R b y) = r)
    (hl : ∀ y ∈ C, ∀ y' ∈ C, y ≠ y' → #(B.filter fun b => R b y ∧ R b y') = lam)
    {x : β} (hx : x ∈ B) {u v : α} (hu : u ∈ C) (hv : v ∈ C) (xu : R x u) (xv : ¬R x v) : #C ≤ #B := by
  classical
  have lam_lt : lam < r := by
    rw [← hr u hu, ← hl u hu v hv fun e => xv (e ▸ xu)]
    refine card_lt_card ((ssubset_iff_of_subset (monotone_filter_right _ fun _ _ => And.left)).2 ⟨x, ?_⟩)
    simp [hx, xu, xv]
  let N : Matrix C B ℝ := .of fun y b => if R b y then 1 else 0
  have entry (y y' : C) : (N * N.transpose) y y' = #(B.filter fun b => R b y ∧ R b y') := by
    rw [card_filter, Nat.cast_sum, ← sum_coe_sort B]
    refine sum_congr rfl fun b _ => ?_
    by_cases R b y <;> by_cases R b y' <;> simp [N, *]
  have gram : N * N.transpose = (r - lam : ℝ) • 1 + (lam : ℝ) • Matrix.vecMulVec 1 (star 1) := by
    ext y y'
    rw [entry]
    obtain rfl | ne := eq_or_ne y y'
    · simp [hr y y.2]
    · simp [hl y y.2 y' y'.2 (Subtype.val_injective.ne ne), ne]
  have posDef : (N * N.transpose).PosDef := by
    rw [gram]
    refine (Matrix.PosDef.one.smul (by simpa using lam_lt)).add_posSemidef ?_
    exact (Matrix.posSemidef_vecMulVec_self_star 1).smul lam.cast_nonneg
  calc #C = (N * N.transpose).rank := by simp [Matrix.rank_of_isUnit _ posDef.isUnit]
    _ ≤ N.rank := Matrix.rank_mul_le_left ..
    _ ≤ #B := by simpa using N.rank_le_card_width

/-- [HBD17, Lemma 5.2], the large clique lemma, for `|C| > |V|/2` as in its proof. Azure is the color of `(x, u)`, the
bronze points are those of the class of `x`. -/
theorem IsCC.eq_of_clique {c : U → U → ℕ} (h : IsCC V c) {w : U} (big : #V < 2 * #(Bab16.colorClass V c w))
    (hC : Clique (Bab16.colorClass V c w) c) {x u v : U} (hx : x ∈ V) (hu : u ∈ Bab16.colorClass V c w)
    (hv : v ∈ Bab16.colorClass V c w) (hxu : x ≠ u) (hxv : x ≠ v) : c x u = c x v := by
  set C := Bab16.colorClass V c w
  set bronze := Bab16.colorClass V c x
  have sub : C ⊆ V := colorClass_subset
  by_cases hxC : x ∈ C
  · exact hC x hxC u hu x hxC v hv hxu hxv
  by_contra ne
  have huv : u ≠ v := fun e => ne (e ▸ rfl)
  have blocks (y : U) (hy : y ∈ C) (y' : U) (hy' : y' ∈ C) :
      (bronze.filter fun b => c b y = c x u ∧ c b y' = c x u) = V.filter fun z => c y z = c u x ∧ c z y' = c x u := by
    ext z
    simp only [bronze, mem_filter, mem_colorClass, and_assoc]
    refine and_congr_right fun hz => ⟨fun ⟨_, azure, azure'⟩ => ⟨?_, azure'⟩, fun ⟨reverse, azure'⟩ => ⟨?_, ?_, azure'⟩⟩
    · exact h.swap z hz y (sub hy) x hx u (sub hu) azure
    · exact h.left z hz y' (sub hy') x hx u (sub hu) azure'
    · exact h.swap y (sub hy) z hz u (sub hu) x hx reverse
  have points (y : U) (hy : y ∈ C) :
      #(bronze.filter fun b => c b y = c x u) = #(V.filter fun z => c u z = c u x ∧ c z u = c x u) := by
    rw [← h.count y (sub hy) y (sub hy) u (sub hu) u (sub hu) (colorClass_hom y hy u hu), ← blocks y hy y hy]
    simp only [and_self]
  have pairs (y : U) (hy : y ∈ C) (y' : U) (hy' : y' ∈ C) (hyy' : y ≠ y') :
      #(bronze.filter fun b => c b y = c x u ∧ c b y' = c x u) =
        #(V.filter fun z => c u z = c u x ∧ c z v = c x u) := by
    rw [blocks y hy y' hy', h.count y (sub hy) y' (sub hy') u (sub hu) v (sub hv) (hC y hy y' hy' u hu v hv hyy' huv)]
  have many_bronze : #C ≤ #bronze :=
    fisher (fun b y => c b y = c x u) points pairs (mem_colorClass.2 ⟨hx, rfl⟩) hu hv rfl (Ne.symm ne)
  have disjoint : #C + #bronze ≤ #V :=
    card_filter_add_le fun z _ inC inBronze => hxC (mem_colorClass.2 ⟨hx, inBronze.symm.trans inC⟩)
  omega

section
variable {c : (Fin k → U) → ℕ} {a t : Fin k → U} {u v w : U}

/-- Two subsets with more than two thirds of the points share more than one third. -/
private theorem card_inter_big {A B : Finset U} (hA : A ⊆ V) (hB : B ⊆ V) (bigA : 2 * #V < 3 * #A)
    (bigB : 2 * #V < 3 * #B) : #V < 3 * #(A ∩ B) := by
  have union_add_inter := card_union_add_card_inter A B
  have union_le := card_le_card (union_subset hA hB)
  omega

/-- If the entries of `t` occur in `pad a l p q`, the color of that tuple tells whether `swap u v` keeps the color of
`t`. -/
private theorem Config.slice_swap_ne (h : Config V c) (hu : u ∈ V) (hv : v ∈ V) (moved : c (swap u v ∘ t) ≠ c t)
    (ha : a ∈ tuples V k) (avoids : ∀ i : Fin k, i < l → a i ≠ u ∧ a i ≠ v) {p q : U} (hp : p ∈ V) (hq : q ∈ V)
    (entries : ∀ i, ∃ j, pad a l p q j = t i) : slice c a l (swap u v p) (swap u v q) ≠ slice c a l p q := by
  choose τ hτ using entries
  have factor : pad a l p q ∘ τ = t := funext hτ
  have swapped : pad a l (swap u v p) (swap u v q) = swap u v ∘ pad a l p q := by
    funext i
    simp only [pad, Function.comp]
    split_ifs with hi
    exacts [(swap_apply_of_ne_of_ne (avoids i hi).1 (avoids i hi).2).symm, rfl, rfl]
  have mem := pad_mem_tuples ha l hp hq
  rw [← factor] at moved
  rw [slice, slice, swapped]
  exact fun e => moved (h.comp _ (swap_mem_tuples hu hv mem) _ mem e τ)

/-- If `u` and `v` are not twins, a tuple `x` without them has (i) `c_x(u) ≠ c_x(v)` or (ii) `c_x(u, v) ≠ c_x(v, u)`:
the distinct entries of a tuple whose color changes, with `u` and `v` put last. -/
private theorem Config.exists_slice_ne (h : Config V c) (hu : u ∈ V) (hv : v ∈ V) (not : ¬Twin V c u v) :
    ∃ a ∈ tuples V k, ∃ l < k, (∀ i : Fin k, i < l → a i ≠ u ∧ a i ≠ v) ∧
      (slice c a l u u ≠ slice c a l v v ∨ l + 1 < k ∧ slice c a l u v ≠ slice c a l v u) := by
  have huv : u ≠ v := fun e => not (e ▸ .refl u)
  obtain ⟨t, ht, moved⟩ : ∃ t ∈ tuples V k, c (swap u v ∘ t) ≠ c t := by simpa [Twin] using not
  set S := univ.image t \ {u, v} with hS
  have card_image : #(univ.image t) ≤ k := card_image_le.trans (by simp)
  have split : #S + #(univ.image t ∩ {u, v}) = #(univ.image t) := card_sdiff_add_card_inter ..
  have sub : S ⊆ V := sdiff_subset.trans (image_subset_iff.2 fun i _ => mem_tuples.1 ht i)
  obtain ⟨a, ha, head, onto⟩ := exists_head sub (by omega : #S ≤ k) hu
  have avoids (i : Fin k) (hi : i < #S) : a i ≠ u ∧ a i ≠ v := by simpa using (mem_sdiff.1 (head i hi)).2
  have entries (p q : U) (rest : ∀ i, t i = u ∨ t i = v → ∃ j, pad a #S p q j = t i) (i : Fin k) :
      ∃ j, pad a #S p q j = t i := by
    by_cases hi : t i ∈ S
    · obtain ⟨j, hj, e⟩ := onto _ hi
      exact ⟨j, (ite_eq_left hj).trans e⟩
    · exact rest i (by simpa [hS, or_iff_not_imp_left] using hi)
  have room (i : Fin k) (hi : t i = u ∨ t i = v) : #S < k := by
    have pos : 0 < #(univ.image t ∩ {u, v}) := card_pos.2 ⟨t i, by simp [hi]⟩
    omega
  by_cases has_u : ∃ i, t i = u <;> by_cases has_v : ∃ i, t i = v
  · have both : univ.image t ∩ {u, v} = {u, v} := inter_eq_right.2 (by simpa [insert_subset_iff] using ⟨has_u, has_v⟩)
    rw [both, card_pair huv] at split
    refine ⟨a, ha, #S, by omega, avoids, .inr ⟨by omega, Ne.symm ?_⟩⟩
    suffices all : ∀ i, ∃ j, pad a #S u v j = t i by simpa using h.slice_swap_ne hu hv moved ha avoids hu hv all
    refine entries u v ?_
    rintro i (e | e) <;> rw [e]
    exacts [⟨⟨#S, by omega⟩, by simp [pad]⟩, ⟨⟨#S + 1, by omega⟩, by simp [pad]⟩]
  · obtain ⟨i, hi⟩ := has_u
    refine ⟨a, ha, #S, room i (.inl hi), avoids, .inl (Ne.symm ?_)⟩
    suffices all : ∀ i, ∃ j, pad a #S u u j = t i by simpa using h.slice_swap_ne hu hv moved ha avoids hu hu all
    exact entries u u fun j hj => ⟨⟨#S, room j hj⟩, by simp [pad, hj.resolve_right fun e => has_v ⟨j, e⟩]⟩
  · obtain ⟨i, hi⟩ := has_v
    refine ⟨a, ha, #S, room i (.inr hi), avoids, .inl ?_⟩
    suffices all : ∀ i, ∃ j, pad a #S v v j = t i by simpa using h.slice_swap_ne hu hv moved ha avoids hv hv all
    exact entries v v fun j hj => ⟨⟨#S, room j hj⟩, by simp [pad, hj.resolve_left fun e => has_u ⟨j, e⟩]⟩
  · refine absurd (congrArg c (funext fun i => ?_)) moved
    exact swap_apply_of_ne_of_ne (fun e => has_u ⟨i, e⟩) fun e => has_v ⟨i, e⟩

/-- Both conclusions of the Design Lemma fail: every skeleton has a dominant color, and its class is a clique. -/
private structure NoDesign (V : Finset U) (c : (Fin k → U) → ℕ) : Prop where
  dominant : ∀ a ∈ tuples V k, ∀ l < k, ∃ w ∈ V, 2 * #V < 3 * #(colorClass V (slice c a l) w)
  clique : ∀ a ∈ tuples V k, ∀ l, l + 1 < k → ∀ w ∈ V, 2 * #V < 3 * #(colorClass V (slice c a l) w) →
    Clique (colorClass V (slice c a l) w) (slice c a l)

/-- Equation (6), iterated: the dominant class `C(x)` contains `C` without the entries of `x`. -/
private theorem NoDesign.mem_of_avoids (no : NoDesign V c) (h : Coherent V c) (hV : 4 ≤ #V) (ha : a ∈ tuples V k)
    {w₀ : U} (big₀ : 2 * #V < 3 * #(colorClass V (slice c a 0) w₀)) (hu : u ∈ colorClass V (slice c a 0) w₀)
    (hl : l < k) (big : 2 * #V < 3 * #(colorClass V (slice c a l) w)) (avoids : ∀ i : Fin k, i < l → a i ≠ u) :
    u ∈ colorClass V (slice c a l) w := by
  induction l generalizing w with
  | zero => exact (colorClass_eq (by omega)).le hu
  | succ l ih =>
    let last : Fin k := ⟨l, by omega⟩
    obtain ⟨w', hw', big'⟩ := no.dominant a ha l last.2
    have before : u ∈ colorClass V (slice c a l) w' := ih last.2 big' fun i hi => avoids i (by omega)
    have third := card_inter_big colorClass_subset colorClass_subset big big'
    obtain ⟨y, hy, y_ne⟩ := exists_mem_ne
      (by omega : 1 < #(colorClass V (slice c a (l + 1)) w ∩ colorClass V (slice c a l) w')) (a last)
    obtain ⟨hy, hy'⟩ := mem_inter.1 hy
    have same : slice c a l (a last) u = slice c a l (a last) y :=
      (h.isCC_slice ha hl).eq_of_clique (by omega) (no.clique a ha l hl w' hw' big') (mem_tuples.1 ha _) before hy'
        (avoids last l.lt_succ_self) y_ne.symm
    have next (z : U) : pad a (l + 1) z z = pad a l (a last) z := by
      funext i
      by_cases hi : (i : ℕ) = l
      · simp [pad, last, ← hi]
      · simp only [pad, hi, ite_self, ite_false, show (i : ℕ) < l + 1 ↔ i < l by omega]
    refine mem_colorClass_of_eq (colorClass_subset hu) hy ?_
    rwa [slice, slice, next, next]

/-- [HBD17, Proposition 5.1], the Design Lemma, for `α = 2/3`; a dominant color has more than `2|V|/3` points. The
class `C` is too big to consist of twins, and two points of `C` that are not twins are told apart. -/
theorem design (h : Coherent V c) (hV : 4 ≤ #V) (hk : 2 ≤ k) (twins : bigTwin V c = ∅) :
    ∃ a ∈ tuples V k, ∃ l < k, (∀ w ∈ V, 3 * #(colorClass V (slice c a l) w) ≤ 2 * #V) ∨
      l + 1 < k ∧ ∃ w ∈ V, 2 * #V < 3 * #(colorClass V (slice c a l) w) ∧
        ¬Clique (colorClass V (slice c a l) w) (slice c a l) := by
  by_contra! neither
  have no : NoDesign V c := ⟨fun a ha l hl => (neither a ha l hl).1, fun a ha l hl => (neither a ha l (by omega)).2 hl⟩
  obtain ⟨p, hp⟩ := card_pos.1 (by omega : 0 < #V)
  obtain ⟨u, hu, card⟩ := no.dominant (fun _ => p) (mem_tuples.2 fun _ => hp) 0 (by omega)
  obtain ⟨v, hv, not⟩ : ∃ v ∈ colorClass V (slice c (fun _ => p) 0) u, ¬Twin V c u v := by
    by_contra! all
    exact notMem_empty u (twins ▸ mem_bigTwin hu colorClass_subset card all)
  have huv : u ≠ v := fun e => not (e ▸ .refl u)
  obtain ⟨a, ha, l, hl, avoids, ne⟩ := h.exists_slice_ne hu (colorClass_subset hv) not
  obtain ⟨w, hw, big⟩ := no.dominant a ha l hl
  have no_head : slice c (fun _ => p) 0 = slice c a 0 := by
    funext u v
    exact congrArg c (funext fun i => by simp [pad])
  rw [no_head] at card hv
  have hu' : u ∈ colorClass V (slice c a l) w :=
    no.mem_of_avoids h hV ha card (mem_colorClass.2 ⟨hu, rfl⟩) hl big fun i hi => (avoids i hi).1
  have hv' : v ∈ colorClass V (slice c a l) w := no.mem_of_avoids h hV ha card hv hl big fun i hi => (avoids i hi).2
  rcases ne with ne | ⟨hl', ne⟩
  · exact ne (colorClass_hom u hu' v hv')
  · exact ne (no.clique a ha l hl' w hw big u hu' v hv' v hv' u hu' huv huv.symm)

end

/-! ## Time -/

derive_poly pad

variable {Γ : Ctx} {U : Γ.ι → Type} [∀ i, Enc (U i)] {k : Γ.ι → ℕ} {V : ∀ i, Finset (U i)}

@[poly] theorem poly_tuples [∀ i, Enc.Injective (U i)] (hV : Poly Γ V) (hk : PolyU Γ k)
    (hb : PBd Γ fun i => (#(V i) + k i + 1) ^ k i) : Poly Γ fun i => tuples (V i) (k i) := by
  refine .finset_piFinset (.lam (.fin hk) hV.weaken) (hb.of_le fun i => ?_)
  simpa using Nat.pow_le_pow_left (by omega) _

theorem small_tuples (hV : Poly Γ V) (hk : PolyU Γ k) :
    Small Γ (fun i => Fin (k i) → U i) fun i t => t ∈ tuples (V i) (k i) :=
  (Small.pi (.fin hk) (.mem_finset hV)).mono fun _ _ => mem_tuples.1

/-- Algorithm 2: the values of `f` are computed once and collected once. -/
private theorem poly_indexed {α β : Γ.ι → Type} [∀ i, DecidableEq (α i)] [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    {S : ∀ i, Finset (α i)} {f : ∀ i, α i → β i} (hS : Poly Γ S)
    (hf : Poly (Γ.ext α fun i y => y ∈ S i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (elems (S i)).map fun x => (x, indexer (S i) (f i) x) := by
  refine Poly.share (hS.finset_values (f := fun i x => (x, enc (f i x))) (.mk .var hf.enc)) ?_
  keep keyed
  have collected : Poly Γ fun i => (S i).image fun y => enc (f i y) :=
    .finset_of_list (keyed.list_map (f := fun _ => Prod.snd) Poly.var.snd) (by simp)
  refine Poly.share collected ?_
  keep values
  refine (keyed.list_map (f := fun i p => (p.1, #{v ∈ (S i).image fun y => enc (f i y) | v < p.2})) (.mk Poly.var.fst
    (values.weaken.finset_filter (by poly)).finset_card_nat)).congr fun i => ?_
  rw [List.map_map]
  exact List.map_congr_left fun x hx => Prod.ext rfl (ite_eq_left (mem_elems.1 hx)).symm

variable [∀ i, Enc.Injective (U i)] [∀ i, DecidableEq (U i)] {c : ∀ i, (Fin (k i) → U i) → ℕ}

derive_poly Table.color

variable (hV : Poly Γ V) (hk : PolyU Γ k) (hb : PBd Γ fun i => (#(V i) + k i + 1) ^ k i)
  (hc : Poly (Γ.ext (fun i => Fin (k i) → U i) fun i t => t ∈ tuples (V i) (k i)) fun p => c p.1 p.2.1)
include hV hk hb hc

@[poly] theorem poly_bigTwin : Poly Γ fun i => bigTwin (V i) (c i) := by
  have twin : Poly ((Γ.ext U fun i u => u ∈ V i).ext (fun p => U p.1) fun p v => v ∈ V p.1) fun q =>
      Twin (V q.1.1) (c q.1.1) q.1.2.1 q.2.1 := by
    refine .finset_forall (by poly) (.eq (.feed (f := c) hc Ctx.Le.refl.ext⁺ (by poly) fun p => ?_) (by poly))
    exact swap_mem_tuples p.1.1.2.2 p.1.2.2 p.2.2
  poly [bigTwin]

private theorem poly_config : Poly Γ fun i => Table.of (V i) (config (V i) (c i)) := by
  have maps : PolyEnum Γ fun i => Fin (k i) → Fin (k i) := by
    refine .pi (.fin hk) (.fin hk.weaken) (hb.of_le fun i => ?_)
    simpa using Nat.pow_le_pow_left (by omega) _
  refine poly_indexed (poly_tuples hV hk hb) (.le (.mk (by poly) (.lam maps.weaken ?_)) (small_tuples hV hk).narrow)
  refine .feed (f := c) hc Ctx.Le.refl.ext⁺ (by poly) fun p => ?_
  exact comp_mem_tuples p.1.2.2 _

private theorem poly_refineStep : Poly Γ fun i => Table.of (V i) (refineStep (V i) (c i)) := by
  refine poly_indexed (poly_tuples hV hk hb)
    (.le (hc.mk (hV.weaken.finset_val.multiset_map (.lam (by poly) ?_))) (small_tuples hV hk).narrow)
  refine .feed (f := c) hc Ctx.Le.refl.ext⁺ (by poly) fun p => ?_
  exact update_mem_tuples p.1.1.2.2 _ p.1.2.2

omit [∀ i, DecidableEq (U i)] in
@[poly] theorem poly_table : Poly Γ fun i => Table.of (V i) (c i) :=
  (poly_tuples hV hk hb).finset_values (f := fun i t => (t, c i t)) (.mk .var hc)

/-- Algorithm 3. The colors of all rounds are ranks, so that the tables are short. -/
theorem course_refinement {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {ok w n} :
    Course Γ ans ok w (fun i => Text.refinement (V i) (c i)) (fun i => Table.of (V i) (refinement (V i) (c i))) n := by
  have all : Poly Γ fun i => tuples (V i) (k i) := poly_tuples hV hk hb
  have short : Small Γ (fun i => Table (U i) (k i)) fun i T =>
      ∃ j, T = Table.of (V i) ((refineStep (V i))^[j] (config (V i) (c i))) := by
    refine (((Small.mem_finset all).prod (.nat_le all.finset_card_nat)).list all.finset_card.bd).mono ?_
    rintro i _ ⟨j, rfl⟩
    simpa [Table.of] using fun _ ht => ⟨ht, (iterate_rank j).1⟩
  refine .step_share (poly_config hV hk hb hc) ?_
  keep start
  have colors : PolyU Γ fun i => #((tuples (V i) (k i)).image (Table.of (V i) (config (V i) (c i))).color) := by poly
  refine .step_share ((hV.finset_card_nat.nat_pow hk).nat_sub colors.toPoly) ?_
  keep rounds
  have few : PolyU Γ fun i =>
      #(V i) ^ k i - #((tuples (V i) (k i)).image (Table.of (V i) (config (V i) (c i))).color) :=
    .of_bd rounds (hb.of_le fun i => (Nat.sub_le ..).trans (Nat.pow_le_pow_left (by omega) _))
  refine .congr (.times (fun i j => Table.of (V i) ((refineStep (V i))^[j] (config (V i) (c i)))) few start
    (fun _ => rfl) short ?_) fun i => by rw [refinement, image_congr fun _ ht => color_of ht]
  refine .congr (.step (poly_refineStep (by poly) (by poly) hb.weaken (by poly))) fun p => ?_
  rw [p.2.2.2, color_iterate, Function.iterate_succ_apply']

end QL.Bab16
