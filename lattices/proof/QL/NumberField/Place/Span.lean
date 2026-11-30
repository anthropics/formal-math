/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Archimedean
public import QL.NumberField.Place.Vector
public import QL.NumberField.Place.Mean
import QL.NumberField.Place.Above

/-! # Spans at one place and at all places; independence -/

public section

namespace QL

open NumberField Module Matrix
open scoped nonZeroDivisors

variable {E K 𝕜 : Type} [Field E] [Field K] [RCLike 𝕜] {ι κ : Type} {X Y : Submodule (𝓞 E) (ι → E)}

/-! ## The span `X ⊗_v K` at one place -/

theorem spanAt_mono (h : X ≤ Y) (v : E →+* K) : spanAt X v ≤ spanAt Y v := Submodule.span_mono (Set.image_mono h)

theorem atPlace_mem_spanAt {x : ι → E} (hx : x ∈ Submodule.span E (X : Set (ι → E))) (v : E →+* K) :
    atPlace v x ∈ spanAt X v :=
  (Submodule.span_le (p := (spanAt X v).comap (atPlace v))).2 (fun y hy => Submodule.subset_span ⟨y, hy, rfl⟩) hx

theorem spanAt_span (s : Set (ι → E)) (v : E →+* K) :
    spanAt (Submodule.span (𝓞 E) s) v = Submodule.span K (atPlace v '' s) :=
  Submodule.span_eq_span (Submodule.image_span_subset_span (σ₁₂ := v.comp (algebraMap (𝓞 E) E))
      { atPlace v with map_smul' a := map_smulₛₗ (atPlace v) (a : E) } s)
    ((Set.image_mono Submodule.subset_span).trans Submodule.subset_span)

/-- A matrix with values in `X_E` has values in `X ⊗_v K` at the place `v`. -/
theorem map_mulVec_mem_spanAt [Fintype κ] {A : Matrix ι κ E}
    (h : LinearMap.range A.mulVecLin ≤ Submodule.span E (X : Set (ι → E))) (v : E →+* K) (y : κ → K) :
    A.map v *ᵥ y ∈ spanAt X v := by
  classical
  rw [← Finset.univ_sum_single y, mulVec_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  have smul_mem := (spanAt X v).smul_mem (y j) (atPlace_mem_spanAt (h ⟨Pi.single j 1, rfl⟩) v)
  rwa [mulVecLin_apply, atPlace_mulVec, atPlace_single, map_one, ← mulVec_smul, ← Pi.single_smul', smul_eq_mul,
    mul_one] at smul_mem

theorem finrank_spanAt [Fintype ι] (X : Submodule (𝓞 E) (ι → E)) (v : E →+* K) :
    finrank K (spanAt X v) = moduleRank X := by
  let := v.toAlgebra
  let b := Module.finBasis E (Submodule.span E (X : Set (ι → E)))
  have hb : LinearIndependent K fun i => atPlace v (b i : ι → E) :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _))
  have e : spanAt X v = Submodule.span K (Set.range fun i => atPlace v (b i : ι → E)) := by
    refine le_antisymm ((spanAt_eq X v).trans_le (Submodule.span_le.2 ?_)) (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, hx, rfl⟩
      have := congrArg (fun y => atPlace v y.1) (b.sum_repr ⟨x, Submodule.subset_span hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smulₛₗ] at this
      exact this ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact atPlace_mem_spanAt (b i).2 v
  rw [e, finrank_span_eq_card hb, Fintype.card_fin, moduleRank]

/-! ## The real span `X_v` -/

theorem realSpan_le_spanAt (X : Submodule (𝓞 E) (ι → E)) (v : Place E 𝕜) :
    realSpan X v ≤ (spanAt X v).restrictScalars ℝ := Submodule.span_le_restrictScalars ..

theorem star_eq_of_mem_realSpan {v : Place E 𝕜} (hv : star v = v) {x : ι → 𝕜} (hx : x ∈ realSpan X v) :
    star x = x := by
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨y, -, rfl⟩ := h; rw [← atPlace_star, hv]
  | _ => simp_all

theorem exists_eq_add_I_smul {v : Place E 𝕜} {x : ι → 𝕜} (hx : x ∈ spanAt X v) :
    ∃ a ∈ realSpan X v, ∃ b ∈ realSpan X v, x = a + (RCLike.I : 𝕜) • b := by
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 hx
  have m (r : Fin n → ℝ) : ∑ i, r i • (y i).1 ∈ realSpan X v :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (y i).2)
  refine ⟨_, m fun i => RCLike.re (c i), _, m fun i => RCLike.im (c i), ?_⟩
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← add_smul,
    mul_comm RCLike.I, RCLike.re_add_im]

variable [NumberField E]

/-- At a complex place `X_v = X ⊗_v ℂ`. -/
theorem realSpan_eq_spanAt {v : Place E 𝕜} (hv : star v ≠ v) (X : Submodule (𝓞 E) (ι → E)) :
    realSpan X v = (spanAt X v).restrictScalars ℝ := by
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 E, RCLike.im (v a) ≠ 0 := by
    by_contra! h
    exact hv (IsLocalization.ringHom_ext (𝓞 E)⁰ (RingHom.ext fun a => RCLike.conj_eq_iff_im.2 (h a)))
  refine (realSpan_le_spanAt X v).antisymm fun z hz => ?_
  obtain ⟨x, hx, y, hy, rfl⟩ := exists_eq_add_I_smul hz
  refine add_mem hx ((Submodule.smul_mem_iff _ ha).1 ?_)
  have e : RCLike.im (v a) • (RCLike.I : 𝕜) • y = v a • y - RCLike.re (v a) • y := by
    simp only [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, eq_sub_iff_add_eq', ← add_smul, RCLike.re_add_im]
  refine e ▸ sub_mem ?_ (Submodule.smul_mem _ _ hy)
  clear e hz
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z, hz, rfl⟩ := h
    exact Submodule.subset_span ⟨a • z, X.smul_mem a hz, map_smulₛₗ (atPlace v) (a : E) z⟩
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [smul_add]; exact add_mem h₁ h₂
  | smul r _ _ h₁ => rw [smul_comm]; exact Submodule.smul_mem _ r h₁

/-- `X_v` is `X ⊗_v 𝕜` at a complex place, and consists of its real vectors at a real place. -/
theorem mem_realSpan {v : Place E 𝕜} {x : ι → 𝕜} :
    x ∈ realSpan X v ↔ x ∈ spanAt X v ∧ (star v = v → star x = x) := by
  rcases em' (star v = v) with hv | hv
  · simp [realSpan_eq_spanAt hv, hv]
  refine ⟨fun h => ⟨realSpan_le_spanAt X v h, fun _ => star_eq_of_mem_realSpan hv h⟩, fun ⟨h, hx⟩ => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_eq_add_I_smul h
  have hI := hx hv
  rw [star_add, star_smul, star_eq_of_mem_realSpan hv ha, star_eq_of_mem_realSpan hv hb, add_right_inj,
    RCLike.star_def, RCLike.conj_I, neg_smul, neg_eq_iff_add_eq_zero, ← two_smul 𝕜, smul_eq_zero_iff_right two_ne_zero]
    at hI
  rwa [hI, add_zero]

/-! ## All places -/

/-- The places are linearly independent on `𝓞`. -/
theorem linearIndependent_places : LinearIndependent 𝕜 fun (v : Place E 𝕜) (a : 𝓞 E) => v a :=
  (linearIndependent_monoidHom (𝓞 E) 𝕜).comp (fun v : Place E 𝕜 => (v.comp (algebraMap (𝓞 E) E) : 𝓞 E →+* 𝕜))
    fun _ _ e => IsLocalization.ringHom_ext (𝓞 E)⁰ (RingHom.ext fun x => congr($e x))

/-- The span of an `𝓞`-module in `⊕_v 𝕜^ι` is the sum of its spans at the places. -/
theorem mem_span_places {x : Place E 𝕜 → ι → 𝕜} :
    x ∈ Submodule.span 𝕜 ((fun y v => atPlace v y) '' X) ↔ ∀ v, x v ∈ spanAt X v := by
  classical
  refine ⟨fun h v => ?_, fun h => ?_⟩
  · have proj := Submodule.apply_mem_span_image_of_mem_span (LinearMap.proj v : (Place E 𝕜 → ι → 𝕜) →ₗ[𝕜] ι → 𝕜) h
    rwa [Set.image_image] at proj
  rw [← Finset.univ_sum_single x]
  refine sum_mem fun v _ => Submodule.mem_comap.1 (Submodule.span_le.2
    (?_ : _ ⊆ (Submodule.comap (LinearMap.single 𝕜 (fun _ => ι → 𝕜) v) _ : Set (ι → 𝕜))) (spanAt_eq X v ▸ h v))
  rintro _ ⟨y, hy, rfl⟩
  let f : (Place E 𝕜 → 𝕜) →ₗ[𝕜] Place E 𝕜 → ι → 𝕜 := .pi fun w => (LinearMap.proj w).smulRight (atPlace w y)
  have hc : Pi.single v 1 ∈ Submodule.span 𝕜 (Set.range (flip fun (v : Place E 𝕜) (a : 𝓞 E) => v a)) :=
    span_flip_eq_top_iff_linearIndependent.2 (linearIndependent_places (E := E) (𝕜 := 𝕜)) ▸ Submodule.mem_top
  have e : Pi.single v (atPlace v y) = f (Pi.single v 1) := funext fun w => by
    by_cases hw : w = v <;> simp [f, hw]
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.single_apply, e]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span f hc)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨a • y, X.smul_mem a hy, funext fun v => map_smulₛₗ (atPlace v) (a : E) y⟩

/-- Its real span consists of the families that are invariant under conjugation. -/
theorem mem_realSpan_places {x : Place E 𝕜 → ι → 𝕜} :
    x ∈ Submodule.span ℝ ((fun y v => atPlace v y) '' X) ↔ (∀ v, x v ∈ spanAt X v) ∧ ∀ v, x (star v) = star (x v) := by
  rw [← mem_span_places]
  refine ⟨fun h => ⟨Submodule.span_le_restrictScalars ℝ 𝕜 _ h, ?_⟩, fun ⟨h, hx⟩ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨y, -, rfl⟩ := h; exact fun _ => rfl
    | _ => simp_all
  obtain ⟨n, c, y, e⟩ := Submodule.mem_span_set'.1 h
  have real_part : x = ∑ i, RCLike.re (c i) • (y i).1 := by
    choose z _ hz using fun i => (y i).2
    ext v j
    have at_v := congrFun₂ e v j
    have at_conj := congrArg star ((congrFun₂ e (star v) j).trans (congrFun (hx v) j))
    simp only [← hz, Finset.sum_apply, Pi.smul_apply, atPlace_apply, smul_eq_mul, Pi.star_apply, RCLike.conj_conj,
      star_sum, star_mul', RingHom.star_apply, RCLike.real_smul_eq_coe_mul, RCLike.re_eq_add_conj, add_div,
      div_mul_eq_mul_div, add_mul, Finset.sum_add_distrib, ← Finset.sum_div, RCLike.star_def] at at_v at_conj ⊢
    rw [at_v, at_conj, add_halves]
  exact real_part ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (y i).2)

/-- The images of `E^ι` span `⊕_v 𝕜^ι`. -/
theorem span_atPlace [Fintype ι] :
    Submodule.span 𝕜 (Set.range fun (x : ι → E) (v : Place E 𝕜) => atPlace v x) = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  rw [← Set.image_univ, ← Submodule.top_coe (R := 𝓞 E), mem_span_places]
  refine fun v => Submodule.span_mono ?_ ((Pi.basisFun 𝕜 ι).mem_span (x v))
  rintro _ ⟨i, rfl⟩
  exact ⟨Pi.single i 1, trivial, show atPlace v _ = _ by simp [atPlace_single]⟩

variable [AllPlaces E 𝕜]

/-- Vectors that are independent over `ℚ` are independent over `𝕜` in `⊕_v 𝕜^ι`. -/
theorem linearIndependent_atPlaces [Fintype ι] {w : κ → ι → E} (hw : LinearIndependent ℚ w) :
    LinearIndependent 𝕜 fun k (v : Place E 𝕜) => atPlace v (w k) := by
  have hs := hw.linearIndepOn_id
  let b := Basis.extend hs
  have := FiniteDimensional.fintypeBasisIndex b
  have hb : LinearIndependent 𝕜 fun k (v : Place E 𝕜) => atPlace v (b k) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (span_atPlace.ge.trans (Submodule.span_le.2 ?_)) ?_
    · rintro _ ⟨x, rfl⟩
      have e : (fun v : Place E 𝕜 => atPlace v x) = ∑ i, (b.repr x i : 𝕜) • fun v : Place E 𝕜 => atPlace v (b i) := by
        conv_lhs => rw [← b.sum_repr x]
        ext
        simp only [atPlace_apply, Finset.sum_apply, Pi.smul_apply, map_sum, Rat.smul_def, map_mul, map_ratCast,
          smul_eq_mul]
      exact Set.mem_of_eq_of_mem e <| sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [← finrank_eq_card_basis b]
      simp [finrank_pi_fintype, card_place, mul_comm]
  simpa [b, Function.comp_def] using
    hb.comp (fun k => ⟨w k, hs.subset_extend _ ⟨k, rfl⟩⟩) fun _ _ e => hw.injective congr(($e).1)

/-- A family on the places whose pairings with a basis of `E` are rational comes from an element of `E`. -/
theorem exists_eq_of_sum_rat [Fintype ι] (b : Basis ι ℚ E) {t : Place E 𝕜 → 𝕜}
    (h : ∀ i, ∃ q : ℚ, ∑ v, v (b i) * t v = q) : ∃ x : E, ∀ v, t v = v x := by
  classical
  choose q hq using h
  let x := ∑ i, q i • b.traceDual i
  have on_basis (i) : ∑ v, (t v - v x) * v (b i) = 0 := by
    have trace : Algebra.trace ℚ E (x * b i) = q i := by
      simp [x, Finset.sum_mul, Basis.trace_traceDual_mul]
    simp only [sub_mul, Finset.sum_sub_distrib, ← map_mul, ← trace_eq_sum, trace, mul_comm (t _), hq, sub_self]
  refine ⟨x, fun v => sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_places (𝕜 := 𝕜))
    (fun v => t v - v x) (funext fun a => ?_) v)⟩
  rw [Finset.sum_apply, Pi.zero_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← b.sum_repr a]
  simp only [map_sum, Rat.smul_def, map_mul, map_ratCast, Finset.mul_sum, mul_left_comm (_ - _)]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, on_basis, mul_zero, Finset.sum_const_zero]

/-- The same for the means over the real places. -/
theorem exists_eq_of_mean_rat [IsTotallyReal E] {t : Place E → ℝ}
    (h : ∀ a : E, ∃ q : ℚ, mean (fun v => v a * t v) = q) : ∃ x : E, ∀ v, t v = v x :=
  exists_eq_of_sum_rat (finBasis ℚ E) fun i => (h _).elim fun q hq =>
    ⟨q * finrank ℚ E, by simpa using (div_eq_iff degree_pos.ne').1 hq⟩

end QL
