/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Printed.Schur
public import QL.P04.Hybrid.Forget
public import QL.P04.StoredState
import QL.Prob.Measure.Kernel
import QL.P04.Hybrid.Haar
import QL.P04.Prelim.Lattice
public import QL.P04.Printed.Operator
import QL.Prob.Measure.Bounded
public import QL.Num.Special.Numbers

/-! # Paper 4, Section 3 as printed: families of sublattices, hybrid distributions, Lemmas 3.3, 3.4, (3.5)

The spaces `𝒱_(≥j)` and their blocks are subspaces of one space `(ℝ^n)^k ⊕ ℝ`; a block `i < j` has the lattice `0`. -/

public section

namespace QL.P04.Printed

open MeasureTheory ProbabilityTheory Matrix Real Euclid Module
open scoped MatrixOrder InnerProductSpace

variable {k n : ℕ} (q : ℕ) [NeZero q] (B : Matrix (Fin n) (Fin n) ℝ) {L : ℕ → Submodule ℤ (Amb k n)}

/-! ## Bases -/

variable {ι κ ρ : Type} {B} {F : Fam n ι}

theorem inner_place (i j : ℕ) (u w) :
    ⟪(place i u : Amb k n), place j w⟫_ℝ = if i = j ∧ i < k then ⟪u, w⟫_ℝ else 0 := by
  simp only [place, PiLp.inner_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial, mul_ite, Fam.sum_lev, mul_zero]
  by_cases h : i = j <;> by_cases hi : i < k <;> simp [h, hi, Ne.symm]

theorem norm_place {i : ℕ} (hi : i < k) (u : EuclideanSpace ℝ (Fin n)) : ‖(place i u : Amb k n)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_place, ite_eq_left ⟨rfl, hi⟩,
    real_inner_self_eq_norm_sq]

theorem inner_place_last (i : ℕ) (u) : ⟪(place i u : Amb k n), last⟫_ℝ = 0 := by
  simp [place, last, EuclideanSpace.inner_single_right]

theorem le_space (i : ℕ) : linearSpan (L i) ≤ Space L := Submodule.span_mono (le_iSup L i)

private theorem mem_full {i : ℕ} {x : Amb k n} (hx : x ∈ full B i) :
    (∃ u, x = place i u) ∨ i = k ∧ ∃ c : ℤ, x = c • last := by
  unfold full at hx
  split_ifs at hx with lt top
  · obtain ⟨u, -, rfl⟩ := hx
    exact .inl ⟨u, rfl⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact .inr ⟨top, c, rfl⟩
  · exact .inl ⟨0, hx.trans (map_zero _).symm⟩

/-- Different blocks are orthogonal. -/
private theorem isOrtho_full {i j : ℕ} (ne : i ≠ j) :
    linearSpan (full B i : Submodule ℤ (Amb k n)) ⟂ linearSpan (full B j) := by
  refine Submodule.isOrtho_span.2 fun x hx y hy => ?_
  rcases mem_full hx with ⟨u, rfl⟩ | ⟨hi, c, rfl⟩ <;> rcases mem_full hy with ⟨w, rfl⟩ | ⟨hj, d, rfl⟩
  · simp [inner_place, ne]
  · simp [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, inner_place_last]
  · simp [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, real_inner_comm (place _ _), inner_place_last]
  · exact absurd (hi.trans hj.symm) ne

/-- The spaces `V_i` of different blocks are orthogonal. -/
theorem IsFam.isOrtho (h : IsFam B L) {i j : ℕ} (ne : i ≠ j) : linearSpan (L i) ⟂ linearSpan (L j) :=
  (isOrtho_full ne).mono (Submodule.span_mono (h i).le) (Submodule.span_mono (h j).le)

theorem IsFam.eq_bot_of_lt (h : IsFam B L) {i : ℕ} (lt : k < i) : L i = ⊥ :=
  le_bot_iff.1 ((h i).le.trans_eq ((ite_eq_right lt.le.not_gt).trans (ite_eq_right lt.ne')))

theorem IsFam.isOrtho_space (h : IsFam B L) {i : ℕ} (none : L i = ⊥) : linearSpan (full B i) ⟂ Space L := by
  refine .symm (Submodule.span_le.2 (iSup_le (a := (linearSpan (full B i))ᗮ.restrictScalars ℤ) fun j x hx => ?_))
  obtain rfl | ne := eq_or_ne j i
  · exact (none.le hx : x = 0) ▸ zero_mem _
  · exact isOrtho_full ne (Submodule.subset_span ((h j).le hx))

namespace Bases

variable (h : Bases B L F)
include h

theorem mem (a : ι) : vec k B F a ∈ L (F.lev a) := h.span _ ▸ Submodule.subset_span ⟨a, rfl, rfl⟩

theorem mem_space (a : ι) : vec k B F a ∈ Space L := le_space _ (Submodule.subset_span (h.mem a))

theorem inner_vec (a b : ι) : ⟪vec k B F a, vec k B F b⟫_ℝ = F.gram k B a b := by
  rw [vec, vec, Fam.gram, of_apply]
  rcases (h.lev_le a).lt_or_eq with ha | ha <;> rcases (h.lev_le b).lt_or_eq with hb | hb
  · rw [ite_eq_left ha, ite_eq_left hb, inner_place]
    simp [ha, ha.ne, point, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  · simp [ha, hb, ha.ne, inner_place_last]
  · simp [ha, hb, hb.ne', real_inner_comm (place _ _), inner_place_last]
  · simp [ha, hb, last]

theorem linearSpan_eq (i : ℕ) : linearSpan (L i) = .span ℝ (vec k B F '' {a | F.lev a = i}) := by
  rw [h.span, linearSpan, Submodule.span_span_of_tower]

/-- The basis vectors of the other blocks are orthogonal to `V_i`. -/
theorem proj_eq_zero {i : ℕ} {W : Submodule ℝ (Amb k n)} (le : W ≤ linearSpan (L i)) {a : ι} (ha : F.lev a ≠ i) :
    proj W (vec k B F) a = 0 := by
  refine Printed.proj_eq_zero (le.trans (h.linearSpan_eq i).le) ?_
  rintro _ ⟨b, rfl, rfl⟩
  exact (h.inner_vec a b).trans (ite_eq_right ha)

/-- The family of the basis vectors `e a`. -/
theorem comap {L' : ℕ → Submodule ℤ (Amb k n)} {e : κ → ι} (he : e.Injective)
    (span : ∀ i, L' i = .span ℤ (vec k B F '' {a ∈ Set.range e | F.lev a = i})) : Bases B L' (F.comap e) := by
  refine ⟨h.toValid.comap he, h.unit, fun i => (span i).trans (congrArg _ (Set.ext fun x => ?_))⟩
  exact ⟨fun ⟨_, ⟨⟨a, rfl⟩, ha⟩, e⟩ => ⟨a, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨_, ⟨⟨a, rfl⟩, ha⟩, e⟩⟩

/-- Only basis vectors of block `j` are left out; those that are kept generate `Λ'`. -/
theorem comap_update {j : ℕ} {Λ'} {e : κ → ι} (he : e.Injective) (out : ∀ a ∉ Set.range e, F.lev a = j)
    (kept : Λ' = .span ℤ (vec k B F '' {a ∈ Set.range e | F.lev a = j})) :
    Bases B (Function.update L j Λ') (F.comap e) := by
  refine h.comap he fun i => ?_
  obtain rfl | hi := eq_or_ne i j
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hi, h.span]
    congr 2
    exact Set.ext fun a => (and_iff_right_of_imp fun ha => by_contra fun c => hi (ha.symm.trans (out a c))).symm

/-- Block `j` is left out. -/
theorem comap_bot {j : ℕ} {e : κ → ι} (he : e.Injective) (range : ∀ a, a ∈ Set.range e ↔ F.lev a ≠ j) :
    Bases B (Function.update L j ⊥) (F.comap e) :=
  h.comap_update he (fun a c => not_not.1 ((range a).not.1 c))
    (Submodule.span_eq_bot.2 (Set.forall_mem_image.2 fun a ha => absurd ha.2 ((range a).1 ha.1))).symm

theorem space_eq : Space L = .span ℝ (Set.range (vec k B F)) := by
  refine le_antisymm (Submodule.span_le.2 fun x hx => ?_) (Submodule.span_le.2 fun _ ⟨a, e⟩ => e ▸ h.mem_space a)
  refine (iSup_le fun i => ?_ : ⨆ i, L i ≤ (Submodule.span ℝ (Set.range (vec k B F))).restrictScalars ℤ) hx
  exact (h.span i).le.trans (Submodule.span_le.2 fun _ ⟨a, _, e⟩ => Submodule.subset_span ⟨a, e⟩)

variable [Fintype ι]

theorem linearIndependent : LinearIndependent ℝ (vec k B F) :=
  have e : gram ℝ (vec k B F) = F.gram k B := Matrix.ext h.inner_vec
  linearIndependent_of_posDef_gram (e ▸ h.posDef_gram h.unit)

theorem frames : Frames (Space L) (vec k B F) := frames_span h.linearIndependent h.space_eq

theorem eq_bot_iff {i : ℕ} : L i = ⊥ ↔ ∀ a, F.lev a ≠ i := by
  rw [h.span, Submodule.span_eq_bot, Set.forall_mem_image]
  exact forall_congr' fun a => imp_congr_right fun _ => iff_false_intro (h.linearIndependent.ne_zero a)

theorem toFrom {j : ℕ} (hL : ∀ i ≤ k, L i = ⊥ ↔ i < j) : F.From k j :=
  ⟨h.toValid, fun a => not_lt.1 fun lt => h.eq_bot_iff.1 ((hL _ (h.lev_le a)).2 lt) a rfl,
    fun i hi hk => by_contra fun none => hi.not_gt ((hL i hk).1 (h.eq_bot_iff.2 (not_exists.1 none)))⟩

section Level

variable {i : ℕ} {e : ρ → ι} (he : F.Lists i e)
include he

omit [Fintype ι] in
theorem span_lists : L i = .span ℤ (Set.range (vec k B F ∘ e)) := by
  rw [h.span, he.image]

theorem frames_lists : Frames (linearSpan (L i)) (vec k B F ∘ e) :=
  frames_span (h.linearIndependent.comp e he.inj) (by rw [h.span_lists he, linearSpan, Submodule.span_span_of_tower])

/-- The Schur complement onto block `i` in coordinates. -/
theorem gramOp_schur [Fintype ρ] [DecidableEq ι] [DecidableEq ρ] (Ω) :
    gramOp (proj (linearSpan (L i)) (vec k B F ∘ e)) (schur (linearSpan (L i)) Ω) =
      sch e (gramOp (proj (Space L) (vec k B F)) Ω) :=
  h.frames.gramOp_schur (h.frames_lists he) (le_space i) he.inj
    (fun a ha => h.proj_eq_zero le_rfl (mt (he.onto a) ha)) Ω

omit [Fintype ι] in
theorem gramOp_one_lists : gramOp (proj (linearSpan (L i)) (vec k B F ∘ e)) 1 = (F.gram k B).submatrix e e := by
  ext a b
  rw [gramOp_apply, inner_proj, one_apply_eq_self, coe_proj (Submodule.subset_span (he.lev b ▸ h.mem (e b)))]
  exact h.inner_vec ..

end Level

private theorem inner_int {y : Amb k n} {i : ℕ} {m : ι → ℤ} (hy : ∀ a, F.lev a = i → ⟪vec k B F a, y⟫_ℝ = m a) {w}
    (hw : w ∈ L i) : ∃ c : F.At i → ℤ, w = ∑ a, c a • vec k B F a ∧ ⟪w, y⟫_ℝ = (∑ a, c a * m a : ℤ) := by
  classical
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (h.span_lists (F.lists_val i) ▸ hw)
  exact ⟨c, rfl, by simp [sum_inner, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_left, fun a : F.At i => hy a a.2]⟩

private theorem mem_dualGroup (y : Space L) : y ∈ dualGroup L ↔ ∀ a ∉ {a | F.lev a = k},
    (round (dualCoords (innerₗ _) (proj (Space L) (vec k B F)) y a) : ℝ) = dualCoords (innerₗ _)
      (proj (Space L) (vec k B F)) y a := by
  simp only [dualCoords_apply, innerₗ_apply_apply, inner_proj]
  refine ⟨fun hy a ha => ?_, fun hy i hi w hw => ?_⟩
  · obtain ⟨z, hz⟩ := hy _ ((h.lev_le a).lt_of_ne ha) _ (h.mem a)
    rw [hz, round_intCast]
  · obtain ⟨c, -, e⟩ := h.inner_int (fun a ha => (hy a (ha.trans_lt hi).ne).symm) hw
    exact ⟨_, e⟩

omit [NeZero q] in
private theorem blocks_eq {y : Amb k n} (hy : ∀ a, F.lev a ≠ k → (round ⟪vec k B F a, y⟫_ℝ : ℝ) = ⟪vec k B F a, y⟫_ℝ) :
    Function.uncurry '' Set.univ.pi (homs q B L y) = F.blocks k q fun a => ⟪vec k B F a, y⟫_ℝ := by
  have hv {i : Fin k} {a} (ha : F.lev a = i) : vec k B F a = place i (point B (F.u a)) := by
    rw [vec, ite_eq_left (ha.trans_lt i.2), ha]
  ext A
  refine ⟨?_, fun H => ⟨A.curry, fun i _ z hz m hm => ?_, rfl⟩⟩
  · rintro ⟨A, H, rfl⟩ i a ha
    exact H i trivial _ (hv ha ▸ ha ▸ h.mem a) _ (hv ha ▸ (hy a (ha.trans_lt i.2).ne).symm)
  obtain ⟨c, e, e'⟩ := h.inner_int (fun a ha => (hy a (ha.trans_lt i.2).ne).symm) hz
  obtain rfl : z = ∑ a, c a • F.u a := by
    have real : (fun r => (z r : ℝ)) ᵥ* B = (fun r => ((∑ a, c a • F.u a) r : ℝ)) ᵥ* B := funext fun r => by
      simpa [fun a : F.At i => hv a.2, place, point, vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc,
        Finset.sum_comm (γ := F.At i)] using congrArg (· (.inl (i, r))) e
    exact funext fun r => Int.cast_injective (α := ℝ)
      (congrFun (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 h.unit) real) r)
  rw [← Int.cast_injective (α := ℝ) (e'.symm.trans hm)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← H i a a.2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => mul_left_comm ..

omit h in
/-- PAPER. P04 Appendix A.2: the condition `Fam.Valid.primitive` says that the sublattices are primitive (conversely:
`IsFam.exists_bases`). -/
theorem isFam (h : Bases B L F) : IsFam B L := fun i => by
  classical
  by_cases h0 : L i = ⊥
  · exact h0 ▸ isSaturated_bot _
  obtain ⟨a, rfl⟩ := not_forall_not.1 (h.eq_bot_iff.not.1 h0)
  rcases (h.lev_le a).lt_or_eq with hk | hk
  swap
  · have : L (F.lev a) = full B (F.lev a) := by
      rw [full, ite_eq_right hk.not_lt, ite_eq_left hk, h.span, ← show vec k B F a = last from ite_eq_right hk.not_lt,
        ← Set.image_singleton]
      congr 2
      exact Set.ext fun b => ⟨fun hb => h.top _ _ (hb.trans hk) hk, fun hb => congrArg _ hb⟩
    exact this ▸ isSaturated_self _
  have hv (b : F.At (F.lev a)) : vec k B F b = place (F.lev a) (point B (F.u b)) := by
    rw [vec, ite_eq_left (b.2.trans_lt hk), b.2]
  rw [full, ite_eq_left hk, h.span_lists (F.lists_val _)]
  refine ⟨Submodule.span_le.2 fun _ ⟨b, e⟩ => ⟨_, mem_rowLat_iff.2 ⟨F.u b, rfl⟩, (hv b).symm.trans e⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ hs
  obtain ⟨z, hz⟩ := mem_rowLat_iff.1 hx
  rw [linearSpan, Submodule.span_span_of_tower, Submodule.mem_span_range_iff_exists_fun] at hs
  obtain ⟨t, ht⟩ := hs
  obtain ⟨w, hw⟩ := h.primitive
  have real : (∑ b, t b • fun r => (F.u b r : ℝ)) ᵥ* B = (fun r => (z r : ℝ)) ᵥ* B := funext fun r => by
    simpa [hv, place, point, hz, sum_vecMul, smul_vecMul] using congrArg (· (.inl (⟨_, hk⟩, r))) ht
  have int (b : F.At (F.lev a)) : t b = (w b ⬝ᵥ z : ℤ) := by
    have dual (c : F.At (F.lev a)) : ((fun r => (w b r : ℝ)) ⬝ᵥ fun r => F.u c r) = if b = c then 1 else 0 := by
      simpa [dotProduct, Subtype.ext_iff] using
        congrArg (Int.cast : ℤ → ℝ) (hw b c (b.2.trans c.2.symm) (b.2.trans_lt hk))
    have := congrArg ((fun r => (w b r : ℝ)) ⬝ᵥ ·)
      (vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 h.unit) real)
    simp only [dotProduct_sum, dotProduct_smul, dual] at this
    simpa [dotProduct] using this
  refine ht ▸ Submodule.sum_mem _ fun b _ => ?_
  rw [int, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- Definition 3.1 (b) in coordinates. -/
theorem hybrid_eq [DecidableEq ι] (Ω) : hybrid q B Ω = P04.hybrid k q F (gramOp (proj (Space L) (vec k B F)) Ω) := by
  obtain ⟨b, e⟩ := h.frames
  have law := e ▸ dgauss_map b (isClosed_dualGroup L) (e ▸ h.mem_dualGroup) .addHaar Ω
  have m := (continuous_dualCoords (proj (Space L) (vec k B F))).measurable
  rw [P04.hybrid_eq, ← law, Measure.bind_map _ m Fam.measurable_given]
  refine Measure.bind_congr_right ((ae_of_ae_map m.aemeasurable (law ▸ ae_dgauss_int _ _)).mono fun y hy => ?_)
  have hc : dualCoords (innerₗ _) (proj (Space L) (vec k B F)) y = fun a => ⟪vec k B F a, y.1⟫_ℝ :=
    funext fun a => inner_proj _ a y
  rw [hc] at hy
  beta_reduce
  rw [← uniformOn_pi, uniformOn_map_bijOn (Function.uncurry_injective.injOn.bijOn_image), h.blocks_eq q hy,
    Fam.given, hc]
  congr 1
  by_cases top : ∃ t, F.lev t = k
  · obtain ⟨t, ht⟩ := top
    rw [ite_eq_right fun e => h.eq_bot_iff.1 e t ht, h.toValid.last_of_eq ht, vec, ite_eq_right ht.not_lt]
  · rw [Fam.last_of_ne (not_exists.1 top), ite_eq_left (h.eq_bot_iff.2 (not_exists.1 top))]

end Bases

/-- Definition 3.8 in coordinates. -/
theorem Bases.accept_eq {P : Par} (O : Oracle P.Query) {B} {L : ℕ → Submodule ℤ (Amb P.k P.n)} {F : Fam P.n ι}
    [Fintype ι] [DecidableEq ι] (h : Bases B L F) {H} (hH : IsPosDef H) :
    accept O B H = P.accept O F (gramOp (proj (Space L) (vec P.k B F)) H) := by
  obtain ⟨b, e⟩ := h.frames
  rw [Par.accept, ← e, ← wishart_map b _ hH, e,
    integral_map (measurable_gramOp _).aemeasurable (Par.measurable_acc_hybrid F).aestronglyMeasurable]
  simp only [accept, h.hybrid_eq P.q]

/-- PAPER. P04 Appendix A.2: the hybrid distribution of Definition 3.1 (b) and the number of Definition 3.8 are those of
the bases `F` and the Gram matrix `G`. -/
theorem Bases.of_isGram {P : Par} (O : Oracle P.Query) {B} {L : ℕ → Submodule ℤ (Amb P.k P.n)} {F : Fam P.n ι}
    [Fintype ι] [DecidableEq ι] (h : Bases B L F) {H : Space L →L[ℝ] Space L} (hH : IsPosDef H) {G}
    (hG : IsGram B H F G) :
    hybrid P.q B H = P04.hybrid P.k P.q F G ∧ accept O B H = P.accept O F G := by
  obtain rfl : G = gramOp (proj (Space L) (vec P.k B F)) H := Matrix.ext hG
  exact ⟨h.hybrid_eq P.q H, h.accept_eq O hH⟩

private theorem bases_bot (hB : IsUnit B.det) (h : L = ⊥) : Bases B L (⟨nofun, nofun, nofun⟩ : Fam n Empty) :=
  ⟨⟨nofun, nofun, nofun, nofun, nofun⟩, hB, fun _ => by simp [h, Set.eq_empty_of_isEmpty]⟩

/-- PAPER. P04 Definition 3.1: `ℛ_(k+1)` is the uniform distribution on the set of all samples. -/
theorem hybrid_bot (q : ℕ) [NeZero q] (hB : IsUnit B.det) (h : L = ⊥) (Ω : Space L →L[ℝ] Space L) :
    hybrid q B Ω = uniformSample k n q :=
  ((bases_bot hB h).hybrid_eq q Ω).trans (hybrid_empty ..)

/-- PAPER. P04 Definition 3.8: `a_(k+1) = acc(ℛ_(k+1))`. -/
theorem accept_bot {P : Par} (O : Oracle P.Query) {B} (hB : IsUnit B.det) {L : ℕ → Submodule ℤ (Amb P.k P.n)}
    (h : L = ⊥) {H : Space L →L[ℝ] Space L} (hH : IsPosDef H) : accept O B H = P.acc O (uniformSample P.k P.n P.q) :=
  ((bases_bot hB h).accept_eq O hH).trans Par.accept_empty

/-- PAPER. P04 Lemma 3.4, the case `j = k`: nothing is left if block `k` is left out of a family that starts at `k`. -/
theorem IsFamily.update_top (h : IsFamily B L k) : Function.update L k ⊥ = ⊥ := funext fun i => by
  obtain lt | rfl | gt := lt_trichotomy i k
  · exact (Function.update_of_ne lt.ne ..).trans ((h.eq_bot i lt.le).2 lt)
  · exact Function.update_self ..
  · exact (Function.update_of_ne gt.ne' ..).trans (h.fam.eq_bot_of_lt gt)

variable (k B F) in
/-- The lattices `Λ_i` that the basis vectors generate. -/
@[expose]
noncomputable def _root_.QL.P04.Fam.lats (i : ℕ) : Submodule ℤ (Amb k n) := .span ℤ (vec k B F '' {a | F.lev a = i})

theorem _root_.QL.P04.Fam.Valid.bases (h : F.Valid k) (hB : IsUnit B.det) : Bases B (F.lats k B) F :=
  ⟨h, hB, fun _ => rfl⟩

theorem Bases.isFamily [Fintype ι] (h : Bases B L F) {j : ℕ} (hF : F.From k j) : IsFamily B L j := by
  refine ⟨h.isFam, fun i hi => h.eq_bot_iff.trans ⟨fun none => ?_, fun lt a e => lt.not_ge (e ▸ hF.le_lev a)⟩⟩
  exact not_le.1 fun le => not_exists.2 none (hF.onto i le hi)

/-! ## Existence of bases -/

/-- A primitive sublattice `N` of the lattice with the basis `m` has a basis that contains a basis of a given primitive
sublattice `N'` of `N`, together with homomorphisms to `ℤ` that are dual to it. -/
private theorem exists_dual {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : Fin n → E} (hm : LinearIndependent ℝ m) {N N' : Submodule ℤ E} (hN : IsSaturated N (.span ℤ (Set.range m)))
    (hN' : IsSaturated N' N) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u w : κ → Fin n → ℤ) (s : Set κ),
      N = .span ℤ (Set.range fun a => ∑ r, u a r • m r) ∧ N' = .span ℤ ((fun a => ∑ r, u a r • m r) '' s) ∧
        ∀ a b, w a ⬝ᵥ u b = if a = b then 1 else 0 := by
  obtain ⟨_, _, _, hb₂, hb₁⟩ := hN.exists_basis (isLat_span hm)
  obtain ⟨_, _, _, hc, hc'⟩ := hN'.exists_basis ((isLat_span hm).mono hN.le)
  let b₁ := hb₁.toBasis
  let b₂ := hb₂.toBasis
  let c := hc.toBasis
  let μ := Basis.span (hm.restrict_scalars' ℤ)
  let ϖ := b₂.constr ℤ (Sum.elim b₁ 0)
  have retract : ϖ ∘ₗ Submodule.inclusion hN.le = .id := b₁.ext fun i => by
    rw [LinearMap.comp_apply, show Submodule.inclusion hN.le (b₁ i) = b₂ (.inl i) from Subtype.ext (by simp [b₁, b₂])]
    simp [ϖ]
  have sum (a) : ∑ r, μ.repr (Submodule.inclusion hN.le (c a)) r • m r = c a := by
    simpa [μ, -Basis.sum_repr] using congrArg Subtype.val (μ.sum_repr (Submodule.inclusion hN.le (c a)))
  refine ⟨_, inferInstance, inferInstance, fun a => μ.repr (Submodule.inclusion hN.le (c a)),
    fun a r => c.repr (ϖ (μ r)) a, Set.range .inl, ?_, ?_, fun a b => ?_⟩
  · simpa only [sum] using ((isBasis_of_basis c).spannedLattice_eq).symm
  · simpa only [sum, ← Set.range_comp', c, hc.coe_toBasis] using! hc'.spannedLattice_eq.symm
  · have := congrArg (fun x => c.repr (ϖ x) a) (μ.sum_repr (Submodule.inclusion hN.le (c b)))
    rw [show ϖ (Submodule.inclusion hN.le (c b)) = c b from LinearMap.congr_fun retract _] at this
    simpa [dotProduct, mul_comm, Finsupp.single_apply, eq_comm (a := b), -Basis.sum_repr] using this

/-- A primitive sublattice of `ℤ x` is `0` or `ℤ x`. -/
private theorem eq_span_of_isSat {x : Amb k n} {N : Submodule ℤ (Amb k n)} (h : IsSaturated N (.span ℤ {x})) :
    N = .span ℤ {y | N ≠ ⊥ ∧ y = x} := by
  by_cases h0 : N = ⊥
  · simp [h0]
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h.le hy)
  have hx : x ∈ N := by
    refine h.mem _ (Submodule.mem_span_singleton_self x) ?_
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℝ).2 (left_ne_zero_of_smul y0)), Int.cast_smul_eq_zsmul]
    exact Submodule.subset_span hy
  simpa [h0] using h.le.antisymm ((Submodule.span_singleton_le_iff_mem ..).2 hx)

private theorem exists_level (hB : IsUnit B.det) (i : Fin (k + 1)) {N N' : Submodule ℤ (Amb k n)}
    (hN : IsSaturated N (full B i)) (hN' : IsSaturated N' N) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u w : κ → Fin n → ℤ) (s : Set κ),
      N = .span ℤ (Set.range (vec k B ⟨fun _ => i, 0, u⟩)) ∧ N' = .span ℤ (vec k B ⟨fun _ => i, 0, u⟩ '' s) ∧
        (i < k → ∀ a b, w a ⬝ᵥ u b = if a = b then 1 else 0) ∧ (i = k → Subsingleton κ) := by
  rcases (Nat.le_of_lt_succ i.2).lt_or_eq with hi | hi
  · have inj : LinearMap.ker (place (k := k) (n := n) i).toLinearMap = ⊥ := LinearMap.ker_eq_bot'.2 fun u hu =>
      norm_eq_zero.1 ((norm_place hi u).symm.trans (norm_eq_zero.2 hu))
    rw [full, ite_eq_left hi, linearImage, rowLat, Submodule.map_span, ← Set.range_comp] at hN
    obtain ⟨κ, _, _, u, w, s, span, span', dual⟩ :=
      exists_dual ((linearIndependent_rows (posDef_mul_transpose hB)).map' _ inj) hN hN'
    have e : vec k B ⟨fun _ => i, 0, u⟩ = fun a => ∑ r, u a r • place i (.toLp 2 (B r)) := funext fun a => by
      simp only [vec, hi, ite_true, ← map_zsmul, ← map_sum]
      congr 1
      ext r
      simp [point, vecMul, dotProduct]
    exact ⟨κ, inferInstance, inferInstance, u, w, s, e ▸ span, e ▸ span', fun _ => dual, fun e => (hi.ne e).elim⟩
  · rw [full, ite_eq_right hi.not_lt, ite_eq_left hi] at hN
    have e (κ : Type) : vec k B (⟨fun _ => i, 0, 0⟩ : Fam n κ) = fun _ => last := funext fun _ => ite_eq_right hi.not_lt
    refine ⟨{_u : Unit // N ≠ ⊥}, .ofFinite _, inferInstance, 0, 0, {_a | N' ≠ ⊥}, ?_, ?_, fun h => (hi.not_lt h).elim,
      fun _ => inferInstance⟩
    · rw [e]
      refine (eq_span_of_isSat hN).trans (congrArg _ (Set.ext fun y => ?_))
      exact ⟨fun h => ⟨⟨(), h.1⟩, h.2.symm⟩, fun ⟨a, h⟩ => ⟨a.2, h.symm⟩⟩
    · rw [e]
      refine (eq_span_of_isSat (hN'.trans hN)).trans (congrArg _ (Set.ext fun y => ?_))
      exact ⟨fun h => ⟨⟨(), ne_bot_of_le_ne_bot h.1 hN'.le⟩, h.1, h.2.symm⟩, fun ⟨_, h, h'⟩ => ⟨h, h'.symm⟩⟩

/-- Bases of the `Λ_i` that contain bases of given primitive sublattices `Λ'_i`. -/
private theorem IsFam.exists_bases_of_isSat (h : IsFam B L) (hB : IsUnit B.det) {L' : ℕ → Submodule ℤ (Amb k n)}
    (h' : ∀ i, IsSaturated (L' i) (L i)) : ∃ (ι : Type) (_ : Fintype ι) (F : Fam n ι) (s : Set ι), Bases B L F ∧
      ∀ i, L' i = .span ℤ (vec k B F '' {a ∈ s | F.lev a = i}) := by
  choose κ _ _ u w s span span' dual top using fun i : Fin (k + 1) => exists_level hB i (h i) (h' i)
  let F : Fam n (Σ i, κ i) := ⟨(·.1), fun a => Fintype.equivFin _ a.2, fun a => u a.1 a.2⟩
  have key {N : ℕ → Submodule ℤ (Amb k n)} (le : N ≤ L) {t : ∀ i, Set (κ i)}
      (e : ∀ i : Fin (k + 1), N i = .span ℤ (vec k B ⟨fun _ => i, 0, u i⟩ '' t i)) (i : ℕ) :
      N i = .span ℤ (vec k B F '' {a ∈ {a | a.2 ∈ t a.1} | F.lev a = i}) := by
    rcases lt_or_ge i (k + 1) with hi | hi
    · refine (e ⟨i, hi⟩).trans (congrArg _ (Set.ext fun x => ⟨fun ⟨a, ha, e⟩ => ⟨⟨_, a⟩, ⟨ha, rfl⟩, e⟩, ?_⟩))
      rintro ⟨⟨⟨j, _⟩, a⟩, ⟨ha, rfl⟩, e⟩
      exact ⟨a, ha, e⟩
    · rw [le_bot_iff.1 ((le i).trans_eq (h.eq_bot_of_lt hi)), eq_comm, Submodule.span_eq_bot]
      rintro _ ⟨a, ⟨-, rfl⟩, -⟩
      exact absurd a.1.2 hi.not_gt
  refine ⟨_, inferInstance, F, _, ⟨⟨fun a => Nat.le_of_lt_succ a.1.2, ?_, ?_, fun a => w a.1 a.2, ?_⟩, hB, fun i => ?_⟩,
    key (fun i => (h' i).le) span'⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ hi hj
    obtain rfl : i = j := Fin.ext (hi.trans hj.symm)
    exact congrArg _ ((top i hi).elim a b)
  · rintro ⟨i, a⟩ ⟨j, b⟩ e e'
    obtain rfl : i = j := Fin.ext e
    exact congrArg _ ((Fintype.equivFin _).injective (Fin.ext e'))
  · rintro ⟨i, a⟩ ⟨j, b⟩ e hi
    obtain rfl : i = j := Fin.ext e
    simpa using dual i hi a b
  · simpa using key le_rfl (t := fun _ => Set.univ) (fun i => by rw [Set.image_univ, ← span]) i

/-- PAPER. P04 Appendix A.2: every family of primitive sublattices has bases. -/
theorem IsFam.exists_bases (h : IsFam B L) (hB : IsUnit B.det) :
    ∃ (ι : Type) (_ : Fintype ι) (F : Fam n ι), Bases B L F :=
  have ⟨ι, finite, F, _, hF, _⟩ := h.exists_bases_of_isSat hB fun _ => isSaturated_self _
  ⟨ι, finite, F, hF⟩

theorem IsFam.isProb_hybrid (h : IsFam B L) (hB : IsUnit B.det) {Ω : Space L →L[ℝ] Space L} (hΩ : IsPosDef Ω) :
    IsProbabilityMeasure (hybrid q B Ω) := by
  classical
  obtain ⟨ι, _, F, hF⟩ := h.exists_bases hB
  rw [hF.hybrid_eq q]
  exact P04.isProb_hybrid hF.toValid (hF.frames.posDef_iff.2 hΩ)

section
variable {P : Par} {B : Matrix (Fin P.n) (Fin P.n) ℝ} {L : ℕ → Submodule ℤ (Amb P.k P.n)} (h : IsFam B L)
  (hB : IsUnit B.det) {H : Space L →L[ℝ] Space L}
include h hB

theorem IsFam.measurable_acc (O : Oracle P.Query) :
    Measurable fun Ω : Space L →L[ℝ] Space L => P.acc O (hybrid P.q B Ω) := by
  classical
  obtain ⟨ι, _, F, hF⟩ := h.exists_bases hB
  simp only [hF.hybrid_eq P.q]
  exact (Par.measurable_acc_hybrid F).comp (measurable_gramOp _)

theorem IsFam.acc_mem (O : Oracle P.Query) (hH : IsPosDef H) : P.acc O (hybrid P.q B H) ∈ Set.Icc (0 : ℝ) 1 :=
  have := h.isProb_hybrid P.q hB hH
  Par.acc_mem prob_le_one

omit h hB in
/-- PAPER. P04, after Definition 3.8: as `R ≥ dim 𝒱_(≥j)`, the operator `Ω` is singular with probability 0. -/
theorem IsFam.ae_posDef (h : IsFam B L) (hB : IsUnit B.det) (hH : IsPosDef H) :
    ∀ᵐ Ω ∂wishart P.R H, IsPosDef Ω := by
  classical
  obtain ⟨ι, _, F, hF⟩ := h.exists_bases hB
  obtain ⟨b, e⟩ := hF.frames
  have coords := Par.ae_posDef hF.toValid ((posDef_gramOp b).2 hH)
  rw [← wishart_map b _ hH] at coords
  exact (ae_of_ae_map (measurable_gramOp b).aemeasurable coords).mono fun _ => (posDef_gramOp b).1

omit h hB in
open Classical in
/-- PAPER. P04 Definition 3.8, the text after it: the convention `acc(ℛ_j(𝚲, Ω)) = 0` for singular `Ω` gives the same
number `a_j(𝚲, H)`. -/
theorem IsFam.accept_eq_posDef (h : IsFam B L) (hB : IsUnit B.det) (O : Oracle P.Query) (hH : IsPosDef H) :
    accept O B H = ∫ Ω, if IsPosDef Ω then P.acc O (hybrid P.q B Ω) else 0 ∂wishart P.R H :=
  integral_congr_ae ((h.ae_posDef hB hH).mono fun _ regular => (ite_eq_left regular).symm)

omit h hB in
/-- PAPER. P04 (3.5). -/
theorem IsFam.res_lower (h : IsFam B L) (hB : IsUnit B.det) (hH : IsPosDef H) (i : ℕ) :
    (wishart P.R H).real {Ω | ¬(P.n / (2 * π)) • schur (linearSpan (L i)) H ≤ schur (linearSpan (L i)) Ω} ≤
      exp (-P.n / 2) := by
  classical
  obtain ⟨ι, _, F, hF⟩ := h.exists_bases hB
  obtain ⟨b, e⟩ := hF.frames
  have coords := Par.res_lower hF.card_le ((posDef_gramOp b).2 hH) Subtype.val_injective
    (hF.card_at (one_le_two.trans P.two_le_n) i)
  rw [← wishart_map b _ hH, map_measureReal_apply (measurable_gramOp b)
    (by exact (measurableSet_loewner measurable_const (by fun_prop)).compl)] at coords
  simpa only [Set.preimage_ofPred_eq, ← (hF.frames_lists (F.lists_val i)).le_iff, map_smul,
    hF.gramOp_schur (F.lists_val i), ← e] using coords

end

/-! ## Lemma 3.3 -/

private theorem apply_mem_of_mem_tensOp {U W : Submodule ℝ (Amb k n)} {Λ : Submodule ℤ W} {Λ' : Submodule ℤ U} {z}
    (hz : z ∈ tensOp Λ (dual Λ')) {u} (hu : u ∈ Λ') : z u ∈ Λ := by
  refine (Submodule.span_le (p := Λ.comap ((ContinuousLinearMap.apply ℝ W u).toLinearMap.restrictScalars ℤ))).2 ?_ hz
  rintro _ ⟨w, hw, χ, hχ, rfl⟩
  obtain ⟨m, hm⟩ := (mem_dual.1 hχ).2 u hu
  have multiple : ⟪χ, u⟫_ℝ • w ∈ Λ := by
    rw [hm, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ hw
  exact multiple

/-- The shear `S_z` of Lemma 3.3 in coordinates: the matrix `1 + Zᵀ`. -/
private theorem Bases.gramOp_shear [Fintype ι] [DecidableEq ι] (h : Bases B L F) {l i : ℕ} {z}
    (hz : z ∈ tensOp (inside (L l)) (dual (inside (L i)))) : ∃ Z : Matrix ι ι ℤ,
      (∀ a b, Z a b ≠ 0 → F.lev a = l ∧ F.lev b = i) ∧ ∀ Ω, gramOp (proj (Space L) (vec k B F))
        (shearOp (tr _ _) z ∘L Ω ∘L (shearOp (tr _ _) z).adjoint) =
          (1 + (Z.map (↑))ᵀ) * gramOp (proj (Space L) (vec k B F)) Ω * (1 + (Z.map (↑))ᵀ)ᵀ := by
  have column (b) : ∃ c : F.At l → ℤ, (F.lev b ≠ i → c = 0) ∧
      ∑ a, c a • proj (linearSpan (L l)) (vec k B F ∘ Subtype.val) a = z (proj _ (vec k B F) b) := by
    by_cases hb : F.lev b = i
    · have hu : proj _ (vec k B F) b ∈ inside (L i) :=
        inside_span (h.span_lists (F.lists_val i)) ▸ Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1
        (inside_span (h.span_lists (F.lists_val l)) ▸ apply_mem_of_mem_tensOp hz hu)
      exact ⟨c, fun e => (e hb).elim, hc⟩
    · exact ⟨0, fun _ => rfl, by simp [h.proj_eq_zero le_rfl hb]⟩
  choose c c₀ hc using column
  let Z : Matrix ι ι ℤ := .of fun a b => if ha : F.lev a = l then c b ⟨a, ha⟩ else 0
  refine ⟨Z, fun a b e => ⟨by_contra fun ha => e (dite_eq_right ha), by_contra fun hb => e (by simp [Z, c₀ b hb])⟩,
    fun Ω => Operator.conj_adjoint (shearOp (tr _ _) z) Ω ▸ gramOp_conj (fun b => ?_) Ω⟩
  have up (a : F.At l) : tr _ _ (proj (linearSpan (L l)) (vec k B F ∘ Subtype.val) a) = proj (Space L) (vec k B F) a :=
    tr_proj_of_mem (c := vec k B F) (Submodule.subset_span (by simpa only [a.2, SetLike.mem_coe] using h.mem a))
  rw [adjoint_shearOp, adjoint_tr, tr_proj (le_space i), ← hc, map_sum]
  simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_zsmul, up, transpose_apply, map_apply, Int.cast_smul_eq_zsmul]
  exact congrArg _ (Fintype.sum_of_injective _ Subtype.val_injective _ _
    (fun a ha => by simp [Z, show ¬F.lev a = l from fun e => ha ⟨⟨a, e⟩, rfl⟩]) fun a => by simp [Z, a.2])

/-- PAPER. P04 Lemma 3.3. -/
theorem periods_shear (q : ℕ) [NeZero q] (hB : IsUnit B.det) {j l i : ℕ} (h : IsFamily B L j) (_ : j ≤ l) (hl : l < i)
    (_ : i ≤ k) {z} (hz : z ∈ tensOp (inside (L l)) (dual (inside (L i)))) :
    ∃ E ∈ Tri k n q, ∀ Ω : Space L →L[ℝ] Space L, IsPosDef Ω →
      (hybrid q B Ω).map (act · E) = hybrid q B (shearOp (tr _ _) z ∘L Ω ∘L (shearOp (tr _ _) z).adjoint) := by
  classical
  obtain ⟨ι, _, F, hF⟩ := h.fam.exists_bases hB
  obtain ⟨Z, hZ, e⟩ := hF.gramOp_shear hz
  obtain ⟨unit, onto, E, hE, H⟩ := hybrid_map_act (q := q) hF.toValid hl Z hZ rfl rfl
  obtain ⟨b, eb⟩ := hF.frames
  refine ⟨E, hE, fun Ω _ => ?_⟩
  rw [hF.hybrid_eq q, hF.hybrid_eq q, e, ← eb]
  exact H _ _ (dgauss_map_mulVec b (isClosed_dualGroup L) (eb ▸ hF.mem_dualGroup) unit onto Ω)

/-- PAPER. P04 (3.2), second assertion, in the situation of Lemma 3.3 with `Λ_l = Λ` and `Λ_i = Λ'`. -/
theorem acc_shear {P : Par} (O : Oracle P.Query) {B} (hB : IsUnit B.det) {L : ℕ → Submodule ℤ (Amb P.k P.n)}
    {j l i : ℕ} (h : IsFamily B L j) (hj : j ≤ l) (hl : l < i) (hi : i ≤ P.k) {Λ Λ'} (eΛ : L l = Λ) (eΛ' : L i = Λ') {z}
    (hz : z ∈ tensOp (inside Λ) (dual (inside Λ'))) {Ω : Space L →L[ℝ] Space L} (hΩ : IsPosDef Ω) :
    P.acc O (hybrid P.q B (shearOp (tr _ _) z ∘L Ω ∘L (shearOp (tr _ _) z).adjoint)) = P.acc O (hybrid P.q B Ω) := by
  subst eΛ eΛ'
  obtain ⟨E, hE, image⟩ := periods_shear P.q hB h hj hl hi hz
  have := h.fam.isProb_hybrid P.q hB hΩ
  rw [← image Ω hΩ, Par.acc_act _ hE]

/-! ## Lemma 3.4 -/

variable {j : ℕ} {Λ' : Submodule ℤ (Amb k n)}

theorem space_update_le (h : Λ' ≤ L j) : Space (Function.update L j Λ') ≤ Space L :=
  Submodule.span_mono (iSup_mono (update_le_iff.2 ⟨h, fun _ _ => le_rfl⟩))

/-- If the basis vectors `e a` of block `j` generate `Λ'`, those that are left out project to a basis of
`pr_(V'')(Λ_j)`. -/
theorem Bases.adapted [Fintype ι] [DecidableEq ι] [Fintype κ] (hF : Bases B L F) {e : κ → ι}
    (he : e.Injective) (out : ∀ a : Out e, F.lev a = j)
    (kept : Λ' = .span ℤ (vec k B F '' {a ∈ Set.range e | F.lev a = j})) :
    Bases B (Function.update L j Λ') (F.comap e) ∧ (Λ' ≠ L j ↔ Nonempty (Out e)) ∧
      ∃ b : Basis (Out e) ℝ (linearSpan (quotientLattice Λ' (L j))),
        inside (quotientLattice Λ' (L j)) = .span ℤ (Set.range b) ∧
        ∀ Ω, gramOp b (schur _ Ω) = sch Subtype.val (gramOp (proj (Space L) (vec k B F)) Ω) := by
  have all : L j = .span ℤ (vec k B F '' (Set.range (Subtype.val : Out e → ι) ∪ {a ∈ Set.range e | F.lev a = j})) := by
    rw [hF.span]
    congr 2
    refine Set.ext fun a => ⟨fun ha => (em _).elim (.inr ⟨·, ha⟩) (.inl ⟨⟨a, ·⟩, rfl⟩), ?_⟩
    rintro (⟨a, rfl⟩ | ha)
    exacts [out a, ha.2]
  have le : Λ' ≤ L j := kept.trans_le ((Submodule.span_mono (Set.image_mono Set.subset_union_right)).trans_eq all.symm)
  obtain ⟨⟨b, eb⟩, lat⟩ := frames_along hF.linearIndependent Subtype.val_injective
    (Set.disjoint_left.2 fun _ ⟨a, e⟩ ha => a.2 (e ▸ ha.1)) kept all
  refine ⟨hF.comap_update he (fun a c => out ⟨a, c⟩) kept,
    ⟨fun ne => not_isEmpty_iff.1 fun c => ne ?_, fun ⟨a⟩ same => ?_⟩, b, eb ▸ lat, fun Ω => ?_⟩
  · rw [all, Set.range_eq_empty, Set.empty_union, ← kept]
  · have mem : vec k B F a ∈ Λ' := same ▸ out a ▸ hF.mem a
    exact (hF.linearIndependent.restrict_scalars' ℤ).notMem_span_image (fun c => a.2 c.1) (kept ▸ mem)
  · refine eb ▸ hF.frames.gramOp_schur ⟨b, eb⟩ ((sp_along_le le).trans (le_space j)) Subtype.val_injective
      (fun a ha => ?_) Ω
    by_cases hj : F.lev a = j
    · have : vec k B F a ∈ Λ' := kept ▸ Submodule.subset_span ⟨a, ⟨not_not.1 fun c => ha ⟨⟨a, c⟩, rfl⟩, hj⟩, rfl⟩
      exact Submodule.orthogonalProjectionOnto_eq_zero_iff.2 (Submodule.orthogonal_le sp_along_le_orthogonal
        (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span this)))
    · exact hF.proj_eq_zero (sp_along_le le) hj

private theorem isSat_update (hΛ : IsSaturated Λ' (L j)) (i : ℕ) : IsSaturated (Function.update L j Λ' i) (L i) := by
  obtain rfl | hi := eq_or_ne i j
  · rwa [Function.update_self]
  · exact Function.update_of_ne hi .. ▸ isSaturated_self _

theorem IsFam.update (h : IsFam B L) (hΛ : IsSaturated Λ' (L j)) : IsFam B (Function.update L j Λ') :=
  fun i => (isSat_update hΛ i).trans (h i)

theorem IsFam.update_bot (h : IsFam B L) (j : ℕ) : IsFam B (Function.update L j ⊥) := h.update (isSaturated_bot _)

/-- PAPER. P04 Lemma 3.4, the case `Λ' = 0`: the family in which `Λ_j` is replaced is `(Λ_i)_(i > j)`. -/
theorem IsFamily.update_bot (h : IsFamily B L j) : IsFamily B (Function.update L j ⊥) (j + 1) := by
  refine ⟨h.fam.update_bot j, fun i hi => ?_⟩
  obtain rfl | ne := eq_or_ne i j
  · simp
  · rw [Function.update_of_ne ne, h.eq_bot i hi]
    omega

/-- Bases of `𝚲` that contain a basis of `Λ'`. -/
theorem exists_adapted (h : IsFam B L) (hB : IsUnit B.det) (hΛ : IsSaturated Λ' (L j)) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (F : Fam n ι) (e : κ → ι), e.Injective ∧ Bases B L F ∧
      (∀ a : Out e, F.lev a = j) ∧ Λ' = .span ℤ (vec k B F '' {a ∈ Set.range e | F.lev a = j}) := by
  classical
  obtain ⟨ι, _, F, s, hF, hs⟩ := h.exists_bases_of_isSat hB (isSat_update hΛ)
  let e : {a // F.lev a = j → a ∈ s} → ι := Subtype.val
  have mem (a) : a ∈ Set.range e ↔ (F.lev a = j → a ∈ s) := by simp [e]
  refine ⟨ι, _, inferInstance, inferInstance, F, e, Subtype.val_injective, hF,
    fun a => by_contra fun c => a.2 ((mem a).2 (absurd · c)), ?_⟩
  rw [← Function.update_self j Λ' L, hs]
  congr 2
  exact Set.ext fun a => and_congr_left fun ha => by simp [mem, ha]

theorem Bases.gramOp_compress {L' : ℕ → Submodule ℤ (Amb k n)} {e : κ → ι} (h' : Bases B L' (F.comap e))
    (Ω : Space L →L[ℝ] Space L) : gramOp (proj (Space L') (vec k B (F.comap e))) (compress _ Ω) =
      (gramOp (proj (Space L) (vec k B F)) Ω).submatrix e e :=
  Printed.gramOp_compress (c := vec k B F) h'.mem_space Ω

/-- PAPER. P04 Lemma 3.4, end of the proof: for `Λ' = Λ_j` the two hybrid distributions coincide (printed for `j =
k`). -/
theorem hybrid_update_self (q : ℕ) [NeZero q] (hB : IsUnit B.det) (h : IsFam B L) (Ω : Space L →L[ℝ] Space L) :
    hybrid (L := Function.update L j (L j)) q B (compress _ Ω) = hybrid q B Ω := by
  classical
  obtain ⟨ι, _, F, hF⟩ := h.exists_bases hB
  have hF' : Bases B (Function.update L j (L j)) (F.comap id) := (Function.update_eq_self j L).symm ▸ hF
  rw [hF.hybrid_eq q, hF'.hybrid_eq q, hF'.gramOp_compress]
  rfl

/-- PAPER. P04 Lemma 3.4, with (3.1) as `flooded`. The span of `quotientLattice Λ' Λ_j = pr_(V'')(Λ_j)` is `V''`, and
`Σ''` is the Schur complement of `Ω` at `V''`. The bound `ε ≤ 1/2` is as printed; the proof needs `ε ≥ 0` only. -/
theorem forget (q : ℕ) [NeZero q] (hB : IsUnit B.det) (_ : j ≤ k) (h : IsFamily B L j) {Ω : Space L →L[ℝ] Space L}
    (hΩ : IsPosDef Ω) (hΛ : IsSaturated Λ' (L j)) {ε : ℝ} (hε : 0 < ε) (_ : ε ≤ 1 / 2)
    (flooded : ∑' w : {w // w ∈ inside (quotientLattice Λ' (L j)) ∧ w ≠ 0}, exp (-π * ⟪w.1, schur _ Ω w⟫_ℝ / q ^ 2) ≤
      ε) :
    (hybrid q B Ω).totalVariation (hybrid (L := Function.update L j Λ') q B (compress _ Ω)) ≤ 4 * ε ∧
      (Λ' = ⊥ → IsFamily B (Function.update L j Λ') (j + 1) ∧
        (j = k → hybrid (L := Function.update L j Λ') q B (compress _ Ω) = uniformSample k n q)) := by
  classical
  refine ⟨?_, by rintro rfl; exact ⟨h.update_bot, by rintro rfl; exact hybrid_bot q hB h.update_top _⟩⟩
  obtain ⟨ι, κ, _, _, F, e, he, hF, out, kept⟩ := exists_adapted h.fam hB hΛ
  obtain ⟨hF', -, b, lat, gram⟩ := hF.adapted he out kept
  have hG := hF.frames.posDef_iff.2 hΩ
  rw [lat, ← formMass_gramOp b (gram Ω ▸ posDef_sch Subtype.val_injective hG) (by have := NeZero.pos q; positivity),
    gram] at flooded
  rw [hF.hybrid_eq q, hF'.hybrid_eq q, hF'.gramOp_compress]
  exact close_hybrid_comap hF.toValid hG he out hε.le flooded

end QL.P04.Printed
