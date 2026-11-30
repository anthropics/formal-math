/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.MaxSlope.Lines
import QL.Analysis.Asymp.Tactic.Rules
import QL.P01.Lemmas.LatticeOver
import QL.P01.Form.Integral
import QL.P01.Absolute.Minkowski
import QL.P01.Weyl.Dim
import QL.Lattice.Geometry.Transference
import QL.P01.Shape.Basic
import QL.LinAlg.Positive.NormLe
import QL.Lattice.Hermitian.Filtration.Canonical
import QL.P01.Weyl.Decomp
import QL.P01.MaxSlope.Power
public import QL.Lattice.Slope.PolygonOf
public import QLStatement.P01.Lemmas.Three.Dictionary
import QL.P01.Weyl.Tab
public import QL.Lattice.Hermitian.Degree.Laws
public import QL.P01.WeylLattice.Basic
import QL.Num.Logs.Basic
import QL.P01.Shape.Dominance
import QL.NumberField.Place.Span
import QL.NumberField.RealSubfield.Integers
import QL.Lattice.Hermitian.Degree.Product
import QL.LinAlg.Tensor.Family
import QL.Lattice.Hermitian.Module.Adapted

/-! # Maximal slopes of Weyl modules; integral forms (Theorem 25.1, Remark 25.2, Proposition 25.4) -/

public section

/-! ## Transference (Proposition 25.4); the least operator norm of an integral form -/

namespace QL.HermitianLattice

open NumberField Module Matrix
open scoped InnerProductSpace MatrixOrder

variable {k : ℕ} {ι : Type} [Fintype ι] {E : Type} [Field E]

/-- The functional `x ↦ u ⬝ x` on a subspace. -/
private noncomputable abbrev functional {F : Type} [Field F] (X : Submodule F (ι → F)) (u : ι → F) : Dual F X :=
  (dotProductBilin F F u).domRestrict X

/-- Step 3 of the proof of Proposition 25.4: if the `χ_i` are a basis of `Hom_E(M_E, E)`, then at every place the
`χ_(i,v)` are a basis of the dual of `M_v`. -/
private theorem basis_atPlace (M : HermitianLattice E ι) {u : Fin M.rank → ι → E}
    (hi : LinearIndependent E fun i => functional M.span (u i))
    (hs : Submodule.span E (Set.range fun i => functional M.span (u i)) = ⊤) (v : Place E) :
    LinearIndependent ℝ (fun i => functional (M.fiber v) (atPlace v (u i))) ∧
      Submodule.span ℝ (Set.range fun i => functional (M.fiber v) (atPlace v (u i))) = ⊤ := by
  let b := Basis.mk hi hs.ge
  let e (j) : M.span := (evalEquiv E M.span).symm (b.coord j)
  have he (i j) : Dual.eval ℝ (M.fiber v) ⟨_, atPlace_mem_spanAt (e j).2 v⟩ (functional (M.fiber v) (atPlace v (u i))) =
      v (b.coord j (b i)) := by
    rw [← apply_evalEquiv_symm_apply E M.span (b i), Basis.coe_mk]
    exact (map_dotProduct v (u i) (e j).1).symm
  have h := LinearIndependent.of_pairwise_dual_eq_zero_one _ _ (fun j i hne => (he i j).trans (by simp [hne.symm]))
    fun i => (he i i).trans (by simp)
  exact ⟨h, h.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_spanAt])⟩

private theorem form_sum_sq {r : ℕ} (u : Fin r → ι → E) (v : Place E) (z : ι → ℝ) :
    z ⬝ᵥ ((of u)ᵀ * of u).map v *ᵥ z = ∑ i, (atPlace v (u i) ⬝ᵥ z) ^ 2 := by
  rw [Matrix.map_mul, transpose_map, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

/-- PAPER. Section 25.2, first sentence: the sum of the squares of `r` linearly independent `𝓞`-valued functionals
`x ↦ u_i ⬝ x` on a lattice of rank `r` is an integral form. -/
theorem isIntegralForm_sum_sq (M : HermitianLattice E ι) {u : Fin M.rank → ι → E}
    (valued : ∀ i, u i ∈ dualModule M.carrierModule)
    (indep : LinearIndependent E fun i => (dotProductBilin E E (u i)).domRestrict M.span) :
    M.IsIntegralForm ((of u)ᵀ * of u) := by
  have spans : Submodule.span E (Set.range fun i => functional M.span (u i)) = ⊤ :=
    indep.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Subspace.dual_finrank_eq]; rfl)
  refine ⟨transpose_mul .., fun x hx x' hx' => ?_, fun v z hz h0 => ?_⟩
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact IsIntegral.sum _ fun i _ => (valued i x hx).mul (valued i x' hx')
  · rw [form_sum_sq]
    refine (Finset.sum_nonneg fun _ _ => sq_nonneg _).lt_of_ne' fun zero => h0 ?_
    have vanish : Dual.eval ℝ _ (⟨z, hz⟩ : M.fiber v) = 0 :=
      LinearMap.ext_on_range (basis_atPlace M indep spans v).2 fun i => by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 zero i (Finset.mem_univ i)
    exact congrArg Subtype.val ((forall_dual_apply_eq_zero_iff ℝ _).1 (LinearMap.congr_fun vanish))

variable [NumberField E] [IsTotallyReal E]

/-- The vector `z` of `M_v` in the Euclidean space of `M`. -/
private noncomputable def embAt (h : Metric E ι) (v : Place E) : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Place E × ι) :=
  open Classical in h.embR ∘ₗ .single ℝ (fun _ => ι → ℝ) v

omit [IsTotallyReal E] in
private theorem sum_embAt (h : Metric E ι) (x : ι → E) : ∑ v, embAt h v (atPlace v x) = h.emb x := by
  classical
  simp only [embAt, LinearMap.comp_apply, ← map_sum, LinearMap.coe_single]
  convert congrArg h.embR (Finset.univ_sum_single fun v => atPlace v x)
  rfl

/-- `‖χ‖_v²` for the functional `χ = u ⬝ ·` on `M_v`: the least `c` with `χ(z)² ≤ c h_v(z, z)` on `M_v`. -/
private noncomputable def dualSq (M : HermitianLattice E ι) (v : Place E) (u : ι → ℝ) : ℝ :=
  sInf {c | 0 ≤ c ∧ ∀ z ∈ M.fiber v, (u ⬝ᵥ z) ^ 2 ≤ c * z ⬝ᵥ M.metric.gram v *ᵥ z}

/-- Step 2 of the proof of Proposition 25.4: `χ` is determined by `tr ∘ χ` on `M`. -/
private theorem eq_of_tr_eq {ι : Type} (M : HermitianLattice E ι) {χ χ' : Dual E M.span}
    (h : ∀ x : M.span, x.1 ∈ M.carrierModule → tr (χ x) = tr (χ' x)) : χ = χ' := by
  have trace_zero (x : M.span) : tr ((χ - χ') x) = 0 := by
    obtain ⟨d, hd, hx⟩ := exists_nsmul_mem x.2
    have multiple := h ((d : E) • x) hx
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.sub_apply, map_smul, map_natCast_smul tr E ℚ] at multiple
    exact (smul_eq_zero.1 multiple).resolve_left (Nat.cast_ne_zero.2 hd)
  refine sub_eq_zero.1 (LinearMap.ext fun x => by_contra fun h0 => ?_)
  have trace_one := trace_zero (((χ - χ') x)⁻¹ • x)
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0, ← Rat.cast_inj (α := ℝ), tr_eq_mean] at trace_one
  simp at trace_one

private theorem tr_eq_inner {M : HermitianLattice E ι} {y : EuclideanSpace ℝ (Place E × ι)} {u : ι → E}
    (hu : ∀ v, ∀ z ∈ M.fiber v, atPlace v u ⬝ᵥ z = finrank ℚ E * ⟪y, embAt M.metric v z⟫_ℝ)
    {x : ι → E} (hx : x ∈ M.span) : (tr (u ⬝ᵥ x) : ℝ) = ⟪y, M.metric.emb x⟫_ℝ := by
  simp only [tr_eq_mean, map_dotProduct, fun v => hu v _ (atPlace_mem_spanAt hx v), ← sum_embAt, inner_sum, mean,
    ← Finset.mul_sum, mul_div_cancel_left₀ _ (degree_pos (E := E)).ne']

/-- `y = tr ∘ χ` on `M`. -/
private def IsTraceOf (M : HermitianLattice E ι) (y : EuclideanSpace ℝ (Place E × ι)) (χ : Dual E M.span) : Prop :=
  ∀ x : M.span, x.1 ∈ M.carrierModule → (tr (χ x) : ℝ) = ⟪y, M.metric.emb x⟫_ℝ

/-- A vector `u` with `y = tr (u ⬝ ·)`, with values in `𝓞^♯` on `M` and `y(x) = mean_v u_v ⬝ x_v`. -/
private theorem exists_functional (M : HermitianLattice E ι) (y : Euclid.dual M.euclid) : ∃ u : ι → E,
    IsTraceOf M y.1 (functional M.span u) ∧ (∀ x ∈ M.carrierModule, u ⬝ᵥ x ∈ sharp E) ∧
      ∀ v, ∀ z ∈ M.fiber v, atPlace v u ⬝ᵥ z = finrank ℚ E * ⟪y.1, embAt M.metric v z⟫_ℝ := by
  have mean_eq (a : E) (x) : (mean fun v => v a * (finrank ℚ E * ⟪y.1, embAt M.metric v (atPlace v x)⟫_ℝ)) =
      ⟪y.1, M.metric.emb (a • x)⟫_ℝ := by
    simp only [← sum_embAt, map_smulₛₗ, inner_sum, real_inner_smul_right, RingHom.id_apply,
      mul_left_comm _ (finrank ℚ E : ℝ), mean, ← Finset.mul_sum, mul_div_cancel_left₀ _ (degree_pos (E := E)).ne']
  choose χ hχ using fun x : M.carrierModule => exists_eq_of_mean_rat
    (t := fun v => finrank ℚ E * ⟪y.1, embAt M.metric v (atPlace v x.1)⟫_ℝ) fun a => by
    obtain ⟨d, hd, hx⟩ := exists_nsmul_mem (Submodule.smul_mem _ a (Submodule.subset_span x.2))
    obtain ⟨q, hq⟩ := (Euclid.mem_dual.1 y.2).2 _ (M.metric.realizes_emb.apply_mem_imageZ.2 hx)
    replace hq : ⟪y.1, M.metric.emb _⟫_ℝ = q := hq
    rw [map_natCast_smul M.metric.emb _ ℝ, real_inner_smul_right] at hq
    exact ⟨q / d, by rw [mean_eq]; push_cast; rw [← hq]; field_simp⟩
  obtain ⟨w⟩ : Nonempty (Place E) := inferInstance
  obtain ⟨A, hA⟩ := M.exists_matrix (κ := Unit)
    { toFun x _ := χ x
      map_add' x x' := funext fun _ => w.injective (by simp [← hχ, map_add, inner_add_right, mul_add])
      map_smul' a x := funext fun _ => w.injective (by
        change w (χ _) = w (a * χ x)
        rw [map_mul, ← hχ, ← hχ, show (a • x).1 = (a : E) • x.1 from rfl, map_smulₛₗ, map_smul, real_inner_smul_right,
          mul_left_comm]) }
  replace hA (x : M.carrierModule) : A () ⬝ᵥ x = χ x := (congrFun (hA x) ()).symm
  have atPlaces v z (hz : z ∈ M.fiber v) : atPlace v (A ()) ⬝ᵥ z = finrank ℚ E * ⟪y.1, embAt M.metric v z⟫_ℝ := by
    induction hz using Submodule.span_induction with
    | mem _ hx => obtain ⟨x, hx, rfl⟩ := hx; exact (map_dotProduct ..).symm.trans (by rw [hA ⟨x, hx⟩, ← hχ]; rfl)
    | zero => simp
    | add _ _ _ _ h h' => rw [dotProduct_add, h, h', map_add, inner_add_right, mul_add]
    | smul _ _ _ h => rw [dotProduct_smul, h, map_smul, real_inner_smul_right, smul_eq_mul, mul_left_comm]
  refine ⟨A (), fun x _ => tr_eq_inner atPlaces x.2, fun x hx => mem_sharp.2 fun a ha => ?_, atPlaces⟩
  obtain ⟨q, hq⟩ := (Euclid.mem_dual.1 y.2).2 _
    (M.metric.realizes_emb.apply_mem_imageZ.2 (M.carrierModule.smul_mem ⟨a, ha⟩ hx))
  refine ⟨q, Rat.cast_injective (α := ℝ) ?_⟩
  rw [tr_eq_mean, Rat.cast_intCast, ← hq, hA ⟨x, hx⟩]
  simpa only [hχ ⟨x, hx⟩, map_mul, mul_comm] using! mean_eq a x

/-- Step 2 of the proof of Proposition 25.4: `y = tr ∘ χ` for a unique `E`-linear map `χ`. -/
private theorem existsUnique_isTraceOf (M : HermitianLattice E ι) (y : Euclid.dual M.euclid) :
    ∃! χ, IsTraceOf M y.1 χ :=
  have ⟨_, trace, _⟩ := exists_functional M y
  existsUnique_of_exists_of_unique ⟨_, trace⟩ fun _ _ h h' =>
    eq_of_tr_eq M fun x hx => Rat.cast_injective (α := ℝ) ((h x hx).trans (h' x hx).symm)

/-- Step 2 of the proof of Proposition 25.4: this map `χ = u ⬝ ·` has `χ(M) ⊆ 𝓞^♯`, and `y(x) = mean_v χ_v(x_v)`. -/
private theorem IsTraceOf.exists_eq {M : HermitianLattice E ι} {y : Euclid.dual M.euclid} {χ} (h : IsTraceOf M y.1 χ) :
    ∃ u : ι → E, χ = functional M.span u ∧ (∀ x ∈ M.carrierModule, u ⬝ᵥ x ∈ sharp E) ∧
      ∀ v, ∀ z ∈ M.fiber v, atPlace v u ⬝ᵥ z = finrank ℚ E * ⟪y.1, embAt M.metric v z⟫_ℝ :=
  (exists_functional M y).imp fun _ => And.imp_left ((existsUnique_isTraceOf M y).unique h)

omit [IsTotallyReal E] in
/-- Step 2 of the proof of Proposition 25.4: the norm of `y` is `(mean_v ‖χ_v‖_v²)^(1/2)`; and the infimum in
`dualSq` is attained. -/
private theorem norm_sq_eq_mean {M : HermitianLattice E ι} {y : EuclideanSpace ℝ (Place E × ι)} {u : ι → E}
    (hu : ∀ v, ∀ z ∈ M.fiber v, atPlace v u ⬝ᵥ z = finrank ℚ E * ⟪y, embAt M.metric v z⟫_ℝ)
    (hy : y ∈ linearSpan M.euclid) :
    ‖y‖ ^ 2 = (mean fun v => dualSq M v (atPlace v u)) ∧ ∀ v, 0 ≤ dualSq M v (atPlace v u) ∧
      ∀ z ∈ M.fiber v, (atPlace v u ⬝ᵥ z) ^ 2 ≤ dualSq M v (atPlace v u) * z ⬝ᵥ M.metric.gram v *ᵥ z := by
  obtain ⟨η, rfl⟩ := M.metric.embR_bijective.2 y
  replace hu v z (hz : z ∈ M.fiber v) : atPlace v u ⬝ᵥ z = η v ⬝ᵥ M.metric.gram v *ᵥ z := by
    rw [hu v z hz, embAt, LinearMap.comp_apply, real_inner_comm, M.metric.inner_embR, mean,
      mul_div_cancel₀ _ degree_pos.ne', Finset.sum_eq_single v (fun w _ hw => by simp [hw, Metric.form_eq]) (by simp)]
    simp [Metric.form_eq]
  have least v : IsLeast {c | 0 ≤ c ∧ ∀ z ∈ M.fiber v, (atPlace v u ⬝ᵥ z) ^ 2 ≤ c * z ⬝ᵥ M.metric.gram v *ᵥ z}
      (η v ⬝ᵥ M.metric.gram v *ᵥ η v) := by
    have nonneg : 0 ≤ η v ⬝ᵥ M.metric.gram v *ᵥ η v := (M.metric.posDef v).posSemidef.dotProduct_mulVec_nonneg (η v)
    refine ⟨⟨nonneg, fun z hz => (hu v z hz).symm ▸ bilin_sq_le (M.metric.posDef v).posSemidef _ _⟩, fun c hc => ?_⟩
    have mem : η v ∈ M.fiber v := (M.metric.mem_linearSpan_euclid.1 hy).1 v
    have at_η := hc.2 _ mem
    rw [hu v _ mem, sq] at at_η
    exact nonneg.eq_or_lt.elim (fun e => e.ge.trans hc.1) (le_of_mul_le_mul_right at_η)
  simp only [dualSq, fun v => (least v).csInf_eq]
  exact ⟨(real_inner_self_eq_norm_sq _).symm.trans (M.metric.inner_embR η η), fun v => (least v).1⟩

/-- Step 1 of the proof of Proposition 25.4: linearly independent `y_1, …, y_s` of norm at most `s e^d`, if all lines
have degree at most `d`. -/
private theorem exists_short (M : HermitianLattice E ι) (hr : 1 ≤ M.rank) {d : ℝ}
    (hd : ∀ W : M.Saturated, QL.moduleRank W.1 = 1 → M.metric.degree W.1 ≤ d) :
    ∃ y : Fin (M.rank * finrank ℚ E) → Euclid.dual M.euclid,
      (∀ i, ‖(y i).1‖ ≤ M.rank * finrank ℚ E * Real.exp d) ∧ LinearIndependent ℝ fun i => (y i).1 := by
  have lattice : Euclid.IsDiscreteLattice M.euclid := M.metric.realizes_emb.isLat M.finitelyGenerated
  have rk_eq : latticeRank M.euclid = M.rank * finrank ℚ E := M.metric.rk_euclid
  have rk_pos : 1 ≤ latticeRank M.euclid := rk_eq ▸ Nat.mul_pos hr finrank_pos
  have ne_bot := lattice.rk_eq_zero_iff.not.1 (Nat.one_le_iff_ne_zero.1 rk_pos)
  have norm_ge {x} (hx : x ∈ M.carrierModule) (h0 : x ≠ 0) : Real.exp (-d) ≤ ‖M.metric.emb x‖ := by
    have pos : 0 < ‖M.metric.emb x‖ := norm_pos_iff.2 ((map_ne_zero_iff _ M.metric.emb_injective).2 h0)
    rw [← Real.le_log_iff_exp_le pos, neg_le, M.metric.norm_emb]
    exact (M.neg_log_norm_le_deg_line hx h0).trans (hd _ (M.rk_line (Submodule.subset_span hx) h0))
  have first_ge : Real.exp (-d) ≤ Euclid.successiveMinimum M.euclid 1 := by
    obtain ⟨_, ⟨⟨x, hx, rfl⟩, h0⟩, e⟩ := (Euclid.isLeast_lam_one lattice ne_bot).1
    exact (norm_ge hx fun e => h0 (by simp [e])).trans_eq e
  have last_le : Euclid.successiveMinimum (Euclid.dual M.euclid) (M.rank * finrank ℚ E) ≤
      M.rank * finrank ℚ E * Real.exp d := by
    have banaszczyk := Euclid.transference lattice ne_bot
    rw [rk_eq, Nat.cast_mul] at banaszczyk
    rw [← div_le_iff₀ (Real.exp_pos d), div_eq_inv_mul, ← Real.exp_neg]
    exact (mul_le_mul_of_nonneg_right first_ge (Euclid.lam_nonneg ..)).trans banaszczyk
  obtain ⟨y, indep, short⟩ :=
    (Euclid.lam_le_iff_exists lattice.isLat_dual (rk_eq ▸ rk_pos) (rk_eq.ge.trans lattice.rk_dual.ge)).1 last_le
  exact ⟨fun i => ⟨y i, (short i).1⟩, fun i => (short i).2, indep⟩

/-- Step 3 of the proof of Proposition 25.4: the `χ_i` span `Hom_E(M_E, E)`. -/
private theorem span_fn_eq_top (M : HermitianLattice E ι) {y : Fin (M.rank * finrank ℚ E) → Euclid.dual M.euclid}
    (hy : LinearIndependent ℝ fun i => (y i).1) {u : Fin (M.rank * finrank ℚ E) → ι → E}
    (hu : ∀ i v, ∀ z ∈ M.fiber v, atPlace v (u i) ⬝ᵥ z = finrank ℚ E * ⟪(y i).1, embAt M.metric v z⟫_ℝ) :
    Submodule.span E (Set.range fun i => functional M.span (u i)) = ⊤ := by
  have lattice : Euclid.IsDiscreteLattice M.euclid := M.metric.realizes_emb.isLat M.finitelyGenerated
  have spans : Submodule.span ℝ (Set.range fun i => (y i).1) = linearSpan M.euclid :=
    Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (y i).2.1)) (by
      rw [finrank_span_eq_card hy, Fintype.card_fin, ← lattice.rk_eq_finrank_linearSpan, M.metric.rk_euclid])
  refine Submodule.span_eq_top_of_ne_zero fun x hx => by_contra fun h => hx (Subtype.ext (M.metric.emb_injective ?_))
  have orthogonal : linearSpan M.euclid ≤ LinearMap.ker (innerₗ _ (M.metric.emb x)) := by
    rw [← spans, Submodule.span_le, Set.range_subset_iff]
    intro i
    have vanish : u i ⬝ᵥ x.1 = 0 := by_contra fun e => h ⟨_, ⟨i, rfl⟩, e⟩
    simpa [vanish, real_inner_comm] using (tr_eq_inner (hu i) x.2).symm
  have self : ⟪M.metric.emb x, M.metric.emb x⟫_ℝ = 0 :=
    orthogonal ((M.metric.mem_linearSpan_euclid (x := fun v => atPlace v x.1)).2 ⟨atPlace_mem_spanAt x.2, fun _ => rfl⟩)
  exact (inner_self_eq_zero.1 self).trans (map_zero _).symm

/-- Steps 1 to 3 of the proof of Proposition 25.4: a basis `χ_1, …, χ_r` of `Hom_E(M_E, E)` with `χ_i(M) ⊆ 𝓞^♯` and
`‖χ_(i,v)‖_v² ≤ N s² e^(2d)` for all `v`. -/
private theorem exists_basis (M : HermitianLattice E ι) (hr : 1 ≤ M.rank) {d : ℝ}
    (hd : ∀ W : M.Saturated, QL.moduleRank W.1 = 1 → M.metric.degree W.1 ≤ d) :
    ∃ χ : Fin M.rank → ι → E, (LinearIndependent E fun i => functional M.span (χ i)) ∧
      (∀ i, ∀ x ∈ M.carrierModule, χ i ⬝ᵥ x ∈ sharp E) ∧ ∀ i v, ∀ z ∈ M.fiber v, (atPlace v (χ i) ⬝ᵥ z) ^ 2 ≤
        finrank ℚ E * (M.rank * finrank ℚ E * Real.exp d) ^ 2 * z ⬝ᵥ M.metric.gram v *ᵥ z := by
  obtain ⟨y, short, indep⟩ := exists_short M hr hd
  choose χ trace using fun i => (existsUnique_isTraceOf M (y i)).exists
  choose u _ valued atPlaces using fun i => (trace i).exists_eq
  have norms i := norm_sq_eq_mean (atPlaces i) (y i).2.1
  have dualSq_le i v : dualSq M v (atPlace v (u i)) ≤ finrank ℚ E * (M.rank * finrank ℚ E * Real.exp d) ^ 2 :=
    calc _ ≤ finrank ℚ E * mean fun v => dualSq M v (atPlace v (u i)) := le_mul_mean (fun v => ((norms i).2 v).1) v
      _ = finrank ℚ E * ‖(y i).1‖ ^ 2 := by rw [(norms i).1]
      _ ≤ _ := by gcongr; exact short i
  obtain ⟨f, chosen, -, basis⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq E (Set.range fun i => functional M.span (u i))
  choose a ha using chosen
  have card : M.rank = finrank E (Submodule.span E (Set.range fun i => functional M.span (u i))) := by
    rw [span_fn_eq_top M indep atPlaces, finrank_top, Subspace.dual_finrank_eq]
    rfl
  refine ⟨fun i => u (a (finCongr card i)), ?_, fun i => valued _, fun i v z hz => (((norms _).2 v).2 z hz).trans ?_⟩
  · exact (funext fun i => ha (finCongr card i)) ▸ basis.comp _ (finCongr card).injective
  · exact mul_le_mul_of_nonneg_right (dualSq_le ..) ((M.metric.posDef v).posSemidef.dotProduct_mulVec_nonneg z)

/-- PAPER. Proposition 25.4, for `N = 2^k`, with `d_M(1)` as the greatest degree `d` of a line. -/
theorem transference (M : HermitianLattice (EN k) ι) (hr : 1 ≤ M.rank) :
    ∃ d φ, IsGreatest {t | ∃ W : M.Saturated, QL.moduleRank W.1 = 1 ∧ t = M.metric.degree W.1} d ∧ M.IsIntegralForm φ ∧
      Real.log (M.formOperatorNorm φ) ≤ 2 * d + Real.log (4 * M.rank ^ 3 * (2 ^ k) ^ 3) := by
  obtain ⟨W, line, deg_eq⟩ := M.degree.exists_deg_eq_dmax hr
  set d := M.degree.dmax 1
  have largest (W' : M.Saturated) (h : QL.moduleRank W'.1 = 1) : M.metric.degree W'.1 ≤ d := by
    simpa only [d, ← h] using! M.degree.deg_le_dmax W'
  obtain ⟨χ, indep, valued, norm_le⟩ := exists_basis M hr largest
  let u i := (2 : EN k) • χ i
  have integral : M.IsIntegralForm ((of u)ᵀ * of u) := by
    refine M.isIntegralForm_sum_sq (fun i x hx => ?_) ?_
    · rw [smul_dotProduct]
      exact isIntegral_two_mul_of_mem_sharp (valued i x hx)
    · convert indep.units_smul fun _ => .mk0 2 two_ne_zero using 2 with i
      ext x
      simp [u, Units.smul_def]
  have bound (v) :
      M.IsAtMostAt v (((of u)ᵀ * of u).map v) ((4 * M.rank ^ 3 * (2 ^ k) ^ 3 * Real.exp (2 * d)) • M.metric.gram v) :=
    fun z hz => calc
      z ⬝ᵥ ((of u)ᵀ * of u).map v *ᵥ z = 4 * ∑ i, (atPlace v (χ i) ⬝ᵥ z) ^ 2 := by
        simp only [form_sum_sq, u, map_smulₛₗ, smul_dotProduct, map_ofNat, smul_eq_mul, Finset.mul_sum, mul_pow]
        norm_num
      _ ≤ 4 * ∑ _ : Fin M.rank,
        finrank ℚ (EN k) * (M.rank * finrank ℚ (EN k) * Real.exp d) ^ 2 * z ⬝ᵥ M.metric.gram v *ᵥ z := by
        gcongr with i
        exact norm_le i v z hz
      _ = _ := by
        rw [smul_mulVec, dotProduct_smul, finrank_EN, two_mul d, Real.exp_add]
        simp
        ring
  refine ⟨d, _, ⟨⟨W, line, deg_eq.symm⟩, fun _ ⟨W', line', e⟩ => e ▸ largest W' line'⟩, integral, ?_⟩
  refine (Real.log_le_log (integral.opNorm_pos (moduleRank_eq_zero_iff.not.1 (Nat.one_le_iff_ne_zero.1 hr)))
    (opNorm_le (by positivity) bound)).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, add_comm]

/-- Proof of Theorem 25.1 (b): the values of an integral form of bounded operator norm at the pairs of elements of a
`ℤ`-basis are elements of `𝓞` that are bounded at all places. -/
theorem finite_isIntegralForm (M : HermitianLattice E ι) [M.Full] (c : ℝ) :
    {φ | M.IsIntegralForm φ ∧ M.formOperatorNorm φ ≤ c}.Finite := by
  classical
  have := finite_int_of_fg M.finitelyGenerated
  let b := finBasis ℤ M.carrierModule
  let x i : ι → E := b i
  have spans : Submodule.span E (Set.range x) = ⊤ := by
    refine top_unique (Full.span_eq (M := M).ge.trans (Submodule.span_le.2 fun z hz => ?_))
    have expansion : ∑ i, b.repr ⟨z, hz⟩ i • x i = z :=
      (Submodule.coe_sum ..).symm.trans (congrArg Subtype.val (b.sum_repr ⟨z, hz⟩))
    exact expansion ▸ sum_mem fun i _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self i)) _
  obtain ⟨C, hC⟩ :=
    Finite.exists_le fun p : Place E × _ × _ => c * M.metric.normAt p.1 (x p.2.1) * M.metric.normAt p.1 (x p.2.2)
  have bounded {φ} (h : M.IsIntegralForm φ) (hc : M.formOperatorNorm φ ≤ c) (i j) (σ : E →+* ℂ) :
      ‖σ (x i ⬝ᵥ φ *ᵥ x j)‖ ≤ C := by
    have real := IsTotallyReal.complexEmbedding_isReal σ
    have upper : φ.map real.embedding ≤ c • M.metric.gram real.embedding :=
      (M.leAt_iff_le (h.symm.map _) ((M.metric.posDef _).isSymm.smul c)).1 ((M.leAt_opNorm φ _).smul_mono hc)
    have lower : -φ.map real.embedding ≤ c • M.metric.gram real.embedding :=
      (neg_le_self (h.totPos real.embedding).posSemidef.nonneg).trans upper
    rw [← real.coe_embedding_apply, Complex.norm_real, map_form]
    exact ((normLe_iff (M.metric.posDef _) (h.symm.map _)).2 ⟨upper, lower⟩ _ _).trans (hC (_, i, j))
  have determined : Function.Injective fun (φ : Matrix ι ι E) i j => x i ⬝ᵥ φ *ᵥ x j := fun φ ψ e =>
    (toLinearMap₂' E).injective <| LinearMap.ext_on_range spans fun i => LinearMap.ext_on_range spans fun j => by
      simpa only [toLinearMap₂'_apply'] using congrFun₂ e i j
  refine .of_finite_image ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Embeddings.finite_of_norm_le E ℂ C).subset ?_) determined.injOn
  rintro _ ⟨φ, ⟨h, hc⟩, rfl⟩ i j
  exact ⟨h.val _ (b i).2 _ (b j).2, bounded h hc i j⟩

omit [IsTotallyReal E] in
/-- The norms of the integral forms are the same in coordinates of `M_E`. -/
private theorem log_opNorm_coords (M : HermitianLattice E ι) :
    {x | ∃ ψ, M.coords.IsIntegralForm ψ ∧ x = Real.log (M.coords.formOperatorNorm ψ)} =
      {x | ∃ φ, M.IsIntegralForm φ ∧ x = Real.log (M.formOperatorNorm φ)} := by
  have opNorm_eq (φ) : M.coords.formOperatorNorm ((subMat M.span)ᵀ * φ * subMat M.span) = M.formOperatorNorm φ :=
    congrArg sInf (Set.ext fun _ => and_congr_right' (forall_congr' fun _ => leAt_pull_iff (range_subMat _)))
  refine Set.ext fun x => ⟨fun ⟨ψ, hψ, e⟩ => ?_, fun ⟨φ, hφ, e⟩ =>
    ⟨_, hφ.pull (subMat_injective _) fun _ => id, opNorm_eq φ ▸ e⟩⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_pull_eq (range_subMat _) hψ
  exact ⟨φ, hφ, opNorm_eq φ ▸ e⟩

/-- Proof of Theorem 25.1 (b): the minimum of `log |φ|_h` over the integral forms is attained. -/
theorem exists_isLeast_log_opNorm {M : HermitianLattice E ι} (hr : 1 ≤ M.rank) {φ : Matrix ι ι E}
    (hφ : M.IsIntegralForm φ) :
    ∃ t, IsLeast {x | ∃ φ, M.IsIntegralForm φ ∧ x = Real.log (M.formOperatorNorm φ)} t := by
  obtain ⟨φ, hφ, -⟩ := M.log_opNorm_coords.ge ⟨φ, hφ, rfl⟩
  have ne_bot : M.coords.carrierModule ≠ ⊥ := moduleRank_eq_zero_iff.not.1 (M.coords.rk_fin.trans_ne (by omega))
  obtain ⟨ψ, ⟨hψ, le⟩, least⟩ :=
    Set.exists_min_image _ M.coords.formOperatorNorm (M.coords.finite_isIntegralForm (M.coords.formOperatorNorm φ))
      ⟨φ, hφ, le_rfl⟩
  refine M.log_opNorm_coords ▸ ⟨_, ⟨ψ, hψ, rfl⟩, ?_⟩
  rintro _ ⟨χ, hχ, rfl⟩
  exact Real.log_le_log (hψ.opNorm_pos ne_bot) ((le_total _ _).elim (fun e => least χ ⟨hχ, e⟩) le.trans)

end QL.HermitianLattice

/-! ## The numbers `p_U(ν)` and `𝖽(ν)` -/

namespace QL

open NumberField Finset Matrix Module

variable {δ : ℕ} {ν : Shape δ} {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜]

/-- Summation by parts. -/
theorem sum_Icc_by_parts (x d : ℕ → ℝ) (n : ℕ) : ∑ g ∈ Icc 1 n, (x (g - 1) - x g) * d g =
    ∑ a ∈ range n, x a * (d (a + 1) - d a) - x n * d n + x 0 * d 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ, Nat.add_sub_cancel]; ring

/-- PAPER. Section 25.1, before Theorem 25.1: `p_U(ν) = ∑_g a_g p_U(g)` is `∑_a ν_a μ_a(U)`, where
`μ_a(U) = p_U(a) - p_U(a - 1)` and the index `a` runs from 0 here; it is `u(ν)` for the concave function `u = p_U`. -/
theorem HermitianLattice.eval_polygon [AllPlaces E 𝕜] (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (ν : Shape δ) :
    ∑ g ∈ Icc 1 δ, ν.mult g * U.polygon g = ∑ a, ν a * (U.polygon (a + 1) - U.polygon a) ∧
      ∑ g ∈ Icc 1 δ, ν.mult g * U.polygon g = ν.eval U.polygon ∧ ConcaveUpTo δ U.polygon := by
  refine ⟨(ν.eval_eq _).symm.trans ?_, (ν.eval_eq _).symm, U.degree.concave_polygon.mono U.rk_fin.ge⟩
  simp [Shape.eval, QL.extend, sum_Icc_by_parts, U.degree.polygon_zero, extendByZero_of_le, sum_range]

/-- PAPER. Section 25.1, before Theorem 25.1: `𝖽(ν) = rk L_ν(U) · ∏_(i < δ) i!`. -/
theorem HermitianLattice.rk_weyl_mul_factorial (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (ν : Shape δ) :
    ν.ddProd = ((weylLattice ν U).rank * ∏ i ∈ range δ, i.factorial : ℕ) := by
  rw [rk_weylLattice, dimV_mul_factorial]

/-- PAPER. Section 25.1, before Theorem 25.1: `𝖽(ν) ≤ (ν_1 + δ)^(δ²/2)`. -/
theorem Shape.ddProd_le_rpow (ν : Shape δ) : (ν.ddProd : ℝ) ≤ (ν.cols + δ : ℝ) ^ (δ ^ 2 / 2 : ℝ) := by
  rcases δ.eq_zero_or_pos with rfl | hδ
  · simp [ddProd]
  have one_le : (1 : ℝ) ≤ δ := mod_cast hδ
  calc (ν.ddProd : ℝ) ≤ (ν.cols + δ - 1) ^ (δ * (δ - 1) / 2) := mod_cast ν.ddProd_le
    _ ≤ (ν.cols + δ) ^ (δ * (δ - 1) / 2) := by gcongr <;> linarith
    _ ≤ _ := pow_pairs_le_rpow (by linarith) δ

/-- PAPER. Section 25.1, after Theorem 25.1: the bounds `∑_g a_g deg W_g` and `p_U(ν)` are linear in `ν`, and so is
`f(ν)`; they are `u(ν)` for `u(g) = deg W_g`, `u = p_U` and `u(g) = t_g`. -/
theorem Shape.eval_linear (u : ℕ → ℝ) (ν ν' : Shape δ) (a a' : ℕ) :
    (a • ν + a' • ν').eval u = a * ν.eval u + a' * ν'.eval u := by
  rw [eval_add, eval_smul, eval_smul]

/-- PAPER. Section 25.1, after Theorem 25.1: for fixed `δ` the error term of part (a) is logarithmic in `ν_1`. -/
theorem Shape.log_ddProd_le (ν : Shape δ) : Real.log ν.ddProd / 2 ≤ δ ^ 2 / 4 * Real.log (ν.cols + δ) := by
  rcases δ.eq_zero_or_pos with rfl | hδ
  · simp [ddProd]
  have := (Real.log_le_log (mod_cast ν.ddProd_pos) ν.ddProd_le_rpow).trans_eq (Real.log_rpow (by positivity) _)
  linarith

/-! ## From lines to slopes -/

open Filter Topology in
/-- Step 2 of the proof of Theorem 25.1 (a): divide by `j` and let `j` tend to infinity. -/
private theorem le_of_forall_mul_le {a b c d : ℝ} (h : ∀ j : ℕ, 1 ≤ j → j * a ≤ j * b + c * Real.log j + d) :
    a ≤ b := by
  have limit : Tendsto (fun j : ℕ => (c * Real.log j + d) / j) atTop (𝓝 0) := by asymp
  refine sub_nonpos.1 (ge_of_tendsto limit ((eventually_ge_atTop 1).mono fun j hj => (le_div_iff₀' (mod_cast hj)).2 ?_))
  linarith [h j hj]

namespace HermitianLattice

section Chain

variable [AllPlaces E 𝕜] {ι 𝒜 : Type} [Fintype ι] [DecidableEq ι] [Fintype 𝒜] [LinearOrder 𝒜] {t : ℝ}

/-- In a chain of lattices `N_α`, in which `K_α` is the member before `N_α`, some quotient `N_α / K_α ≠ 0` has slope at
least that of the last member, by (Additivity). -/
theorem exists_quot_ge_of_chain {N : 𝒜 → HermitianLattice E ι 𝕜} (K : ∀ α, (N α).Saturated)
    (before : ∀ α α', α' ⋖ α → (K α).asLattice = N α') (first : ∀ α, IsBot α → (K α).1 = ⊥) {α : 𝒜}
    (h0 : (N α).carrierModule ≠ ⊥) (ht : (N α).rank * t ≤ (N α).deg) :
    ∃ α, K α ≠ ⊤ ∧ t ≤ ((N α).quotient (K α)).slopeOfLattice := by
  induction α using WellFoundedLT.induction with | ind α ih =>
  by_cases h : K α ≠ ⊤ ∧ t ≤ ((N α).quotient (K α)).slopeOfLattice
  · exact ⟨α, h⟩
  have kernel : (K α).asLattice.rank * t ≤ (K α).asLattice.deg ∧ (K α).asLattice.carrierModule ≠ ⊥ := by
    by_cases e : K α = ⊤
    · rw [e]
      exact ⟨ht, h0⟩
    have rk_add : (N α).rank = (K α).asLattice.rank + ((N α).quotient (K α)).rank := (N α).rk_eq_add_quotient (K α)
    have rk_lt : (K α).asLattice.rank < (N α).rank :=
      lt_of_not_ge fun h => e (HermitianLattice.Saturated.eq_of_le_of_rk_le le_top h)
    have quot_lt : ((N α).quotient (K α)).deg / ((N α).quotient (K α)).rank < t := not_le.1 fun h' => h ⟨e, h'⟩
    rw [div_lt_iff₀' (Nat.cast_pos.2 (by omega))] at quot_lt
    rw [rk_add, (N α).deg_eq_add_quotient (K α), Nat.cast_add] at ht
    have lt_deg : (QL.moduleRank (K α).1 : ℝ) * t < (N α).metric.degree (K α).1 :=
      show (K α).asLattice.rank * t < (K α).asLattice.deg by linarith
    exact ⟨lt_deg.le, fun zero => by simp [show (K α).1 = ⊥ from zero] at lt_deg⟩
  obtain ⟨β, hβ⟩ := not_isMin_iff.1 fun least => kernel.2 (first α least.isBot)
  obtain ⟨α', -, covers⟩ := exists_le_covBy_of_lt hβ
  exact ih α' covers.lt (before α α' covers ▸ kernel.2) (before α α' covers ▸ kernel.1)

/-- If the maps `R_α` have no common zero on `M ≠ 0`, some quotient `M_α / (M_α ∩ ker R_α) ≠ 0` in the chain of the
`M_α = {x : R_α' x = 0 for α' > α}` has slope at least `μ(M)`. -/
theorem exists_quot_ge {κ : 𝒜 → Type} [∀ α, Fintype (κ α)] (R : ∀ α, Matrix (κ α) ι E) (M : HermitianLattice E ι 𝕜)
    (h0 : ∀ x ∈ M.carrierModule, (∀ α, R α *ᵥ x = 0) → x = 0) (ht : M.rank * t ≤ M.deg) (hM : M.carrierModule ≠ ⊥) :
    ∃ α, ∃ N : HermitianLattice E ι 𝕜, N.metric = M.metric ∧ N.carrierModule ≤ M.carrierModule ∧
      N.saturatedCut (LinearMap.ker (R α).mulVecLin) ≠ ⊤ ∧
        t ≤ (N.quotient (N.saturatedCut (LinearMap.ker (R α).mulVecLin))).slopeOfLattice := by
  let N (α : 𝒜) := (M.saturatedCut (⨅ α' > α, LinearMap.ker (R α').mulVecLin)).asLattice
  have mem_kernel {α x} : x ∈ ((N α).saturatedCut (LinearMap.ker (R α).mulVecLin)).1 ↔
      x ∈ M.carrierModule ∧ ∀ α' ≥ α, R α' *ᵥ x = 0 := by
    change (x ∈ M.carrierModule ∧ x ∈ (⨅ α' > α, LinearMap.ker (R α').mulVecLin)) ∧ R α *ᵥ x = 0 ↔ _
    simp only [Submodule.mem_iInf, ge_iff_le, le_iff_eq_or_lt, or_imp, forall_and, forall_eq', and_assoc]
    exact and_congr_right fun _ => and_comm
  have : Nonempty 𝒜 := by_contra fun empty =>
    hM ((Submodule.eq_bot_iff _).2 fun x hx => h0 x hx fun α => (empty ⟨α⟩).elim)
  obtain ⟨last, hlast⟩ := Finite.exists_max (id : 𝒜 → 𝒜)
  have all : N last = M := HermitianLattice.ext (Submodule.ext fun x => and_iff_left (by
    simpa using fun α hα => (hα.not_ge (hlast α)).elim)) rfl
  obtain ⟨α, slope⟩ := exists_quot_ge_of_chain (fun α => (N α).saturatedCut (LinearMap.ker (R α).mulVecLin))
    (fun α α' covers => HermitianLattice.ext (Submodule.ext fun x => mem_kernel.trans (and_congr_right fun _ => by
      simp [fun β => (⟨covers.lt.trans_le, covers.ge_of_gt⟩ : α ≤ β ↔ α' < β)])) rfl)
    (fun α least => (Submodule.eq_bot_iff _).2 fun x hx => h0 x (mem_kernel.1 hx).1 fun β =>
      (mem_kernel.1 hx).2 β (least β)) (all ▸ hM) (all ▸ ht)
  exact ⟨α, N α, rfl, HermitianLattice.intersection_le _ _, slope⟩

end Chain

/-- Step 1 of the proof of Theorem 25.1 (a): `Y^(⊗ j)` is a saturated submodule of `M^(⊗ j)`, because the saturated
submodule `Y` is a direct summand of `M` (`HermitianLattice.Saturated.exists_proj`, in the proof of `isSat_pi`). -/
theorem isSat_tpow {ι : Type} [Fintype ι] {M : HermitianLattice E ι 𝕜} (Y : M.Saturated) (j : ℕ) :
    (M.tpow j).IsSaturated (tensorPowerSpan Y.1 j) :=
  isSat_pi fun _ => Y

/-- The dual of a tensor product. -/
theorem dual_pi {J : Type} [Fintype J] [DecidableEq J] {σ : J → Type} [∀ j, Fintype (σ j)]
    [∀ j, DecidableEq (σ j)] (M : ∀ j, HermitianLattice E (σ j) 𝕜) [∀ j, (M j).Full] :
    (HermitianLattice.pi M).dual = .pi fun j => (M j).dual := by
  refine HermitianLattice.ext ?_ (Metric.dualMetric_pi _)
  choose 𝔞 A h0 hu h1 h2 using fun j => (M j).exists_eq_imageUnder_directSumOfIdeals
  have key {X : ∀ j, Submodule (𝓞 E) (σ j → E)} {𝔟 : ∀ j, σ j → FractionalIdealOf E} {B : ∀ j, Matrix (σ j) (σ j) E}
      (h : ∀ j i, 𝔟 j i ≠ 0) (hB : ∀ j, IsUnit (B j).det) (e : ∀ j, X j = imageUnder (B j) (directSumOfIdeals (𝔟 j))) :
      tensorSpanOfFamily X = imageUnder (tensorMatrixOfFamily B) (directSumOfIdeals fun k => ∏ j, 𝔟 j (k j)) :=
    funext e ▸ (IsPseudoBasis.pi fun j => .of_imageUnder (h j)
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (hB j)))).eq_imageUnder
  change dualModule (tensorSpanOfFamily fun j => (M j).carrierModule) =
    tensorSpanOfFamily fun j => dualModule (M j).carrierModule
  rw [key h0 hu h1, key (fun j i => inv_ne_zero (h0 j i)) (fun j => by simpa using (hu j).ne_zero) h2,
    dualModule_imageUnder, dualModule_directSumOfIdeals fun k => Finset.prod_ne_zero_iff.2 fun j _ => h0 j _,
    preimageUnder_eq_imageUnder (B := tensorMatrixOfFamily fun j => (A j)⁻¹ᵀ)]
  · simp only [Finset.prod_inv_distrib]
  · exact (tensorMatrixOfFamily_mul (fun j => (A j)ᵀ) _).trans (by
      simp only [← transpose_mul, nonsing_inv_mul _ (hu _), transpose_one, tensorMatrixOfFamily_one])
  · exact (tensorMatrixOfFamily_mul _ fun j => (A j)ᵀ).trans (by
      simp only [← transpose_mul, mul_nonsing_inv _ (hu _), transpose_one, tensorMatrixOfFamily_one])

variable (U : HermitianLattice E (Fin δ) 𝕜) [U.Full]

/-- Step 1 of the proof of Theorem 25.1 (a): `L_ν(U)^(⊗ j) = 𝒯_ν(U)^(⊗ j) ∩ V_ν(E)^(⊗ j)`, because `L_ν(U)` is a direct
summand of `𝒯_ν(U)`: the tensor power of a projection `P` onto it fixes the right-hand side. -/
theorem powSpan_weyl (j : ℕ) : tensorPowerSpan (weylLattice ν U).carrierModule j =
    tensorPowerSpan (U.word ν.len).carrierModule j ⊓ (tensorPowerSpan (V ν E) j).restrictScalars (𝓞 E) := by
  obtain ⟨P, maps, fixes⟩ := Saturated.exists_proj (M := U.word ν.len) ⟨_, isSat_weylLattice (ν := ν)⟩
  rw [← span_weylLattice (U := U)]
  refine le_antisymm (le_inf (multiSpan_mono fun _ => isSat_weylLattice.le) fun x hx => ?_) fun x hx => ?_
  · exact (span_tensorSpanOfFamily E fun _ => (weylLattice ν U).carrierModule).le (Submodule.subset_span hx)
  · exact tensorMatrixOfFamily_mulVec_eq_self (fun _ => fixes) hx.2 ▸ tensorMatrixOfFamily_mulVec_mem (fun _ => maps)
      hx.1

/-- Step 2 of the proof of Theorem 25.1 (a): `rk L_ν(U) ≤ 𝖽(ν)`. -/
theorem rk_weyl_le_ddProd (ν : Shape δ) : ((weylLattice ν U).rank : ℝ) ≤ ν.ddProd := by
  rw [U.rk_weyl_mul_factorial]
  exact_mod_cast Nat.le_mul_of_pos_right _ (Finset.prod_pos fun k _ => Nat.factorial_pos k)

theorem rk_weyl_pos (ν : Shape δ) : 0 < (weylLattice ν U).rank := rk_weylLattice (U := U) ▸ dimV_pos ν

/-- PAPER. Section 25.1, after Theorem 25.1: for fixed `δ` and `N` the error term of part (b) is logarithmic in
`ν_1`. -/
theorem log_error_le (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (ν : Shape δ) {N : ℝ} (hN : 0 < N) :
    Real.log (4 * N ^ 3 * (weylLattice ν U).rank ^ 3 * ν.ddProd) ≤
    3 * Real.log (2 * N) + 2 * δ ^ 2 * Real.log (ν.cols + δ) :=
  have rk_pos := U.rk_weyl_pos ν
  have dd_pos := ν.ddProd_pos
  calc _ ≤ Real.log ((2 * N) ^ 3 * ν.ddProd ^ 3 * ν.ddProd) := by
        gcongr
        exacts [by nlinarith [pow_pos hN 3], U.rk_weyl_le_ddProd ν]
    _ = 3 * Real.log (2 * N) + 4 * Real.log ν.ddProd := by logs
    _ ≤ _ := by linarith [ν.log_ddProd_le]

/-- The second inequality in Step 2 of the proof of Theorem 25.1 (a). -/
private theorem muMax_weyl_le_discr [AllPlaces E 𝕜] (hν : ν ≠ 0) : (weylLattice ν U).muMax ≤
    (ν.eval U.polygon + Real.log ν.ddProd + Real.log |(discr E : ℝ)| / (2 * finrank ℚ E) : ℝ) := by
  obtain ⟨Y, line, minkowski⟩ := (weylLattice ν U).exists_line_ge (U.rk_weyl_pos ν)
  have log_rk_le := Real.log_le_log (Nat.cast_pos.2 (U.rk_weyl_pos ν)) (U.rk_weyl_le_ddProd ν)
  refine (EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))).1 minkowski |>.trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [deg_line_le hν line]

/-- Step 2 of the proof of Theorem 25.1 (a): `log 𝖽(λ) ≤ δ² log (j ν_1 + δ)` for `λ ≤ j ν`. -/
private theorem log_ddProd_le_of_le (hν : ν ≠ 0) {j : ℕ} {lam : Shape δ} (h : lam ≤ j • ν) :
    Real.log lam.ddProd ≤ δ ^ 2 * Real.log (j * ν.cols + δ) := by
  have cols_le : lam.cols ≤ j * ν.cols := (Shape.cols_le_of_le h).trans_eq (Shape.cols_smul ..)
  have rank_pos := Shape.rank_pos hν
  calc Real.log lam.ddProd ≤ δ ^ 2 / 2 * Real.log (lam.cols + δ) := by linarith [lam.log_ddProd_le]
    _ ≤ δ ^ 2 * Real.log (j * ν.cols + δ) := by
        gcongr
        · exact Real.log_nonneg (by num)
        · linarith [sq_nonneg (δ : ℝ)]
        · exact_mod_cast cols_le

variable [AllPlaces E 𝕜] {U} {j : ℕ} {𝒜 : Type} [Fintype 𝒜] [LinearOrder 𝒜]
  {lam : 𝒜 → Shape δ} {R : ∀ α, Matrix (Tab (lam α)) (Fin j → Tab ν) ℚ}
  {π : ∀ α, Matrix (Tab (lam α)) (Fin j → Tab ν) ℤ}

variable (R) in
/-- The module `Y_α = Y^(⊗ j) ∩ B_(≤ α)`, with the metric of `B = L_ν(U)^(⊗ j)`. -/
private noncomputable def stage (Y : (weylLattice ν U).Saturated) (α : 𝒜) : HermitianLattice E (Fin j → Tab ν) 𝕜 :=
  ((weylLattice ν U).tpow j).sublattice
    (tensorPowerSpan Y.1 j ⊓ modLE (tensorPowerSpan (U.word ν.len).carrierModule j) (tensorPowerSpan (V ν ℚ) j) R α)
    (inf_le_left.trans (isSat_tpow Y j).le)

omit [Fintype 𝒜] [AllPlaces E 𝕜] in
/-- Step 1 of the proof of Theorem 25.1 (a): `R_α` maps `Y_α` to `L_λ(α)(U)`, with kernel `Y'_α = Y^(⊗ j) ∩ B_(< α)`,
the preceding module of the chain of the `Y_α`. -/
private theorem stage_spec (hW : IsWeylFil ((tabRep ν).pow j) (Word.sigmaEquiv fun _ : Fin j => ν.len)
    (tensorPowerSpan (V ν ℚ) j) lam R π) (Y : (weylLattice ν U).Saturated) (α : 𝒜) :
    imageUnder ((R α).map Rat.cast) (stage R Y α).carrierModule ≤ (weylLattice (lam α) U).carrierModule ∧
      let kernel := ((stage R Y α).saturatedCut (LinearMap.ker ((R α).map (Rat.cast : ℚ → E)).mulVecLin)).1
      kernel = tensorPowerSpan Y.1 j ⊓ modLT (tensorPowerSpan (U.word ν.len).carrierModule j)
      (tensorPowerSpan (V ν ℚ) j) R α ∧
        (∀ α', α' ⋖ α → kernel = (stage R Y α').carrierModule) ∧ (IsBot α → kernel = ⊥) := by
  have carried := (Rep.Carries.pi fun _ : Fin j => carries_word (M := U.carrierModule) ν.len).mem_iff hW.reindex
  have integral {x} (hx : x ∈ (stage R Y α).carrierModule) := hW.integral carried α hx.2
  have kernel_eq : ((stage R Y α).saturatedCut (LinearMap.ker ((R α).map (Rat.cast : ℚ → E)).mulVecLin)).1 =
      tensorPowerSpan Y.1 j ⊓ modLT (tensorPowerSpan (U.word ν.len).carrierModule j) (tensorPowerSpan (V ν ℚ) j)
        R α := by
    refine Submodule.ext fun x => ⟨fun h => ⟨h.1.1, (integral h.1).2.1 h.2⟩, fun h => ?_⟩
    have mem : x ∈ (stage R Y α).carrierModule :=
      ⟨h.1, mem_modLE.2 ⟨(mem_modLT.1 h.2).1, fun β hβ => (mem_modLT.1 h.2).2 β hβ.le⟩⟩
    exact ⟨mem, (integral mem).2.2 h.2⟩
  refine ⟨?_, kernel_eq, fun α' covers => kernel_eq.trans (congrArg _ (modLT_eq_modLE covers)), fun least => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (integral hx).1
  · rw [kernel_eq, hW.modLT_of_isBot least, inf_bot_eq]

/-- Step 1 of the proof of Theorem 25.1 (a): some quotient `Y_α / Y'_α ≠ 0` has slope at least `j μ(Y)`. -/
private theorem exists_stage (hW : IsWeylFil ((tabRep ν).pow j) (Word.sigmaEquiv fun _ : Fin j => ν.len)
    (tensorPowerSpan (V ν ℚ) j) lam R π) {Y : (weylLattice ν U).Saturated} (h0 : Y.1 ≠ ⊥) :
    ∃ α, let kernel := (stage R Y α).saturatedCut (LinearMap.ker ((R α).map (Rat.cast : ℚ → E)).mulVecLin)
      kernel ≠ ⊤ ∧ j * Y.asLattice.slopeOfLattice ≤ ((stage R Y α).quotient kernel).slopeOfLattice := by
  let power : ((weylLattice ν U).tpow j).Saturated := ⟨tensorPowerSpan Y.1 j, isSat_tpow Y j⟩
  have rk_ne : Y.asLattice.rank ≠ 0 := mt moduleRank_eq_zero_iff.1 h0
  have rk_pow_ne : power.asLattice.rank ≠ 0 :=
    (rk_tensorSpanOfFamily fun _ => Y.asLattice.finitelyGenerated).trans_ne (Finset.prod_ne_zero_iff.2 fun _ _ => rk_ne)
  have mu_pow : power.asLattice.slopeOfLattice = j * Y.asLattice.slopeOfLattice := by
    simpa using! mu_pi (M := fun _ : Fin j => Y.asLattice) fun _ => rk_ne
  have deg_pow : power.asLattice.rank * (j * Y.asLattice.slopeOfLattice) = power.asLattice.deg := by
    rw [← mu_pow, slopeOfLattice, Metric.submoduleSlope, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 rk_pow_ne)]
  have mem_B {x} (hx : x ∈ tensorPowerSpan Y.1 j) :
      x ∈ modIn (tensorPowerSpan (U.word ν.len).carrierModule j) (tensorPowerSpan (V ν ℚ) j) := by
    obtain ⟨int, mem⟩ := (U.powSpan_weyl j).le (power.2.le hx)
    refine ⟨int, (extQ_tensorSpanOfFamily _).ge ?_⟩
    simp only [V, extQ_VW]
    exact mem
  have : Nonempty 𝒜 := by_contra fun empty => rk_pow_ne
    (moduleRank_eq_zero_iff.2 ((Submodule.eq_bot_iff _).2 fun x hx =>
    hW.eq_zero (mem_B hx).2 fun α => (empty ⟨α⟩).elim))
  obtain ⟨last, hlast⟩ := Finite.exists_max (id : 𝒜 → 𝒜)
  have all : stage R Y last = power.asLattice :=
    HermitianLattice.ext (inf_eq_left.2 fun _ hx => (modLE_of_isTop hlast).ge (mem_B hx)) rfl
  exact exists_quot_ge_of_chain _ (fun α α' covers => HermitianLattice.ext ((stage_spec hW Y α).2.2.1 α' covers) rfl)
    (fun α => (stage_spec hW Y α).2.2.2) (all ▸ moduleRank_eq_zero_iff.not.1 rk_pow_ne) (all ▸ deg_pow.le)

/-- The first inequality in Step 2 of the proof of Theorem 25.1 (a), for a shape `λ = λ(α) ≤ j ν`. -/
private theorem exists_le_muMax (hν : ν ≠ 0) (hj : 1 ≤ j) {Y : (weylLattice ν U).Saturated} (h0 : Y.1 ≠ ⊥) :
    ∃ lam ≤ j • ν, ((j * Y.asLattice.slopeOfLattice - (j - 1) * Real.log ν.ddProd / 2 : ℝ) : EReal) ≤
      (weylLattice lam U).muMax := by
  obtain ⟨𝒜, _, _, lam, R, π, hW, hR⟩ := exists_isWeylFil_pow hν hj
  obtain ⟨α, ne_top, slope⟩ := exists_stage hW h0
  obtain ⟨shape_le, norm_le⟩ := hR α
  have pos : (0 : ℝ) < ν.ddProd ^ (j - 1) := pow_pos (Int.cast_pos.2 ν.ddProd_pos) _
  have opLe : (stage R Y α).OpLe ((R α).map Rat.cast) (weylLattice (lam α) U).metric fun _ => √(ν.ddProd ^ (j - 1)) :=
    (opLe_iff _ fun _ => Real.sqrt_nonneg _).2 fun v x _ => by
      simpa only [Real.sq_sqrt pos.le, Metric.rep_pi, Metric.rep_wordRep]
        using! norm_le.sqAt_le (hW.hom α).1 U.metric v x
  have images := (stage R Y α).mu_quotient_le_mu_imageUnder (fun _ => Real.sqrt_pos.2 pos) opLe ne_top
  rw [mean_const, Real.log_sqrt pos.le, Real.log_pow, Nat.cast_pred hj] at images
  have index := (weylLattice (lam α) U).mu_le_muMax (stage_spec hW Y α).1 fun e =>
    ne_top (top_unique fun x hx => ⟨hx, e.le ⟨x, hx, rfl⟩⟩)
  exact ⟨_, shape_le, (EReal.coe_le_coe_iff.2 (by linarith)).trans index⟩

/-- Step 2 of the proof of Theorem 25.1 (a): the bound for the slopes of the saturated submodules of `L_ν(U)`. -/
private theorem mu_le (hν : ν ≠ 0) {Y : (weylLattice ν U).Saturated} (h0 : Y.1 ≠ ⊥) :
    Y.asLattice.slopeOfLattice ≤ ν.eval U.polygon + Real.log ν.ddProd / 2 := by
  set D := Real.log |(discr E : ℝ)| / (2 * finrank ℚ E) with hD
  refine le_of_forall_mul_le (c := δ ^ 2) (d := δ ^ 2 * Real.log (ν.cols + δ) + D) fun j hj => ?_
  obtain ⟨lam, shape_le, first⟩ := exists_le_muMax hν hj h0
  have display : j * Y.asLattice.slopeOfLattice - (j - 1) * Real.log ν.ddProd / 2 ≤
      lam.eval U.polygon + Real.log lam.ddProd + D :=
    EReal.coe_le_coe_iff.1 (first.trans (U.muMax_weyl_le_discr (ne_zero_of_le_smul hν hj shape_le)))
  have polygon_le : lam.eval U.polygon ≤ j * ν.eval U.polygon :=
    (Shape.eval_mono (U.eval_polygon ν).2.2 U.degree.polygon_zero shape_le).trans_eq (Shape.eval_smul ..)
  have log_le : Real.log lam.ddProd ≤ δ ^ 2 * (Real.log j + Real.log (ν.cols + δ)) :=
    (log_ddProd_le_of_le hν shape_le).trans <| by
      gcongr
      logs [Shape.cols_pos.2 hν, j * ν.cols + δ ≤ j * (ν.cols + δ)]
  linarith [Real.log_nonneg (Int.cast_one_le_of_pos (R := ℝ) ν.ddProd_pos)]

variable {W : ℕ → U.Saturated}

/-- The second inequality of Theorem 25.1 (a). -/
theorem muMax_weyl_le (U : HermitianLattice E (Fin δ) 𝕜) [U.Full] (hν : ν ≠ 0) :
    (weylLattice ν U).muMax ≤ (ν.eval U.polygon + Real.log ν.ddProd / 2 : ℝ) :=
  (weylLattice ν U).degree.muMaxOn_le_iff.2 fun Y hY _ => ((weylLattice ν U).degree_slope_bot Y).trans_le
    (mu_le hν fun e => hY.ne' (Subtype.ext e))

/-- The first inequality of Theorem 25.1 (a), by Lemma 15.11 (b). -/
theorem eval_deg_le_muMax_weyl (hW : IsFlagFor ν W) :
    (ν.eval fun g => U.metric.degree (W g).1 : ℝ) ≤ (weylLattice ν U).muMax := by
  have h := (weylLattice ν U).mu_le_muMax hW.isSat.le (moduleRank_eq_zero_iff.not.1 (hW.rk_flagLine ▸ one_ne_zero))
  rwa [Metric.submoduleSlope, hW.rk_flagLine, hW.deg_flagLine, Nat.cast_one, div_one] at h

/-- Theorem 25.1 (a). -/
theorem duality_slopes (hν : ν ≠ 0) (hW : IsFlagFor ν W) :
    (ν.eval fun g => U.metric.degree (W g).1 : ℝ) ≤ (weylLattice ν U).muMax ∧
      (weylLattice ν U).muMax ≤ (ν.eval U.polygon + Real.log ν.ddProd / 2 : ℝ) :=
  ⟨eval_deg_le_muMax_weyl hW, U.muMax_weyl_le hν⟩

omit [U.Full] [AllPlaces E 𝕜] in
/-- PAPER. Section 25.1, after Theorem 25.1: the two bounds agree if the `W_g` are terms of the canonical filtration (so
that the lengths of the columns of `ν` are ranks of terms). -/
theorem eval_deg_eq_of_isTerm [AllPlaces E 𝕜] (hW : IsFlagFor ν W) (ht : ∀ g, ν.mult g ≠ 0 → ∃ t, U.IsGe t (W g)) :
    (ν.eval fun g => U.metric.degree (W g).1) = ν.eval U.polygon := by
  rw [ν.eval_eq, ν.eval_eq]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : ν.mult g = 0
  · simp [h]
  · rw [← U.degree_deg, ← Degree.IsTerm.polygon_rk ((ht g h).imp fun _ => (U.eq_ge_iff _).2), degree_rk, hW.rk_eq g h]

end HermitianLattice

/-! ## Integral forms -/

variable {k : ℕ}

/-- Transference for `L_ν(U)`: a bound for the degrees of the lines gives an integral form. -/
theorem exists_isIntegralForm_of_lines (U : HermitianLattice (EN k) (Fin δ)) [U.Full] {t : ℝ}
    (ht : ∀ Y : (weylLattice ν U).Saturated, moduleRank Y.1 = 1 → (weylLattice ν U).metric.degree Y.1 ≤ t) :
    ∃ φ, (weylLattice ν U).IsIntegralForm φ ∧ Real.log ((weylLattice ν U).formOperatorNorm φ) ≤
      2 * t + Real.log (4 * (2 ^ k) ^ 3 * dimV ν ^ 3) := by
  obtain ⟨_, φ, ⟨⟨Y, line, rfl⟩, -⟩, integral, le⟩ := (weylLattice ν U).transference (U.rk_weyl_pos ν)
  rw [rk_weylLattice, mul_right_comm] at le
  exact ⟨φ, integral, by linarith [ht Y line]⟩

/-- Theorem 25.1 (b); the number `t` is the minimum of `log |φ|_T`. -/
theorem duality_forms {U : HermitianLattice (EN k) (Fin δ)} [U.Full] {W : ℕ → U.Saturated} (hν : ν ≠ 0)
    (hW : IsFlagFor ν W) :
    ∃ t : ℝ, IsLeast {x | ∃ φ, (weylLattice ν U).IsIntegralForm φ ∧ x = Real.log ((weylLattice ν U).formOperatorNorm φ)}
      t ∧ (2 * ν.eval fun g => U.metric.degree (W g).1 : ℝ) ≤ 2 * (weylLattice ν U).muMax ∧
        2 * (weylLattice ν U).muMax ≤ t ∧
      t ≤ 2 * ν.eval U.polygon + Real.log (4 * (2 ^ k) ^ 3 * (weylLattice ν U).rank ^ 3 * ν.ddProd) := by
  obtain ⟨φ, integral, le⟩ := exists_isIntegralForm_of_lines U fun _ => HermitianLattice.deg_line_le hν
  obtain ⟨t, least⟩ := HermitianLattice.exists_isLeast_log_opNorm (U.rk_weyl_pos ν) integral
  refine ⟨t, least, ?first, ?second, ?third⟩
  case first =>
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (HermitianLattice.duality_slopes hν hW).1 (by norm_num)
  case second =>
    obtain ⟨ψ, hψ, rfl⟩ := least.1
    refine (mul_le_mul_of_nonneg_left hψ.muMax_le (by norm_num)).trans_eq ?_
    exact (EReal.coe_mul 2 _).symm.trans (by rw [mul_div_cancel₀ _ two_ne_zero])
  case third =>
    calc t ≤ Real.log ((weylLattice ν U).formOperatorNorm φ) := least.2 ⟨φ, integral, rfl⟩
      _ ≤ 2 * ν.eval U.polygon + Real.log ν.ddProd + Real.log (4 * (2 ^ k) ^ 3 * dimV ν ^ 3) := by linarith
      _ = _ := by
        rw [rk_weylLattice, Real.log_mul (x := _ * _ * _) (by positivity) (by positivity)]
        ring

/-- PAPER. Remark 25.2. -/
theorem IsLatticeOver.deg_eq_log_nd {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {n : ℕ} {U : HermitianLattice (EN k) (Fin δ)} {φ : (Fin δ → EN k) →+ F}
    (o : IsLatticeOver n Λ ζ U φ) :
    (∀ W : U.Saturated, 1 ≤ moduleRank W.1 →
      U.metric.degree W.1 = moduleRank W.1 * Real.log (cDict k / Euclid.normalizedDet (imageZ φ W.1))) ∧
      U.polygon = majorant
        (insert (0, 0) {p | ∃ W : U.Saturated, 1 ≤ moduleRank W.1 ∧ p = (moduleRank W.1, U.metric.degree W.1)}) := by
  refine ⟨fun W hW => ?_, ?_⟩
  · have dictionary : Euclid.normalizedDet (imageZ φ W.1) = cDict k * Real.exp (-U.metric.submoduleSlope W.1) :=
      (o.realizes.nd_imageZ (U.fg_of_le W.2.le) (moduleRank_eq_zero_iff.not.1 (by omega))).2
    rw [dictionary, div_mul_cancel_left₀ (one_pos.trans_le (one_le_cDict k)).ne', ← Real.exp_neg, Real.log_exp, neg_neg,
      Metric.submoduleSlope, mul_div_cancel₀ _ (by positivity)]
  · refine congrArg majorant (Set.ext fun p => ⟨?_, ?_⟩)
    · rintro ⟨W, rfl⟩
      by_cases h : moduleRank W.1 = 0
      · exact .inl (by simp [Degree.point, moduleRank_eq_zero_iff.1 h])
      · exact .inr ⟨W, by omega, rfl⟩
    · rintro (rfl | ⟨W, -, rfl⟩)
      · exact ⟨⊥, by simp [Degree.point]⟩
      · exact ⟨W, rfl⟩

end QL
