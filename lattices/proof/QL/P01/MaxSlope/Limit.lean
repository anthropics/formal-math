/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Absolute.Zhang
import QL.Analysis.Asymp.Tactic.Rules
public import QL.P01.WeylLattice.Duality
import QL.P01.WeylLattice.Text
import QL.P01.MaxSlope.Main
import QL.P01.MaxSlope.Exist
import QL.P01.MaxSlope.Stronger
import QL.P01.Square.Exchange
import QL.P01.Square.PurityCore
import QL.LinAlg.Tensor.Exterior
import QL.P01.Weyl.Tab
import QL.P01.Weyl.Dim
import QL.Lattice.Hermitian.Degree.Product

/-! # The limit of the maximal slopes of `L_(m,g)(U)` (Remark 25.18, last item) -/

public section

namespace QL

open Filter Topology Asymptotics Shape Matrix MvPolynomial

variable {E : Type} [Field E] {δ g : ℕ}

/-- The functionals on `annih I m` are the forms of degree `m` modulo `I`. -/
theorem exists_formDual {ι : Type} [Fintype ι] [DecidableEq ι] (I : Ideal (MvPolynomial ι E)) (m : ℕ) :
    ∃ Φ : homogeneousSubmodule ι E m →ₗ[E] Module.Dual E (annih I m), Function.Surjective Φ ∧ (∀ p, Φ p = 0 ↔ p.1 ∈ I) ∧
      ∀ f t, Φ ⟨tensForm f, isHomogeneous_tensForm f⟩ t = f ⬝ᵥ t.1 := by
  let form := (tensFormLin E ι m).codRestrict (homogeneousSubmodule ι E m) isHomogeneous_tensForm
  have onto : Function.Surjective form := fun p => (exists_tensForm_eq p.2).imp fun _ e => Subtype.ext e
  obtain ⟨lift, form_lift⟩ := form.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 onto)
  let Φ := (annih I m).dualRestrict ∘ₗ dotProductBilin E E ∘ₗ lift
  have apply_form (f) (t : annih I m) : Φ (form f) t = f ⬝ᵥ t.1 := by
    have same_form : tensForm (lift (form f)) = tensForm f := congrArg Subtype.val (LinearMap.congr_fun form_lift _)
    refine sub_eq_zero.1 ((sub_dotProduct ..).symm.trans (t.2 _ ?_))
    rw [tensForm_sub, same_form, sub_self]
    exact I.zero_mem
  refine ⟨Φ, fun χ => ?_, fun p => ?_, apply_form⟩
  · obtain ⟨χ', rfl⟩ := Subspace.dualRestrict_surjective χ
    refine ⟨form fun w => χ' (Pi.single w 1), LinearMap.ext fun t => (apply_form _ t).trans ?_⟩
    rw [Submodule.dualRestrict_apply, χ'.pi_apply_eq_sum_univ, dotProduct_comm]
    exact Finset.sum_congr rfl fun w _ => congrArg (_ * χ' ·) (funext fun _ => by simp [Pi.single_apply, eq_comm])
  · obtain ⟨f, rfl⟩ := onto p
    simp only [LinearMap.ext_iff, apply_form, Subtype.forall]
    exact tensForm_mem_iff.symm

attribute [local instance] gradedAlgebra in
theorem isGraded_plucker : IsGraded (plucker E δ g) := Ideal.homogeneous_span _ _ fun _ h => h.1

theorem annih_plucker (m : ℕ) : annih (plucker E δ g) m =
    Submodule.span E {z | ∃ x : Fin g → Fin δ → E, z = tensorPowerVector (wedge x) m} := by
  have h (f) : tensForm f ∈ plucker E δ g ↔ ∀ x : Fin g → Fin δ → E, f ⬝ᵥ tensorPowerVector (wedge x) m = 0 :=
    ⟨fun h x => (aeval_tensForm f _).symm.trans
      (Ideal.span_le (I := RingHom.ker (aeval (wedge x))).2 (fun _ hp => hp.2 x) h),
      fun h => Ideal.subset_span ⟨⟨m, isHomogeneous_tensForm f⟩, fun x => (aeval_tensForm f _).trans (h x)⟩⟩
  refine le_antisymm (fun t ht => Submodule.mem_of_forall_mem_perp fun f hf => ?_)
    (Submodule.span_le.2 fun _ ⟨x, e⟩ f hf => e ▸ (h f).1 hf x)
  exact ht f ((h f).2 fun x => (dotProduct_comm ..).trans (hf _ (Submodule.subset_span ⟨x, rfl⟩)))

/-- The Plücker relations are the Garnir relations between two columns. -/
private theorem mem_pluckerRelations {q : MvPolynomial (IndexSubset δ g) E} : q ∈ pluckerRelations E δ g ↔
    ∃ (s t : ℕ) (L Z M : Finset (Fin δ)),
      g < Z.card ∧ q = ∑ p : IndexSubset δ s × IndexSubset δ t × IndexSubset δ g × IndexSubset δ g,
      garnirCoef L Z M p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 • (X p.2.2.1 * X p.2.2.2) := by
  simp only [Fintype.sum_prod_type]
  rfl

private theorem pluckerRelations_subset (hg : g ≤ δ) : pluckerRelations E δ g ⊆ plucker E δ g := by
  intro q hq
  obtain ⟨s, t, L, Z, M, hZ, rfl⟩ := mem_pluckerRelations.1 hq
  refine Ideal.subset_span ⟨⟨2, .sum _ _ _ fun p _ => (homogeneousSubmodule _ E 2).smul_of_tower_mem _
    ((isHomogeneous_X E _).mul (isHomogeneous_X E _))⟩, fun x => ?_⟩
  let A : Matrix (Fin δ) (Fin δ) E := of fun a b => if h : b.1 < g then x ⟨b, h⟩ a else 0
  have minor (W : IndexSubset δ g) : compound g A W (head hg) = wedge x W := by
    rw [compound_apply, increasingList_head, wedge_apply, ← det_transpose]
    congr 1
    ext r c
    simp [A]
  simpa [minor] using garnir_compound (s := s) (t := t) A (H := head hg) (H' := head hg) subset_rfl hZ
    ⟨L, rfl⟩ ⟨Z, rfl⟩ ⟨M, rfl⟩

/-- A tensor that the Plücker relations annihilate satisfies the Garnir relations. -/
private theorem garnir_of_mem_annih {m : ℕ} {y : (Fin m → IndexSubset δ g) → E}
    (hy : y ∈ annih (.span (pluckerRelations E δ g)) m) : Garnir (c := fun _ => g) y := by
  intro i j hij _ k N r s t hN L Z M A
  have monomial (W W' : IndexSubset δ g) : tensForm (Pi.single (Function.update (Function.update A j W) i W') (1 : E)) =
      X W * X W' * ∏ l ∈ (Finset.univ.erase i).erase j, X (A l) := by
    rw [tensForm_single, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), Function.update_self,
      Function.update_of_ne hij.symm, Function.update_self, mul_left_comm, mul_assoc]
    refine congrArg _ (congrArg _ (Finset.prod_congr rfl fun l hl => ?_))
    rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)),
      Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have zero := hy (∑ p : IndexSubset δ s × IndexSubset δ t × IndexSubset δ g × IndexSubset δ g,
    garnirCoef L.1 Z.1 M.1 p.1.1 p.2.1.1 p.2.2.1.1 p.2.2.2.1 •
      Pi.single (Function.update (Function.update A j p.2.2.1) i p.2.2.2) 1) (by
      change tensFormLin E _ m _ ∈ _
      simp only [map_sum, map_zsmul]
      simp only [tensFormLin, LinearMap.coe_mk, AddHom.coe_mk, monomial, ← smul_mul_assoc _ (_ * _),
        ← Finset.sum_mul]
      exact Ideal.mul_mem_right _ _
        (Ideal.subset_span (mem_pluckerRelations.2 ⟨s, t, L.1, Z.1, M.1, Z.card.symm ▸ hN, rfl⟩)))
  simp only [sum_dotProduct, smul_dotProduct, single_one_dotProduct] at zero
  simpa only [zsmul_eq_mul] using zero

/-- PAPER. Remark 25.18, last item: the Plücker relations generate the ideal of the forms that vanish at all
decomposable vectors. -/
theorem span_pluckerRelations [CharZero E] (h0 : 0 < g) (hg : g ≤ δ) :
    Ideal.span (pluckerRelations E δ g) = plucker E δ g := by
  refine (Ideal.span_le.2 (pluckerRelations_subset hg)).antisymm (Ideal.span_le.2 fun p hp => ?_)
  obtain ⟨m, hm⟩ := hp.1
  obtain ⟨f, rfl⟩ := exists_tensForm_eq hm
  refine tensForm_mem_iff.2 fun y hy => (tensForm_mem_iff (I := plucker E δ g)).1 (Ideal.subset_span hp) y ?_
  have mem_VW {l} {c : Fin l → ℕ} (cols : (m • ω δ g).cols = l) (len : ∀ i, c i = g) {z : Word δ c → E}
      (hz : Garnir z) : z ∈ VW δ c E := by
    subst cols
    obtain rfl : c = (m • ω δ g).len := funext fun i => (len i).trans (len_smul_ω hg i).symm
    exact hz.mem_V
  exact (annih_plucker m).ge ((HermitianLattice.VW_const hg m).le
    (mem_VW (by simp [cols_ω h0 hg]) (fun _ => rfl) (garnir_of_mem_annih hy)))

open Square Square.Purity in
/-- The zeros of the Plücker relations, over any extension, are decomposable: the coordinates of `π_1 (ξ ⊗ ξ)` are
quadratic forms that vanish at the decomposable vectors. -/
theorem IsZeroOf.exists_mem_wedgeSpan {E' : Type} [Field E'] [Algebra E E'] {ξ : IndexSubset δ g → E'}
    (h : IsZeroOf ξ (plucker E δ g)) :
    ∃ X : Submodule E' (Fin δ → E'), Module.finrank E' X = g ∧ ξ ∈ wedgeSpan g X := by
  have hπ : (piC δ g 1).map Int.cast *ᵥ tensorOfTwo ξ ξ = 0 := funext fun p => by
    let q : MvPolynomial (IndexSubset δ g) E := ∑ r, piC δ g 1 p r • (X r.1 * X r.2)
    have value {F : Type} [Field F] [Algebra E F] (w : IndexSubset δ g → F) :
        aeval w q = ((piC δ g 1).map Int.cast *ᵥ tensorOfTwo w w) p := by simp [q, mulVec, dotProduct, tensorOfTwo]
    have hq : q.IsHomogeneous 2 := .sum _ _ _ fun _ _ =>
      (homogeneousSubmodule _ E 2).smul_of_tower_mem _ ((isHomogeneous_X ..).mul (isHomogeneous_X ..))
    exact (value ξ).symm.trans
      (h.2 _ (Ideal.subset_span ⟨⟨2, hq⟩, fun x => (value _).trans (congrFun (piC_mulVec_wedge one_pos x) p)⟩))
  exact ⟨_, finrank_support (η := fun _ : Unit => ξ) (fun _ => h.1) fun _ _ => hπ, (isLeast_support _).1 ()⟩

variable [NumberField E]

/-- The line through a vector `ξ ≠ 0` of `∧^g X`, where `dim X = g`, is `∧^g W` for `W = U ∩ X`. -/
private theorem HermitianLattice.line_eq_wedgeMod (U : HermitianLattice E (Fin δ) ℂ) [U.Full]
    {X : Submodule E (Fin δ → E)} (hX : Module.finrank E X = g) {ξ : IndexSubset δ g → E} (hξ : ξ ∈ wedgeSpan g X)
    (h0 : ξ ≠ 0) :
    ((U.wedge g).line ξ).1 = exteriorPowerModule g (U.saturatedCut X).1 := by
  refine congrArg Subtype.val (HermitianLattice.Saturated.eq_of_le_of_rk_le
    (b := ⟨_, U.isSat_wedge (U.saturatedCut X) g⟩) (Sat.span_le_span.1 ?_) ?_)
  · refine (HermitianLattice.span_intersection ..).trans_le
      (inf_le_right.trans ((Submodule.span_singleton_le_iff_mem ..).2 ?_))
    exact (span_exteriorPowerModule _).ge ((congrArg (wedgeSpan g) (U.span_saturatedCut X)).ge hξ)
  · exact ((rk_wedgeMod (U.fg_of_le (HermitianLattice.intersection_le ..))).trans
      ((congrArg (·.choose g) ((rk_saturatedCut X).trans hX)).trans
      g.choose_self)).trans_le (HermitianLattice.rk_line _ ((U.wedge g).mem_span _) h0).ge

/-- Remark 25.18, last item: `L_(m,g)(U)` consists of the tensors in `(∧^g U)^(⊗ m)` that the Plücker relations of
degree `m` annihilate. -/
theorem HermitianLattice.reindex_weyl_eq_sec (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (hg : g ≤ δ) {m : ℕ}
    (σ : Matching (m • ω δ g).len fun _ : Fin m => g) :
    (weylLattice (m • ω δ g) U).reindex (σ.word δ) = (U.wedge g).sec (plucker E δ g) m := by
  rw [HermitianLattice.reindex_weyl_smul_ω _ hg, sec, annih_plucker]
  rfl

/-- PAPER. Remark 25.18, last item: a tensor lies in `L_(m,g)(U)` if and only if it lies in `(∧^g U)^(⊗ m)` and the
Plücker relations annihilate it; `σ` numbers the columns. -/
theorem HermitianLattice.comp_mem_weyl_iff (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (h0 : 0 < g) (hg : g ≤ δ) {m : ℕ}
    (σ : Matching (m • ω δ g).len fun _ : Fin m => g) (x) : x ∘ σ.word δ ∈ (weylLattice (m • ω δ g) U).carrierModule ↔
      x ∈ (tensorSpanOfFamily fun _ => exteriorPowerModule g U.carrierModule) ∧
        ∀ f, tensForm f ∈ Ideal.span (pluckerRelations E δ g) → f ⬝ᵥ x = 0 := by
  rw [span_pluckerRelations h0 hg, ← mem_reindex, U.reindex_weyl_eq_sec hg σ]
  rfl

/-- PAPER. Remark 25.18, last item: the functionals on `L_(m,g)(U)` are the forms of degree `m` in the Plücker
coordinates, modulo the Plücker relations. -/
theorem HermitianLattice.exists_dual_weyl (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (h0 : 0 < g) (hg : g ≤ δ) {m : ℕ}
    (σ : Matching (m • ω δ g).len fun _ : Fin m => g) :
    ∃ Φ : homogeneousSubmodule (IndexSubset δ g) E m →ₗ[E] Module.Dual E (weylLattice (m • ω δ g) U).span,
      Function.Surjective Φ ∧ (∀ p, Φ p = 0 ↔ p.1 ∈ Ideal.span (pluckerRelations E δ g)) ∧
        ∀ p f y, p.1 = tensForm f → Φ p y = f ⬝ᵥ (y.1 ∘ (σ.word δ).symm) := by
  rw [span_pluckerRelations h0 hg]
  let renumber := LinearEquiv.funCongrLeft E E (σ.word δ).symm
  have span_eq : ((weylLattice (m • ω δ g) U).reindex (σ.word δ)).span = annih (plucker E δ g) m :=
    U.reindex_weyl_eq_sec hg σ ▸ span_saturatedCut _
  have image : (weylLattice (m • ω δ g) U).span.map renumber.toLinearMap = annih (plucker E δ g) m :=
    (Submodule.map_span ..).trans span_eq
  obtain ⟨Φ, onto, kernel, apply_form⟩ := exists_formDual (plucker E δ g) m
  let onDuals := (renumber.ofSubmodules _ _ image).dualMap
  refine ⟨onDuals ∘ₗ Φ, onDuals.surjective.comp onto, fun p => onDuals.map_eq_zero_iff.trans (kernel p), ?_⟩
  rintro ⟨_, _⟩ f y rfl
  exact apply_form f _

omit [NumberField E] in
/-- The zeros of the Plücker relations span the lines `∧^g W`. -/
private theorem HermitianLattice.pointsLe_plucker (U : HermitianLattice E (Fin δ) ℂ) [U.Full] {s : ℝ}
    (hs : U.absDeg g ≤ s) :
    (U.wedge g).PointsLe (plucker E δ g) s := fun E' _ _ _ ξ hξ => by
  obtain ⟨X, hX, mem⟩ := hξ.exists_mem_wedgeSpan
  have hW := (rk_saturatedCut (U := U.extend E') X).trans hX
  rw [extend_wedge, (U.extend E').line_eq_wedgeMod hX mem hξ.1]
  exact ((U.extend E').metric.deg_exteriorPowerModule_top (fg_of_le _ (saturatedCut _ X).2.le) hW).trans_le
    (EReal.coe_le_coe_iff.1 (absDeg_le_iff.1 hs E' _ hW))

/-- PAPER. Remark 25.18, last item (Zhang's theorem for a Grassmannian): the limit of `μ m / m`, for
`μ m = μ_max(L_(m,g)(U))`, is the supremum `s` of the degrees of the saturated submodules of rank `g` over all finite
extensions. -/
theorem HermitianLattice.tendsto_muMax_weyl (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (h0 : 0 < g) (hg : g ≤ δ) :
    ∃ (μ : ℕ → ℝ) (s : ℝ), (∀ m, (weylLattice (m • ω δ g) U).muMax = μ m) ∧ U.absDeg g = s ∧
      Tendsto (fun m : ℕ => μ m / m) atTop (𝓝 s) := by
  have hr : g ≤ U.rank := hg.trans_eq (U.rk_fin).symm
  choose μ muMax_eq using fun m : ℕ =>
    (weylLattice (m • ω δ g) U).exists_muMax_eq (rk_weylLattice (U := U) ▸ dimV_pos _)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, U.absDeg g = s := ⟨_, (EReal.coe_toReal
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) (absDeg_le_polygon hr)) (bot_lt_absDeg hr).ne').symm⟩
  have sec_eq (m) : ((U.wedge g).sec (plucker E δ g) m).muMax = μ m := by
    obtain ⟨σ⟩ := nonempty_matching_pow hg m
    rw [← U.reindex_weyl_eq_sec hg σ, muMax_reindex, muMax_eq]
  refine ⟨μ, s, muMax_eq, hs, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨_, ⟨E', _, _, _, W, hW, rfl⟩, close⟩ := lt_sSup_iff.1
    ((EReal.coe_lt_coe_iff.2 (sub_lt_self s hε)).trans_eq hs.symm)
  filter_upwards [(U.pointsLe_plucker hs.le).eventually_muMax_le isGraded_plucker (half_pos hε), eventually_ge_atTop 1]
    with m upper hm
  have lower := eval_deg_le_muMax_weyl (isFlagFor_const m hW)
  rw [← extend_weyl, muMax_extend, eval_smul, eval_ω_of_pos h0 hg, muMax_eq, EReal.coe_le_coe_iff] at lower
  rw [sec_eq, EReal.coe_le_coe_iff] at upper
  rw [EReal.coe_lt_coe_iff] at close
  have m_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [Real.dist_eq, abs_sub_lt_iff, sub_lt_iff_lt_add, sub_lt_comm, div_lt_iff₀ m_pos, lt_div_iff₀ m_pos]
  constructor <;> nlinarith

/-- PAPER. Remark 25.18, last item, and the text after Theorem 25.1: hence `μ_max(L_(m,g)(U)) ≤ m p_U(g) + o(m)` for
every fixed `U`. -/
theorem HermitianLattice.exists_muMax_weyl_le (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (h0 : 0 < g) (hg : g ≤ δ) :
    ∃ r : ℕ → ℝ, (r =o[atTop] fun m : ℕ => (m : ℝ)) ∧
      ∀ m : ℕ, (weylLattice (m • ω δ g) U).muMax ≤ (m * U.polygon g + r m : ℝ) := by
  obtain ⟨μ, s, muMax_eq, sup_eq, limit⟩ := U.tendsto_muMax_weyl h0 hg
  have sup_le : s ≤ U.polygon g :=
    EReal.coe_le_coe_iff.1 (sup_eq ▸ absDeg_le_polygon (M := U) (hg.trans_eq (U.rk_fin).symm))
  refine ⟨fun m => μ m - m * s, by asymp, fun m => ?_⟩
  rw [muMax_eq, EReal.coe_le_coe_iff]
  linarith [mul_le_mul_of_nonneg_left sup_le m.cast_nonneg]

/-- PAPER. Remark 25.18, last item: the same for lattices with real metrics over a totally real field. -/
theorem HermitianLattice.exists_muMax_weyl_le_real [NumberField.IsTotallyReal E] (U : HermitianLattice E (Fin δ))
    [U.Full] (h0 : 0 < g) (hg : g ≤ δ) :
    ∃ r : ℕ → ℝ, (r =o[atTop] fun m : ℕ => (m : ℝ)) ∧
      ∀ m : ℕ, (weylLattice (m • ω δ g) U).muMax ≤ (m * U.polygon g + r m : ℝ) := by
  simpa only [← U.herm_weylLattice, HermitianLattice.muMax_complexify,
    U.polygon_complexify] using U.complexify.exists_muMax_weyl_le h0 hg

/-- PAPER. Remark 25.18, after the items: the upper bound of Theorem 25.1 (a) yields no rate of convergence to the limit
in the last item if this limit is smaller than `p_U(g)`; it exceeds `μ m = μ_max(L_(m,g)(U))` by more than `o(m)`. -/
theorem HermitianLattice.not_isLittleO_bound (U : HermitianLattice E (Fin δ) ℂ) [U.Full] (h0 : 0 < g) (hg : g ≤ δ)
    (lt : U.absDeg g < U.polygon g) : ∃ μ : ℕ → ℝ, (∀ m, (weylLattice (m • ω δ g) U).muMax = μ m) ∧
      ¬(fun m : ℕ => (m • ω δ g).eval U.polygon + Real.log (m • ω δ g).ddProd / 2 - μ m) =o[atTop]
        fun m : ℕ => (m : ℝ) := by
  obtain ⟨μ, s, muMax_eq, sup_eq, limit⟩ := U.tendsto_muMax_weyl h0 hg
  have gap : 0 < U.polygon g - s := sub_pos.2 (EReal.coe_lt_coe_iff.1 (sup_eq ▸ lt))
  have near : (fun m => μ m - m * s) =o[atTop] fun m : ℕ => (m : ℝ) := by asymp
  refine ⟨μ, muMax_eq, fun small => not_isLittleO_mul_natCast gap.ne' ?_⟩
  refine (isBigO_of_le _ fun m => ?_).trans_isLittleO (small.add near)
  have log_nonneg := Real.log_nonneg (Int.cast_one_le_of_pos (R := ℝ) (m • ω δ g).ddProd_pos)
  rw [Real.norm_of_nonneg (by positivity), eval_smul, eval_ω_of_pos h0 hg]
  exact le_trans (by linarith) (le_abs_self _)

/-- PAPER. Remark 25.18, last sentence: the last item and Proposition 25.4 yield certificates for a fixed `U` and
sufficiently large exponents. -/
theorem eventually_exists_certificate {k : ℕ} {U : HermitianLattice (EN k) (Fin δ)} [U.Full] (hδ : 2 ≤ δ)
    {𝒲 : Finset U.Saturated} (h𝒲 : ∀ W, W ∈ 𝒲 ↔ ∃ t, U.IsGe t W) {η : ℝ} (h₀ : 0 < η) (h₁ : η ≤ 1) :
    ∀ᶠ m : ℕ in atTop, ∃ φ, U.IsCertificate 𝒲 η m φ := by
  have last_item (g : Fin δ) : ∀ᶠ m : ℕ in atTop, 0 < g.1 →
      (weylLattice (m • ω δ g) U).muMax ≤ (m * U.polygon g + η / 2 * m : ℝ) :=
    eventually_imp_distrib_left.2 fun h0 => by
      obtain ⟨r, small, le⟩ := U.exists_muMax_weyl_le_real h0 g.2.le
      filter_upwards [small.bound (half_pos h₀)] with m hm
      refine (le m).trans (EReal.coe_le_coe_iff.2 (add_le_add_right ((le_abs_self _).trans ?_) _))
      simpa using hm
  have transference : ∀ᶠ m : ℕ in atTop,
      3 * Real.log (2 * 2 ^ k) + 3 / 4 * δ ^ 2 * Real.log (m + δ) ≤ η * m := by asymp
  filter_upwards [eventually_all.2 last_item, transference, eventually_ge_atTop 1] with m slopes error hm
  refine exists_isCertificate_of_forms hδ h𝒲 h₀ h₁ hm fun g g₀ g₁ => (exists_isIntegralForm_of_lines U
    (t := m * U.polygon g + η / 2 * m) fun Y hY => ?_).imp fun φ hφ => ⟨hφ.1, hφ.2.trans ?_⟩
  · exact EReal.coe_le_coe_iff.1 ((HermitianLattice.deg_line_le_muMax _ hY).trans (slopes ⟨g, g₁⟩ g₀))
  · rw [eval_smul, eval_ω_of_pos g₀ g₁.le]
    linarith [log_dimV_smul_ω_le (k := k) (m := m) g₀ g₁]

end QL
