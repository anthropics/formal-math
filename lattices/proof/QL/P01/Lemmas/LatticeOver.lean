/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Dictionary
import QL.Lattice.Hermitian.Filtration.Canonical
public import QL.Lattice.Module.Filtration
public import QL.Lattice.Hermitian.Degree.Laws
import QL.NumberField.Place.Span
import QL.NumberField.RealSubfield.Places
import QL.Lattice.Hermitian.Euclid.Quotient
import QL.Lattice.Hermitian.Module.Adapted

/-! # Determinants over `𝓞_N`; the lattice over `𝓞_N` of a module lattice (Lemma 15.5, Definition 15.6, Lemma 15.7) -/

public section

namespace QL

open NumberField Module Matrix
open scoped InnerProductSpace

variable {k : ℕ} {ι : Type} [Fintype ι]

theorem intCovol_EN (k : ℕ) : intCovol (EN k) = 2 ^ (((2 : ℝ) ^ k - 1) / 2) := by
  have h : |(discr (EN k) : ℝ)| = 2 ^ (2 ^ k - 1) * (2 ^ k) ^ 2 ^ k := mod_cast abs_discr_EN k
  rw [intCovol, h, finrank_EN, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (by positivity),
    ← Real.rpow_natCast 2 (_ - 1), Nat.cast_pred (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le,
    Nat.cast_pow, Nat.cast_ofNat, mul_one_div]

theorem one_le_cDict (k : ℕ) : 1 ≤ cDict k :=
  Real.one_le_rpow one_le_two (div_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)))
    two_pos.le)

/-- After (15.1): `c_N < √2`. -/
theorem cDict_lt (k : ℕ) : cDict k < √2 := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith [show 0 < 1 / (2 : ℝ) ^ k by positivity])

private theorem covol_std_sq [DecidableEq ι] : (Metric.std : Metric (EN k) ι).covol (directSumOfIdeals fun _ => 1) ^ 2 =
    (intCovol (EN k) ^ Fintype.card ι) ^ 2 := by
  have gram_one (v) : (Metric.std : Metric (EN k) ι).gramOf v (fun i => Pi.single i 1) = 1 := by
    ext; simp [Metric.gramOf, Metric.bilinearAt_real, Metric.std, atPlace_single, one_apply]
  simpa [gram_one, Metric.gramDeterminant_eq, pow_right_comm] using
    (isPseudoBasis_directSumOfIdeals (ι := ι) (E := EN k) fun _ => one_ne_zero).covol_sq (.std : Metric (EN k) ι)

/-- Proof of Lemma 15.5 (a): by Lemma 15.2 (a) the determinant of `𝓞^r` with the metric `∑ x_i y_i` is
`2^(r (N - 1) / 2)`. -/
private theorem covol_std [DecidableEq ι] : (Metric.std : Metric (EN k) ι).covol (directSumOfIdeals fun _ => 1) =
    2 ^ (Fintype.card ι * ((2 : ℝ) ^ k - 1) / 2) := by
  rw [(pow_left_inj₀ (Metric.covol_pos _ (fg_directSumOfIdeals _)).le
    (pow_pos intCovol_pos _).le two_ne_zero).1 covol_std_sq,
    intCovol_EN, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
  congr 1
  ring

/-- Proof of Lemma 15.5 (a): the determinant of `⨁ 𝔞_i e_i` is the product of that of `𝓞^r` and
`∏ Nm(𝔞_i) ∏_v det (h_v(e_i, e_l))^(1/2)`. -/
private theorem covol_eq_mul {κ : Type} [Fintype κ] [DecidableEq κ] (h : Metric (EN k) ι)
    {X : Submodule (ON k) (ι → EN k)} {𝔞 : κ → FractionalIdealOf (EN k)} {e : κ → ι → EN k} (b : IsPseudoBasis X 𝔞 e) :
    h.covol X = (Metric.std : Metric (EN k) κ).covol (directSumOfIdeals fun _ => 1) *
      ((∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ)) * ∏ v, √(h.gramDeterminant v e)) := by
  have std_pos := (Metric.std : Metric (EN k) κ).covol_pos (fg_directSumOfIdeals fun _ => 1)
  have norms_pos := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => absNorm_pos (b.ne i)
  refine (pow_left_inj₀ (h.covol_pos b.fg).le (by positivity) two_ne_zero).1 ?_
  simp only [b.covol_sq h, mul_pow, covol_std_sq, ← Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Real.sq_sqrt (h.gramDeterminant_pos _ b.indep).le]
  ring

/-- Lemma 15.5 (a): by (10.2) the second factor in `covol_eq_mul` is `exp (-N deg X)`. -/
theorem Metric.covol_eq_exp (h : Metric (EN k) ι) {X : Submodule (ON k) (ι → EN k)} (hX : X.FG) :
    h.covol X = 2 ^ (moduleRank X * ((2 : ℝ) ^ k - 1) / 2) * Real.exp (-(2 ^ k * h.degree X)) := by
  obtain ⟨𝔞, e, b⟩ := exists_isPseudoBasis hX
  rw [covol_eq_mul h b, covol_std, Fintype.card_fin, b.deg_eq h, mean, finrank_EN]
  congr 1
  have norm_pos i := absNorm_pos (b.ne i)
  have det_pos v := h.gramDeterminant_pos v b.indep
  have exponent (x y : ℝ) : -(2 ^ k * (-x / (2 ^ k : ℕ) - y / (2 ^ k : ℕ) / 2)) = x + y / 2 := by
    push_cast
    field
  rw [exponent, Real.exp_add, Finset.sum_div, Real.exp_sum, Real.exp_sum]
  simp only [Real.exp_log (norm_pos _), ← Real.log_sqrt (det_pos _).le, Real.exp_log (Real.sqrt_pos.2 (det_pos _))]

/-- (15.1). -/
theorem Metric.nd_euclid (h : Metric (EN k) ι) {X : Submodule (ON k) (ι → EN k)} (hX : X.FG) (h0 : X ≠ ⊥) :
    Euclid.normalizedDet (h.euclid X) = cDict k * Real.exp (-h.submoduleSlope X) := by
  have rk_ne : (moduleRank X : ℝ) ≠ 0 := by simpa [moduleRank_eq_zero_iff]
  rw [Euclid.normalizedDet, h.rk_euclid, ← Metric.covol, h.covol_eq_exp hX, finrank_EN,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le, ← Real.exp_mul,
    cDict, Metric.submoduleSlope]
  congr 2 <;> push_cast <;> field

/-- Lemma 15.5 (b), second inequality; the first one is `HermitianLattice.neg_mean_log_le_deg_line`. -/
theorem Metric.mean_log_normAt_le {E : Type} [Field E] [NumberField E] [IsTotallyReal E] (h : Metric E ι) {x : ι → E}
    (hx : x ≠ 0) : (mean fun v => Real.log (h.normAt v x)) ≤ Real.log (h.norm x) := by
  have log_eq (v) : Real.log (h.normAt v x) = 1 / 2 * Real.log (h.squaredNormAt v x) := by
    rw [← h.normAt_sq, Real.log_pow]
    push_cast
    ring
  simp only [log_eq, mean_mul_left, Metric.norm, Real.log_sqrt (mean_nonneg fun v => h.squaredNormAt_nonneg v x),
    Metric.inner_self]
  linarith [mean_log_le fun v => h.squaredNormAt_pos v hx]

/-- Lemma 15.5 (b). -/
theorem HermitianLattice.neg_log_norm_le_deg_line {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (M : HermitianLattice E ι) {x : ι → E} (hx : x ∈ M.carrierModule) (h0 : x ≠ 0) :
    -Real.log (M.metric.norm x) ≤ M.metric.degree (M.line x).1 :=
  (neg_le_neg (M.metric.mean_log_normAt_le h0)).trans (M.neg_mean_log_le_deg_line hx h0)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {n r : ℕ}

/-- PAPER. P01 Definition 15.6: `N = ⌈n / 2⌉` for `n = 2^a`. -/
theorem two_pow_halfLog {a : ℕ} : 2 ^ halfLog (2 ^ a) = (2 ^ a + 1) / 2 := by
  rw [halfLog, Nat.log_pow one_lt_two]
  rcases a with _ | a
  · rfl
  · rw [Nat.add_sub_cancel, pow_succ]; omega

theorem Metric.bil_single {E : Type} [Field E] [DecidableEq ι] (h : Metric E ι) (v : Place E) (i j : ι) :
    h.bilinearAt v (Pi.single i 1) (Pi.single j 1) = h.gram v i j := by simp [Metric.bilinearAt_real, atPlace_single]

/-- PAPER. P01, for Definition 15.6: the Euclidean inner product determines the metric. -/
theorem Metric.eq_of_inner_eq {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {h h' : Metric E ι}
    (e : ∀ x y, h.inner x y = h'.inner x y) : h = h' := by
  classical
  ext v i j
  have mean_zero (a : E) : mean (fun v => v a * (h.gram v i j - h'.gram v i j)) = 0 := by
    have diff_zero := sub_eq_zero.2 (e (a • Pi.single i 1) (Pi.single j 1))
    simpa only [Metric.inner_real, ← mean_sub, Metric.bilinearAt_smul_left, Metric.bil_single, mul_sub] using diff_zero
  obtain ⟨x, hx⟩ := exists_eq_of_mean_rat fun a => ⟨0, (mean_zero a).trans Rat.cast_zero.symm⟩
  have square_le := le_mul_mean (x := fun v => v x * v x) (fun _ => mul_self_nonneg _) v
  rw [show mean (fun v : Place E => v x * v x) = 0 by simpa only [hx] using mean_zero x, ← hx] at square_le
  nlinarith

omit [Fintype ι] [InnerProductSpace ℝ F] in
/-- A group that `θ_1` maps into itself is a module over `𝓞_N`. -/
theorem exists_submodule_comap (φ : (ι → EN k) →+ F) (W : Submodule ℤ F)
    (hθ : ∀ x, φ x ∈ W → φ (theta k 1 • x) ∈ W) : ∃ W' : Submodule (ON k) (ι → EN k), ∀ x, x ∈ W' ↔ φ x ∈ W := by
  have stable {a : EN k} (ha : a ∈ Algebra.adjoin ℤ {theta k 1}) : ∀ x, φ x ∈ W → φ (a • x) ∈ W := by
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ha ▸ hθ
    | algebraMap z => exact fun x hx => by rw [algebraMap_smul, map_zsmul]; exact W.smul_mem z hx
    | add a b _ _ ha hb => exact fun x hx => by simpa [add_smul] using add_mem (ha x hx) (hb x hx)
    | mul a b _ _ ha hb => exact fun x hx => by simpa [mul_smul] using ha _ (hb x hx)
  exact ⟨⟨(W.toAddSubgroup.comap φ).toAddSubmonoid, fun a x => stable (isIntegral_iff_mem_adjoin.1 a.2) x⟩,
    fun _ => .rfl⟩

/-- An inner product on `⊕_v ℝ^ι` for which an element that separates the places is self-adjoint comes from a metric. -/
theorem exists_metric_of_selfAdjoint {E : Type} [Field E] [NumberField E] [IsTotallyReal E]
    (Φ : (Place E → ι → ℝ) →ₗ[ℝ] F) (hΦ : Function.Injective Φ) {θ : E} (hθ : Function.Injective fun v : Place E => v θ)
    (hs : ∀ x y : ι → E, ⟪Φ fun v => atPlace v (θ • x), Φ fun v => atPlace v y⟫_ℝ =
      ⟪Φ fun v => atPlace v x, Φ fun v => atPlace v (θ • y)⟫_ℝ) :
    ∃ h : Metric E ι, ∀ x y, ⟪Φ fun v => atPlace v x, Φ fun v => atPlace v y⟫_ℝ = h.inner x y := by
  classical
  let T : (Place E → ι → ℝ) →ₗ[ℝ] (Place E → ι → ℝ) := .pi fun v => v θ • .proj v
  have self_adjoint (x y) : ⟪Φ (T x), Φ y⟫_ℝ = ⟪Φ x, Φ (T y)⟫_ℝ := by
    have T_atPlace (x : ι → E) : T (fun v => atPlace v x) = fun v => atPlace v (θ • x) :=
      funext fun v => (map_smulₛₗ (atPlace v) _ x).symm
    refine LinearMap.congr_fun₂ (f := (innerₗ F).compl₁₂ (Φ ∘ₗ T) Φ) (g := (innerₗ F).compl₁₂ Φ (Φ ∘ₗ T))
      (LinearMap.ext_on_range span_atPlace fun x => LinearMap.ext_on_range span_atPlace fun y => ?_) x y
    simpa [T_atPlace] using hs x y
  have orthogonal {v w} (hvw : v ≠ w) (a b) : ⟪Φ (Pi.single v a), Φ (Pi.single w b)⟫_ℝ = 0 := by
    have eigen (v a) : T (Pi.single v a) = v θ • Pi.single v a := funext fun u => by
      rcases eq_or_ne u v with rfl | h <;> simp [T, *]
    have product := self_adjoint (Pi.single v a) (Pi.single w b)
    rw [eigen, eigen, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, ← sub_eq_zero,
      ← sub_mul] at product
    exact (mul_eq_zero.1 product).resolve_left fun h => hvw (hθ (sub_eq_zero.1 h))
  have indep (v) : LinearIndependent ℝ fun i => Φ (Pi.single v (Pi.single i 1)) := by
    simpa [Function.comp_def] using (Pi.basisFun ℝ ι).linearIndependent.map' (Φ ∘ₗ .single ℝ (fun _ => ι → ℝ) v)
      (LinearMap.ker_eq_bot.2 (hΦ.comp (Pi.single_injective (M := fun _ => ι → ℝ) v)))
  have hN : (0 : ℝ) < finrank ℚ E := degree_pos
  refine ⟨.ofReal (fun v => (finrank ℚ E : ℝ) • gram ℝ fun i => Φ (Pi.single v (Pi.single i 1)))
    fun v => (posDef_gram_of_linearIndependent (indep v)).smul hN, fun x y => ?_⟩
  have expand (v) (a : ι → ℝ) : Φ (Pi.single v a) = ∑ i, a i • Φ (Pi.single v (Pi.single i 1)) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    ext u i
    rcases eq_or_ne u v with rfl | h <;> simp [Pi.single_apply, *]
  rw [← Finset.univ_sum_single fun v => atPlace v x, ← Finset.univ_sum_single fun v => atPlace v y,
    map_sum, map_sum, sum_inner, Metric.inner_real, mean, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inner_sum, Finset.sum_eq_single v (fun w _ h => orthogonal h.symm _ _) (by simp), expand,
    expand v (atPlace v y), Metric.bilinearAt_real, Metric.ofReal, smul_mulVec, dotProduct_smul, smul_eq_mul,
    mul_div_cancel_left₀ _ hN.ne']
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, mulVec, gram_apply,
    Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

/-- The metric whose Euclidean inner product is a given one, for which `θ_1` is self-adjoint: `N ⟨·,·⟩` on the
eigenspaces of `θ_1` (Definition 15.6). -/
theorem exists_metric_inner_eq [DecidableEq ι] (φ : (ι → EN k) →+ F)
    (hi : LinearIndependent ℝ fun p : ι × Fin (2 ^ k) => φ (Pi.single p.1 (theta k p.2)))
    (hs : ∀ x y, ⟪φ (theta k 1 • x), φ y⟫_ℝ = ⟪φ x, φ (theta k 1 • y)⟫_ℝ) :
    ∃ h : Metric (EN k) ι, ∀ x y, ⟪φ x, φ y⟫_ℝ = h.inner x y := by
  let c : (Place (EN k) → ι → ℝ) →ₗ[ℝ] (ι × Fin (2 ^ k) → ℝ) :=
    { toFun x p := coordR (fun v => x v p.1) p.2
      map_add' x y := by ext p; simp [coordR, add_mul, mean_add, add_div]
      map_smul' a x := by ext p; simp [coordR, mul_assoc, mean_mul_left, mul_div_assoc] }
  let Φ := Fintype.linearCombination ℝ (fun p : ι × Fin (2 ^ k) => φ (Pi.single p.1 (theta k p.2))) ∘ₗ c
  have c_injective : Function.Injective c := fun x y expand => funext₂ fun v i => by
    rw [← sum_coordR (fun v => x v i) v, ← sum_coordR (fun v => y v i) v]
    exact Finset.sum_congr rfl fun j _ => congrArg (· * _) (congrFun expand (i, j))
  have extends_φ (x) : Φ (fun v => atPlace v x) = φ x := by
    have expand : x = ∑ p : ι × Fin (2 ^ k), coord (x p.1) p.2 • (Pi.single p.1 (theta k p.2) : ι → EN k) := by
      ext i
      simpa [Fintype.sum_prod_type, Pi.single_apply, Finset.sum_comm (s := Finset.univ (α := ι)), -ofCoord_coord,
        ofCoord] using (ofCoord_coord (x i)).symm
    conv_rhs => rw [expand, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show c (fun v => atPlace v x) p = coord (x p.1) p.2 from coordR_place _ _, ← Rat.cast_smul_eq_qsmul ℚ,
      map_ratCast_smul φ ℚ ℝ]
  simpa only [extends_φ] using exists_metric_of_selfAdjoint Φ (hi.fintypeLinearCombination_injective.comp c_injective)
    (θ := theta k 1) (fun _ _ => EN.hom_ext k) fun x y => by simpa only [extends_φ] using hs x y

variable [FiniteDimensional ℝ F]

/-- (15.1) for a copy `ψ(X)` of `X` in any Euclidean space. -/
theorem Metric.Realizes.nd_imageZ {h : Metric (EN k) ι} {ψ : (ι → EN k) →+ F} (r : h.Realizes ψ)
    {X : Submodule (ON k) (ι → EN k)} (hX : X.FG) (h0 : X ≠ ⊥) :
    imageZ ψ X ≠ ⊥ ∧ Euclid.normalizedDet (imageZ ψ X) = cDict k * Real.exp (-h.submoduleSlope X) := by
  refine ⟨fun e => h0 (eq_bot_iff.2 fun x hx => r.injective ((e.le ⟨x, hx, rfl⟩).trans (map_zero ψ).symm)), ?_⟩
  rw [← h.nd_euclid hX h0, Euclid.normalizedDet, Euclid.normalizedDet, r.covol_imageZ hX, r.rk_imageZ, h.rk_euclid,
    Metric.covol]

/-- Proof of Lemma 15.7, last paragraph: the saturated submodules of `Q` are sublattices of the Euclidean lattice
`ψ(Q)`; hence `Q` is semistable if `ψ(Q)` is, by (15.1). -/
private theorem semistable_of_imageZ (Q : HermitianLattice (EN k) ι) {ψ : (ι → EN k) →+ F} (hψ : Q.metric.Realizes ψ)
    (hs : Euclid.Semistable (imageZ ψ Q.carrierModule)) : Q.Semistable := by
  have ne_bot : Q.carrierModule ≠ ⊥ :=
    fun e => hs.1 (by rw [e, imageZ, Submodule.restrictScalars_bot, Submodule.map_bot])
  refine Q.semistable_iff.2 ⟨ne_bot,
    le_antisymm (Q.muMax_eq_iSup.trans_le (iSup₂_le fun W hW => ?_)) (Q.mu_le_muMax le_rfl ne_bot)⟩
  obtain ⟨image_ne, nd_eq⟩ :=
    hψ.nd_imageZ W.asLattice.finitelyGenerated (Sat.eq_bot_iff.not.1 hW)
  have cDict_pos := one_pos.trans_le (one_le_cDict k)
  have nd_le := hs.ndMin_eq.ge.trans
    (Euclid.ndMin_le (W := imageZ ψ W.asLattice.carrierModule) (Submodule.map_mono W.2.le) image_ne)
  rw [nd_eq, (hψ.nd_imageZ Q.finitelyGenerated ne_bot).2, ENNReal.ofReal_le_ofReal_iff (by positivity),
    mul_le_mul_iff_right₀ cDict_pos, Real.exp_le_exp, neg_le_neg_iff] at nd_le
  exact EReal.coe_le_coe nd_le

namespace IsLatticeOver

variable {M : HermitianLattice (EN k) ι} {φ : (ι → EN k) →+ F} (o : IsLatticeOver n Λ ζ M φ)
include o

section
omit [FiniteDimensional ℝ F]

/-- Lemma 15.7: the same group. -/
theorem imageZ_mod : imageZ φ M.carrierModule = Λ := SetLike.ext fun y => SetLike.ext_iff.1 o.map_eq y

/-- Lemma 15.7: the same Euclidean norm. -/
theorem realizes : M.metric.Realizes φ := fun x => by rw [norm_eq_sqrt_real_inner, o.inner_eq, Metric.norm]

/-- Lemma 15.7: `tr (a h(x, y)) = ⟨a x, y⟩`. -/
theorem inner_smul (a : EN k) (x y : ι → EN k) :
    (mean fun v => v a * M.metric.bilinearAt v x y) = ⟪φ (a • x), φ y⟫_ℝ := by
  simp only [o.inner_eq, Metric.inner_real, Metric.bilinearAt_smul_left]

/-- Lemma 15.7: the metric is defined over `E_N`. -/
theorem exists_over (hq : Euclid.IsRational Λ) : ∃ G, M.metric.Over G := by
  classical
  have rational (x y : ι → EN k) : ∃ q : ℚ, ⟪φ x, φ y⟫_ℝ = q := by
    obtain ⟨d, hd, hx⟩ := exists_nsmul_mem (X := M.carrierModule) (x := x) (o.full.span_eq.ge trivial)
    obtain ⟨d', hd', hy⟩ := exists_nsmul_mem (X := M.carrierModule) (x := y) (o.full.span_eq.ge trivial)
    obtain ⟨q, hq⟩ := hq _ (o.imageZ_mod.le ⟨_, hx, rfl⟩) _ (o.imageZ_mod.le ⟨_, hy, rfl⟩)
    refine ⟨q / (d * d'), ?_⟩
    change ⟪φ _, φ _⟫_ℝ = _ at hq
    rw [map_natCast_smul φ _ ℝ, map_natCast_smul φ _ ℝ, real_inner_smul_left, real_inner_smul_right] at hq
    push_cast
    field_simp
    linarith
  choose G hG using fun i j => exists_eq_of_mean_rat (t := fun v => M.metric.gram v i j) fun a => by
    simpa only [← Metric.bil_single, o.inner_smul] using rational (a • Pi.single i 1) (Pi.single j 1)
  exact ⟨.of G, fun v => Matrix.ext fun i j => hG i j v⟩

end

variable (h : Euclid.IsModLat n r Λ ζ)
include h

omit [FiniteDimensional ℝ F] in
/-- Lemma 15.7: the rank over `ℤ` is `N` times the rank over `𝓞_N`. -/
theorem rk_mul : M.rank * 2 ^ k = r * n := by
  rw [← h.rk_eq, ← o.imageZ_mod, o.realizes.rk_imageZ, finrank_EN]

omit [FiniteDimensional ℝ F] in
/-- Lemma 15.7: the rank is `k n / N ≤ 2 k`. -/
theorem rk_eq : M.rank = r * n / 2 ^ k ∧ M.rank ≤ 2 * r := by
  have ranks := (o.rk_mul h).symm
  refine ⟨by rw [ranks, Nat.mul_div_cancel _ (by positivity)], Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos k)⟩
  obtain ⟨a, rfl⟩ := h.pow_two
  rw [← ranks, mul_comm 2, mul_assoc, o.level, two_pow_halfLog]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A submodule of `(Λ, ζ)` is a submodule over `𝓞_N`. -/
theorem exists_imageZ_eq {W : Submodule ℤ F} (hW : Euclid.IsSubmod ζ W Λ) :
    ∃ W' ≤ M.carrierModule, imageZ φ W' = W := by
  obtain ⟨W', hW'⟩ := exists_submodule_comap (k := k) φ W fun x hx => by
    rcases le_or_gt 2 n with hn | hn
    · rw [o.theta_smul hn]
      exact add_mem ((h.sub hW).apply_mem hx) ((h.sub hW).symm_apply_mem hx)
    · obtain rfl : k = 0 := by
        obtain rfl : n = 1 := by have := h.pos; omega
        exact o.level
      simp [show theta 0 1 = 0 from cheb_pow 0]
  refine ⟨W', fun x hx => o.realizes.apply_mem_imageZ.1 (o.imageZ_mod.ge (hW.le ((hW' x).1 hx))),
    SetLike.ext fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact (hW' x).1 hx
  · obtain ⟨x, -, rfl⟩ := o.imageZ_mod.ge (hW.le hy)
    exact ⟨x, (hW' x).2 hy, rfl⟩

/-- Lemma 15.7: the same canonical filtration. The terms `X_i` are preserved by `ζ`, hence saturated submodules `Z_i`
over `𝓞_N`, with the same successive quotients. -/
theorem term_eq : M.degree.len = (Euclid.degree h.isLat).len ∧
    ∀ i, imageZ φ (M.degree.term i).1 = ((Euclid.degree h.isLat).term i).1 := by
  classical
  set D := Euclid.degree h.isLat
  choose Y hY image using fun i => o.exists_imageZ_eq h (h.isSubmod_term i)
  let Z (i) : M.Saturated := ⟨Y i, (HermitianLattice.isSat_imageZ_iff o.realizes).1 (by
    rw [image, o.imageZ_mod]; exact (D.term i).2)⟩
  have chain := (Euclid.isStableChain_iff h.isLat (Y := fun i => (D.term i).1)).2 ⟨rfl, fun _ _ => rfl⟩
  have lt_iff {a b} : imageZ φ a < imageZ φ b ↔ a < b :=
    lt_iff_lt_of_le_iff_le' o.realizes.imageZ_le_iff o.realizes.imageZ_le_iff
  have eq_top {i} (hi : D.len ≤ i) : Z i = ⊤ := top_le_iff.1 (o.realizes.imageZ_le_iff.1 (by
    change imageZ φ M.carrierModule ≤ imageZ φ (Y i)
    rw [image, D.term_eq_top_iff.2 hi, o.imageZ_mod]; rfl))
  choose ψ hψ quotient _ using fun i => HermitianLattice.exists_realizes_subquotient o.realizes (Z i) (Z (i + 1))
  replace quotient (i) : imageZ (ψ i) _ = Euclid.quotientLattice (D.term i).1 (D.term (i + 1)).1 :=
    image i ▸ image (i + 1) ▸ quotient i
  have semistable (i) (hi : i < D.len) := semistable_of_imageZ _ (hψ i) (quotient i ▸ chain.semistable i hi)
  have nd_eq (i) (hi : i < D.len) := (quotient i).symm ▸
    ((hψ i).nd_imageZ (M.subquotient (Z i) (Z (i + 1))).finitelyGenerated
      ((HermitianLattice.semistable_iff _).1 (semistable i hi)).1).2
  have flag : IsFlag Z D.len := .of_lt (le_bot_iff.1 (o.realizes.imageZ_le_iff.1 ((image 0).trans_le bot_le)))
    (eq_top le_rfl) fun i hi => lt_iff.1 (image i ▸ image (i + 1) ▸ chain.lt i hi)
  have falls (i) (hi : i + 1 < D.len) : (M.subquotient (Z (i + 1)) (Z (i + 2))).slopeOfLattice <
      (M.subquotient (Z i) (Z (i + 1))).slopeOfLattice := by
    have rises := chain.rises i hi
    rwa [nd_eq i (by omega), nd_eq _ hi, mul_lt_mul_iff_right₀ (one_pos.trans_le (one_le_cDict k)), Real.exp_lt_exp,
      neg_lt_neg_iff] at rises
  obtain ⟨len_eq, characterization⟩ := M.eq_term_iff.2 ⟨flag, semistable, falls⟩
  refine ⟨len_eq.symm, fun i => .trans ?_ (image i)⟩
  rcases le_total i D.len with hi | hi
  · rw [← characterization i hi]
  · rw [M.degree.term_eq_top_iff.2 (len_eq ▸ hi), ← eq_top hi]

end IsLatticeOver

/-- A lattice in a vector space over `E_N` that `θ_1` preserves, in coordinates. -/
theorem exists_lat_of_module {V : Type} [AddCommGroup V] [Module (EN k) V] (ψ : V →+ F) (hψ : Function.Injective ψ)
    (hΛ : Euclid.IsDiscreteLattice Λ) (hr : ∀ y ∈ Λ, ∃ w, ψ w = y) (hθ : ∀ w, ψ w ∈ Λ → ψ (theta k 1 • w) ∈ Λ)
    (hs : ∀ w w', ⟪ψ (theta k 1 • w), ψ w'⟫_ℝ = ⟪ψ w, ψ (theta k 1 • w')⟫_ℝ) :
    ∃ (m : ℕ) (M : HermitianLattice (EN k) (Fin m)) (P : (Fin m → EN k) →ₗ[EN k] V), M.Full ∧
      M.carrierModule.toAddSubgroup.map (ψ.comp P.toAddMonoidHom) = Λ.toAddSubgroup ∧
        ∀ x y, ⟪ψ (P x), ψ (P y)⟫_ℝ = M.metric.inner x y := by
  have fg {U : Type} [AddCommGroup U] (χ : U →+ F) (hχ : Function.Injective χ) : (Λ.comap χ.toIntLinearMap).FG :=
    Submodule.fg_of_fg_map_injective χ.toIntLinearMap hχ
      (Module.Finite.iff_fg.1 (have := hΛ.mono (Submodule.map_comap_le χ.toIntLinearMap Λ); inferInstance))
  obtain ⟨t, ht⟩ := fg ψ hψ
  have : FiniteDimensional (EN k) (Submodule.span (EN k) (Λ.comap ψ.toIntLinearMap : Set V)) := by
    rw [← ht, Submodule.span_span_of_tower]
    infer_instance
  obtain ⟨e, he, hsp, hi⟩ := Submodule.exists_fun_fin_finrank_span_eq (EN k) (Λ.comap ψ.toIntLinearMap : Set V)
  let P := Fintype.linearCombination (EN k) e
  let φ := ψ.comp P.toAddMonoidHom
  have φ_apply (x) : φ x = ψ (P x) := rfl
  have hφ : Function.Injective φ := hψ.comp hi.fintypeLinearCombination_injective
  obtain ⟨X, hX⟩ := exists_submodule_comap φ Λ fun x hx => by rw [φ_apply, map_smul]; exact hθ _ hx
  have single_mem (i) : Pi.single i 1 ∈ X := (hX _).2 (by
    rw [φ_apply, Fintype.linearCombination_apply_single, one_smul]; exact he i)
  have indep_int : LinearIndependent ℤ fun p : _ × Fin (2 ^ k) => φ (Pi.single p.1 (theta k p.2)) := by
    convert (((thetaBasis k).smulTower' (Pi.basisFun (EN k) _)).linearIndependent.restrict_scalars' ℤ).map'
      φ.toIntLinearMap (LinearMap.ker_eq_bot.2 hφ) using 2 with p
    rw [Function.comp_apply, Basis.smulTower'_apply, Pi.basisFun_apply, ← Pi.single_smul, smul_eq_mul, mul_one,
      thetaBasis_apply, AddMonoidHom.coe_toIntLinearMap]
  have basis_mem (p : _ × Fin (2 ^ k)) : φ (Pi.single p.1 (theta k p.2)) ∈ Λ := by
    have smul_mem := X.smul_mem (thetaO k p.2) (single_mem p.1)
    rw [← Pi.single_smul, Algebra.smul_def, mul_one] at smul_mem
    exact (hX _).1 smul_mem
  have indep : LinearIndependent ℝ fun p : _ × Fin (2 ^ k) => φ (Pi.single p.1 (theta k p.2)) := by
    have lat := hΛ.mono (Submodule.span_le.2 (Set.range_subset_iff.2 basis_mem))
    simpa only [Basis.span_apply] using (lat.isBasis (Basis.span indep_int)).indep
  obtain ⟨h, hh⟩ := exists_metric_inner_eq φ indep fun x y => by simpa only [φ_apply, map_smul] using hs (P x) (P y)
  refine ⟨_, ⟨X, .of_restrictScalars ℤ ?_, h⟩, P, ⟨?_⟩, ?_, hh⟩
  · exact (SetLike.ext hX : X.restrictScalars ℤ = Λ.comap φ.toIntLinearMap) ▸ fg φ hφ
  · exact eq_top_iff.2 ((Pi.basisFun _ _).span_eq.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun i => by
      rw [Pi.basisFun_apply]; exact single_mem i)))
  · refine le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (hX x).1 hx) fun y hy => ?_
    obtain ⟨w, rfl⟩ := hr y hy
    obtain ⟨x, rfl⟩ : w ∈ LinearMap.range P := by
      rw [Fintype.range_linearCombination, hsp]
      exact Submodule.subset_span hy
    exact ⟨x, (hX x).2 hy, rfl⟩

/-- A homomorphism from `E_N` to a ring that need not be commutative. -/
theorem EN.exists_ringHom {A : Type} [Ring A] (g : Polynomial ℚ →+* A) (hg : g (cN ℚ k) = 0) :
    ∃ ρ : EN k →+* A, ρ (theta k 1) = g Polynomial.X := by
  have hs : Function.Surjective (Polynomial.aeval (R := ℚ) (theta k 1)).toRingHom :=
    (AlgHom.range_eq_top _).1 (Algebra.adjoin_singleton_eq_range_aeval ℚ (theta k 1) ▸ adjoin_theta_one k)
  refine ⟨RingHom.liftOfSurjective _ hs ⟨g, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨q, rfl⟩ := minpoly.dvd ℚ _ hp
    rw [RingHom.mem_ker, map_mul, minpoly_theta_one, hg, zero_mul]
  · simpa using RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hs) _ Polynomial.X

/-- Definition 15.6: the lattice over `𝓞_N` exists. -/
theorem exists_isLatticeOver (h : Euclid.IsModLat n r Λ ζ) :
    ∃ (M : HermitianLattice (EN (halfLog n)) (Fin (r * n / 2 ^ halfLog n)))
    (φ : (Fin (r * n / 2 ^ halfLog n) → EN (halfLog n)) →+ F), IsLatticeOver n Λ ζ M φ := by
  set k := halfLog n with hk
  have maps (x : linearSpan Λ) : ζ x ∈ linearSpan Λ := by
    conv_lhs => rw [← h.act_eq, Euclid.act, linearSpan_linearImage]
    exact ⟨x, x.2, rfl⟩
  have symm_maps (x : linearSpan Λ) : ζ.symm x ∈ linearSpan Λ := Submodule.span_induction
    (fun x hx => Submodule.subset_span (h.symm_apply_mem hx)) (by simp)
      (fun x y _ _ hx mul_inv => map_add ζ.symm x y ▸ add_mem hx mul_inv)
    (fun a x _ hx => map_smul ζ.symm a x ▸ Submodule.smul_mem _ a hx) x.2
  let y : Module.End ℝ (linearSpan Λ) := (ζ.toLinearEquiv : F →ₗ[ℝ] F).restrict fun x hx => maps ⟨x, hx⟩
  let y' : Module.End ℝ (linearSpan Λ) :=
    (ζ.symm.toLinearEquiv : F →ₗ[ℝ] F).restrict fun x hx => symm_maps ⟨x, hx⟩
  have mul_inv : y * y' = 1 := by ext; simp [y, y']
  have inv_mul : y' * y = 1 := by ext; simp [y, y']
  let τ := if 2 ≤ n then y + y' else 0
  have root : Polynomial.aeval τ (cN ℝ k) = 0 := by
    obtain ⟨a, rfl⟩ := h.pow_two
    rcases a with _ | a
    · simp [τ, cN, show k = 0 from rfl]
    · have square : y ^ 2 ^ a * y ^ 2 ^ a = -1 := by
        ext x
        have pow_apply (j : ℕ) (x : linearSpan Λ) : ((y ^ j) x : F) = (ζ ^ j) x := by
          induction j with
          | zero => rfl
          | succ j ih =>
            rw [pow_succ', pow_succ', Module.End.mul_apply, LinearIsometryEquiv.coe_mul]
            exact congrArg ζ ih
        rw [← pow_add, ← mul_two, ← pow_succ, pow_apply, h.pow_apply_sp x.2]
        rfl
      have inverse : y' ^ 2 ^ a * y ^ 2 ^ a = 1 := by
        rw [← (show Commute y' y from inv_mul.trans mul_inv.symm).mul_pow, inv_mul, one_pow]
      rw [show τ = y + y' from ite_eq_left (Nat.le_self_pow a.succ_ne_zero 2), show k = a by simp [hk, halfLog], cN,
        aeval_chebyshevC mul_inv inv_mul, ← one_mul (y ^ 2 ^ a)]
      nth_rw 1 [← inverse]
      rw [mul_assoc, square]
      exact (congrArg (· + _) (mul_neg_one (y' ^ 2 ^ a))).trans (neg_add_cancel _)
  obtain ⟨ρ, hρ⟩ := EN.exists_ringHom (k := k) ((Polynomial.aeval τ).toRingHom.comp
    (Polynomial.mapRingHom (algebraMap ℚ ℝ))) (by simpa [cN] using root)
  replace hρ : ρ (theta k 1) = τ := by simpa using hρ
  let : Module (EN k) (linearSpan Λ) := Module.compHom _ ρ
  have theta_smul (w : linearSpan Λ) : ((theta k 1 • w : linearSpan Λ) : F) = if 2 ≤ n then ζ w + ζ.symm w
      else 0 := by
    rw [show theta k 1 • w = τ w from hρ ▸ rfl]
    split_ifs with hn <;> simp [τ, hn, y, y']
  have preserves (w : linearSpan Λ) (hw : (w : F) ∈ Λ) : ((theta k 1 • w :) : F) ∈ Λ := by
    rw [theta_smul]
    split_ifs
    exacts [add_mem (h.apply_mem hw) (h.symm_apply_mem hw), zero_mem _]
  have self_adjoint (w w' : linearSpan Λ) :
      ⟪((theta k 1 • w :) : F), w'⟫_ℝ = ⟪(w : F), ((theta k 1 • w' :) : F)⟫_ℝ := by
    rw [theta_smul, theta_smul]
    split_ifs
    · rw [inner_add_left, inner_add_right, ← ζ.inner_map_map (ζ.symm w), ← ζ.inner_map_map w (ζ.symm w'),
        ζ.apply_symm_apply, ζ.apply_symm_apply, add_comm]
    · simp
  obtain ⟨m, M, P, hM, hm, hi⟩ := exists_lat_of_module (k := k) (linearSpan Λ).subtype.toAddMonoidHom
    Subtype.val_injective h.isLat (fun y hy => ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩) preserves self_adjoint
  have o : IsLatticeOver n Λ ζ M _ := ⟨hk, hM, hm, fun hn x => by simpa [hn] using theta_smul (P x), hi⟩
  obtain rfl : m = r * n / 2 ^ k := by simpa [M.rk_eq_card] using (o.rk_eq h).1
  exact ⟨M, _, o⟩

omit [FiniteDimensional ℝ F] in
/-- PAPER. P01 Definition 15.6, the metric as printed: `φ` extends to an isomorphism `Φ` of `⨁_v M_v` onto `Λ_ℝ` that
maps the `M_v` onto the eigenspaces `Λ_v` of `ζ + ζ⁻¹`, and `h_v = N ⟨·,·⟩` on `Λ_v`. -/
theorem IsLatticeOver.exists_eigen [DecidableEq (Place (EN k))] {M : HermitianLattice (EN k) ι}
    {φ : (ι → EN k) →+ F} (o : IsLatticeOver n Λ ζ M φ) (h : Euclid.IsModLat n r Λ ζ) :
    let eigenspace (t : ℝ) :=
      linearSpan Λ ⊓ End.eigenspace ((ζ.toLinearEquiv : F →ₗ[ℝ] F) + (ζ.symm.toLinearEquiv : F →ₗ[ℝ] F)) t
    ∃ (Φ : (Place (EN k) → ι → ℝ) →ₗ[ℝ] F) (c : Place (EN k) → ℝ),
      (∀ x, Φ (fun v => atPlace v x) = φ x) ∧ Function.Injective Φ ∧ LinearMap.range Φ = linearSpan Λ ∧
      Function.Injective c ∧ (∀ v, c v = if 2 ≤ n then v (theta k 1) else -2) ∧
      (∀ v, LinearMap.range (Φ ∘ₗ .single ℝ _ v) = eigenspace (c v)) ∧ (∀ t ∉ Set.range c, eigenspace t = ⊥) ∧
      ∀ v a b, a ⬝ᵥ M.metric.gram v *ᵥ b = 2 ^ k * ⟪Φ (Pi.single v a), Φ (Pi.single v b)⟫_ℝ := by
  intro eigenspace
  obtain ⟨Φ, hΦ, inner_Φ, mem_sp⟩ := o.realizes.exists_isometry
  let c (v : Place (EN k)) : ℝ := if 2 ≤ n then v (theta k 1) else -2
  have injective : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun x hx => funext fun v => by_contra fun h0 => ?_
    have nonpos := le_mul_mean (fun v => (M.metric.posDef v).posSemidef.dotProduct_mulVec_nonneg (x v)) v
    simp only [star_trivial, ← inner_Φ, hx, inner_zero_left, mul_zero] at nonpos
    exact nonpos.not_gt ((M.metric.posDef v).dotProduct_mulVec_pos h0)
  have range_eq : LinearMap.range Φ = linearSpan Λ := by
    rw [← o.imageZ_mod]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact mem_sp _ x fun v => have := o.full; (M.fiber_eq_top v).ge trivial
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨_, hΦ x⟩
  have eq_one (hn : ¬2 ≤ n) : n = 1 := by have := h.pos; omega
  have c_injective : Function.Injective c := fun v w e => by
    by_cases hn : 2 ≤ n
    · exact EN.hom_ext k (by simpa [c, hn] using e)
    · obtain rfl := eq_one hn
      obtain rfl : k = 0 := o.level
      exact EN.hom_ext 0 (by simp [show theta 0 1 = 0 from cheb_pow 0])
  have eigen (x) : ζ (Φ x) + ζ.symm (Φ x) = Φ fun v => c v • x v := by
    by_cases hn : 2 ≤ n
    · refine LinearMap.congr_fun (f := ((ζ.toLinearEquiv : F →ₗ[ℝ] F) + (ζ.symm.toLinearEquiv : F →ₗ[ℝ] F)) ∘ₗ Φ)
        (g := Φ ∘ₗ .pi fun v => c v • .proj v) (LinearMap.ext_on_range span_atPlace fun x => ?_) x
      have scaled : (fun v => c v • atPlace v x) = fun v => atPlace v (theta k 1 • x) :=
        funext fun v => by simp [c, hn]
      exact (by simp [hΦ, o.theta_smul hn] : _ = φ (theta k 1 • x)).trans ((hΦ _).symm.trans (congrArg Φ scaled.symm))
    · have neg : ζ (Φ x) = -Φ x := by simpa [eq_one hn] using h.pow_apply_sp (range_eq.le ⟨x, rfl⟩)
      have symm_neg : ζ.symm (Φ x) = -Φ x := by rw [ζ.symm_apply_eq, map_neg, neg, neg_neg]
      rw [neg, symm_neg, show (fun v => c v • x v) = (-2 : ℝ) • x from funext fun v => by simp [c, hn], map_smul]
      module
  have mem_iff {t y} : y ∈ eigenspace t ↔ ∃ x, (∀ v, c v ≠ t → x v = 0) ∧ Φ x = y := by
    unfold eigenspace
    rw [← range_eq, Submodule.mem_inf, End.mem_eigenspace_iff]
    have eigen_iff (x) : ζ (Φ x) + ζ.symm (Φ x) = t • Φ x ↔ ∀ v, c v ≠ t → x v = 0 := by
      simp only [eigen, ← map_smul, injective.eq_iff, funext_iff (f := fun v => c v • x v), Pi.smul_apply,
        ← sub_eq_zero (a := c _ • _), ← sub_smul, smul_eq_zero, sub_eq_zero, or_iff_not_imp_left, ne_eq]
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ => ⟨x, (eigen_iff x).1 (hx ▸ h), hx⟩,
      fun ⟨x, h, hx⟩ => ⟨⟨x, hx⟩, hx ▸ (eigen_iff x).2 h⟩⟩
  refine ⟨Φ, c, hΦ, injective, range_eq, c_injective, fun _ => rfl,
    fun v => Submodule.ext fun y => .trans ⟨?_, ?_⟩ mem_iff.symm,
    fun t ht => eq_bot_iff.2 fun y hy => ?_, fun v a b => ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨Pi.single v a, fun w hw => by simp [c_injective.ne_iff.1 hw], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x v, congrArg Φ (funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      exacts [Pi.single_eq_same .., (Pi.single_eq_of_ne hw _).trans (hx w (c_injective.ne hw)).symm])⟩
  · obtain ⟨x, hx, rfl⟩ := mem_iff.1 hy
    rw [show x = 0 from funext fun v => hx v fun e => ht ⟨v, e⟩]
    exact map_zero Φ
  · rw [inner_Φ, mean, Finset.sum_eq_single v (fun w _ hw => by simp [hw]) (by simp), finrank_EN]
    simp [mul_div_cancel₀]

end QL
