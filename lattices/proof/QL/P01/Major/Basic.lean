/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Three.Forms
import QL.LinAlg.Tensor.Two
import QL.P01.Form.Integral
public import QL.P01.Form.Orbit
import QL.NumberField.Place.Span
import QL.LinAlg.Positive.Sup
public import QL.LinAlg.Positive.RankOne

/-! # Norming sets and majorized forms (Definition 17.1, Lemma 17.2) -/

public section

namespace QL

open Matrix NumberField
open scoped MatrixOrder Kronecker

variable {E : Type} [Field E] {ι ι' υ : Type} [Fintype ι] [Fintype ι'] [Fintype υ]

attribute [instance] NLat.full

theorem isCompact_sphere {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    IsCompact ((fun x i => (x i : ℂ)) '' {x : ι → ℝ | x ⬝ᵥ T *ᵥ x = 1}) := by
  classical
  refine ((isCompact_univ_pi fun i => isCompact_Icc (a := -√(T⁻¹ i i)) (b := √(T⁻¹ i i))).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun x hx i _ => abs_le.1 (Real.abs_le_sqrt ?_)).image (by fun_prop)
  simpa [show quad T x = 1 from hx] using coord_sq_le hT x i

theorem span_sphere {T : Matrix ι ι ℝ} (hT : T.PosDef) :
    Submodule.span ℂ ((fun x i => (x i : ℂ)) '' {x : ι → ℝ | x ⬝ᵥ T *ᵥ x = 1}) = ⊤ := by
  classical
  rw [eq_top_iff, ← (Pi.basisFun ℂ ι).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have h : 0 < √(T i i) := Real.sqrt_pos.2 hT.diag_pos
  have : Pi.basisFun ℂ ι i = (√(T i i) : ℂ) • fun j => ((Pi.single i (√(T i i))⁻¹ : ι → ℝ) j : ℂ) := by
    ext j; by_cases hj : j = i <;> simp [hj, h.ne']
  refine this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  simp [field, Real.sq_sqrt hT.diag_pos.le]

instance : SphereFacts := ⟨isCompact_sphere, span_sphere⟩

/-- Proof of 17.2 (e), second assertion, at one place: for `G = l G₁ + l ∑ c_i y_i²` the `l` traces `Tr(G⁻¹ K₁)`,
`Tr(G⁻¹ c_i y_i²)` add up to at most `1`, as each is at most `1 / l`. -/
private theorem trace_inv_add_sum_le [DecidableEq ι] {G K : Matrix ι ι ℝ} (hG : G.PosDef) (hK : K.PosSemidef)
    (h : (G⁻¹ * K).trace ≤ 1) {α : Type} (I : Finset α) (y : α → ι → ℝ) {c : α → ℝ} (hc : ∀ i ∈ I, 0 < c i) :
    (((I.card + 1 : ℝ) • (G + ∑ i ∈ I, c i • vecMulVec (y i) (y i)))⁻¹ *
      (K + ∑ i ∈ I, c i • vecMulVec (y i) (y i))).trace ≤ 1 := by
  classical
  set l : ℝ := I.card + 1
  have hl : 0 < l := by positivity
  have pos : ∀ i ∈ I, (c i • vecMulVec (y i) (y i)).PosSemidef := fun i hi =>
    (posSemidef_vecMulVec_self_star (y i)).smul (hc i hi).le
  have rank_one_le : ∀ i ∈ I, ((l • (G + ∑ i ∈ I, c i • vecMulVec (y i) (y i)))⁻¹ * c i • vecMulVec (y i) (y i)).trace ≤
      1 / l :=
    fun i hi => by
      have := Matrix.trace_rank_one_le ((hG.add_posSemidef (posSemidef_sum (I.erase i) fun j hj =>
        pos j (Finset.mem_of_mem_erase hj))).smul hl) (y i) (mul_pos hl (hc i hi))
      rw [mul_smul, ← smul_add, add_assoc, Finset.sum_erase_add _ _ hi, ← div_div, le_div_iff₀' (hc i hi)] at this
      rwa [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have h₂ : ((l • (G + ∑ i ∈ I, c i • vecMulVec (y i) (y i)))⁻¹ * K).trace ≤ 1 / l :=
    (Matrix.trace_inv_mul_anti (hG.smul hl) hK (smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right (posSemidef_sum I pos).nonneg) hl.le)).trans <| by
      rw [Matrix.trace_inv_smul_mul hl.ne']
      gcongr
  rw [Matrix.mul_add, trace_add, Matrix.mul_sum, trace_sum]
  refine (add_le_add h₂ (Finset.sum_le_card_nsmul _ _ _ rank_one_le)).trans_eq ?_
  rw [nsmul_eq_mul, ← one_add_mul, add_comm, mul_one_div_cancel hl.ne']

namespace NLat

theorem lat_data (S : NLat E ι) [NumberField E] : S.data.lat = S.toHermitianLattice :=
  HermitianLattice.ext S.mod_eq.symm (Metric.ext (funext fun v => (S.over v).symm))

/-- `‖u‖_P` is a norm (after Definition 17.1): it vanishes at `0` only. -/
theorem eq_zero_of_supFun (S : NLat E ι) (v : Place E) {u : ι → ℝ} (h : supFun (S.P v) u = 0) : u = 0 := by
  have : dotProductBilin ℂ ℂ (fun i => (u i : ℂ)) = 0 := LinearMap.ext_on (S.span v) fun p hp =>
    norm_le_zero_iff.1 (h ▸ le_supFun (S.compact v) u hp)
  have : complexValue u (castVec (algebraMap ℝ ℂ) u) = 0 := LinearMap.congr_fun this _
  simpa using this

/-- `‖G‖_P ≤ x` if `G ≤ x T`. -/
theorem supForm_le_of_le (S : NLat E ι) (v : Place E) {G : Matrix ι ι ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h : G ≤ x • S.T.map v) : supForm (S.P v) G ≤ x :=
  supForm_le hx fun p hp => by simpa [S.unit v p hp] using hermitianProduct_mono h p

/-- The span of `y` is spanned by real elements of the `P_v` if these contain real multiples of `y`. -/
theorem spannedByReal_of_span_eq {S : NLat E ι} {y : ι → E}
    (hy : ∀ v : Place E, ∃ c : ℝ, (fun i => ((c * v (y i) : ℝ) : ℂ)) ∈ S.P v)
    {Y : Submodule (𝓞 E) (ι → E)} (hY : Submodule.span E (Y : Set (ι → E)) = Submodule.span E {y}) :
    S.SpannedByReal Y := by
  intro v
  obtain ⟨c, hc⟩ := hy v
  have c_ne : c ≠ 0 := fun h => by simpa [h, hermitianProduct_eq, quad_apply] using S.unit v _ hc
  refine ⟨c • atPlace v y, hc, ?_⟩
  rw [Submodule.span_singleton_smul_eq c_ne.isUnit]
  refine le_antisymm (Submodule.span_le.2 ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    (atPlace_mem_spanAt (hY.ge (Submodule.mem_span_singleton_self y)) v))
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hY.le (Submodule.subset_span hx))
  exact Submodule.mem_span_singleton.2 ⟨v a, (map_smulₛₗ (atPlace v) a y).symm⟩

/-- A bound `‖F‖_P ≤ s` gives `F ≤ s T` on a module that is spanned by a real element of `P_v`. -/
theorem SpannedByReal.le {S : NLat E ι} {Y : Submodule (𝓞 E) (ι → E)} (h : S.SpannedByReal Y) {v : Place E}
    {F : Matrix ι ι ℝ} {s : ℝ} (le : ∀ p ∈ S.P v, hermitianProduct F p ≤ s) {z : ι → ℝ} (hz : z ∈ spanAt Y v) :
    z ⬝ᵥ F *ᵥ z ≤ s * (z ⬝ᵥ S.T.map v *ᵥ z) := by
  obtain ⟨x, hx, e⟩ := h v
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (e.le hz)
  have bound := (hermitianProduct_ofReal ..).symm.trans_le (le _ hx)
  have unit := (hermitianProduct_ofReal ..).symm.trans (S.unit v _ hx)
  rw [← quad_apply, ← quad_apply, quad_smul_vec, quad_smul_vec, unit]
  nlinarith [sq_nonneg a]

variable [DecidableEq ι] [DecidableEq ι'] [DecidableEq υ] {S : NLat E ι} {c : MForm E ι}

/-- `‖u‖_P` is at most the norm dual to `T_v` (after Definition 17.1). -/
theorem supFun_le_sqrt (S : NLat E ι) (v : Place E) (u : ι → ℝ) :
    supFun (S.P v) u ≤ √(u ⬝ᵥ (S.T.map v)⁻¹ *ᵥ u) :=
  supFun_le (Real.sqrt_nonneg _) fun p hp =>
    Real.le_sqrt_of_sq_le (by simpa [S.unit v p hp, quad_apply] using normSq_complexValue_le (S.totPos v) u p)

theorem TraceCond.herm_le {K : Place E → Matrix ι ι ℝ} {G : Matrix ι ι E} {s : ℚ} (h : S.TraceCond K G s)
    {v : Place E} {p : ι → ℂ} (hp : p ∈ S.P v) : hermitianProduct (G.map v) p ≤ s :=
  (le_supForm (S.compact v) _ hp).trans (h.sup_le v)

/-- The trace condition passes to smaller `K` and larger `s`. -/
theorem TraceCond.mono {K K' : Place E → Matrix ι ι ℝ} {G : Matrix ι ι E} {s s' : ℚ} (h : S.TraceCond K G s)
    (hK : ∀ v : Place E, K' v ≤ K v) (hs : s ≤ s') : S.TraceCond K' G s' :=
  ⟨h.pos, h.s_pos.trans_le hs, fun v => (Matrix.trace_inv_mul_mono (h.pos v) (hK v)).trans (h.trace_le v),
    fun v => (h.sup_le v).trans (Rat.cast_le.2 hs)⟩

/-- The traces for `c N G` add up to at most `1/c` (proofs of Proposition 19.3, and Lemma 22.12 (a)). -/
theorem TraceCond.sum_trace_le [NumberField E] [IsTotallyReal E] {K : Place E → Matrix ι ι ℝ} {G : Matrix ι ι E} {s : ℚ}
    (h : S.TraceCond K G s) {c : ℕ} (hc : 0 < c) :
    ∑ v : Place E, ((((c * Module.finrank ℚ E : E) • G).map v)⁻¹ * K v).trace ≤ 1 / c := by
  refine (Finset.sum_le_card_nsmul _ _ (1 / (c * Module.finrank ℚ E : ℝ)) fun v _ => ?_).trans_eq ?_
  · rw [Matrix.map_smul_ringHom, map_mul, map_natCast, map_natCast, Matrix.trace_inv_smul_mul (by positivity)]
    gcongr
    exact h.trace_le v
  · rw [Finset.card_univ, card_place, nsmul_eq_mul]
    field_simp

/-- Lemma 17.2 (e), second assertion, for a set `I` of indices in place of the `1 < i ≤ l`. -/
theorem TraceCond.sum [CharZero E] {K₁ K : Place E → Matrix ι ι ℝ} {G₁ : Matrix ι ι E} {s₁ : ℚ}
    (h : S.TraceCond K₁ G₁ s₁) (hK₁ : ∀ v : Place E, (K₁ v).PosSemidef) {α : Type} (I : Finset α) {y : α → ι → E}
    {c s : α → ℚ} (hc : ∀ i ∈ I, 0 < c i) (hs : ∀ i ∈ I, 0 < s i)
    (hy : ∀ i ∈ I, ∀ v : Place E, c i * supFun (S.P v) (atPlace v (y i)) ^ 2 ≤ s i)
    (hK : ∀ v : Place E, K v ≤ K₁ v + (∑ i ∈ I, (c i : E) • vecMulVec (y i) (y i)).map v) :
    S.TraceCond K ((I.card + 1 : E) • G₁ + (I.card + 1 : E) • ∑ i ∈ I, (c i : E) • vecMulVec (y i) (y i))
      ((I.card + 1) * (s₁ + ∑ i ∈ I, s i)) := by
  have hc' : ∀ i ∈ I, (0 : ℝ) < c i := mod_cast hc
  have e (v : Place E) : (∑ i ∈ I, (c i : E) • vecMulVec (y i) (y i)).map v =
      ∑ i ∈ I, (c i : ℝ) • vecMulVec (atPlace v (y i)) (atPlace v (y i)) := by
    ext; simp [Matrix.sum_apply, vecMulVec_apply]
  have e' (v : Place E) :
      ((I.card + 1 : E) • G₁ + (I.card + 1 : E) • ∑ i ∈ I, (c i : E) • vecMulVec (y i) (y i)).map v =
      (I.card + 1 : ℝ) • (G₁.map v + ∑ i ∈ I, (c i : ℝ) • vecMulVec (atPlace v (y i)) (atPlace v (y i))) := by
    rw [← smul_add, Matrix.map_smul_ringHom, Matrix.map_add _ (map_add v), e]; simp
  have pos (v : Place E) := (h.pos v).add_posSemidef (posSemidef_sum I fun i hi =>
    (posSemidef_vecMulVec_self_star (atPlace v (y i))).smul (hc' i hi).le)
  have hs₀ : 0 < (I.card + 1) * (s₁ + ∑ i ∈ I, s i) :=
    mul_pos (by positivity) (add_pos_of_pos_of_nonneg h.s_pos (Finset.sum_nonneg fun i hi => (hs i hi).le))
  refine ⟨fun v => e' v ▸ (pos v).smul (by positivity), hs₀, fun v => ?_, fun v => ?_⟩
  · rw [e']
    exact (Matrix.trace_inv_mul_mono ((pos v).smul (by positivity)) (e v ▸ hK v)).trans
      (trace_inv_add_sum_le (h.pos v) (hK₁ v) (h.trace_le v) I _ hc')
  · refine supForm_le (mod_cast hs₀.le) fun p hp => ?_
    simp only [e', hermitianProduct_smul, map_add, map_sum, Pi.add_apply, Finset.sum_apply, hermitianProduct_vecMulVec]
    push_cast
    gcongr with i hi
    · exact h.herm_le hp
    · exact le_trans (by gcongr; exacts [(hc' i hi).le, le_supFun (S.compact v) _ hp]) (hy i hi v)

namespace IsMajorized

theorem exp_logBound (h : S.IsMajorized c) : Real.exp c.logBound = c.s :=
  Real.exp_log (by exact_mod_cast h.s_pos)

/-- Lemma 17.2 (a): `φ ≤ G`. -/
theorem le (h : S.IsMajorized c) : TotLe c.φ c.G := fun v =>
  (Matrix.le_trace_smul (h.pos v) (h.integral.totPos v).posSemidef).trans <| by
    simpa using smul_le_smul_of_nonneg_right (h.trace_le v) (h.pos v).posSemidef.nonneg

/-- Lemma 17.2 (a): `‖φ_v‖_P ≤ exp Ω`. -/
theorem supForm_le (h : S.IsMajorized c) (v : Place E) : supForm (S.P v) (c.φ.map v) ≤ Real.exp c.logBound :=
  h.exp_logBound ▸ (supForm_mono (S.compact v) (h.pos v).posSemidef (h.le v)).trans (h.sup_le v)

/-- Lemma 17.2 (a): `G_v ≤ s rk Σ · T_v` if the norming sets are orbits. -/
theorem le_of_orbit (h : S.IsMajorized c) {v : Place E} (ho : IsOrbit (S.T.map v) (S.P v)) :
    c.G.map v ≤ ((c.s : ℝ) * Fintype.card ι) • S.T.map v :=
  (ho.le_smul (S.totPos v) (S.unit v) (h.pos v).posSemidef).trans <|
    smul_le_smul_of_nonneg_right (by gcongr; exact h.sup_le v) (S.totPos v).posSemidef.nonneg

/-- Lemma 17.2 (b), for every submodule of rank one. -/
theorem two_mul_deg_le [NumberField E] [IsTotallyReal E] (h : S.IsMajorized c) {Y : Submodule (𝓞 E) (ι → E)}
    (hY : Y ≤ S.carrierModule) (h1 : moduleRank Y = 1) (hr : S.SpannedByReal Y) :
    2 * S.metric.degree Y ≤ c.logBound := by
  have := h.integral.two_mul_mu_le hY (fun e => by simp [e] at h1) (Ω := fun _ => c.logBound) fun v z hz => by
    simpa only [S.over v, smul_mulVec, dotProduct_smul, smul_eq_mul] using
      hr.le (fun p hp => (le_supForm (S.compact v) _ hp).trans (h.supForm_le v)) hz
  simpa [Metric.submoduleSlope, h1] using this

/-- Lemma 17.2 (c), for every submodule `Ξ` and every metric on it. -/
theorem prod {S' : NLat E ι'} {c' : MForm E ι'} {X : NLat E υ} {A : Matrix (ι × ι') υ E} (h : S.IsMajorized c)
    (h' : S'.IsMajorized c') (hA : X.IsProd S S' A) : X.IsMajorized (c.prod c' A) := by
  have e (F : Matrix ι ι E) (F' : Matrix ι' ι' E) (v : Place E) :
      (Aᵀ * (F ⊗ₖ F') * A).map v = (A.map v)ᵀ * (F.map v ⊗ₖ F'.map v) * A.map v := by
    rw [Matrix.map_mul, Matrix.map_mul, transpose_map, kronecker_map]
  have inj (v : Place E) := injective_map_mulVec v hA.inj
  have hs := mul_pos h.s_pos h'.s_pos
  refine ⟨⟨fun v => ?_, hs, fun v => ?_, fun v => QL.supForm_le (mod_cast hs.le) fun p hp => ?_⟩,
    (h.integral.tensor h'.integral).pull hA.inj hA.maps⟩ <;> simp only [MForm.prod, e]
  · exact ((h.pos v).kronecker (h'.pos v)).conjTranspose_mul_mul_same (inj v)
  · have hφ := (h.integral.totPos v).posSemidef
    have hφ' := (h'.integral.totPos v).posSemidef
    refine (Matrix.trace_pull_le ((h.pos v).kronecker (h'.pos v)) (hφ.kronecker hφ') (inj v)).trans ?_
    rw [Matrix.trace_inv_kronecker]
    exact (mul_le_of_le_one_left (Matrix.trace_inv_mul_nonneg (h'.pos v) hφ') (h.trace_le v)).trans (h'.trace_le v)
  · obtain ⟨a, ha, b, hb, hab⟩ := hA.norming v p hp
    rw [hermitianProduct_pull, Complex.coe_algebraMap, hab.trans (rfl : _ = tensorOfTwo a b),
      hermitianProduct_kronecker (h.pos v).isHermitian, Rat.cast_mul]
    exact mul_le_mul (h.herm_le ha) (h'.herm_le hb) (hermitianProduct_nonneg (h'.pos v).posSemidef b)
      (mod_cast h.s_pos.le)

theorem logBound_prod {υ : Type} {S' : NLat E ι'} {c' : MForm E ι'} (h : S.IsMajorized c) (h' : S'.IsMajorized c')
    (A : Matrix (ι × ι') υ E) : (c.prod c' A).logBound = c.logBound + c'.logBound := by
  simp [MForm.logBound, MForm.prod, Real.log_mul, h.s_pos.ne', h'.s_pos.ne']

/-- Lemma 17.2 (d), with the number of coordinates for the rank. -/
theorem ofForm [CharZero E] {φ : Matrix ι ι E} (hφ : S.IsIntegralForm φ) {x : ℝ}
    (hx : ∀ v : Place E, φ.map v ≤ x • S.T.map v) {s : ℚ} (hs : x * Fintype.card ι ≤ s) (h0 : 0 < s) :
    S.IsMajorized (.ofForm φ S.T s) := by
  have h0' : (0 : ℝ) < s := mod_cast h0
  refine ⟨⟨fun v => ?_, h0, fun v => ?_, fun v => ?_⟩, hφ⟩ <;>
    simp only [MForm.ofForm, map_smul_ringHom, map_ratCast]
  · exact (S.totPos v).smul h0'
  · rw [Matrix.trace_inv_smul_mul h0'.ne', div_le_one h0']
    exact (Matrix.trace_inv_mul_le_card (S.totPos v) (hx v)).trans hs
  · exact S.supForm_le_of_le v h0'.le le_rfl

end IsMajorized

/-! ## Lemma 17.2 as it is printed -/

/-- PAPER. Lemma 17.2 (a). -/
theorem IsMajorized.size [NumberField E] (h : S.IsMajorized c) :
    (TotLe c.φ c.G ∧ ∀ v : Place E, supForm (S.P v) (c.φ.map v) ≤ Real.exp c.logBound) ∧
      ∀ v : Place E, IsOrbit (S.T.map v) (S.P v) →
        (∀ G' : Matrix ι ι ℝ, G'.PosSemidef → G' ≤ (supForm (S.P v) G' * S.rank) • S.T.map v) ∧
          c.G.map v ≤ (c.s * S.rank : ℝ) • S.T.map v :=
  ⟨⟨h.le, h.supForm_le⟩, fun v orbit =>
    S.rk_eq_card ▸ ⟨fun _ => orbit.le_smul (S.totPos v) (S.unit v), h.le_of_orbit orbit⟩⟩

/-- PAPER. Lemma 17.2 (b). -/
theorem IsMajorized.line [NumberField E] [IsTotallyReal E] (h : S.IsMajorized c) (Y : S.Saturated)
    (line : moduleRank Y.1 = 1) (real : S.SpannedByReal Y.1) : 2 * S.metric.degree Y.1 ≤ c.logBound :=
  h.two_mul_deg_le Y.2.le line real

/-- PAPER. Lemma 17.2 (c): the product of two majorized forms (Lemma 17.2). -/
theorem IsMajorized.satProd {S' : NLat E ι'} {c' : MForm E ι'} {X : NLat E υ} {A : Matrix (ι × ι') υ E}
    (h : S.IsMajorized c) (h' : S'.IsMajorized c') (hA : X.IsSatProd S S' A) : X.IsMajorized (c.prod c' A) :=
  h.prod h' hA.toIsProd

/-- PAPER. Lemma 17.2 (d). -/
theorem isMajorized_ofForm [NumberField E] {φ : Matrix ι ι E} (hφ : S.IsIntegralForm φ) {x : ℝ}
    (hx : ∀ v : Place E, φ.map v ≤ x • S.T.map v) {s : ℚ} (pos : 0 < s) (hs : x * S.rank ≤ s) :
    S.IsMajorized (.ofForm φ S.T s) := .ofForm hφ hx (S.rk_eq_card ▸ hs) pos

open Finset in
/-- PAPER. Lemma 17.2 (e), with `a i` for `c_i` and `F = ∑_(i>1) c_i y_i²`. -/
theorem trace_squares [CharZero E] (S : NLat E ι) :
    (∀ (y : Place E → ι → ℝ) (G' : Metric E ι) (a : ℝ), 0 < a → ∀ v,
      ((G'.gram v + a • vecMulVec (y v) (y v))⁻¹ * vecMulVec (y v) (y v)).trace ≤ 1 / a) ∧
    ∀ (l : ℕ) (K₁ K : Metric E ι) G₁ (y : ℕ → ι → E) (a s : ℕ → ℚ), 1 ≤ l → S.TraceCond K₁.gram G₁ (s 1) →
      (∀ i ∈ Ioc 1 l, 0 < a i ∧ 0 < s i ∧ ∀ v : Place E, a i * supFun (S.P v) (atPlace v (y i)) ^ 2 ≤ s i) →
      let F := ∑ i ∈ Ioc 1 l, (a i : E) • vecMulVec (y i) (y i)
      (∀ v, K.gram v ≤ K₁.gram v + F.map v) →
        S.TraceCond K.gram ((l : E) • G₁ + (l : E) • F) (l * ∑ i ∈ Icc 1 l, s i) := by
  refine ⟨fun y G' _ pos v => Matrix.trace_rank_one_le (G'.posDef v) (y v) pos, ?_⟩
  intro l K₁ K G₁ y a s hl h data F hK
  have count : #(Ioc 1 l) + 1 = l := by
    rw [Nat.card_Ioc]
    omega
  have sum := h.sum (fun v => (K₁.posDef v).posSemidef) (Ioc 1 l) (fun i hi => (data i hi).1)
    (fun i hi => (data i hi).2.1) (fun i hi => (data i hi).2.2) hK
  rwa [← Nat.cast_succ, ← Nat.cast_succ, Nat.succ_eq_add_one, count, add_sum_Ioc_eq_sum_Icc hl] at sum

end NLat

end QL
