/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.RankTwoOracle.Basic
public import QL.P01.Lemmas.Trusted.Tower
public import QL.P01.Approx.Output
import QL.P01.Data.Check.Text
public import QL.P01.Data.PolyZGiven
import QL.Poly.Tactic.Reuse.Keep
import QL.Num.Logs.Basic
import QL.P01.Constants
import QL.P01.Data.PseudoText
public import QL.P01.Tower.Restriction
import QL.P01.Data.Check.Plain
public import QL.P01.Data.RankTwoEnc
import QL.P01.Numbers.Near

/-! # From Approx over 𝓞_(N/2) to an answer over 𝓞_N, in polynomial time -/

public section

/-! ## From Approx over 𝓞_(N/2) to an answer over 𝓞_N (Construction 23.4 and Proposition 23.5 (a), the case N ≥ 2)

The basis b of E over E' is (1, θ₁) in the application. -/

namespace QL.RankTwo

open Matrix NumberField Module Approx

variable {E' E : Type} [Field E'] [Field E] [Algebra E' E] (b : Basis (Fin 2) E' E) (θ : E)

theorem planeBasis_equivFun (x : Fin 2 → E) (p : Fin 2 × Fin 2) :
    (planeBasis b).equivFun x (finProdFinEquiv p) = b.repr (x p.2) p.1 := by
  simp [planeBasis]

variable [NumberField E'] [NumberField E] [IsTotallyReal E] (q : Query E)

section
variable {k : ℕ} (q : Query (EN (k + 1)))

variable (k) in
/-- The ℤ-basis of 𝓞_N². -/
noncomputable abbrev planeFamily : Fin (2 * 2 ^ (k + 1)) → Fin 2 → EN (k + 1) :=
  (standard (EN (k + 1))).lat.hnfFamily

/-- Res Π is given by the ℤ-basis of 𝓞_N², its Gram matrix with respect to tr ∘ 𝔤, and the matrix of θ₁ ∈ 𝓞_(N/2). -/
theorem gives_res : (ZGiven.ofBasis (planeFamily k) q.gram (algebraMap (EN k) _ (theta k 1))).Gives
    (q.lat.res (planeBasis (towerBasis k))) fun j => (planeBasis (towerBasis k)).equivFun (planeFamily k j) := by
  have base := (standard (EN (k + 1))).lat.gives (standard _).over
  have same : (standard (EN (k + 1))).lat.carrierModule = q.lat.carrierModule :=
    Submodule.ext fun _ => HermitianLattice.mem_free.trans (mem_plane q.r_pos q.t).symm
  have degree : finrank (EN k) (EN (k + 1)) = 2 := by simpa using finrank_eq_card_basis (towerBasis k)
  let φ := (planeBasis (towerBasis k)).equivFun.toLinearMap.restrictScalars ℚ
  refine ZGiven.gives_of_map φ (planeBasis (towerBasis k)).equivFun.injective (fun x => ?_) (fun x y => ?_)
    base.indep ?_
  · rw [algebraMap_smul]
    exact map_smul (planeBasis (towerBasis k)).equivFun _ x
  · exact (q.lat.metric.inner_res _ degree x y).trans ((plane_over q.r_pos q.t).inner_eq x y)
  · rw [Set.range_comp, ← LinearMap.coe_restrictScalars ℤ φ, ← Submodule.map_span, base.span, same]
    rfl

/-- The value of the text of Lemma C.3 (b) for Res Π. -/
@[expose] noncomputable def resEncoded : ZEncoded (2 * 2 ^ (k + 1)) 4 k :=
  (gives_res q).valid.encoded (Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos k) (by omega))

/-- The encoding of Res Π. -/
@[expose] noncomputable def resData : LatData (EN k) (Fin 4) := (resEncoded q).1

/-- The coordinates of the pseudo-basis of Res Π. -/
@[expose] noncomputable def resMat : Matrix (Fin 4) (Fin 4) (EN k) :=
  pseudoCols (resEncoded q) fun j => (planeBasis (towerBasis k)).equivFun (planeFamily k j)

theorem isUnit_resMat : IsUnit (resMat q) := mulVec_injective_iff_isUnit.1 ((gives_res q).pseudoCols_injective _)

theorem resBasis_equivFun_symm {f : Matrix (Fin 4) (Fin 4) (EN k)} (unit : IsUnit f) (c : Fin 4 → EN k) :
    (resBasis f).equivFun.symm c = (planeBasis (towerBasis k)).equivFun.symm (f *ᵥ c) := by
  have injective : Function.Injective f.mulVecLin := mulVec_injective_iff_isUnit.2 unit
  rw [resBasis, dite_eq_left injective, Basis.map_equivFun, Pi.basisFun_equivFun]
  rfl

theorem resBasis_apply {f : Matrix (Fin 4) (Fin 4) (EN k)} (unit : IsUnit f) (a : Fin 4) :
    resBasis f a = ∑ l, f l a • planeBasis (towerBasis k) l := by
  simpa [Pi.single_apply] using resBasis_equivFun_symm unit (Pi.single a 1)

/-- The Gram matrix of Res Π changes with the basis. -/
private theorem resGram_resBasis {f : Matrix (Fin 4) (Fin 4) (EN k)} (unit : IsUnit f) :
    resGram (resBasis f) q.gram = fᵀ * resGram (planeBasis (towerBasis k)) q.gram * f := by
  ext a c
  simp only [resGram, resBasis_apply unit, of_apply, mul_apply, transpose_apply, sum_dotProduct, mulVec_sum,
    dotProduct_sum, smul_dotProduct, mulVec_smul, dotProduct_smul, map_sum, map_smul, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The encoding describes Res Π in the coordinates of its pseudo-basis. -/
theorem lat_resData : (resData q).lat = q.lat.res (resBasis (resMat q)) := by
  refine ((gives_res q).lat_encoded _).trans
    (HermitianLattice.ext (Submodule.ext fun c => ?_) (Metric.ext (funext fun v => ?_)))
  · obtain ⟨x, rfl⟩ := (resBasis (resMat q)).equivFun.surjective c
    have coordinates := (LinearEquiv.symm_apply_eq _).1
      (resBasis_equivFun_symm (isUnit_resMat q) ((resBasis (resMat q)).equivFun x)).symm
    change resMat q *ᵥ _ ∈ (q.lat.res _).carrierModule ↔ _
    rw [coordinates, LinearEquiv.symm_apply_apply]
    exact (equivFun_mem_resMod _).trans (equivFun_mem_resMod _).symm
  · have pulled := ((plane_over q.r_pos q.t).res (planeBasis (towerBasis k))).pullBack _
      (mulVec_injective_iff_isUnit.2 (isUnit_resMat q)) v
    exact pulled.trans ((congrArg (·.map v) (resGram_resBasis q (isUnit_resMat q)).symm).trans
      ((plane_over q.r_pos q.t).res _ v).symm)

theorem isRes_resData : Tower.IsRes (resBasis (resMat q)) q.lat (resData q).lat :=
  lat_resData q ▸ ⟨fun _ => equivFun_mem_resMod _, _, plane_over q.r_pos q.t, (plane_over q.r_pos q.t).res _⟩

end

variable (β : Basis (Fin 4) E' (Fin 2 → E)) (U : LatData E' (Fin 4))

/-- The answer that is read from an output of Approx on `U`, which is Res Π in the basis `β`. -/
@[expose] noncomputable def answerOf [IsTotallyReal E'] (o : Output U) : Answer E :=
  if o.first ≠ ⊤ ∧ q.kappa < U.lat.metric.submoduleSlope (U.lat.intersection o.first) then .inr (lineSpace β θ o.first)
  else .inl (liftForm β θ o.F)

end QL.RankTwo

namespace QL.RankTwo

open Matrix NumberField Module Approx Tower

variable {k C N : ℕ} (q : Query (EN (k + 1))) {β : Basis (Fin 4) (EN k) (Fin 2 → EN (k + 1))}
  {U : LatData (EN k) (Fin 4)} {η : ℚ} {o : Output U}

private theorem rk_lat : q.lat.rank = 2 := rk_plane q.r_pos q.t

/-- As det 𝔤 = 1, we have deg Π = 0. -/
private theorem deg_lat : q.lat.deg = 0 := deg_plane q.r_pos q.t

private theorem plane_ne_bot : q.lat.carrierModule ≠ ⊥ := fun h => by simpa [HermitianLattice.rank, h] using rk_lat q

section
variable (res : IsRes β q.lat U.lat)
include res

private theorem resLaws : ResLaws β q.lat U.lat := (restriction (plane_over q.r_pos q.t)).2 _ res

private theorem res_ne_bot : U.lat.carrierModule ≠ ⊥ := fun h => by
  have rank := (resLaws q res).rank
  rw [rk_lat, HermitianLattice.rank, moduleRank_eq_zero_iff.2 h] at rank
  omega

/-- The slope of Res Π, by Lemma 23.1 (c), as Π has the degree 0. -/
private theorem mu_res : U.lat.slopeOfLattice = -(Real.log 2 / (2 * 2 ^ (k + 1))) := by
  rw [(resLaws q res).slope (plane_ne_bot q), HermitianLattice.slopeOfLattice, Metric.submoduleSlope,
    ← HermitianLattice.deg, deg_lat, zero_div, zero_sub]

end

variable (h : Part3.Approximates C U η o)
include h

@[sign] private theorem scale_pos : (0 : ℝ) < o.a := by
  have form_pos := (h.form.1.totPos (Classical.arbitrary _)).diag_pos (i := 0)
  have gram_pos := (U.pos (Classical.arbitrary _)).diag_pos (i := 0)
  have upper := (h.form.2 (Classical.arbitrary _)).2 (Pi.single 0 1) ((U.lat.fiber_eq_top _).ge trivial)
  simp only [mulVec_single_one, single_dotProduct, one_mul, col_apply, Matrix.smul_apply, smul_eq_mul] at upper
  simpa using (mul_pos_iff_of_pos_right gram_pos).1 (form_pos.trans_le upper)

/-- Lower bound: log (a / 4) ≥ 2 μ(Res Π) = -(1 / N) log 2, by Lemmas 15.9 (a) and 23.1 (c); hence a ≥ 2. -/
private theorem two_le_scale (res : IsRes β q.lat U.lat) : (2 : ℝ) ≤ o.a := by
  have pos := scale_pos h
  have slope_le := h.form.1.two_mul_mu_le le_rfl (res_ne_bot q res) (Ω := fun _ => Real.log (o.a / 4)) fun v => by
    rw [Real.exp_log (by positivity), show (o.a / 4 : ℝ) = 1 / (4 : ℕ) * o.a by push_cast; ring]; exact (h.form.2 v).2
  have half_le : Real.log (1 / 2) ≤ Real.log (o.a / 4) :=
    calc Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
      _ ≤ -(1 / 2 ^ (k + 1) * Real.log 2) := neg_le_neg (mul_le_of_le_one_left (Real.log_nonneg one_le_two)
          (div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)))
      _ = 2 * U.lat.slopeOfLattice := by
          rw [mu_res q res]
          ring
      _ ≤ _ := slope_le.trans_eq (mean_const _)
  linarith [(Real.log_le_log_iff one_half_pos (by positivity)).1 half_le]

variable (scale : Real.log o.a ≤
  2 * U.lat.polygonOf (U.lat.satSet o.𝒲) 1 + 1 + 4 * theta0 (2 ^ k) + Const.Cc * (4 : ℕ) ^ 2)
include scale

/-- Upper bound: a ≤ exp (2ϰ + 1 + 16 C_c) Θ₀(N/2)⁴ by (17.5), and 2 a ≤ C_a Θ₀(N)⁴ e^(2ϰ) ≤ a₀ e^(2ϰ). -/
private theorem two_mul_scale_le (polygon_le : U.lat.polygonOf (U.lat.satSet o.𝒲) 1 ≤ q.kappa) (hN : 2 ^ k ≤ N)
    {a₀ : ℚ} (ha : Const.Ca * Theta0 N N ^ 4 ≤ a₀) : 2 * (o.a : ℝ) ≤ a₀ * q.x := by
  have one_le : (1 : ℝ) ≤ (2 ^ k : ℕ) := mod_cast Nat.one_le_two_pow
  have pos := Theta0_pos one_le one_le
  have upper : o.a ≤ Real.exp (2 * q.kappa + 1 + 16 * Const.Cc) * Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ^ 4 := by
    rw [← Real.log_le_log_iff (scale_pos h) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_exp, Real.log_pow]
    rw [theta0] at scale
    push_cast at scale ⊢
    linarith
  have mono : Theta0 (2 ^ k : ℕ) (2 ^ k : ℕ) ≤ Theta0 N N := Theta0_mono one_le one_le (mod_cast hN) (mod_cast hN)
  calc 2 * (o.a : ℝ) ≤ 2 * (Real.exp (2 * q.kappa + 1 + 16 * Const.Cc) * Theta0 N N ^ 4) := by
        refine mul_le_mul_of_nonneg_left (upper.trans ?_) zero_le_two
        gcongr
    _ = 2 * Real.exp (1 + 16 * Const.Cc) * Theta0 N N ^ 4 * q.x := by
        rw [add_assoc, Real.exp_add, q.exp_two_mul_kappa]
        ring
    _ ≤ Const.Ca * Theta0 N N ^ 4 * q.x := by
        gcongr
        exacts [q.x_pow.pos.le, Const.le_Ca]
    _ ≤ _ := mul_le_mul_of_nonneg_right ha q.x_pow.pos.le

/-- Proof of Proposition 23.5 (a), the case N ≥ 2: the answer that is read from an output of Approx. -/
theorem correct_answerOf (res : IsRes β q.lat U.lat) (hN : 2 ^ k ≤ N) {a₀ : ℚ}
    (ha : Const.Ca * Theta0 N N ^ 4 ≤ a₀) : q.Correct a₀ (answerOf (θ₁ k) q β U o) := by
  have hκ := q.kappa_nonneg
  unfold answerOf
  split_ifs with first
  · have line := positiveSlope res (rk_lat q) (deg_lat q) (Y := U.lat.saturatedCut o.first)
      (mt HermitianLattice.saturatedCut_eq_bot.1 (h.first_spec top_ne_bot).2.1)
      (fun e => first.1
        ((HermitianLattice.span_saturatedCut _).symm.trans
          ((congrArg Sat.span e).trans HermitianLattice.Full.span_eq)))
      (hκ.trans_lt first.2)
    rw [HermitianLattice.span_saturatedCut] at line
    exact ⟨line.dim, first.2.trans_le line.deg⟩
  have polygon_le : U.lat.polygonOf (U.lat.satSet o.𝒲) 1 ≤ q.kappa := by
    rw [h.polygon_one top_ne_bot]
    refine not_lt.1 fun hlt => first ⟨fun e => ?_, hlt⟩
    have negative : U.lat.slopeOfLattice < 0 := by
      rw [mu_res q res, neg_lt_zero]
      exact div_pos (Real.log_pos one_lt_two) (by positivity)
    rw [e, show HermitianLattice.intersection _ ⊤ = _ from inf_top_eq _, ← HermitianLattice.slopeOfLattice] at hlt
    linarith
  have two_le := two_le_scale q h res
  have two_mul_le := two_mul_scale_le q h scale polygon_le hN ha
  obtain ⟨integral, between⟩ := h.form
  simp only [← U.over _] at between
  obtain ⟨i, lo, up⟩ := ((resLaws q res).form _ integral.symm integral.val).bounds _ _ (by positivity) (by positivity)
    (fun v => (between v).1) fun v => (between v).2
  have hg : q.gram.IsSymm := isSymm_gram _ _
  rw [show (8 * (3 / (10 * (4 : ℕ)) * o.a) : ℝ) = 3 / 5 * o.a by push_cast; ring] at lo
  rw [show (8 * (1 / (4 : ℕ) * o.a) : ℝ) = 2 * o.a by push_cast; ring] at up
  have lower_factor : (6 / 5 : ℝ) ≤ 3 / 5 * o.a := by linarith only [two_le]
  refine ⟨i, (q.lat.le_iff_totLe (hg.smul _) i.symm).1 fun v z hz => le_trans ?_ (lo v z hz),
    (q.lat.le_iff_totLe i.symm (hg.smul _)).1 fun v z hz => (up v z hz).trans ?_⟩ <;>
  · simp only [map_smul_ringHom, map_ratCast, smul_mulVec, dotProduct_smul, smul_eq_mul,
      show q.lat.metric.gram v = q.gram.map v from rfl]
    refine mul_le_mul_of_nonneg_right ?_ ((totPos_gram q.r_pos q.t v).posSemidef.dotProduct_mulVec_nonneg z)
    push_cast
    linarith only [lower_factor, two_mul_le]

end QL.RankTwo

/-! ## The computations of the rank-two algorithm over 𝓞_N, N ≥ 2, take polynomial time (proof of 23.6, Step 1) -/

namespace QL

open Matrix NumberField Module RankTwo Approx

variable {E' E : Type} [Field E'] [Field E] [Algebra E' E]

theorem upSpan_eq_span [IsFormallyReal E'] {ι κ : Type} [Fintype κ] (β : Basis κ E' (ι → E))
    (S : Submodule E' (κ → E')) :
    upSpan β S = Submodule.span E (Set.range ((projOf S).map (algebraMap E' E) * of β).row) := by
  conv_lhs => rw [upSpan, ← span_projOf S, ← LinearEquiv.coe_coe, ← Submodule.map_coe, Submodule.map_span,
    Submodule.span_span_of_tower, ← Set.range_comp]
  congr 2
  ext l j
  simp [Matrix.mul_apply, Algebra.smul_def]

theorem coe_planeBasis (b : Basis (Fin 2) E' E) :
    ⇑(planeBasis b) = fun l : Fin (2 * 2) => Pi.single l.modNat (b l.divNat) := by
  ext l j
  simp [planeBasis, Pi.single_apply]
  rfl

theorem planeBasis_equivFun_eq (b : Basis (Fin 2) E' E) (x : Fin 2 → E) :
    (planeBasis b).equivFun x = fun l : Fin (2 * 2) => b.repr (x l.modNat) l.divNat := funext fun l =>
  (congrArg _ (finProdFinEquiv.apply_symm_apply (show Fin (2 * 2) from l)).symm).trans (planeBasis_equivFun b x _)

theorem IsSqrtGen.repr_eq [NumberField E'] [NumberField E] [IsTotallyReal E] {θ : E} {s : E'} (g : IsSqrtGen θ s)
    {b : Basis (Fin 2) E' E} (hb : ⇑b = ![1, θ]) (x : E) (j : Fin 2) :
    b.repr x j = Algebra.trace E' E (x * (2 * b j)⁻¹) := by
  rw [mul_inv, mul_left_comm, ← map_ofNat (algebraMap E' E), ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    ← div_eq_inv_mul, ← div_eq_mul_inv]
  have shift (y : E) : b.repr (y * θ) 1 = b.repr y 0 := by
    have product : y * θ = (b.repr y 1 * s) • b 0 + b.repr y 0 • b 1 := by
      conv_lhs => rw [← b.sum_repr y]
      simp [hb, Algebra.smul_def, g.sq]
      ring
    simp [product]
  have half (y : E) : Algebra.trace E' E y / 2 = b.repr y 0 := by
    simp [Algebra.trace_eq_matrix_trace b, trace_fin_two, Algebra.leftMulMatrix_eq_repr_mul, hb, shift]
  revert j
  simp [half, hb, ← shift (x / θ), g.ne_zero]

theorem coord_trace {k : ℕ} (x : EN (k + 1)) (j : Fin (2 ^ k)) :
    coord (Algebra.trace (EN k) (EN (k + 1)) x) j = 2 * tr (x * theta (k + 1) (2 * j)) / thetaSq j := by
  rw [coord_eq_tr, ← algebraMap_theta, mul_comm x, ← Algebra.smul_def, tr_apply, tr_apply,
    ← Algebra.trace_trace (S := EN k) (theta k j • x), map_smul, smul_eq_mul, mul_comm (theta _ _), finrank_EN,
    finrank_EN]
  push_cast
  ring

namespace Poly

variable {Γ : Ctx} {k : Γ.ι → ℕ}

theorem un_two_pow_pred (hk : PolyU Γ fun i => 2 ^ (k i + 1)) : PolyU Γ fun i => 2 ^ k i :=
  (hk.un_div (const 2)).congr fun i => by simp [pow_succ]

@[poly] theorem en_relTrace {x : ∀ i, EN (k i + 1)} (hk : PolyU Γ fun i => 2 ^ (k i + 1)) (hx : Poly Γ x) :
    Poly Γ fun i => Algebra.trace (EN (k i)) (EN (k i + 1)) (x i) := by
  have c : Poly Γ fun i (j : Fin (2 ^ k i)) => 2 * tr (x i * theta (k i + 1) (2 * j)) / QL.thetaSq j :=
    lam (.fin hk.un_two_pow_pred) (((const 2).rat_mul (ring_mul hx.weaken (en_theta hk.weaken
      ((const 2).nat_mul var.fin_val))).en_tr).rat_div
        (rat_natCast (ite (var.fin_val.eq (const 0)) (const 1) (const 2))))
  exact c.en_ofCoord.congr fun i => by simp only [← coord_trace, ofCoord_coord]

@[poly] theorem towerBasis (hk : PolyU Γ fun i => 2 ^ (k i + 1)) : Poly Γ fun i => ⇑(towerBasis (k i)) :=
  ((en_one hk).vecCons ((en_theta hk (const 1)).vecCons vecEmpty)).congr fun _ => (coe_towerBasis _).symm

/-- The basis that is dual to (1, θ₁) with respect to the relative trace. -/
theorem towerDual (hk : PolyU Γ fun i => 2 ^ (k i + 1)) : Poly Γ fun i j => (2 * QL.towerBasis (k i) j)⁻¹ :=
  (towerBasis hk).fun_map (φ := fun _ x => (2 * x)⁻¹)
    (field_inv (ring_mul (en_one hk.weaken).ring_ofNat var))

@[poly] theorem planeBasis (hk : PolyU Γ fun i => 2 ^ (k i + 1)) :
    Poly Γ fun i => ⇑(planeBasis (QL.towerBasis (k i))) := by
  have tower := towerBasis hk
  exact (lam (J := fun _ => Fin (2 * 2)) .const (by poly)).congr fun _ => (coe_planeBasis _).symm

variable (hk : PolyU Γ fun i => 2 ^ (k i + 1))
include hk

theorem planeBasis_equivFun {x : ∀ i, Fin 2 → EN (k i + 1)}
    (dual : Poly Γ fun i j => (2 * QL.towerBasis (k i) j)⁻¹) (hx : Poly Γ x) :
    Poly Γ fun i => (RankTwo.planeBasis (QL.towerBasis (k i))).equivFun (x i) := by
  have traces : Poly Γ fun i (l : Fin (2 * 2)) => Algebra.trace (EN (k i)) (EN (k i + 1))
      (x i l.modNat * (2 * QL.towerBasis (k i) l.divNat)⁻¹) :=
    lam .const (en_relTrace hk.weaken (ring_mul
      (hx.weaken.app ((const 2).fin_modNat var)) (dual.weaken.app ((const 2).fin_divNat var))))
  exact traces.congr fun _ => by simp only [planeBasis_equivFun_eq, (isSqrtGen_theta _).repr_eq (coe_towerBasis _)]

variable {f : ∀ i, Matrix (Fin 4) (Fin 4) (EN (k i))} (hf : Poly Γ f) (unit : ∀ i, IsUnit (f i))
include unit

local notation "β" i => RankTwo.resBasis i

include hf in
theorem resBasis : Poly Γ fun i => ⇑(β (f i)) :=
  (matrix_mul (.en_one hk) .const (hf.transpose_sq.matrix_map
    (φ := fun i => algebraMap (EN (k i)) (EN (k i + 1))) var.en_algebraMap) (planeBasis hk).matrix_of).rows.congr
    fun i => by ext a j; simp [resBasis_apply (unit i), mul_apply, Algebra.smul_def]

theorem resBasis_equivFun {x : ∀ i, Fin 2 → EN (k i + 1)} (inv : Poly Γ fun i => (f i)⁻¹)
    (dual : Poly Γ fun i j => (2 * QL.towerBasis (k i) j)⁻¹) (hx : Poly Γ x) :
    Poly Γ fun i => (β (f i)).equivFun (x i) :=
  (mulVec (.en_one hk.un_two_pow_pred) inv (planeBasis_equivFun hk dual hx)).congr
    fun i => (LinearEquiv.symm_apply_eq _).1 <| by
      rw [resBasis_equivFun_symm (unit i), mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (unit i)),
        one_mulVec, LinearEquiv.symm_apply_apply]

omit unit in
theorem resVal {F : ∀ i, Matrix (Fin 4) (Fin 4) (EN (k i))} {x y : ∀ i, Fin 2 → EN (k i + 1)} (hF : Poly Γ F)
    (hx : Poly Γ fun i => (β (f i)).equivFun (x i)) (hy : Poly Γ fun i => (β (f i)).equivFun (y i)) :
    Poly Γ fun i => resVal (β (f i)) (F i) (x i) (y i) :=
  (dotProduct (.en_one hk.un_two_pow_pred) hx (mulVec (.en_one hk.un_two_pow_pred) hF hy)).en_algebraMap

variable (dual : Poly Γ fun i j => (2 * QL.towerBasis (k i) j)⁻¹)

include hf dual in
/-- The coordinates of the vectors e_j and a e_j. -/
private theorem unitCoordinates {a : ∀ i, EN (k i + 1)} (ha : Poly Γ a) : Poly Γ fun i (j : Fin 2) =>
    ((β (f i)).equivFun (Pi.single j 1), (β (f i)).equivFun (a i • (Pi.single j 1 : Fin 2 → EN (k i + 1)))) := by
  have inv := matrix_inv hf
  have units : Poly Γ fun i (j : Fin 2) => (Pi.single j 1 : Fin 2 → EN (k i + 1)) :=
    lam .const (pi_single .const var (en_one hk.weaken) (en_one hk.weaken).ring_zero)
  exact lam .const ((resBasis_equivFun hk.weaken (fun _ => unit _) inv.weaken dual.weaken (units.weaken.app var)).mk
    (resBasis_equivFun hk.weaken (fun _ => unit _) inv.weaken dual.weaken
      (smul_vec ha.weaken (units.weaken.app var))))

include hf dual in
/-- These coordinates and the numbers a², 4 / a² serve all entries. -/
theorem liftForm {a : ∀ i, EN (k i + 1)} {F : ∀ i, Matrix (Fin 4) (Fin 4) (EN (k i))} (ha : Poly Γ a)
    (hF : Poly Γ F) : Poly Γ fun i => liftForm (β (f i)) (a i) (F i) := by
  have sq := ha.ring_pow (const (UnaryNumber.mk 2))
  have both := unitCoordinates hk hf unit dual ha
  have factor := ((en_one hk).ring_ofNat (n := 4)).field_div sq
  have hk' := hk.weaken (α := fun _ => Fin 2 × Fin 2) (P := fun _ _ => True)
  have x := both.weaken.app (var (α := fun _ => Fin 2 × Fin 2) (P := fun _ _ => True)).fst
  have y := both.weaken.app (var (α := fun _ => Fin 2 × Fin 2) (P := fun _ _ => True)).snd
  exact matrix_ext .const .const (ring_mul factor.weaken (((ring_mul sq.weaken
    (resVal hk' hF.weaken x.fst y.fst)).ring_add (resVal hk' hF.weaken x.snd y.snd)).ring_add (ring_mul
      ha.weaken ((resVal hk' hF.weaken x.snd y.fst).ring_add (resVal hk' hF.weaken x.fst y.snd)))))

variable (basis : Poly Γ fun i => ⇑(β (f i)))
include basis

include hf dual in
theorem mulMat {a : ∀ i, EN (k i + 1)} (ha : Poly Γ a) : Poly Γ fun i => mulMat (β (f i)) (a i) := by
  have inv := matrix_inv hf
  have columns : Poly Γ fun i => of fun l => (β (f i)).equivFun (a i • (β (f i)) l) := by
    exact lam .const (resBasis_equivFun hk.weaken (fun _ => unit _) inv.weaken dual.weaken
      (smul_vec ha.weaken (basis.weaken.app var)))
  exact columns.transpose_sq

omit unit in
theorem upSpan {S : ∀ i, Submodule (EN (k i)) (Fin 4 → EN (k i))} (hS : Poly Γ S) :
    Poly Γ fun i => upSpan (β (f i)) (S i) :=
  (span_range (en_one hk) .const (matrix_mul (.en_one hk) .const
    (hS.projOf.matrix_map (φ := fun i => algebraMap (EN (k i)) (EN (k i + 1))) var.en_algebraMap)
      basis.matrix_of).rows).congr fun _ => (upSpan_eq_span ..).symm

omit basis in
include hf dual in
theorem lineSpace {a : ∀ i, EN (k i + 1)} {S : ∀ i, Submodule (EN (k i)) (Fin 4 → EN (k i))}
    (ha : Poly Γ a) (hS : Poly Γ S) (rank : PolyU Γ fun i => finrank (EN (k i)) (S i)) :
    Poly Γ fun i => lineSpace (β (f i)) (a i) (S i) := by
  have basis := resBasis hk hf unit
  have h1 := en_one hk.un_two_pow_pred
  exact ite (rank.toPoly.nat_le (const 2)) (upSpan hk basis hS).weakenSub
    (upSpan hk basis (sub_inf h1 hS (sub_map_mulVecLin h1 (mulMat hk hf unit dual basis ha) hS))).weakenSub

end Poly

/-- Step 1 before Approx makes no call and returns the encoding of Res Π with the matrix of its pseudo-basis. -/
theorem RankTwo.plain_resText {S : Interface} {k : ℕ} (q : Query (EN (k + 1))) :
    (resText q : Alg S _).Plain (resData q, resMat q) :=
  .step_bind <| .step_bind <| ((gives_res q).valid.plain_text _).bind <| .step_bind .pure

/-- The module 𝓞² and the dual of the basis 1, θ₁, which depend on N only and serve all steps. -/
theorem Poly.planeData {Γ : Ctx} {k : Γ.ι → ℕ} (hk : PolyU Γ fun i => 2 ^ (k i + 1)) :
    Poly Γ fun i => (RankTwo.standard (EN (k i + 1)), fun j => (2 * QL.towerBasis (k i) j)⁻¹) :=
  (Poly.standard hk).mk (.towerDual hk)

/-- Step 1 before Approx, the encoding of Res Π, takes polynomial time. -/
theorem Feas.resText {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i + 1))} (hk : PolyU Γ fun i => 2 ^ (k i + 1)) (hq : Poly Γ q)
    (plane : Poly Γ fun i => (standard (EN (k i + 1)), fun j => (2 * towerBasis (k i) j)⁻¹)) :
    Feas Γ (pace := pace) ans fun i => resText (q i) := by
  have hk' := hk.un_two_pow_pred
  have rank : PolyEnum Γ fun i => Fin (2 * 2 ^ (k i + 1)) := .fin ((Poly.const (UnaryNumber.mk 2)).un_mul hk)
  keep basis := Poly.hnfFamily (Poly.data_mod hk .const plane.fst)
  have frame := Poly.zframe_ofBasis hk .const rank basis hk' (δ := fun _ => 4) .const
    (fun i => Nat.div_eq_of_eq_mul_left (Nat.two_pow_pos _) (by ring))
    hq.query_gram (Poly.en_theta hk' (.const 1)).en_algebraMap
    (fun i => ((standard (EN (k i + 1))).lat.gives (standard _).over).indep) fun i => (gives_res (q i)).valid
  have coordinates : Poly Γ fun i j => (planeBasis (towerBasis (k i))).equivFun (planeFamily (k i) j) :=
    .lam rank (.planeBasis_equivFun hk.weaken plane.snd.weaken (basis.weaken.app .var))
  refine .step_share frame.data fun data => (Poly.ZFrame.text { frame.weaken with data } _).bind ?_
  refine (step _ ?_).bind (pure (Poly.var.weaken.fst.mk .var))
  exact .pseudoCols hk'.weaken⁺ .const rank.weaken⁺ coordinates.weaken⁺ hk'.weaken⁺ .const .var

/-- The encoding of Res Π and the matrix of its pseudo-basis, for bounds on their size. -/
theorem Poly.resValue {Γ : Ctx} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i + 1))} (hk : PolyU Γ fun i => 2 ^ (k i + 1))
    (hq : Poly Γ q) : Poly Γ fun i => (resData (q i), resMat (q i)) :=
  (planeData hk).share fun plane => of_plain (.resText hk.weaken hq.weaken plane) fun _ => plain_resText _

/-- Steps 2 and 3 make no call; the test of the degree decides whether the slope of the first term exceeds ϰ. -/
theorem RankTwo.plain_readAnswer {S : Interface} {k : ℕ} (q : Query (EN (k + 1))) (U : LatData (EN k) (Fin 4)) (f)
    (o : Output U) : (readAnswer q U f o : Alg S _).Plain (answerOf (theta (k + 1) 1) q (resBasis f) U o) := by
  have slope : finrank (EN k) o.first * Real.log q.x < 2 * U.lat.metric.degree (U.lat.intersection o.first) ↔
      q.kappa < U.lat.metric.submoduleSlope (U.lat.intersection o.first) := by
    rw [← U.lat.rk_saturatedCut o.first, Metric.submoduleSlope, Query.kappa]
    obtain h | h := (moduleRank (U.lat.intersection o.first)).eq_zero_or_pos
    · simpa [HermitianLattice.saturatedCut, moduleRank_eq_zero_iff.1 h, Query.kappa] using q.kappa_nonneg
    · rw [lt_div_iff₀' (Nat.cast_pos.2 h), ← mul_div_assoc, div_lt_iff₀' two_pos]
      rfl
  refine .step_bind ((Test.plain_degGt U.over (U.lat.fg_of_le (U.lat.intersection_le _))
    (mod_cast q.x_pow.pos) _).bind ?_)
  rw [show (U.hold o.first).span = o.first from rfl]
  simp only [answerOf, ← Bool.decide_and, decide_eq_true_eq, slope]
  split_ifs
  exacts [.step_bind .pure, .step]

/-- Steps 2 and 3 take polynomial time. -/
theorem Feas.readAnswer {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} {k : Γ.ι → ℕ} {q : ∀ i, Query (EN (k i + 1))} {U : ∀ i, LatData (EN (k i)) (Fin 4)}
    {f : ∀ i, Matrix (Fin 4) (Fin 4) (EN (k i))} {o : ∀ i, Output (U i)} (hk : PolyU Γ fun i => 2 ^ (k i + 1))
    (hq : Poly Γ q) (hU : Poly Γ U) (hf : Poly Γ f) (unit : ∀ i, IsUnit (f i)) (ho : Poly Γ o)
    (plane : Poly Γ fun i => (standard (EN (k i + 1)), fun j => (2 * towerBasis (k i) j)⁻¹)) :
    Feas Γ (pace := pace) ans fun i => readAnswer (q i) (U i) (f i) (o i) := by
  have hk' := hk.un_two_pow_pred
  have one := Poly.en_one hk'
  refine (step _ (Poly.output_first hk' .const hU ho)).bind ?_
  enter Y held first
  have rows := Poly.sub_rows hk' .const hU held
  have hY := Poly.sub_span_of hk' .const hU held rows
  have rank : Poly Γ fun i => UnaryNumber.mk (finrank (EN (k i)) (Y i).span) := Poly.sub_rank hk' .const held
  refine (test_degGt hk' .const (LatData.poly_T hU) (.sub_cut_of hk' .const rows) (fun _ => LatData.pos _)
    (Query.poly_x hq) rank).bind ?_
  enter steep hsteep tested
  refine .ite ((hY.ne (.sub_top one .const)).decide.bool_and hsteep).eq_true ?_ ?_
  · enter passed
    have line := Poly.lineSpace hk hf unit plane.snd (.en_theta hk (.const 1)) hY rank
    exact (step _ (.data_hold hk .const plane.fst line)).bind (pure Poly.var.inr)
  · enter failed
    exact step _ (Poly.liftForm hk hf unit plane.snd (.en_theta hk (.const 1)) (Output.poly_F ho)).inl

end QL
