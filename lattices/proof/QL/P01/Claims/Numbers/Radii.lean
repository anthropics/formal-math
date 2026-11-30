/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Decoding.Gap
public import QL.P01.Decode.Radius
import QL.Gauss.Form.SamplingInstance
public import QLStatement.P01.PartTwo
import QL.P01.Decode.Lattice.VJ
import QL.Num.Logs.Basic
import QL.Analysis.Asymp.Tactic.Rules
import QL.Lattice.Smoothing.Slopes
import QL.Lattice.Euclid.Sub.Primitive
import QL.Lattice.Filtration.NdMax
import QL.LinAlg.Positive.Spectral
public import QL.LinAlg.Matrix.Inverse
public import QLStatement.P01.Data.Scaling
public import QLStatement.Base.Lattice.Gauss.Instance
public import QL.Lattice.ReverseMinkowski.RS24

/-! # Radii, widths and approximation factors: the Overview, Remark 1.6, the text of Sections 9, 11.2 and 12.2 -/

public section

namespace QL.Text

open Real Euclid Module Matrix Alg Filter Topology
open scoped ENNReal

/-! ## Numbers -/

section Numbers

variable {ε : ℝ}

/-- PAPER. Table 2: `ς_ε(r) = O(√r + log^(1/2)(1/ε))`. -/
theorem minWidth_le (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (r : ℕ) : minWidth ε r ≤ 3 * (√r + √(log (1 / ε))) := by
  have error : √(14 * log (2 / ε)) ≤ 6 * √(log (1 / ε)) := by logs [log (2 / ε) ≤ 2 * log (1 / ε)]
  logs [minWidth]

/-- PAPER. Overview (success probabilities), on Table 1, second row: the least widths that (Width) and (Width for radius
`1/√2`) allow for `Σ = s²` are `O(√m + log^(1/2)(1/ε))`. -/
theorem leastWidth_le (hε : 0 < ε) (hε' : ε ≤ 1 / 2) (m : ℕ) :
    Part1.leastWidth m ε ≤ 2 * (√m + √(log (1 / ε))) ∧
    (√m + √(28 * log (2 / ε))) / √(4 * π) ≤ 3 * (√m + √(log (1 / ε))) := by
  have error : √(4 * log (8 / ε)) ≤ 4 * √(log (1 / ε)) := by logs [log (8 / ε) ≤ 4 * log (1 / ε)]
  have error' : √(28 * log (2 / ε)) ≤ 8 * √(log (1 / ε)) := by logs [log (2 / ε) ≤ 2 * log (1 / ε)]
  exact ⟨by logs [Part1.leastWidth], by logs⟩

end Numbers

/-- PAPER. Table 2 and Section 9.5: `Φ_r = O(r)`. -/
theorem Phi_le {r : ℕ} (hr : 1 ≤ r) : Phi r ≤ 10.5 * r := by
  logs [Phi, √r + 7 ≤ 8 * √r]

/-- PAPER. Table 2 and Section 9.5: the approximation factor `(1 + 4 Φ_r²)^(1/2)` for CVP is `O(r)`. -/
theorem cvpFactor_le {r : ℕ} (hr : 1 ≤ r) : √(1 + 4 * Phi r ^ 2) ≤ 22 * r := by
  have nonneg : 0 ≤ Phi r := by unfold Phi; positivity
  logs [Phi_le hr]

/-- PAPER. Overview (two algorithms for ideals), Section 9.5, Section 11.2: `Φ_n = (1 + o(1)) n/(2π)`. -/
theorem tendsto_Phi : Tendsto (fun n : ℕ => Phi n / (n / (2 * π))) atTop (𝓝 1) := by asymp [Phi]

/-- PAPER. Table 2: `J` tends to infinity as `γ` tends to `1`. -/
theorem tendsto_leastJ : Tendsto leastListIndex (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun J => ?_
  filter_upwards [Ioo_mem_nhdsGT (one_lt_vJ (J := J + 1) (by omega))] with γ hγ
  by_contra! lt
  exact (vJ_leastJ_lt hγ.1).not_ge (hγ.2.le.trans (vJ_strictAntiOn.antitoneOn (one_le_leastJ hγ.1)
    (show 1 ≤ J + 1 by omega) (by omega)))

/-- PAPER. Section 9.5: `k_* = max {k + 1, 2J - 1}` tends to infinity as `γ` tends to `1`. -/
theorem tendsto_kStar (k : ℕ) : Tendsto (ModuleLattices.decodingRank k) (𝓝[>] 1) atTop := by
  refine tendsto_atTop.2 fun J => (tendsto_leastJ.eventually_ge_atTop (J + 1)).mono fun γ hγ => ?_
  rw [ModuleLattices.decodingRank]
  omega

/-- PAPER. Remark 1.6 (c) and the Limitations in the Overview: in `ℤ^m`, hence in its sublattices, a point at distance
less than `1/2` from a target is obtained by rounding. -/
theorem eq_round {m : ℕ} {t : EuclideanSpace ℝ (Fin m)} {z : Fin m → ℤ}
    (h : ‖t - WithLp.toLp 2 fun i => (z i : ℝ)‖ < 1 / 2) (i : Fin m) : z i = round (t i) := by
  have := (PiLp.norm_apply_le _ i).trans_lt h
  rw [eq_comm, round_eq, Int.floor_eq_iff]
  simp only [PiLp.sub_apply, norm_eq_abs, abs_lt] at this
  constructor <;> linarith [this.1, this.2]

/-! ## Convention 9.4 -/

section Forms

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S b g : Matrix ι ι ℝ}

/-- PAPER. Convention 9.4, first item: the inverse matrix is that of the dual form, whose value at the functionals
`S(x, ·)` and `S(y, ·)` is `S(x, y)`; every functional is of this kind. -/
theorem pair_inv (hS : S.PosDef) :
    (∀ x y, S⁻¹.bilin (S *ᵥ x) (S *ᵥ y) = S.bilin x y) ∧ Function.Bijective S.mulVec := by
  refine ⟨fun x y => ?_, mulVec_injective_of_isUnit hS.isUnit, mulVec_surjective_iff_isUnit.2 hS.isUnit⟩
  rw [bilin_apply, inv_mulVec_cancel _ hS.isUnit_det, dotProduct_comm,
    hS.isSymm.bilin_comm, bilin_apply]

private theorem inv_eq_mul_transpose (hg : gᵀ * S * g = 1) : S⁻¹ = g * gᵀ :=
  inv_eq_right_inv (by rw [← Matrix.mul_assoc, mul_eq_one_comm, ← Matrix.mul_assoc, hg])

/-- PAPER. Convention 9.4, third item: `Tr(S⁻¹ b)` is the trace of the Gram matrix of `b` in an `S`-orthonormal basis,
the columns of `g`. -/
theorem trace_inv_mul (hg : gᵀ * S * g = 1) : (S⁻¹ * b).trace = (gᵀ * b * g).trace := by
  rw [inv_eq_mul_transpose hg, Matrix.mul_assoc, trace_mul_comm]

/-- PAPER. Convention 9.4, third item: the eigenvalues of `S⁻¹ b`, the largest of which is `‖S⁻¹ b‖`, are those of this
Gram matrix. -/
theorem spectrum_inv_mul (hg : gᵀ * S * g = 1) (hb : (gᵀ * b * g).IsHermitian) :
    spectrum ℝ (S⁻¹ * b) = Set.range hb.eigenvalues := by
  obtain ⟨u, rfl⟩ : IsUnit g := IsUnit.of_mul_eq_one_right _ hg
  rw [← hb.spectrum_real_eq_range_eigenvalues, ← spectrum.units_conjugate (a := _ * b * _) (u := u),
    inv_eq_mul_transpose hg]
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- PAPER. Convention 9.4, second and third items: `α S ≥ b` holds if and only if `α` bounds these eigenvalues. -/
theorem posSemidef_sub_iff (hg : gᵀ * S * g = 1) (hb : (gᵀ * b * g).IsHermitian) (α : ℝ) :
    (α • S - b).PosSemidef ↔ ∀ i, hb.eigenvalues i ≤ α := by
  have unit : IsUnit g := IsUnit.of_mul_eq_one_right _ hg
  have orthonormal : (α • S - b).PosSemidef ↔ (α • (1 : Matrix ι ι ℝ) - gᵀ * b * g).PosSemidef := by
    rw [← unit.posSemidef_star_left_conjugate_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hg]
  exact orthonormal.trans (hb.spectral.le_smul_iff α)

/-- PAPER. Convention 9.4, fourth item: `ρ_S = ρ_(1/ς)` if `S` is `ς²` times the inner product. -/
theorem gaussMass_sq_mul {F : Type} [NormedAddCommGroup F] (Z : Set F) (ς : ℝ) :
    gaussianSum (fun x : Z => ς ^ 2 * ‖(x : F)‖ ^ 2) = gaussianMass (1 / ς) Z := by
  simp [gaussianSum, gaussianMass, gaussianWeight, div_eq_mul_inv, mul_comm]

end Forms

/-! ## The text after Definition 9.5 -/

section Width

variable {I : SamplingInstance} {ς : ℝ}

/-- PAPER. Text after Definition 9.5: `Tr(S⁻¹ b) = D / ς²` for `S = ς² b`. -/
theorem trace_of_smul (hς : 0 < ς) (hb : I.bR.PosDef) (hS : I.SR = ς ^ 2 • I.bR) :
    (I.SR⁻¹ * I.bR).trace = I.D / ς ^ 2 := by
  rw [hS, Matrix.inv_smul_of_ne (by positivity), Matrix.smul_mul, Matrix.nonsing_inv_mul _ hb.isUnit_det,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, div_eq_inv_mul]

/-- PAPER. Text after Definition 9.5: the condition on the sampling instance is `ς ≥ 2 (D log(2/ε))^(1/2)`. -/
theorem valid_iff_of_smul (hς : 0 < ς) (hb : I.bR.PosDef) (hS : I.SR = ς ^ 2 • I.bR) :
    I.Valid ↔ 2 * √(I.D * log (2 / I.eps)) ≤ ς := by
  have hl : 0 < log (2 / I.eps) := log_pos (by
    rw [one_lt_div (by linarith [I.le_eps])]
    linarith [I.eps_le])
  have e : (I.D : ℝ) / ς ^ 2 ≤ 1 / (4 * log (2 / I.eps)) ↔ 2 * √(I.D * log (2 / I.eps)) ≤ ς := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← le_div_iff₀' (c := (2 : ℝ)) two_pos,
      sqrt_le_left (by positivity)]
    constructor <;> intro <;> linarith
  rw [← e, ← trace_of_smul hς hb hS]
  exact ⟨(·.trace_le), fun h => ⟨hb, hS ▸ hb.smul (by positivity), h⟩⟩

/-- PAPER. Text after Definition 9.5: the distribution is the discrete Gaussian of width `ς` on the dual lattice, whose
squared norm is `b⁻¹`. -/
theorem law_of_smul (hς : 0 < ς) (hS : I.SR = ς ^ 2 • I.bR) :
    I.law = gaussianLaw fun y : Fin I.D → ℤ => quad I.bR⁻¹ (fun i => y i - I.cR i) / ς ^ 2 := by
  simp only [SamplingInstance.law, dualLaw, formLaw, hS, Matrix.inv_smul_of_ne (pow_pos hς 2).ne', map_smul,
    Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]

end Width

/-! ## Lattices and module lattices -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {X Λ : Submodule ℤ F}
  {ζ : F ≃ₗᵢ[ℝ] F} {r n k : ℕ}

/-- PAPER. Section 12.2, first sentence: `nd_min X ≥ λ / ρ_λ(X)`. -/
theorem div_rhoSet_le_ndMin (h : IsDiscreteLattice X) (h0 : X ≠ ⊥) {l : ℝ} (hl : 0 < l) :
    .ofReal (l / gaussianMass l (X : Set F)) ≤ extendedMinNormalizedDet X := by
  have first : l / successiveNormalizedDet X 1 ≤ gaussianMass l (X : Set F) := by
    refine le_trans ?_ (prod_max_le_rhoSet h hl)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_Icc.2 ⟨le_rfl, Nat.pos_of_ne_zero (mt h.rk_eq_zero_iff.1 h0)⟩)]
    exact (le_max_right 1 _).trans
      (le_mul_of_one_le_right (by positivity) (Finset.one_le_prod₀ fun _ _ => le_max_left ..))
  have pos := ndj_pos X 1
  rw [← h.ndj_one h0]
  exact ENNReal.ofReal_le_ofReal ((div_le_comm₀ ((div_pos hl pos).trans_le first) pos).2 first)

/-- The canonical filtration of a semistable lattice is `0 ⊊ X`. -/
theorem filtration_of_semistable (h : Semistable X) :
    IsCanonical X (fun i => if i = 0 then ⊥ else X) 1 := by
  refine ⟨⟨rfl, rfl, fun i _ => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩
  · split_ifs
    exacts [(⊥ : Sat X).2, (⊤ : Sat X).2]
  · simpa [Nat.lt_one_iff.1 hi] using h.1.bot_lt
  · simpa [Nat.lt_one_iff.1 hi] using isDestabilizing_self_iff.2 h

/-- PAPER. Section 11.2, "Ideals", and the Overview: for `k = 1` the canonical filtration is `0 ⊊ Λ`. -/
theorem filtration_of_rank_one (h : IsModLat n 1 Λ ζ) : IsCanonical Λ (fun i => if i = 0 then ⊥ else Λ) 1 :=
  filtration_of_semistable h.semistable

/-- PAPER. After Theorem B: `nd₁ = nd` for `k = 1`. -/
theorem ndj_one_eq_nd (h : IsModLat n 1 Λ ζ) : successiveNormalizedDet Λ 1 = normalizedDet Λ :=
  h.semistable.ndj_eq h.isLat le_rfl (h.isLat.one_le_rk (h.ne_bot le_rfl))

/-- PAPER. Section 9.6, decoding radius, and the Overview: `λ₁/√(kn) ≤ nd_min ≤ λ₁ ≤ √(kn) nd_min`. -/
theorem ndMin_mem (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) :
    successiveMinimum Λ 1 / √(k * n) ≤ minNormalizedDet Λ ∧ minNormalizedDet Λ ≤
      successiveMinimum Λ 1 ∧ successiveMinimum Λ 1 ≤ √(k * n) * minNormalizedDet Λ := by
  have h1 := lam_one_le_sqrt_mul_ndj h.isLat (h.ne_bot hk)
  rw [h.rk_eq, Nat.cast_mul] at h1
  rw [h.isLat.minNormalizedDet_eq_ndj (h.ne_bot hk)]
  exact ⟨div_le_of_le_mul₀ (by positivity) (ndj_pos _ _).le (h1.trans_eq (mul_comm ..)),
    ndj_le_lam h.isLat le_rfl (h.rk_eq ▸ Nat.mul_pos hk h.pos), h1⟩

/-- PAPER. Section 9.6, decoding radius: `nd_min/γ < nd_min`. -/
theorem ndMin_div_lt (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) {γ : ℝ} (hγ : 1 < γ) :
    minNormalizedDet Λ / γ < minNormalizedDet Λ :=
  div_lt_self (h.isLat.minNormalizedDet_eq_ndj (h.ne_bot hk) ▸ ndj_pos _ _) hγ

/-- PAPER. Section 9.6, widths: those in Theorem B (d) exceed `(kn/2π)^(1/2) nd_max`. -/
theorem lt_width (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) {ε ς : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hς : minWidth ε (k * n) * determinantSmoothing Λ ≤ ς) :
    √(k * n / (2 * π)) * determinantSmoothing Λ < ς := by
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (h.isLat.etaDet_pos (h.ne_bot hk))) hς
  have : 0 < log (2 / ε) := log_pos (by rw [one_lt_div hε]; linarith)
  rw [minWidth, sqrt_div' _ (by positivity), Nat.cast_mul]
  gcongr
  exact lt_add_of_pos_right _ (by positivity)

/-- PAPER. Section 9.6, widths: `η_{1/2} ≤ 10 (log kn + 2) nd_max`, [RS24, (1)]. -/
theorem smoothing_le (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) :
    smoothingParameter (1 / 2) Λ ≤ 10 * (log (k * n) + 2) * determinantSmoothing Λ := by
  simpa only [h.rk_eq, Nat.cast_mul] using RS24.eta_le_mul_etaDet h.isLat (h.ne_bot hk)

private theorem gap (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) {d : ℝ} :
    (successiveMinimum Λ 1 ≤ d → successiveNormalizedDet Λ 1 ≤ d) ∧
      (√(k * n) * d < successiveMinimum Λ 1 → ¬successiveNormalizedDet Λ 1 ≤ d) :=
  have ⟨_, h₁, h₂⟩ := h.isLat.minNormalizedDet_eq_ndj (h.ne_bot hk) ▸ ndMin_mem h hk
  ⟨h₁.trans, fun h h' => (h.trans_le h₂).not_ge (by gcongr)⟩

section
variable (h : IsModLat n k Λ ζ) (hk : 1 ≤ k) {q : Given r} {b : Fin r → F} (hq : q.Realizes b Λ ζ)
include h hk hq

/-- Text after Theorem B: an algorithm for the canonical filtration solves GapSVP within the factor `√(k n)`. -/
theorem gapSVP_sure {d : ℝ} {D : ℚ} (hd : 0 < d) (hD : d ^ 2 = D) : (gapSVP n q D).Sure filtAns fun p =>
    (successiveMinimum Λ 1 ≤ d → p) ∧ (√(k * n) * d < successiveMinimum Λ 1 → ¬p) := by
  refine .bind (P := (· = filtrationOf q.G)) (fun _ answer => answer) ?_
  rintro _ rfl
  have h0 := h.ne_bot hk
  have hY := hq.toIsGram.map_filtrationOf
  obtain rfl := hq.lat_eq
  have hd1 := (isDestabilizing_term_one h.isLat h0).1
  have hl := h.isLat.len_pos h0
  have long : 1 < (filtrationOf q.G).length := by
    simpa [show _ = _ from (List.length_map ..).symm.trans (congrArg List.length hY), terms] using hl
  have e : latOf b ((filtrationOf q.G).getD 1 ⊥) = term h.isLat 1 :=
    (latOf_term hY (by simp [List.getElem?_eq_getElem long])).2
  have hb : latOf b ⊥ = ⊥ := Submodule.map_bot _
  have key : StepLe q.G 1 D ⊥ ((filtrationOf q.G).getD 1 ⊥) ↔ successiveNormalizedDet (latOf b ⊤) 1 ≤ d := by
    rw [hq.toIsGram.stepLe_iff (l := d) (hb ▸ (⊥ : Sat _).2) (fun e' => hd1.2.1 (e.symm.trans (by rw [← e', hb])))
      le_rfl hd hD, hb, along_bot, e, hd1.2.2, h.isLat.minNormalizedDet_eq_ndj h0]
  exact .step (by simpa only [decide_eq_true_eq, key] using gap h hk)

omit hk in
/-- Text after Theorem B: for `k = 1` GapSVP within the factor `√n` is decided by the test `det G ≤ (d²)^n`. -/
theorem gapSVP_one (rank : k = 1) {d : ℝ} {D : ℚ} (hd : 0 < d) (hD : d ^ 2 = D) :
    (q.G.det ≤ D ^ r ↔ normalizedDet Λ ≤ d) ∧ (successiveMinimum Λ 1 ≤ d → q.G.det ≤ D ^ r) ∧
      (√n * d < successiveMinimum Λ 1 → ¬q.G.det ≤ D ^ r) := by
  subst rank
  have hr : 1 ≤ r := (hq.valid h).rank_eq ▸ Nat.mul_pos one_pos h.pos
  have test : q.G.det ≤ D ^ r ↔ normalizedDet Λ ≤ d := by
    have compare := (hq.toIsGram.nd_lt_iff hr le_rfl hd hD).2.2
    rw [hq.lat_eq, pow_one] at compare
    rw [← not_lt, ← compare, not_lt]
  exact ⟨test, by simpa [test, ndj_one_eq_nd h] using gap h le_rfl (d := d)⟩

end

/-- One query is asked. -/
theorem gapSVP_cost (n : ℕ) (q : Given r) (D : ℚ) (p τ) :
    (gapSVP n q D).wp ((Laws.on filtAns).fn p) τ 0 ≤ p ⟨n, r, q⟩ :=
  wp_ask_le (S := filtSig) _ p τ ⟨n, r, q⟩

variable {Γ : Ctx} {r n k : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {D : Γ.ι → ℚ}

/-- The reduction of GapSVP to one query takes polynomial time. -/
theorem brisk_gapSVP (hn : PolyU Γ n) (hq : Poly Γ q) (hD : Poly Γ D) (hv : ∀ i, (q i).Valid (n i) (k i)) :
    Brisk Γ (fun _ => filtAns) fun i => gapSVP (n i) (q i) (D i) := by
  have hG := (Given.poly_G hq).weaken (α := fun i => List (Submodule ℤ (Fin (r i) → ℤ)))
    (P := fun i => (Alg.ask (S := filtSig) ⟨n i, r i, q i⟩).Out filtAns)
  have hb := Poly.zbot (.pi_zero hG.enum_of_matrix (.const (0 : ℤ)))
  exact ((Feas.askGiven hn.toPoly hq fun i => (hv i).posDef).bind (.step _ (by poly))).brisk
    ⟨_, .const 1, fun i => (gapSVP_cost (n i) (q i) (D i) 1 1).trans_eq (by simp)⟩

/-- Text after Theorem B: the test of `gapSVP_one` takes polynomial time. -/
theorem poly_gapSVP_one (hq : Poly Γ q) (hD : Poly Γ D) : Poly Γ fun i => (q i).G.det ≤ D i ^ r i := by
  poly

end QL.Text
