/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Vectors
public import QLStatement.P01.Ideals
import QL.Algo.Field.Given.Place
import QL.Gauss.Form.Compare
import QL.Num.Logs.Basic
import QL.Lattice.Ideal.Gauss
import QL.NumberField.Real.Span

/-! # Gaussian sampling on ideals (Proposition 30.6) over the algorithms of Part 1 -/

public section

namespace QL.NumberFields

open Matrix Alg Sampler Module FractionalIdeal NumberField

section One

variable {K : Type} [Field K] [NumberField K] {C₂ : ℕ}

local notation "n" => finrank ℚ K
local notation "k" => conjugationCount K

/-- The form `b_θ` on `𝔪 = I^∨`, for the ideal `I` with the basis `b`. -/
noncomputable abbrev Aux.gram (x : Aux K) (b : Fin n → K) : Matrix (Fin n) (Fin n) ℤ := intGram x.1.2 (subDual b)

variable (C₂) in
/-- What the proof of Proposition 30.6 uses of the auxiliary data. -/
structure AuxOk [Based K] [Enumeration (Conjugation K)] (I : FractionalIdealOf K) (b : Fin n → K) (ε : ℚ) (x : Aux K) :
    Prop where
  dualForm : IsDualForm C₂ I b x.1.1 (x.gram b)
  short : IsShortDual (x.gram b) x.2.1 ((12 * n) ^ 2)
  near : NearOne (ε / (16 * k * n) : ℚ) (embV x.2.2)

/-- The call of `𝓘₁`. -/
@[expose] noncomputable def idealDraw [Based K] [Enumeration (Conjugation K)] (b : Fin n → K) (ε : ℚ) (u : K) (sSq : ℚ)
    (x : Aux K) :
    Draw :=
  ⟨n, 2 • x.gram b, innGram x.2.2 (subDual b), x.2.1, fun i => Algebra.trace ℚ K (u * subDual b i), sSq, ε⟩

theorem AuxOk.form [Based K] [Enumeration (Conjugation K)] {I b ε} {x : Aux K} (hx : AuxOk C₂ I b ε x) :
    Matrix.PosDef (x.gram b) :=
  hx.dualForm.form

section Gram

/-- The Gram matrix of `b_ω`. -/
private noncomputable abbrev gramK (ω : Conjugation K → RealAlgebra K) (d : Fin n → K) : Matrix (Fin n) (Fin n) ℝ :=
  gramOn (form ω) fun i => ι₀ (d i)

private theorem innGram_eq (ω : Conjugation K → K) (d : Fin n → K) : (innGram ω d).map (↑) = gramK (embV ω) d := by
  ext i j
  simp [innGram, (finrank_pos (R := ℚ) (M := K)).ne']

variable [GaloisOverReal K] {ω : Conjugation K → RealAlgebra K} {d : Fin (finrank ℚ K) → K} {η : ℝ}

private theorem quad_ind (a : Fin n → ℝ) :
    quad (gramK Conjugation.ind d) a = ‖∑ i, a i • (ι₀ (d i) : RealAlgebra K)‖ ^ 2 := by
  rw [quad_gramOn, form_ind_self]

private theorem NearOne.posDef (h : NearOne η ω) (hη : k * η < 1) (li : LinearIndependent ℚ d) : (gramK ω d).PosDef :=
  posDef_gramOn (fun _ _ => form_comm h.inV ..) (linearIndependent_emb.2 li) fun _ _ => h.pos hη

private theorem posDef_ind (li : LinearIndependent ℚ d) : (gramK Conjugation.ind d).PosDef :=
  isOmega_ind.posDef IsOmega.lt_one li

/-- `‖x‖²` is the squared norm of the linear form `y ↦ Tr(x y)`. -/
private theorem cnorm_sq_eq (li : LinearIndependent ℚ d) (x : K) :
    canonicalNorm x ^ 2 = quad (gramK Conjugation.ind d)⁻¹ fun i => (Algebra.trace ℚ K (x * d i) : ℝ) := by
  obtain ⟨a, ha⟩ := exists_eq_sum_real li (star (ι₀ x))
  have traces : (fun i => (Algebra.trace ℚ K (x * d i) : ℝ)) = gramK Conjugation.ind d *ᵥ a := by
    ext i
    rw [gramOn_mulVec, dualCoords_apply, trace_one.1, ha, inner_emb_star, mul_comm]
  have cancel : (gramK Conjugation.ind d)⁻¹ *ᵥ gramK Conjugation.ind d *ᵥ a = a := by
    rw [inv_mulVec_cancel _ (posDef_ind li).isUnit_det]
  calc canonicalNorm x ^ 2 = ‖star (ι₀ x : RealAlgebra K)‖ ^ 2 := by rw [norm_star, norm_emb]
    _ = quad (gramK Conjugation.ind d) a := by rw [quad_ind, ha]
    _ = quad (gramK Conjugation.ind d)⁻¹ (gramK Conjugation.ind d *ᵥ a) := by
        rw [quad_apply, quad_apply, cancel, dotProduct_comm]
    _ = _ := by rw [traces]

end Gram

/-! ## The discrete Gaussian on an ideal in coordinates -/

variable {I : FractionalIdealOf K} {b : Fin (finrank ℚ K) → K} {ε : ℚ}

private theorem IsIdealBasis.trace_mul_subDual (hb : IsIdealBasis I b) (z : Fin n → ℤ) (i) :
    Algebra.trace ℚ K ((∑ j, z j • b j) * NumberFields.subDual b i) = z i := by
  simpa [subDual_eq_dualFam, Int.cast_smul_eq_zsmul] using
    (coordsIn_apply ..).symm.trans (congrFun (coordsIn_sum hb.indep fun j => z j) i)

/-- The law of the trusted statement. -/
theorem pr_idealAt {s : ℝ} (hs : 0 < s) (u : K) (A : Set K) : (idealAt I √s (ι₀ u)).prob A = gaussProb I s u A := by
  have summable := (latEquiv I).summable_iff.2 (summable_rho (isLat_lat I) (Real.sqrt_pos.2 hs) (-ι₀ u))
  rw [idealAt, PMF.pr_map, pr_gaussianLaw (by simpa only [gaussianWeight, ← sub_eq_add_neg] using! summable)]
  simp only [← map_sub, norm_emb, Real.sq_sqrt hs.le]
  rfl

variable [GaloisOverReal K]

/-- `D_(I,s,u)` in the coordinates of the basis `b`. -/
private theorem idealAt_eq (hb : IsIdealBasis I b) {s : ℝ} (hs : 0 < s) (u : K) :
    idealAt I √s (ι₀ u) = (dualLaw (s • gramK Conjugation.ind (subDual b)) fun i =>
      (Algebra.trace ℚ K (u * subDual b i) : ℝ)).map fun z => ∑ j, z j • b j := by
  rw [idealAt_eq_spanAt hb (Real.sqrt_pos.2 hs), spanAt]
  refine congrArg (PMF.map _) (congrArg gaussianLaw (funext fun z => ?_))
  rw [← map_sub, norm_emb, Real.sq_sqrt hs.le, cnorm_sq_eq hb.subDual.indep, Matrix.inv_smul_of_ne hs.ne', map_smul,
    Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  simp only [sub_mul, map_sub, hb.trace_mul_subDual, Rat.cast_sub, Rat.cast_intCast]

/-- PAPER. Proposition 30.6, proof, Step 1: Lemma 29.8(b) applies to `η = ε / (16 k n)`. -/
theorem accuracy_le (K : Type) [Field K] [NumberField K] [GaloisOverReal K] {ε : ℚ} (h1 : ε ≤ 1 / 2) :
    (ε / (16 * conjugationCount K * finrank ℚ K) : ℚ) ≤ 1 / (8 * conjugationCount K) :=
  have hn : 1 ≤ finrank ℚ K := finrank_pos
  calc (ε / (16 * conjugationCount K * finrank ℚ K) : ℚ) ≤ 1 / (8 * conjugationCount K * 1) := by gcongr <;> num
    _ = 1 / (8 * conjugationCount K) := by rw [mul_one]

/-- PAPER. Proposition 30.6, proof, Step 3: `k η = ε / (16 n)`. -/
theorem mul_accuracy {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {ε : ℚ} :
    (conjugationCount K * (ε / (16 * conjugationCount K * finrank ℚ K) : ℚ) : ℝ) = ε / (16 * finrank ℚ K) := by
  push_cast
  field_simp

private theorem div_le_quarter {d : ℕ} (hd : 1 ≤ d) (h1 : ε ≤ 1 / 2) : (ε / (16 * d) : ℝ) ≤ 1 / 4 := by logs [hd, h1]

/-! ## Step 1: the auxiliary data -/

variable [Based K] [Enumeration (Conjugation K)]

section
variable (hb : IsIdealBasis I b) (hC : 1 ≤ C₂)
include hb hC

/-- Proof of 30.6, Step 1: every output of `𝓘₀`. -/
theorem idealAux_sure (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) : (idealAux C₂ b ε).Sure part1Ans (AuxOk C₂ I b ε) := by
  have := hb.basisIn.pos
  refine plain_approxText.sure_bind <| (dualPiece_abides hC hb.basisIn).sure.bind fun p ⟨_, gram, form, short⟩ =>
    sure_approxText.bind ?_
  rintro _ rfl
  rw [gram] at form short
  exact .step ⟨form, short, nearOne_approxOne (by positivity) (accuracy_le K h1)⟩

theorem idealAux_asks : (idealAux C₂ b ε).Asks part1Ans (Part1.Ok n) :=
  plain_approxText.asks_bind <| (dualPiece_abides hC hb.basisIn).asks.bind fun _ _ => plain_approxText.asks_bind .step

/-- The expected number of executions and rounds of loops. -/
theorem idealAux_events (dev : Deviation K C₂) :
    (idealAux C₂ b ε).wp (part1Laws.fn 1) 1 0 ≤ idealCount n k (scaledRounds (spanIdeal (subDual b))) := by
  simp only [idealAux, bind_eq, wp_bind, plain_approxText.wp, wp_step]
  exact (dualPiece_events hC hb.basisIn dev).trans (Nat.cast_le.2 (by unfold idealCount; gcongr; norm_num))

end

/-! ## Steps 2 and 3 -/

/-- Proof of 30.6, Step 2: `2 b_θ ≤ (8/3) T b_ω ≤ 3 T ⟨·,·⟩`. -/
private theorem IsDualForm.two_mul_quad_le {T : ℚ} {G : Matrix (Fin n) (Fin n) ℤ} (h : IsDualForm C₂ I b T G) (a) :
    2 * quad (realM G) a ≤ 3 * T * quad (gramK Conjugation.ind (subDual b)) a := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have le := Matrix.PosSemidef.quad_nonneg (posSemidef_cast h.le) a
  rw [innGram_eq, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, quad_gramOn, sub_nonneg] at le
  push_cast at le
  rw [div_self hn] at le
  set y : RealAlgebra K := ∑ i, a i • ι₀ (subDual b i)
  calc 2 * quad (realM G) a ≤ 8 / 3 * T * NumberFields.form (embV (omega K)) y y := by linarith
    _ ≤ 8 / 3 * T * (9 / 8 * ‖y‖ ^ 2) := by grw [(isOmega_omega.bounds y).2]
    _ = 3 * T * quad (gramK Conjugation.ind (subDual b)) a := by rw [quad_ind]; ring

variable {x : Aux K}

/-- PAPER. Proof of Proposition 30.6, Step 1, in the coordinates of Steps 2 and 3. `Tr(ι̃(y) x) = b_ω̃(y, x)`, so that
the center `ι̃⁻¹(u)` is given by the numbers `Tr(u e_i)`. The integers `Y_i` represent a `y` with `z = ι̃(y)`, and
`Q(z) = b_ω̃(y, y)` is the squared norm for `b_ω̃` of the linear form with the values `Y_i = Tr(z e_i)`. -/
theorem iota_near {K : Type} [Field K] [NumberField K] [GaloisOverReal K] {I : FractionalIdealOf K}
    {b : Fin (finrank ℚ K) → K} (hb : IsIdealBasis I b) {ω : Conjugation K → K}
    (near : ∀ c : Conjugation K, c.1 (ω c) = ω c ∧ ∀ σ : K →+* ℂ, ‖σ (ω c) - c.set.indicator 1 σ‖ ≤
      1 / (8 * conjugationCount K)) :
    let ι (y : K) : K := ∑ c, ω c * c.1 y
    (∀ y x, Algebra.trace ℚ K (ι y * x) = traceForm ω y x) ∧
    ∀ Y : Fin (finrank ℚ K) → ℤ, ∃ y, (∀ i, traceForm ω y (subDual b i) = Y i) ∧ ι y = ∑ j, Y j • b j ∧
      traceForm ω y y = quad (innGram ω (subDual b))⁻¹ (ratV Y) := by
  intro ι
  have isOmega : IsOmega (embV ω) := ⟨inV_embV.2 fun c => c.mem_fix.2 (near c).1, fun c σ => by
    simpa only [embV, RealAlgebra.ev_emb, Conjugation.ev_ind] using (near c).2 σ⟩
  have trace (y x) : Algebra.trace ℚ K (ι y * x) = traceForm ω y x := by
    rw [traceForm_comm isOmega.inV]
    simp only [ι, traceForm, Finset.sum_mul, map_sum, mul_right_comm]
  refine ⟨trace, fun Y => ?_⟩
  obtain ⟨y, products, iota, inner, -⟩ := hb.basisIn.exists_iotaF isOmega (y := ∑ j, Y j • b j) rfl
  have hn : (finrank ℚ K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [div_self hn, one_mul, Algebra.algebraMap_self_apply] at products iota inner
  refine ⟨y, products, sub_eq_zero.1 ((traceForm_nondegenerate ℚ K).1 _ fun x => ?_), inner⟩
  rw [Algebra.traceForm_apply, sub_mul, map_sub, trace, iota, sub_self]

/-- Lemma 29.8(a) for `ω̃`. -/
private theorem AuxOk.quad_bounds (hx : AuxOk C₂ I b ε x) (d : Fin n → K) (a : Fin n → ℝ) :
    (1 - ε / (16 * n)) * quad (gramK Conjugation.ind d) a ≤ quad (gramK (embV x.2.2) d) a ∧
      quad (gramK (embV x.2.2) d) a ≤ (1 + ε / (16 * n)) * quad (gramK Conjugation.ind d) a := by
  rw [quad_ind, quad_gramOn, ← mul_accuracy]
  exact hx.near.bounds _

private theorem AuxOk.posDef (hx : AuxOk C₂ I b ε x) (hb : IsIdealBasis I b) (h1 : ε ≤ 1 / 2) :
    (gramK (embV x.2.2) (subDual b)).PosDef := by
  refine hx.near.posDef ?_ hb.subDual.indep
  rw [mul_accuracy]
  exact (div_le_quarter finrank_pos h1).trans_lt (by norm_num)

/-- Proof of 30.6, Step 2: `T ≤ C n Z rd_K² Nm(I)^(2/n)` with `C = 2¹⁶ C₂²`, by (30.2), (30.1) and (29.1). -/
private theorem IsDualForm.scale_le {T : ℚ} {G : Matrix (Fin n) (Fin n) ℤ} (h : IsDualForm C₂ I b T G) (hC : 1 ≤ C₂) :
    T ≤ 2 ^ 16 * C₂ ^ 2 * n * conjugationTerm K * rootDiscr K ^ 2 * (absNorm I : ℝ) ^ (2 / n : ℝ) := by
  have hN : (0 : ℝ) ≤ absNorm I := mod_cast absNorm_nonneg I
  grw [h.scale, (bigA_bounds hC).le]
  exact le_of_eq (by ring)

/-- Proof of 30.6, Step 2: condition (7.1) for an inner product `H` with `3 ⟨·,·⟩ ≤ 4 H`, from
`2 b_θ ≤ (8/3) T b_ω ≤ 3 T ⟨·,·⟩ ≤ 4 T H`. -/
private theorem AuxOk.width (hx : AuxOk C₂ I b ε x) (hC : 1 ≤ C₂) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) {sSq : ℚ}
    (hs : WideEnough (idealC C₂) I ε sSq) {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef)
    (h : ∀ a, 3 * quad (gramK Conjugation.ind (subDual b)) a ≤ 4 * quad H a) :
    0 < sSq ∧ Width (realM (2 • x.gram b)) H √sSq (2 * Real.log (8 / ε)) := by
  have form := hx.dualForm
  set T := x.1.1
  have hn : 1 ≤ n := finrank_pos
  have hL : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (one_le_one_div (by num) (by num))
  have wide : 16 * T * (n + Real.log (1 / ε)) ≤ sSq := by
    grw [form.scale_le hC]
    exact le_of_eq_of_le (by push_cast [idealC]; ring) hs
  have chain (a) : 2 * quad (realM (x.gram b)) a ≤ 4 * T * quad H a :=
    calc 2 * quad (realM (x.gram b)) a ≤ 3 * T * quad (gramK Conjugation.ind (subDual b)) a := form.two_mul_quad_le a
      _ = T * (3 * quad (gramK Conjugation.ind (subDual b)) a) := by ring
      _ ≤ T * (4 * quad H a) := by grw [h a]
      _ = 4 * T * quad H a := by ring
  have le : ((2 * T : ℝ) • H - realM (x.gram b)).PosSemidef := by
    have symm : (realM (x.gram b)).IsSymm := (posDef_realM form.form).isSymm
    refine posSemidef_iff_quad.2 ⟨(hH.isSymm.smul _).sub symm, fun a => ?_⟩
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith [chain a]
  have pos : (0 : ℝ) < sSq := lt_of_lt_of_le (by positivity) wide
  have log_nonneg : 0 ≤ Real.log (8 / ε) := by logs [h0, h1]
  have trace : 2 * (2 * T : ℝ) * n ≤ 4 * n * T := le_of_eq (by ring)
  have norm : 2 * (2 * T : ℝ) ≤ 4 * T := le_of_eq (by ring)
  refine ⟨mod_cast pos, width_two_smul hH (by positivity) le trace norm ?_⟩
  rw [← Real.sqrt_mul (by positivity)]
  refine (sqrt_add_sqrt_le (by positivity) (by positivity)).trans (Real.sqrt_le_sqrt ?_)
  calc _ = T * (8 * (n + 4 * Real.log (8 / ε))) := by ring
    _ ≤ T * (96 * (n + Real.log (1 / ε))) := by gcongr T * ?_; logs [h0, h1]
    _ = 2 * 3 * (16 * T * (n + Real.log (1 / ε))) := by ring
    _ ≤ 2 * Real.pi * sSq := by gcongr; exact Real.pi_gt_three.le

variable (hb : IsIdealBasis I b) (hC : 1 ≤ C₂) (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) (hx : AuxOk C₂ I b ε x) {sSq : ℚ}
  (hs : WideEnough (idealC C₂) I ε sSq)
include hb hC h0 h1 hx hs

/-- Proof of 30.6, Step 2: condition (7.1) holds for `b_ω̃`. -/
theorem idealDraw_ok (u : K) : Part1.Ok n (Part1.draw (idealDraw b ε u sSq x)) := by
  have hH : (gramK (embV x.2.2) (subDual b)).PosDef := hx.posDef hb h1
  have compare (a) : 3 * quad (gramK Conjugation.ind (subDual b)) a ≤ 4 * quad (gramK (embV x.2.2) (subDual b)) a := by
    have nonneg : 0 ≤ quad (gramK Conjugation.ind (subDual b)) a := (sq_nonneg _).trans_eq (quad_ind a).symm
    calc 3 * quad (gramK Conjugation.ind (subDual b)) a =
      4 * ((1 - 1 / 4) * quad (gramK Conjugation.ind (subDual b)) a) := by ring
      _ ≤ 4 * ((1 - ε / (16 * n)) * quad (gramK Conjugation.ind (subDual b)) a) := by
        grw [div_le_quarter finrank_pos h1]
      _ ≤ 4 * quad (gramK (embV x.2.2) (subDual b)) a := by grw [(hx.quad_bounds _ a).1]
  obtain ⟨pos, width⟩ := hx.width hC h0 h1 hs hH compare
  rw [← innGram_eq] at hH width
  exact ⟨⟨finrank_pos, isForm_two_smul hx.form, Matrix.posDef_map_ratCast_iff.1 hH,
    isShortDual_two_smul hx.form hx.short, pos,
    h0, h1, width⟩, le_rfl, _, rfl⟩

/-- Proof of 30.6, Step 2: `δ = ρ_(1/s)(𝔪 ∖ 0) ≤ ε²/32 ≤ ε/64`. -/
private theorem mass_le : 0 < sSq ∧ formMass ((sSq : ℝ) • gramK Conjugation.ind (subDual b)) 0 - 1 ≤ ε / 64 := by
  have hP : (gramK Conjugation.ind (subDual b)).PosDef := posDef_ind hb.subDual.indep
  obtain ⟨pos, width⟩ := hx.width hC h0 h1 hs hP fun a => by linarith [Matrix.PosSemidef.quad_nonneg hP.posSemidef a]
  have hε : (0 : ℝ) < ε := mod_cast h0
  refine ⟨pos, ?_⟩
  calc formMass ((sSq : ℝ) • gramK Conjugation.ind (subDual b)) 0 - 1 ≤ 2 / (8 / ε) ^ 2 :=
        mass_le_of_width hx.form hP (by num) (by rw [le_div_iff₀ hε]; num) width
    _ = ε ^ 2 / 32 := by field
    _ ≤ ε / 64 := by logs [h1]

/-- Proof of 30.6, Step 3: the law `∝ exp(-π Q(z - u)/s²)` on `I`, in coordinates (`iota_near`), is within `ε` of
`D_(I,s,u)`. -/
theorem tv_idealDraw (u : K) :
    ((idealDraw b ε u sSq x).law.map fun z => ∑ j, z j • b j).totalVariation (idealAt I √sSq (ι₀ u)) ≤ ε := by
  obtain ⟨pos, mass⟩ := mass_le hb hC h0 h1 hx hs
  replace pos : (0 : ℝ) < sSq := mod_cast pos
  have law : (idealDraw b ε u sSq x).law = dualLaw ((sSq : ℝ) • gramK (embV x.2.2) (subDual b)) fun i =>
      (Algebra.trace ℚ K (u * subDual b i) : ℝ) := by
    rw [← innGram_eq x.2.2]
    exact congrArg (dualLaw · _) (Matrix.map_smul_ringHom (Rat.castHom ℝ) ..)
  have rank : 1 ≤ Fintype.card (Fin n) := finrank_pos.trans_eq (Fintype.card_fin _).symm
  rw [law, idealAt_eq hb pos, PMF.tv_comm]
  refine (PMF.tv_map_le ..).trans (tv_dualLaw_le ((posDef_ind hb.subDual.indep).smul pos) ((hx.posDef hb h1).smul pos)
    rank (by num) (by num) (fun a => ?_) (fun a => ?_) mass _)
  all_goals rw [map_smul, map_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm,
    Fintype.card_fin]
  · grw [(hx.quad_bounds _ a).1]
  · grw [(hx.quad_bounds _ a).2]

/-- Proposition 30.6(b), the law of the output: for every output `x` of `𝓘₀` and every law `μ` that the answer of the
circuit may have. -/
theorem tv_sample (u : K) {μ} (hμ : μ ∈ drawLaws (idealDraw b ε u sSq x)) :
    (μ.map fun z => ∑ j, z j • b j).totalVariation (idealAt I √sSq (ι₀ u)) ≤ 2 * ε := by
  have circuit : μ.totalVariation (idealDraw b ε u sSq x).law ≤ ε := hμ (idealDraw_ok hb hC h0 h1 hx hs u).1
  refine (PMF.tv_triangle _ ((idealDraw b ε u sSq x).law.map fun z => ∑ j, z j • b j) _).trans ?_
  grw [PMF.tv_map_le, circuit, tv_idealDraw hb hC h0 h1 hx hs u, two_mul]

end One

/-! ## The time -/

/-- The steps of `𝓘₀` between the calls. -/
theorem feas_idealAux {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Based (K i)]
    [∀ i, Enumeration (Conjugation (K i))] {b : ∀ i, Fin (finrank ℚ (K i)) → K i} {ε : Γ.ι → ℚ}
    (h1 : Poly Γ fun i => (1 : K i)) (hb : Poly Γ b) (hε : Poly Γ ε) [∀ i, GaloisOverReal (K i)] {C₂ c : ℕ}
    (hC : 1 ≤ C₂) (hk : PolyEnum Γ fun i => Conjugation (K i)) (hn : PBd Γ fun i => finrank ℚ (K i))
    (ok : ∀ i, IsSubBasis (b i)) :
    Feas Γ (fun _ => part1Bits c) fun i => idealAux C₂ (b i) (ε i) :=
  feas_after_omega h1 hk fun le hω =>
    (feas_dualPiece hC (hk.le le) (h1.le le) (hn.le le) (hb.le le) (fun _ => ok _) hω).bind
      ((feas_approxText (h1.le le).weaken (hk.le le).weaken (by have := hε.le le; have := h1.le le; poly)).bind
        (.step _ (by poly)))

end QL.NumberFields
