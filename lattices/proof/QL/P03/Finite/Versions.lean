/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Estimate.Estimators
public import QL.P03.Estimate.Sizes
public import QL.P03.Estimate.Numbers
public import QL.P03.Finite.Mean
public import QL.Algo.Draw.Coins
import QL.Data.Matrix.Det
import QL.Prob.Measure.Kernel
import QL.P03.Quotient.Gaussian
import QL.Algo.Lattice.Rat.Plane
import QL.Prob.Coupling.LiftsLaw

/-! # Paper 3, Appendix A: finite-precision versions of the estimators -/

public section

namespace QL.P03

open P02 Matrix MeasureTheory

variable {n p : ℕ}

attribute [fields] encEst

/-- An approximation of the square of a Rayleigh variable. -/
@[expose] noncomputable def rayleighSq (c : ℕ) : CoinMap ℚ := ((CoinMap.gauss c).pi 2).map fun x => x 0 ^ 2 + x 1 ^ 2

/-- The vectors `Dᵀ x'` and `Wᵀ x''`, for approximations of vectors with distribution `ν_1`. -/
@[expose] noncomputable def Rep.spread (B : Matrix (Fin n) (Fin n) ℚ) (ψ : Rep ℚ n) (c : ℕ) :
    CoinMap ((Fin ψ.k → ℚ) × (Fin ψ.k → ℚ)) :=
  (((CoinMap.gauss c).pi n).prod ((CoinMap.gauss c).pi ψ.W.length)).map fun x => ((ψ.D B)ᵀ *ᵥ x.1, ψ.Wmᵀ *ᵥ x.2)

theorem Rep.noise_eq (B : Matrix (Fin n) (Fin n) ℚ) (τ2 : ℚ) (ψ : Rep ℚ n) (c₁ c₂ : ℚ) (h hψ : ℕ) :
    ψ.noise B τ2 c₁ c₂ h hψ = (ψ.spread B (hNoise h hψ)).map fun x i =>
      rootMul (x.1 i) (c₁ * τ2) (h + 2) + rootMul (x.2 i) (c₂ * τ2) (h + 2) := rfl

/-- The random variables, block by block. -/
@[expose] noncomputable def Rep.draw (B : Matrix (Fin n) (Fin n) ℚ) (ψ : Rep ℚ n) (J c : ℕ) :
    CoinMap (Apx ψ.k J × (Fin (n - ψ.k) → ℚ)) :=
  ((((rayleighSq (c + 2)).prod (.unif c)).prod .bit).prod (((ψ.spread B (c + 2)).map fun x => x.1 + x.2).prod
    (((rayleighSq (c + 2)).prod .bit).prod (CoinMap.bit.prod ((CoinMap.unif c).map (indexOf J)))))).prod
      ((CoinMap.unif c).pi (n - ψ.k))

/-- The grid point and the signs for the answers `0` and `1`. -/
@[expose] noncomputable def Est.shot (e : Est n) (p : ℕ) (a : Apx e.ψ.k e.J × (Fin (n - e.ψ.k) → ℚ)) :
    Shot (Grid p n) :=
  e.place p (e.query (e.fine p + 2) a.1) a.2

theorem always_normals {S : Interface} {r c : ℕ} (ω : Fin r → Fin (5 * c) → Bool) :
    Alg.Always (normals c ω : Alg S _) fun i => Draw.contOf c (ω i) := by
  refine (Alg.Always.mapA fun i => Draw.always_contFrom (ω i)).bind ?_
  rw [dite_eq_left (by simp [Enumeration.card])]
  exact Alg.Always.pure.congr (funext fun i => by simp)

theorem Est.always_finiteText {S : Interface} (e : Est n) (p : ℕ) (ω) :
    Alg.Always (e.finiteText p ω : Alg S _) ((e.finite p).run ω) :=
  (always_normals _).bind ((always_normals _).bind ((always_normals _).bind ((always_normals _).bind
    (.step_bind (.step_bind .step)))))

theorem Est.computes (e : Est n) (p : ℕ) : Computes (e.finite p).run (e.finiteText p) := e.always_finiteText p

/-- The product of the signs other than `2χ - 1`, read off three bits of `ω` and the index. -/
@[expose] noncomputable def Est.parity (e : Est n) (p : ℕ) (ω : Fin (e.finite p).len → Bool) : Bool :=
  let ((((_, _), s₁), _, (_, s₂), s₃, y'), _) := (e.ψ.raw (e.fine p) (bitsFor (e.fine p + 2))).run ω
  e.kind.elim (fun _ => s₁ == s₂) fun _ => (indexOf e.J y').elim true fun j => (s₃ == s₁) == decide (0 < alpha e.J j)

theorem Est.signs_finite (e : Est n) (p : ℕ) (ω) : ((e.finite p).run ω).2 = (!e.parity p ω, e.parity p ω) := by
  have second (c a) : (e.query c a).2 = e.kind.elim (fun _ => a.s₁ == a.s₂) fun _ =>
      a.j.elim true fun j => (a.s₃ == a.s₁) == decide (0 < alpha e.J j) := by
    unfold query
    rcases e.kind with μ | ⟨g, t⟩
    · rfl
    · cases a.j <;> rfl
  exact congrArg (fun b => (!b, b)) (second ..)

theorem Rep.always_noiseText {S : Interface} {B τ2} {ψ : Rep ℚ n} {c₁ c₂ h hψ line} (ω) :
    Alg.Always (ψ.noiseText B τ2 c₁ c₂ h hψ line ω : Alg S _) ((ψ.noise B τ2 c₁ c₂ h hψ).run ω) :=
  (always_normals _).bind ((always_normals _).bind .step)

theorem Est.signed_ideal (e : Est n) (t : e.V) : (e.ideal t).Signed := by
  unfold ideal
  split
  exacts [signed_gradEst, signed_extraEst _]

private theorem invT_map (ψ : Rep ℚ n) : (ψ.invT.map (↑) : Matrix _ _ ℝ) = (ψ.U.map (↑))⁻¹ᵀ := by
  rw [Rep.invT, transpose_map, ← re_intCast (K := ℚ), Matrix.inv_map_ringHom]
  rfl

theorem isAcceptOn_accOf {B : Matrix (Fin n) (Fin n) ℚ} (hB : IsUnit B.det) (D : Grid p n → PMF Bool) :
    IsAcceptOn (latK B) (accOf B D) :=
  isAcceptOn_accFn (isUnit_det_re hB) fun y => ⟨(D y).real_nonneg _, (D y).real_le_one _⟩

/-- PAPER. P03 Section 11.1: by (Queries), drawing `z'` and running `𝒟` on the grid point is a query to `a_ψ` at `x`. -/
theorem Rep.bind_run {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} (hB : IsUnit B.det) (ψ : Rep ℚ n)
    (D : Grid p n → PMF Bool) (x : ψ.V B τ2) :
    (cube _).bind (fun z => (D (ψ.gridAt p x z)).toMeasure) = answerLaw (ψ.acc B τ2 (accOf B D)) x := by
  rw [← Rep.bind_query (isAcceptOn_accOf hB D).toIsAcceptanceFunction]
  simp only [← toMeasure_run, Rep.point, Rep.gridAt, invT_map]
  simp only [mulVec_mulVec, nonsing_inv_mul_cancel_left _ _ (isUnit_det_re hB)]

private theorem ex_bool (μ : PMF Bool) (v : Bool → ℝ) :
    μ.expectation v = v true * μ.real true + v false * (1 - μ.real true) := by
  rw [PMF.ex_bool, PMF.real_false]
  ring

private theorem signMean_valueLaw {G : Type} {len : ℕ} (a : G → PMF Bool) (F : (Fin len → Bool) → Shot G) :
    signMean (valueLaw a F) = ∫ ω, (a (F ω).1).expectation fun χ => sgnB ((F ω).sign χ) ∂CoinMap.bits len := by
  have sign (μ : PMF Bool) : signMean μ = μ.expectation (sgnB ·) := by
    simp [ex_bool, signMean, sgnB]
    ring
  rw [sign, valueLaw, PMF.HasEx.ex_bind, PMF.integral_eq_ex]
  simp only [PMF.ex_map_eq]

private theorem measurable_gridAt (ψ : Rep ℚ n) {G : Matrix (Fin ψ.k) (Fin ψ.k) ℝ} :
    Measurable fun x : Sp G × (Fin (n - ψ.k) → ℝ) => ψ.gridAt p x.1 x.2 :=
  measurable_roundP.comp <| (continuous_const.matrix_mulVec continuous_id).measurable.comp <|
    measurable_glue.comp (Sp.continuous_co.measurable.prodMap measurable_id)

private theorem ex_mem {μ : PMF Bool} {v : Bool → ℝ} (hv : ∀ χ, |v χ| = 1) :
    μ.expectation v ∈ Set.Icc (-1) (-1 + 2) := by
  simpa [abs_le, show (-1 + 2 : ℝ) = 1 by norm_num] using μ.abs_ex_le fun χ => (hv χ).le

section
variable {B : Matrix (Fin n) (Fin n) ℚ} {τ2 : ℚ} {J : ℕ} {ψ : Rep ℚ n} {E : Estimator (ψ.V B τ2) J}
  {D : Grid p n → PMF Bool}

variable (E D) in
/-- The expectation of the value of the estimator, given its variables and `z'`. -/
private noncomputable def valueAt (x : Draw (ψ.V B τ2) J × (Fin (n - ψ.k) → ℝ)) : ℝ :=
  (D (ψ.gridAt p (E.point x.1) x.2)).expectation (E.value x.1 ·)

private theorem measurable_accept (hE : E.Signed) : Measurable fun x : Draw (ψ.V B τ2) J × (Fin (n - ψ.k) → ℝ) =>
    (D (ψ.gridAt p (E.point x.1) x.2)).real true := by
  have grid := (measurable_gridAt (p := p) ψ).comp (hE.point.prodMap measurable_id)
  exact (measurable_of_finite fun y => (D y).real true).comp grid

private theorem measurable_valueAt (hE : E.Signed) : Measurable (valueAt E D) := by
  have value χ : Measurable fun x : Draw (ψ.V B τ2) J × (Fin (n - ψ.k) → ℝ) => (E.value x.1 χ : ℝ) :=
    (measurable_of_countable (Int.cast (R := ℝ))).comp ((hE.value χ).comp measurable_fst)
  unfold valueAt
  simp only [ex_bool]
  exact ((value true).mul (measurable_accept hE)).add ((value false).mul ((measurable_accept hE).const_sub 1))

private theorem mean_eq_integral (hB : IsUnit B.det) (hJ : 1 ≤ J) (hE : E.Signed) :
    E.mean (ψ.acc B τ2 (accOf B D)) = ∫ x, valueAt E D x ∂(drawLaw _ J).prod (cube _) := by
  have := isProbabilityMeasure_drawLaw (V := ψ.V B τ2) hJ
  rw [integral_prod _ (.of_mem_Icc _ _ (measurable_valueAt hE).aemeasurable (.of_forall fun x => ex_mem (hE.abs x.1)))]
  unfold Estimator.mean
  congr with d
  have grid := (measurable_gridAt (p := p) ψ).comp (measurable_prodMk_left (x := E.point d))
  have run : Measurable fun z => (D (ψ.gridAt p (E.point d) z)).toMeasure :=
    (measurable_of_finite fun y => (D y).toMeasure).comp grid
  have finite : IsFiniteMeasure ((cube _).bind fun z => (D (ψ.gridAt p (E.point d) z)).toMeasure) := by
    rw [ψ.bind_run hB]
    infer_instance
  rw [← ψ.bind_run hB, (Measure.integral_bind_eq run .of_finite).2]
  simp only [PMF.integral_eq_ex, valueAt]

/-- The values are signs. -/
theorem Estimator.Signed.abs_mean_le (hE : E.Signed) (hB : IsUnit B.det) (hJ : 1 ≤ J) (D : Grid p n → PMF Bool) :
    |E.mean (ψ.acc B τ2 (accOf B D))| ≤ 1 := by
  have := isProbabilityMeasure_drawLaw (V := ψ.V B τ2) hJ
  rw [mean_eq_integral hB hJ hE]
  have each (x) : ‖valueAt E D x‖ ≤ 1 := PMF.abs_ex_le _ fun χ => (hE.abs x.1 χ).le
  simpa using norm_integral_le_of_norm_le_const (μ := (drawLaw _ J).prod (cube _)) (.of_forall each)

/-- First step of the proof of Proposition 11.4: the expectations differ by at most twice the error probability. -/
theorem IsFinite.abs_sub_le {F : CoinMap (Shot (Grid p n))} {ε : ℝ} (h : IsFinite ψ p E F ε) (hε : 0 ≤ ε)
    (hB : IsUnit B.det) (hJ : 1 ≤ J) (hE : E.Signed) (D : Grid p n → PMF Bool) :
    |signMean (valueLaw D F.run) - E.mean (ψ.acc B τ2 (accOf B D))| ≤ 2 * ε := by
  have := isProbabilityMeasure_drawLaw (V := ψ.V B τ2) hJ
  rw [signMean_valueLaw, mean_eq_integral hB hJ hE]
  simpa using h.lifts.abs_integral_sub_le hε (e := 0) .of_discrete (measurable_valueAt hE) measurable_zero
    (integrable_zero ..) (fun _ => le_rfl) two_pos (.of_forall fun _ => ex_mem fun _ => abs_sgnB _)
    (.of_forall fun x => ex_mem (hE.abs x.1)) fun ω x hx => by simp [valueAt, hx.1, hx.2]

end

/-! ## Time -/

derive_poly rootMul sgnB

derive_poly unary hOne hFine given unary n, unary p, unary J, unary h, unary hψ

variable {Γ : Ctx} {n p c r : Γ.ι → ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)}

/-- `C_J` is computed once, from the table of the weights. -/
theorem poly_indexProb {J : Γ.ι → ℕ} (hJ : PolyU Γ J) (weights : Poly Γ fun i => alpha (J i)) :
    Poly Γ fun i => indexProb (J i) := by
  have general {α : ∀ i, Fin (J i) → ℚ} (hα : Poly Γ α) :
      Poly Γ fun i j => |α i j| / (((j : ℕ) + 1) * ∑ l, |α i l| / ((l : ℕ) + 1)) := by
    have total : Poly Γ fun i => ∑ l, |α i l| / ((l : ℕ) + 1) := by poly
    poly
  exact general weights

/-- The index is found from the table of the probabilities. -/
private theorem poly_indexOf {J : Γ.ι → ℕ} {y : Γ.ι → ℚ} (hJ : PolyU Γ J) (hy : Poly Γ y)
    (probs : Poly Γ fun i => indexProb (J i)) : Poly Γ fun i => indexOf (J i) (y i) := by
  have general {f : ∀ i, Fin (J i) → ℚ} (hf : Poly Γ f) :
      Poly Γ fun i => (List.finRange (J i)).find? fun j => y i < ∑ l ∈ Finset.Iic j, f i l := by poly
  exact general probs

/-- The query point of (Gradient): `⟪ξ, μ₀⟫` and `‖μ₀‖²` are computed once for all coordinates. -/
private theorem poly_gradient {k : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℚ} {x ξ μ : ∀ i, Fin (k i) → ℚ}
    {τ2 ϱ' : Γ.ι → ℚ} {s : Γ.ι → Bool} (hG : Poly Γ G) (hx : Poly Γ x) (hξ : Poly Γ ξ) (hμ : Poly Γ μ)
    (hτ : Poly Γ τ2) (hϱ : Poly Γ ϱ') (hs : Poly Γ s) (hc : PolyU Γ c) : Poly Γ fun i j =>
      x i j + rootMul (ξ i j - (G i).bilin (ξ i) (μ i) / quad (G i) (μ i) * μ i j) (τ2 i) (c i) +
        rootMul (sgnB (s i) * μ i j) (ϱ' i / quad (G i) (μ i)) (c i) := by
  have inner : Poly Γ fun i => (G i).bilin (ξ i) (μ i) := by poly
  have norm : Poly Γ fun i => quad (G i) (μ i) := by poly
  exact .lam hμ.enum_of_fun (by poly)

@[poly] theorem polyCoins_bitsFor (hc : PolyU Γ c) : PolyCoins Γ fun i => bitsFor (c i) := ⟨by poly [bitsFor], .var⟩

@[poly] theorem brisk_normals {ω : ∀ i, Fin (r i) → Fin (5 * c i) → Bool} (hc : PolyU Γ c) (hω : Poly Γ ω) :
    Brisk Γ ans fun i => normals (c i) (ω i) :=
  .tab hω.enum_of_fun (Draw.brisk_contFrom hc.weaken (by poly))

/-- The objects that do not depend on `ω`: `D`, `Γ⁻¹`, `U^(-T)`, the weights `α_j` and the probabilities of the
indices. -/
noncomputable abbrev Est.fixed {n : ℕ} (e : Est n) :=
  (e.ψ.D e.B, (e.ψ.gram e.B e.τ2)⁻¹, e.ψ.invT, alpha e.J, indexProb e.J)

variable {e : ∀ i, Est (n i)} {ω : ∀ i, Fin ((e i).finite (p i)).len → Bool} (he : Poly Γ e) (hp : PolyU Γ p)
  (hω : Poly Γ ω)
include he

/-- Each of them is computed once. -/
theorem Est.poly_fixed : Poly Γ fun i => (e i).fixed := by
  have dual : Poly Γ fun i => (e i).ψ.D (e i).B := by poly
  have weights : Poly Γ fun i => alpha (e i).J := by poly
  have gram : Poly Γ fun i => (e i).ψ.gram (e i).B (e i).τ2 := Rep.poly_gram_of (by poly) (by poly) (by poly) dual
  exact dual.mk ((Poly.matrix_inv gram).mk
    (Poly.mk (by poly) (weights.mk (poly_indexProb (by poly) weights))))

private theorem Est.poly_query {a : ∀ i, Apx (e i).ψ.k (e i).J} (hc : PolyU Γ c) (ha : Poly Γ a)
    (inverse : Poly Γ fun i => ((e i).ψ.gram (e i).B (e i).τ2)⁻¹) (weights : Poly Γ fun i => alpha (e i).J) :
    Poly Γ fun i => (e i).query (c i) (a i) := by
  have general {α : ∀ i, Fin (e i).J → ℚ} (hα : Poly Γ α) (table : ∀ i, alpha (e i).J = α i) :
      Poly Γ fun i => (e i).query (c i) (a i) := by
    unfold query
    simp only [table]
    poly [poly_gradient]
  exact general weights fun _ => rfl

include hp

private theorem polyCoins_raw :
    PolyCoins Γ fun i => (e i).ψ.raw ((e i).fine (p i)) (bitsFor ((e i).fine (p i) + 2)) := by
  poly [Rep.raw, Rep.pair]

/-- Lemma A.2: the length of `ω`. -/
theorem Est.polyU_len : PolyU Γ fun i => ((e i).finite (p i)).len := (polyCoins_raw he hp).len

include hω

/-- The bits are divided into blocks. -/
private theorem poly_blocks :
    Poly Γ fun i => ((e i).ψ.raw ((e i).fine (p i)) (bitsFor ((e i).fine (p i) + 2))).run (ω i) :=
  (polyCoins_raw he hp).run.feed (f := fun i => ((e i).ψ.raw ((e i).fine (p i)) (bitsFor ((e i).fine (p i) + 2))).run)
    .refl hω fun _ => trivial

private theorem Est.poly_parity {α : ∀ i, Fin (e i).J → ℚ} (weights : Poly Γ α) (table : ∀ i, alpha (e i).J = α i)
    (probs : Poly Γ fun i => indexProb (e i).J) : Poly Γ fun i => (e i).parity (p i) (ω i) := by
  have blocks := poly_blocks he hp hω
  unfold parity
  simp only [table]
  poly [poly_indexOf]

/-- The signs are computed without the samples. -/
theorem Est.poly_signs : Poly Γ fun i => (((e i).finite (p i)).run (ω i)).2 := by
  have parity : Poly Γ fun i => (e i).parity (p i) (ω i) := by
    have weights : Poly Γ fun i => alpha (e i).J := by poly
    exact poly_parity he hp hω weights (fun _ => rfl) (poly_indexProb (by poly) weights)
  exact (parity.share fun parity => parity.bool_not.mk parity).congr fun i => ((e i).signs_finite ..).symm

/-- The running time, if the objects that do not depend on `ω` are at hand. -/
theorem Est.brisk_finiteText_of (fixed : Poly Γ fun i => (e i).fixed) :
    Brisk Γ ans fun i => (e i).finiteText (p i) (ω i) := by
  have blocks := poly_blocks he hp hω
  have fine : PolyU Γ fun i => (e i).fine (p i) + 2 := by poly
  have dual := fixed.fst
  have inverse := fixed.snd.fst
  have basis := fixed.snd.snd.fst
  have weights := fixed.snd.snd.snd.fst
  have probs := fixed.snd.snd.snd.snd
  poly [finiteText, Rep.variables, place, poly_query, poly_indexOf]

/-- Lemma A.2: the running time. -/
theorem Est.brisk_finiteText : Brisk Γ ans fun i => (e i).finiteText (p i) (ω i) := by
  have fixed := poly_fixed he
  exact brisk_finiteText_of he hp hω fixed

end QL.P03
