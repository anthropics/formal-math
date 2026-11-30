/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Algebra.Group.Residues
import QL.P04.Prelim.Lattice
import QL.P04.Prelim.Wishart
public import QL.P04.Hybrid.Distinguisher
import Mathlib.MeasureTheory.Function.Floor
import QL.Prob.Measure.Kernel
import QL.P04.Hybrid.Haar
import QL.Gauss.Family.Tilted
import QL.Lattice.Gauss.Law.Image
public import QLStatement.P04.Lemmas.Stored
public import QL.P04.Prelim.Basic
import QL.Prob.Measure.Bounded
public import QL.Prob.Distance.NearConst
import QL.Prob.Measure.Interval
import QL.LinAlg.Matrix.Inverse

/-! # Paper 4, Sections 3.1 and 3.4: restriction to a sublattice, and averages over Wishart matrices -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MatrixOrder ENNReal

/-! ## Lemma 3.4

The basis vectors `ι` are kept, the basis vectors `κ` are left out; `x = ϖ y` and `y''` are the coordinates of `y`. In
these coordinates `K''` is `ℤ^κ`, of full rank in `V''`, and the fibers of `ϖ` are its cosets; without coordinates, the
rank and the dual of `K''` are given by `dual_inf_orthogonal`. -/

section
variable {k n q : ℕ} [NeZero q] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Fam n (ι ⊕ κ)} {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} {S : Matrix κ κ ℝ} {ε : ℝ}

/-- The distribution of `y''`, given `ϖ y`, for the Haar measure `η` and the center `c`. -/
private noncomputable abbrev fiberLaw (η : Measure (κ → ℝ)) (S : Matrix κ κ ℝ) (c : κ → ℝ) : Measure (κ → ℝ) :=
  η.tilted fun y => -π * quad S⁻¹ (y - c)

/-- The two steps of the proof: the Gaussian mass of the fibers of `ϖ` is nearly constant (`mass`), and, given `ϖ y`,
the sample has nearly the distribution of the second hybrid (`given`). -/
private theorem close_of_fibers (hF : F.Valid k) (hΩ : Ω.PosDef) (hε : 0 ≤ ε) {η : Measure (κ → ℝ)}
    (hη : haar {a | F.lev (.inr a) = k} = η)
    (mass : Proportional (nearRatio ε) (fun c => ∫⁻ y, .ofReal (rhoM (sch Sum.inr Ω) (y - c)) ∂η) fun _ => 1)
    (given : ∀ x c, ((fiberLaw η (sch Sum.inr Ω) c).bind fun y => F.given k q (Sum.elim x y)).totalVariation
      ((F.comap Sum.inl).given k q x) ≤ 2 * ε) :
    (hybrid k q F Ω).totalVariation (hybrid k q (F.comap Sum.inl) (Ω.submatrix Sum.inl Sum.inl)) ≤ 4 * ε := by
  subst hη
  rw [sch_inr hΩ] at mass given
  let s : Set (ι ⊕ κ) := {a | F.lev a = k}
  let center (x : ι → ℝ) := (regr Ω)ᵀ *ᵥ x
  let g (x : ι → ℝ) (y : κ → ℝ) := -π * quad (schurComplement Ω)⁻¹ (y - center x)
  let joint := ((haar (Sum.inl ⁻¹' s)).prod (haar (Sum.inr ⁻¹' s))).tilted fun p => -π * quad Ω⁻¹ (Sum.elim p.1 p.2)
  have join := measurePreserving_elim s
  have law : dgauss s Ω = joint.map fun p => Sum.elim p.1 p.2 := by
    rw [map_tilted_comp _ join.measurable (measurable_exponent_right Ω), join.map_eq, dgauss]
  have : IsProbabilityMeasure joint :=
    (Measure.isProbabilityMeasure_map_iff join.measurable.aemeasurable).1 (law ▸ isProb_dgauss s hΩ)
  have exponent : Measurable g.uncurry :=
    (measurable_exponent_right _).fun_comp (measurable_snd.sub (measurable_mulVec measurable_const measurable_fst))
  have int (x) : Integrable (fun y => exp (g x y)) (haar (Sum.inr ⁻¹' s)) :=
    have ⟨_, _, finite, mem⟩ := mass
    (lintegral_ofReal_ne_top_iff_integrable exponent.of_uncurry_left.exp.aestronglyMeasurable
      (.of_forall fun _ => (exp_pos _).le)).1 (ne_top_of_le_ne_top (by simpa) (mem (center x)).2)
  obtain ⟨first, _, weight, steps⟩ := exists_tilted_eq_bind (haar (Sum.inl ⁻¹' s)) _
    (measurable_exponent_right Ω.toBlocks₁₁) exponent int (T := joint)
    (by simp only [joint, quad_inv_elim hΩ, mul_add, g, center])
  have := isProb_dgauss (Sum.inl ⁻¹' s) (posDef_blocks hΩ).1
  let ρ (x : ι → ℝ) : ℝ≥0∞ := .ofReal (rhoM Ω.toBlocks₁₁ x)
  have fiber_mass : Proportional (nearRatio ε)
      (fun x => ρ x * ∫⁻ y, .ofReal (exp (g x y)) ∂haar (Sum.inr ⁻¹' s)) ρ := by
    simpa only [mul_one] using! (mass.comp center).mul_left ρ
  have marginal : Proportional (nearRatio ε) first (dgauss (Sum.inl ⁻¹' s) Ω.toBlocks₁₁) :=
    (weight.one_trans (fiber_mass.withDensity _)).trans_one (Proportional.of_eq_smul (dgauss_eq ..)).symm
  have near : first.totalVariation (dgauss (Sum.inl ⁻¹' s) Ω.toBlocks₁₁) ≤ 2 * ε :=
    marginal.measure_tv_le.trans (sub_le_comm.1 (one_sub_le_nearRatio hε))
  have fiber (x) := isProbabilityMeasure_tilted (int x)
  have kernel := measurable_tilted (haar (Sum.inr ⁻¹' s)) exponent
  have := hF.isProb_given (q := q)
  have := (hF.comap Sum.inl_injective).isProb_given (q := q)
  have sample : Measurable fun p : (ι → ℝ) × (κ → ℝ) => F.given k q (Sum.elim p.1 p.2) :=
    Fam.measurable_given.comp join.measurable
  have := fun x => Measure.isProbabilityMeasure_bind_of_measurable (μ := (haar (Sum.inr ⁻¹' s)).tilted (g x))
    (sample.fun_comp (measurable_prodMk_left (x := x)))
  rw [hybrid_eq, law, Measure.bind_map _ join.measurable Fam.measurable_given, steps,
    Measure.bind_bind (Measure.measurable_map₂ kernel (f := Prod.mk) measurable_id).aemeasurable sample.aemeasurable]
  simp only [Measure.bind_map _ measurable_prodMk_left sample]
  have second := Measure.measurable_bind₂ kernel (L := fun x y => F.given k q (Sum.elim x y)) sample
  exact (Measure.tv_bind_bind_le_add second Fam.measurable_given near fun x => given x _).trans_eq (by ring)

/-- The class of `y''` modulo `q K''` is within statistical distance `2 ε` of the uniform distribution. -/
private theorem class_int (hS : S.PosDef) (hε : 0 ≤ ε) (h : formMass (((q : ℝ) ^ 2)⁻¹ • S) 0 - 1 ≤ ε) (c : κ → ℝ) :
    ((dualLaw S c).map fun z a => (z a : ZMod q)).totalVariation (PMF.uniformOfFintype _) ≤ 2 * ε := by
  have hq : (((q : ℝ) ^ 2)⁻¹ • S).PosDef := hS.smul (by positivity)
  have rescale (r : κ → ZMod q) (w : κ → ℤ) : quad S⁻¹ (fun a => divMod κ q (r, w) a - c a) =
      quad (((q : ℝ) ^ 2)⁻¹ • S)⁻¹ fun a => w a - (c a - (r a).val) / q := by
    rw [Matrix.inv_smul_of_ne (by positivity), inv_inv, map_smul, Pi.smul_apply, smul_eq_mul, ← quad_smul_vec]
    refine congrArg (quad S⁻¹) (funext fun a => ?_)
    simp [divMod, -ZMod.natCast_val, field]
    ring
  let mass (r : κ → ZMod q) : ℝ≥0∞ := .ofReal (formMass (((q : ℝ) ^ 2)⁻¹ • S)⁻¹ fun a => (c a - (r a).val) / q)
  have weights : Proportional 1 ((dualLaw S c).map fun z a => (z a : ZMod q)) mass := by
    refine ((proportional_gaussianLaw (gaussSummable_form hS.inv c)).comp (divMod κ q)).tsum.congr (fun r => ?_)
      fun r => ?_
    · rw [PMF.map_apply, ← (divMod κ q).tsum_eq, ENNReal.tsum_prod',
        tsum_eq_single r fun r' ne => by simp [divMod, ne.symm]]
      simp [divMod, dualLaw, formLaw]
    · simp only [rescale]
      exact ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (gaussSummable_form hq.inv _)
  have masses : Proportional (nearRatio ε) mass fun _ => 1 := ((nearConst_formMass hq h).comp _).proportional
  exact ((weights.one_trans masses).trans_one (Proportional.uniform _).symm).tv_le_two_mul hε

omit [DecidableEq ι] [DecidableEq κ] in
/-- If the values on the basis vectors that are left out are uniformly distributed, so is the block among the
homomorphisms with the given restriction to `Λ'`. -/
private theorem bind_fiber (hF : F.Valid k) (hk : ∀ a, F.lev (.inr a) < k) (t : ι → ZMod q) :
    ((uniformOn Set.univ).bind fun r => uniformOn (F.fiber k q (Sum.elim t r))) =
      uniformOn ((F.comap Sum.inl).fiber k q t) := by
  obtain ⟨w, hw⟩ := hF.exists_dual q
  let shift (r : κ → ZMod q) (a : Fin k × Fin n → ZMod q) := a + Sum.elim 0 r ᵥ* F.res k w
  have each (r) : Set.BijOn (shift r) (F.fiber k q (Sum.elim t 0)) (F.fiber k q (Sum.elim t r)) := by
    simpa [← Sum.elim_add_add] using Fam.bijOn_add_fiber (hw (Sum.elim 0 r)) (Sum.elim t 0)
  have all : Set.BijOn (fun p => shift p.1 p.2) (Set.univ ×ˢ F.fiber k q (Sum.elim t 0))
      ((F.comap Sum.inl).fiber k q t) := by
    have values {r a} (ha : a ∈ F.fiber k q (Sum.elim t 0)) : (fun b => (F.values k q *ᵥ shift r a) (.inr b)) = r :=
      funext fun b => (each r).mapsTo ha (.inr b) (hk b)
    refine ⟨fun p hp b hb => (each p.1).mapsTo hp.2 (.inl b) hb, fun p hp p' hp' (same : shift _ _ = shift _ _) => ?_,
      fun a ha => ?_⟩
    · have same_values : p.1 = p'.1 := by rw [← values (r := p.1) hp.2, ← values (r := p'.1) hp'.2, same]
      exact Prod.ext same_values ((each p.1).injOn hp.2 hp'.2 (by rwa [← same_values] at same))
    · have mem : a ∈ F.fiber k q (Sum.elim t fun b => (F.values k q *ᵥ a) (.inr b)) := by
        rintro (b | b) hb
        exacts [ha b hb, rfl]
      obtain ⟨a', ha', image⟩ := (each _).surjOn mem
      exact ⟨(_, a'), ⟨trivial, ha'⟩, image⟩
  simp only [← uniformOn_map_bijOn all, ← uniformOn_prod, Measure.map_prod_eq_bind _ _ .of_discrete,
    uniformOn_map_bijOn (each _)]

/-- The case `j < k`. -/
private theorem forget_lt (hF : F.Valid k) (hΩ : Ω.PosDef) (hk : ∀ a, F.lev (.inr a) < k) (hε : 0 ≤ ε)
    (h : formMass (((q : ℝ) ^ 2)⁻¹ • sch Sum.inr Ω) 0 - 1 ≤ ε) :
    (hybrid k q F Ω).totalVariation (hybrid k q (F.comap Sum.inl) (Ω.submatrix Sum.inl Sum.inl)) ≤ 4 * ε := by
  have hS := posDef_sch Sum.inr_injective hΩ
  have hq : (1 : ℝ) ≤ q := Nat.one_le_cast.2 (NeZero.pos q)
  have smooth : formMass (sch Sum.inr Ω) 0 - 1 ≤ ε := by
    refine (sub_le_sub_right (formMass_anti (hS.smul (by positivity)) (fun x => quad_mono ?_ x) 0) _).trans h
    simpa using smul_le_smul_of_nonneg_right (inv_le_one_of_one_le₀ (one_le_pow₀ (n := 2) hq)) hS.posSemidef.nonneg
  refine close_of_fibers hF hΩ hε (η := haar ∅) (congrArg _ (Set.eq_empty_of_forall_notMem fun a => (hk a).ne))
    ((nearConst_formMass hS smooth).proportional.congr (fun c => ?_) fun _ => rfl) fun x c => ?_
  · rw [lintegral_haar_empty ((measurable_rho _).fun_comp (measurable_sub_const c))]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (gaussSummable_form hS.inv c)).symm
  let t (b : ι) : ZMod q := (round (x b) : ℤ)
  let sample (r : κ → ZMod q) := (uniformOn (F.fiber k q (Sum.elim t r))).prod ((F.comap Sum.inl).last k q x)
  have := fun r => hF.isProb_fiber (Sum.elim t r)
  have given (z : κ → ℤ) : F.given k q (Sum.elim x fun a => z a) = sample fun a => z a := by
    rw [Fam.given, Fam.blocks_eq, ← hF.last_comap Sum.inl_injective
      (Sum.forall.2 ⟨fun a _ => ⟨a, rfl⟩, fun a ha => absurd ha (hk a).ne⟩)]
    exact congrArg (fun t => (uniformOn (F.fiber k q t)).prod _) (funext (Sum.forall.2 ⟨by simp [t], by simp⟩))
  have close := (Measure.tv_bind_le _ _ (K := sample) .of_discrete).trans
    ((PMF.tv_toMeasure ..).trans_le (class_int hS hε h c))
  rw [← PMF.toMeasure_map _ _ .of_discrete, Measure.bind_map _ .of_discrete .of_discrete, dualLaw, formLaw,
    toMeasure_gaussianLaw (gaussSummable_form hS.inv c)] at close
  rw [fiberLaw, haar_empty, ← map_tilted_comp _ .of_discrete
    ((measurable_exponent_right _).fun_comp (measurable_sub_const c)), Measure.bind_map _ .of_discrete
      (Fam.measurable_given.fun_comp (by fun_prop)), funext given, Fam.given, Fam.blocks_eq, ← bind_fiber hF hk,
    Measure.prod, Measure.bind_bind Measurable.of_discrete.aemeasurable Measurable.map_prodMk_left.aemeasurable]
  simpa only [toMeasure_uniform, sample, Measure.prod] using! close

/-- The class modulo `q ℤ` of a coordinate of a Gaussian vector, by Fact 2.1 for the vector divided by `q`. -/
private theorem class_real (hS : S.PosDef) (h : formMass (((q : ℝ) ^ 2)⁻¹ • S) 0 - 1 ≤ ε) (c : κ → ℝ) (a : κ) :
    ((normalVec S).map fun y => ((c + y) a : AddCircle (q : ℝ))).totalVariation AddCircle.haarAddCircle ≤ ε / 2 := by
  have hq : (0 : ℝ) < q := Fact.out
  let entry (x : κ → ℝ) : AddCircle (q : ℝ) := (q * x a : ℝ)
  have scale : Measurable fun u : ℝ => ((q * u : ℝ) : AddCircle (q : ℝ)) := AddCircle.measurable_mk'.comp (by fun_prop)
  have hentry : Measurable entry := scale.comp (measurable_pi_apply a)
  have fract : Measurable fun (y : κ → ℝ) i => Int.fract (((q : ℝ)⁻¹ • c + y) i) :=
    .of_eval fun i => measurable_fract.comp (by fun_prop)
  have uniform : (Measure.pi fun _ : κ => volume.restrict (.Ico 0 1)).map entry = AddCircle.haarAddCircle := by
    have unit := map_mul_restrict_Ico hq (mul_one _) 0
    rw [zero_add, ENNReal.ofReal_one, one_smul] at unit
    exact ((MeasurePreserving.mk scale unit).comp (measurePreserving_eval _ a)).map_eq
  have divided : normalVec (((q : ℝ) ^ 2)⁻¹ • S) = (normalVec S).map (((q : ℝ)⁻¹ • (1 : Matrix κ κ ℝ)) *ᵥ ·) := by
    rw [normalVec_map hS.posSemidef]
    simp [smul_smul, sq]
  have close := (Measure.tv_map_le _ _ hentry).trans (close_fract (hS.smul (by positivity)) h ((q : ℝ)⁻¹ • c))
  rw [uniform, Measure.map_map hentry fract, divided,
    Measure.map_map (hentry.comp fract) (by fun_prop)] at close
  refine le_of_eq_of_le (congrArg (Measure.totalVariation · _) (Measure.map_congr (.of_forall fun y => ?_))) close
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊(q : ℝ)⁻¹ * c a + (q : ℝ)⁻¹ * y a⌋, ?_⟩)
  simp only [smul_mulVec, one_mulVec, Int.fract, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_neg]
  field

/-- The case `j = k`. -/
private theorem forget_top (hF : F.Valid k) (hΩ : Ω.PosDef) (hk : ∀ a, F.lev (.inr a) = k) (a : κ) (hε : 0 ≤ ε)
    (h : formMass (((q : ℝ) ^ 2)⁻¹ • sch Sum.inr Ω) 0 - 1 ≤ ε) :
    (hybrid k q F Ω).totalVariation (hybrid k q (F.comap Sum.inl) (Ω.submatrix Sum.inl Sum.inl)) ≤ 4 * ε := by
  have hS := posDef_sch Sum.inr_injective hΩ
  refine close_of_fibers hF hΩ hε ((congrArg _ (Set.eq_univ_of_forall hk)).trans haar_univ) ?_ fun x c => ?_
  · simp only [lintegral_rhoM hS]
    refine NearConst.proportional ⟨_, sqrt_pos.2 hS.det_pos, fun _ => ?_⟩
    constructor <;> nlinarith [sqrt_nonneg (sch Sum.inr Ω).det]
  let U := uniformOn ((F.comap Sum.inl).blocks k q x)
  have blocks (y) : F.blocks k q (Sum.elim x y) = (F.comap Sum.inl).blocks k q x := by
    refine Set.ext fun v => forall_congr' fun i => ?_
    exact Sum.forall.trans (and_iff_left fun b hb => absurd ((hk b).symm.trans hb) i.2.ne')
  have entry : Measurable fun y : κ → ℝ => ((c + y) a : AddCircle (q : ℝ)) :=
    AddCircle.measurable_mk'.comp (by fun_prop)
  have shift : fiberLaw volume (sch Sum.inr Ω) c = (normalVec (sch Sum.inr Ω)).map (c + ·) := by
    rw [fiberLaw, ← map_add_left_eq_self volume c, ← map_tilted_comp _ (measurable_const_add c)
      ((measurable_exponent_right _).fun_comp (measurable_sub_const c)), ← dgauss_univ hS, dgauss, haar_univ]
    simp only [add_sub_cancel_left]
  rw [shift, Measure.bind_map _ (measurable_const_add c) (Fam.measurable_given.fun_comp (by fun_prop))]
  simp only [Fam.given, blocks, hF.last_of_eq (hk a), Sum.elim_inr,
    Fam.last_of_ne (F := F.comap Sum.inl) fun b hb => Sum.inl_ne_inr (hF.top _ _ hb (hk a)), Measure.prod_dirac]
  have : IsProbabilityMeasure U := by
    simpa only [U, Fam.blocks_eq] using (hF.comap Sum.inl_injective).isProb_fiber _
  have product := (MeasurePreserving.id U).prod (entry.measurePreserving (normalVec (sch Sum.inr Ω)))
  have law := (Measure.bind_map_comm U _ product.measurable).trans
    ((Measure.map_prod_eq_bind _ _ product.measurable).symm.trans product.map_eq)
  exact (congrArg (Measure.totalVariation · _) law).trans_le
    ((Measure.tv_prod_le ..).trans (by linarith [class_real hS h c a, U.tv_self]))

/-- The indices of the basis vectors that are left out. -/
abbrev Out (e : κ → ι) : Type := {a // a ∉ Set.range e}

/-- The proof of Lemma 3.4 (`Printed.forget`), after a basis of `Λ_j` has been chosen that contains a basis of `Λ'`: the
basis vectors `e a` are kept, and the images of the others are a basis of `pr_(V'')(Λ_j)`, on which `Σ''` has the Gram
matrix `sch val Ω`. -/
theorem close_hybrid_comap {F : Fam n ι} (hF : F.Valid k) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) {e : κ → ι}
    (he : e.Injective) {j : ℕ} (hj : ∀ a : Out e, F.lev a = j) {ε : ℝ} (hε : 0 ≤ ε)
    (h : formMass (((q : ℝ) ^ 2)⁻¹ • sch (Subtype.val : Out e → ι) Ω) 0 - 1 ≤ ε) :
    (hybrid k q F Ω).totalVariation (hybrid k q (F.comap e) (Ω.submatrix e e)) ≤ 4 * ε := by
  let σ : κ ⊕ Out e ≃ ι := ((Equiv.ofInjective e he).sumCongr (.refl _)).trans (Equiv.Set.sumCompl (Set.range e))
  rw [← hybrid_reindex F hF σ]
  rw [show (Subtype.val : Out e → ι) = σ ∘ Sum.inr from rfl, ← sch_submatrix] at h
  by_cases below : ∀ a : Out e, F.lev a < k
  · exact forget_lt (hF.comap σ.injective) (hΩ.submatrix σ.injective) below hε h
  · obtain ⟨a, ha⟩ := not_forall.1 below
    obtain rfl : j = k := (hj a).symm.trans ((hF.lev_le a).eq_of_not_lt ha)
    exact forget_top (hF.comap σ.injective) (hΩ.submatrix σ.injective) hj a hε h

end

/-! ## Section 3.4: averages over Wishart matrices -/

namespace Par

variable {P : Par} {O : Oracle P.Query} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {F : Fam P.n ι} {H : Matrix ι ι ℝ}

omit [DecidableEq ι] in
theorem card_le_R (hF : F.Valid P.k) : Fintype.card ι + P.n ≤ P.R := by
  have := hF.card_le
  have := Nat.mul_le_mul_right P.n P.one_le_k
  have := P.two_le_n
  rw [R, mul_assoc]
  omega

theorem ae_posDef (hF : F.Valid P.k) (hH : H.PosDef) : ∀ᵐ Ω ∂wishartLaw P.R H, Ω.PosDef :=
  ae_posDef_wishart (le_of_add_le_left (card_le_R hF)) hH

theorem accept_mem : P.accept O F H ∈ Set.Icc (0 : ℝ) 1 :=
  Measure.integral_mem_Icc _ (acc_hybrid_mem F)

theorem accept_empty [IsEmpty ι] : P.accept O F H = P.acc O (uniformSample P.k P.n P.q) := by
  simp [Subsingleton.elim H 0, accept, hybrid_empty]

/-- The average for the compression `H'` of `H` is an average over `Ω ∼ 𝒲_R(H)`, as the compression of `Ω` has the
distribution `𝒲_R(H')`. -/
theorem accept_submatrix {F' : Fam P.n κ} (hH : H.PosSemidef) (e : κ → ι) : P.accept O F' (H.submatrix e e) =
    ∫ Ω, P.acc O (hybrid P.k P.q F' (Ω.submatrix e e)) ∂wishartLaw P.R H := by
  rw [accept, ← wishart_submatrix _ hH,
    integral_map (by fun_prop) (measurable_acc_hybrid F').aestronglyMeasurable]

theorem accept_reindex (hF : F.Valid P.k) (hH : H.PosDef) (σ : κ ≃ ι) :
    P.accept O (F.comap σ) (H.submatrix σ σ) = P.accept O F H := by
  simp only [accept_submatrix hH.posSemidef, hybrid_reindex F hF]
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- PAPER. P04 Section 3.4: `R' ≥ 9n`, where `R'` is `R` minus the sum of the dimensions of the other blocks. -/
theorem degrees (hι : Fintype.card ι ≤ P.k * P.n + 1) :
    Fintype.card ι ≤ P.R ∧ 9 * P.n ≤ P.R - (Fintype.card ι - Fintype.card κ) := by
  have := Nat.mul_le_mul_right P.n P.one_le_k
  have := P.two_le_n
  rw [R, mul_assoc]
  omega

/-- (3.5) for Gram matrices, for a block of at most `n` coordinates. -/
theorem res_lower (hι : Fintype.card ι ≤ P.k * P.n + 1) (hH : H.PosDef) {e : κ → ι}
    (he : e.Injective) (hκ : Fintype.card κ ≤ P.n) :
    (wishartLaw P.R H).real {Ω | ¬(P.n / (2 * π)) • sch e H ≤ sch e Ω} ≤ exp (-P.n / 2) := by
  have hN := posDef_sch he hH
  have degrees := degrees (κ := κ) hι
  have law := wishart_sch degrees.1 hH he
  set R' := P.R - (Fintype.card ι - Fintype.card κ)
  have root_R' : 3 * √P.n ≤ √R' := le_sqrt_of_sq_le (by rw [mul_pow, sq_sqrt P.n.cast_nonneg]; exact_mod_cast degrees.2)
  have root_κ : √(Fintype.card κ) ≤ √P.n := sqrt_le_sqrt (Nat.cast_le.2 hκ)
  have gap : (P.n : ℝ) ≤ (√R' - √(Fintype.card κ) - √P.n) ^ 2 :=
    (sqrt_le_left (by linarith [sqrt_nonneg P.n])).1 (by linarith)
  have tail := (wi_norm (R := R') (by omega) hN (sqrt_nonneg P.n)).2 (by linarith [sqrt_nonneg P.n])
  have event : MeasurableSet {Ω | ¬(√R' - √(Fintype.card κ) - √P.n) ^ 2 • sch e H ≤ (2 * π) • Ω} :=
    (measurableSet_loewner (by fun_prop) (by fun_prop)).compl
  rw [← law, map_measureReal_apply (by fun_prop) event, sq_sqrt P.n.cast_nonneg] at tail
  refine le_trans (measureReal_mono ?_) tail
  refine fun Ω => mt fun good => ?_
  calc (P.n / (2 * π)) • sch e H = (2 * π)⁻¹ • (P.n : ℝ) • sch e H := by rw [smul_smul, div_eq_inv_mul]
    _ ≤ (2 * π)⁻¹ • (2 * π) • sch e Ω :=
      smul_le_smul_of_nonneg_left ((smul_le_smul_of_nonneg_right gap hN.posSemidef.nonneg).trans good) (by positivity)
    _ = sch e Ω := inv_smul_smul₀ (by positivity) _

/-- PAPER. P04 Section 3.3, and the proof of Lemma 4.6: a Wishart matrix of size at most `n` for the operator `e_i² I`
is at most `σ_i² I`, except with probability at most `e^(-n/2)`. -/
theorem wishart_le (hι : Fintype.card ι ≤ P.n) (i : ℕ) :
    (wishartLaw P.R ((P.e i : ℝ) ^ 2 • (1 : Matrix ι ι ℝ))).real {A | ¬A ≤ (P.σ i : ℝ) ^ 2 • 1} ≤ exp (-P.n / 2) := by
  have hH : ((P.e i : ℝ) ^ 2 • (1 : Matrix ι ι ℝ)).PosDef := PosDef.one.smul (by positivity)
  have hR : Fintype.card ι ≤ P.R := hι.trans (Nat.le_mul_of_pos_left _ (by have := P.one_le_k; omega))
  have numbers : (√P.R + √(Fintype.card ι) + √P.n) ^ 2 ≤ 2 * π * P.s ^ 2 := by
    have hk : (1 : ℝ) ≤ P.k := by exact_mod_cast P.one_le_k
    have root_n : √P.n ≤ √(P.k * P.n) := sqrt_le_sqrt (by nlinarith)
    have root_ι : √(Fintype.card ι) ≤ √P.n := sqrt_le_sqrt (Nat.cast_le.2 hι)
    have root_R : √P.R ≤ 4 * √(P.k * P.n) := by
      rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt (by positivity), R]
      push_cast
      nlinarith
    calc _ ≤ (2 * (P.s : ℝ)) ^ 2 := by gcongr; linarith [P.pow_s.1]
      _ ≤ _ := by nlinarith [two_le_pi, sq_nonneg (P.s : ℝ)]
  have tail := (wi_norm hR hH (sqrt_nonneg P.n)).1
  rw [sq_sqrt P.n.cast_nonneg] at tail
  refine le_trans (measureReal_mono fun A => mt fun good => ?_) tail
  calc A = (2 * π)⁻¹ • (2 * π) • A := (inv_smul_smul₀ (by positivity) _).symm
    _ ≤ (2 * π)⁻¹ • (2 * π * P.s ^ 2) • (P.e i : ℝ) ^ 2 • 1 :=
      smul_le_smul_of_nonneg_left (good.trans (smul_le_smul_of_nonneg_right numbers hH.posSemidef.nonneg))
        (by positivity)
    _ = (P.σ i : ℝ) ^ 2 • 1 := by
      rw [smul_smul, smul_smul, inv_mul_cancel_left₀ (by positivity), σ, Rat.cast_mul, Rat.cast_natCast, mul_pow]

end Par

end QL.P04
