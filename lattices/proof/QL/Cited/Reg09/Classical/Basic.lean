/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Lattice.Data.Gauss
public import QLStatement.Cited.Text.LWE.Reg09
public import QL.Num.App.Functions
public import QL.Data.ZModule.Vectors
import QL.Algo.Lattice.Basis.Babai
import QL.Gauss.Int.Floor
public import QL.Gauss.Subgauss.Discrete
import QL.Lattice.Geometry.Transference
public import QL.Text.Party.Supplied
import QL.Prob.Distance.Scheffe
import QL.Lattice.Euclid.Short.Minima
public import QLStatement.Base.Lattice.Form
import QL.Lattice.Smoothing.Bounds
public import QL.Gauss.Weight.TailFn
public import PaperDefs.Common.Lattices
public import PaperDetails.Common.GaussianMeasure

/-! # Regev, On lattices, learning with errors, random linear codes, and cryptography [Reg09]: Section 2

A lattice is given by the columns of `B`; its points are held by their coefficient vectors. Statistical distances
(`totalVariation`) are one half of those of [Reg09]. Reductions are parties (`Process`); samples are answers of an
oracle. -/

public section

namespace QL.Cryptography.Process

variable {S : Interface} {α J V V' : Type}

@[simp] theorem party_fed [DecidableEq J] [Zero V] (t : Text (S ⊞ functionInterface J V) α) (ξ : J → List V) :
    (t.fed ξ).party = t.party.feed ξ := by
  simp only [fed, feed, party_bind, party_served, party_ret]
  congr 2
  funext q ξ
  cases q <;> simp

@[simp] theorem party_transformed [Enc V] (line) (t : Text (S ⊞ functionInterface Unit V) α) (f : V' → PMF V) :
    (t.transformed line f).party = t.party.through f := by
  simp only [transformed, through, party_answered]
  congr 1
  funext q
  cases q <;> simp

end QL.Cryptography.Process

namespace QL.Reg09

open Common Real Euclid
open Matrix hiding one_div_pow

variable {n : ℕ}

/-- The distance of `x` from the lattice point with the coefficient vector `c`. -/
@[expose] noncomputable def gap (B : RatMatrix n n) (x : RatVector n) (c : Coef n) : ℝ :=
  ‖toSpace x - toSpace (point B c)‖

/-- `D_(L,r)`, on the coefficient vectors. -/
@[expose]
noncomputable def gauss (B : RatMatrix n n) (r : ℝ) : PMF (Coef n) :=
  gaussianLaw fun a => ‖toSpace (point B a)‖ ^ 2 / r ^ 2

noncomputable instance : Cosines := ⟨inferInstance⟩

theorem cosTurn_spec [Cosines] (x : ℚ) (k : ℕ) : |cosTurn x k - cos (2 * π * x)| ≤ 2⁻¹ ^ k :=
  app_spec _ (h := Cosines.approx x) k

theorem gauss_eq_formLaw (B : RatMatrix n n) (r : ℝ) : gauss B r = formLaw ((r ^ 2)⁻¹ • (Bᵀ * B).map (↑)) 0 := by
  refine congrArg gaussianLaw (funext fun a => ?_)
  rw [point, norm_pt_mulVec_sq, map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
  simp only [Pi.zero_apply, sub_zero]
  exact congrArg (· / r ^ 2) (quad_map (Rat.castHom ℝ) _ _).symm

variable {B : RatMatrix n n} {r s ε : ℝ}

theorem latCoef_point (h : HasIndependentColumns B) (a : Coef n) : latCoef B (point B a) = a :=
  latCoef_mulVec h.det_ne_zero.isUnit a

theorem point_injective (h : HasIndependentColumns B) : (point B).Injective :=
  Function.LeftInverse.injective (latCoef_point h)

theorem point_mem (B : RatMatrix n n) (a : Coef n) : toSpace (point B a) ∈ latticeOf B := mulVec_mem_latP B a

theorem point_latCoef (h : HasIndependentColumns B) {v : RatVector n} (hv : toSpace v ∈ latticeOf B) :
    point B (latCoef B v) = v := by
  obtain ⟨z, rfl⟩ := mem_latP.1 hv
  exact congrArg _ (latCoef_point h z)

theorem isBasis_dualB (h : HasIndependentColumns B) : HasIndependentColumns (dualB B) :=
  dualB.eq_1 B ▸ h.dualOf_eq ▸ h.isBasis_dualOf

theorem inv_dualB (h : HasIndependentColumns B) : (dualB B)⁻¹ = Bᵀ := by
  rw [dualB, ← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ h.det_ne_zero.isUnit]

theorem dualB_dualB (h : HasIndependentColumns B) : dualB (dualB B) = B := by
  rw [dualB.eq_1 (dualB B), inv_dualB h, transpose_transpose]

theorem point_dotProduct_point (h : HasIndependentColumns B) (c a : Coef n) :
    point (dualB B) c ⬝ᵥ point B a = (c ⬝ᵥ a : ℤ) := by
  rw [point, point, dualB, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ h.det_ne_zero.isUnit]
  simp [dotProduct]

theorem gauss_map_point (h : HasIndependentColumns B) (hr : 0 < r) :
    (gauss B r).map (fun a => toSpace (point B a)) = (latticeGaussian (latticeOf B) r 0).map (↑) := by
  simpa only [sub_zero] using!
    map_gaussianLaw_listed (isLat_latP B) hr (h.isBasis).toBasis.equivFun.symm.toEquiv h.coe_basis_symm 0

theorem cosetLaw_zero_eq (h : HasIndependentColumns B) (hr : 0 < r) :
    Common.cosetLaw B 0 r = (gauss B r).map (point B) := by
  refine PMF.eq_of_tv_le_zero ?_
  rw [← PMF.tv_map_of_injective _ _ toSpace_injective, h.cosetLaw_map_pt hr 0, PMF.map_comp, Function.comp_def,
    gauss_map_point h hr, map_zero toSpace, cosetLaw_zero, PMF.tv_self]

theorem nearGauss_of_tv (h : HasIndependentColumns B) (hr : 0 < r) {μ : PMF (Coef n)}
    (e : μ.totalVariation (gauss B r) ≤ ε) :
    NearGaussian B 0 r ε (μ.map fun a => some (point B a)) := by
  rw [h.nearGauss_iff hr, cosetLaw_zero_eq h hr, PMF.map_comp]
  exact (PMF.tv_map_le ..).trans e

/-- [Ban93, Lemma 1.5], on the coefficient vectors. -/
theorem pr_gauss_norm_tail (h : HasIndependentColumns B) (hr : 0 < r) {t : ℝ} (ht : (√(2 * π))⁻¹ ≤ t) :
    (gauss B r).prob {a | t * √n * r < ‖toSpace (point B a)‖} ≤ tailFn t ^ n := by
  have tail := pr_cosetLaw_zero_norm_tail (isLat_latP B) hr h.rk_latP.le ht
  rw [cosetLaw_zero, ← gauss_map_point h hr, PMF.pr_map] at tail
  refine le_trans (PMF.pr_mono _ fun a (ha : _ < _) => ?_) tail
  exact ha.le

/-- Reg09 Lemma 2.5 -/
theorem pr_gauss_tail (h : HasIndependentColumns B) (hr : 0 < r) :
    (gauss B r).prob {a | √n * r < ‖toSpace (point B a)‖} ≤ 1 / 4 ^ n := by
  simpa only [one_mul, one_div_pow] using
    (pr_gauss_norm_tail h hr inv_sqrt_two_pi_le_one).trans (tailFn_one_pow_le (a := 1 / 4) n)

/-- The same for a lattice without short vectors (as in Lemma 2.11). -/
theorem flat_le_of_lam (h : HasIndependentColumns B) (hn : 1 ≤ n) (hs : 0 < s)
    (le : √n < s * successiveMinimum (latticeOf (dualB B)) 1) :
    flatness (latticeOf B) s ≤ 2 / 4 ^ n := by
  have hL := isLat_latP B
  rw [dualB, h.lat_inv_transpose] at le
  refine (gaussianMass_diff_le_inv_pow hL.isLat_dual (one_div_pos.2 hs) hn
    (hL.rk_dual.trans h.rk_latP).le fun x hx x0 =>
      ?_).trans ?_
  · rw [one_div, inv_mul_le_iff₀ hs]
    exact le.le.trans (mul_le_mul_of_nonneg_left (lam_one_le hx x0) hs.le)
  · rw [pow_mul, ← one_div]
    gcongr <;> norm_num

/-- Reg09 Lemma 2.12 -/
theorem eta_le_lam (h : HasIndependentColumns B) (hε : 0 < ε) :
    smoothingParameter ε (latticeOf B) ≤ √(log (2 * n * (1 + 1 / ε)) / π) * successiveMinimum (latticeOf B) n := by
  simpa only [h.rk_latP] using Euclid.eta_le_lam (isLat_latP B) hε

/-- Reg09 Claim 2.13 -/
theorem le_eta (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε) :
    √(log (1 / ε) / π) / successiveMinimum (latticeOf (dualB B)) 1 ≤ smoothingParameter ε (latticeOf B) ∧
    √(log (1 / ε) / π) * (successiveMinimum (latticeOf B) n / n) ≤
      √(log (1 / ε) / π) / successiveMinimum (latticeOf (dualB B)) 1 := by
  have hL := isLat_latP B
  have h0 : 0 < successiveMinimum (latticeOf (dualB B)) 1 := (isBasis_dualB h).lam_pos le_rfl hn
  have h1 := lam_mul_lam_one_dual_le hL
  rw [h.rk_latP] at h1
  rw [dualB, h.lat_inv_transpose] at h0 ⊢
  refine ⟨Euclid.sqrt_div_lam_dual_le_eta hL hε, ?_⟩
  rw [div_eq_mul_one_div _ (successiveMinimum _ 1)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  rwa [div_le_div_iff₀ (by exact_mod_cast hn) h0, one_mul]

/-- Claim 2.13 for `ε ≤ e^(-π)`, where the root is at least 1. -/
theorem le_eta_of_le_exp (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ exp (-π)) :
    1 / successiveMinimum (latticeOf (dualB B)) 1 ≤ smoothingParameter ε (latticeOf B) ∧
      successiveMinimum (latticeOf B) n / n ≤ smoothingParameter ε (latticeOf B) := by
  have root : 1 ≤ √(log (1 / ε) / π) := by
    rwa [one_le_sqrt, one_le_div pi_pos, one_div, log_inv, le_neg, log_le_iff_le_exp hε]
  exact ⟨le_trans (by gcongr) (le_eta h hn hε).1,
    (le_mul_of_one_le_left (by positivity) root).trans ((le_eta h hn hε).2.trans (le_eta h hn hε).1)⟩

/-! ## LLL and the nearest plane algorithm -/

/-- The basis that the LLL algorithm computes, as a list. -/
@[expose] noncomputable def reduced {n : ℕ} (B : RatMatrix n n) : List (RatVector n) := P02.cols (lllOf B)

theorem norm_reduced_le (h : HasIndependentColumns B) {v} (hv : v ∈ reduced B) :
    ‖toSpace v‖ ≤ √2 ^ n * successiveMinimum (latticeOf B) n := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
  refine (h.norm_lllOf_le i).trans (mul_le_mul ?_ (lam_mono (isLat_latP B) i.2 h.rk_latP.ge) (lam_nonneg ..)
    (by positivity))
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul zero_le_two]
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- [PRS17] Lemma 2.12, with the factor `2^(-(n+1)/2)`: the value; for the text and its time see `meets_babaiText`,
`brisk_babaiText`. -/
theorem nearest_eq_of_norm_lt (h : HasIndependentColumns B) {x : RatVector n} {c : Coef n}
    (lt : √2 ^ (n + 1) * ‖toSpace x - toSpace (point B c)‖ < successiveMinimum (latticeOf B) 1) :
    nearest B x = c := by
  rw [nearest, h.babai_lllOf_eq (point_mem B c), latCoef_point h]
  rw [neg_div, rpow_neg zero_le_two, lt_inv_mul_iff₀ (by positivity), norm_sub_rev]
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul zero_le_two] at lt
  rwa [show (n + 1 : ℝ) / 2 = 1 / 2 * (n + 1 : ℕ) by push_cast; ring]

/-- The same in terms of `gap`. -/
theorem nearest_eq (h : HasIndependentColumns B) {x : RatVector n} {c : Coef n}
    (lt : √2 ^ (n + 1) * gap B x c < successiveMinimum (latticeOf B) 1) :
    nearest B x = c :=
  nearest_eq_of_norm_lt h lt

/-! ## Learning with errors -/

variable {q P : ℕ}

/-- The distribution `A_(s,Ψ_α)`, with `P` binary digits; one row of `lweTorusAt` (`pack_samples`). -/
@[expose] noncomputable def sample [NeZero q] (P : ℕ) (α : ℝ) (s : Secret n q) : PMF (Sample n q P) :=
  (uniformLaw (Fin n → ZMod q)).bind fun a =>
    (floorLaw (2 ^ P * α) (2 ^ P * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ P)))

theorem samples_map_pack {R T : Type} [Zero R] [Zero T] (m : ℕ) (μ : PMF ((Fin n → R) × T)) :
    (μ.samples m).map (pack m) = (iid μ m).map fun z => (.of fun i => (z i).1, fun i => (z i).2) := by
  same_draws [PMF.samples] with z
  simp [pack]

theorem pack_samples [NeZero q] (m P : ℕ) (α : ℝ) (s : Secret n q) :
    ((sample P α s).samples m).map (pack m) = lweTorusAt m q P α s := samples_map_pack ..

open MeasureTheory in
/-- The computation in the proof of Claim 2.2, for the widths `1` and `1 + ε`. -/
private theorem integral_abs_sub_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∫ x : ℝ, |QL.gaussianWeight 1 x - QL.gaussianWeight (1 + ε) x / (1 + ε)| ≤ 9 * ε := by
  set s := 1 + ε with hs
  have s1 : 1 ≤ s := by linarith
  have s0 : 0 < s := by linarith
  have close (x : ℝ) : |QL.gaussianWeight 1 x - QL.gaussianWeight s x| ≤ 2 * π * ε * x ^ 2 * QL.gaussianWeight s x := by
    have z0 : 0 ≤ π * (1 - 1 / s ^ 2) * x ^ 2 := by
      bound
    have split : QL.gaussianWeight 1 x = exp (-(π * (1 - 1 / s ^ 2) * x ^ 2)) * QL.gaussianWeight s x := by
      simp only [QL.gaussianWeight, ← exp_add, norm_eq_abs, sq_abs]
      congr 1
      ring
    have rate : 1 - 1 / s ^ 2 ≤ 2 * ε := by
      rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity), hs]
      nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (mul_nonneg h0 h0)]
    rw [split, ← sub_one_mul, abs_mul, abs_of_pos (gaussianWeight_pos ..), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 z0)))]
    refine mul_le_mul_of_nonneg_right ?_ (gaussianWeight_pos ..).le
    calc _ ≤ π * (1 - 1 / s ^ 2) * x ^ 2 := by linarith [one_sub_le_exp_neg (π * (1 - 1 / s ^ 2) * x ^ 2)]
      _ ≤ π * (2 * ε) * x ^ 2 := by gcongr
      _ = 2 * π * ε * x ^ 2 := by ring
  have bound (x : ℝ) :
      |QL.gaussianWeight 1 x - QL.gaussianWeight s x / s| ≤ QL.gaussianWeight s x / s * (2 * π * ε * s * x ^ 2 + ε) :=
    calc _ ≤ |QL.gaussianWeight 1 x - QL.gaussianWeight s x| + |QL.gaussianWeight s x - QL.gaussianWeight s x / s| :=
      abs_sub_le ..
      _ ≤ 2 * π * ε * x ^ 2 * QL.gaussianWeight s x + QL.gaussianWeight s x / s * ε := by
          have e : QL.gaussianWeight s x - QL.gaussianWeight s x / s = QL.gaussianWeight s x / s * ε := by
            field_simp
            rw [hs]
            ring
          rw [e, abs_of_nonneg (a := _ * ε) (by have := gaussianWeight_pos s x; positivity)]
          linarith [close x]
      _ = _ := by field_simp
  have square : Integrable (fun x : ℝ => 2 * π * ε * s * x ^ 2) (gaussianMeasure ℝ s) :=
    .const_mul (by simpa using integrable_norm_pow (μ := gaussianMeasure ℝ s) 2) _
  have weighted := (integrable_gaussianMeasure_iff s0).1 (square.add (integrable_const ε))
  calc _ ≤ ∫ x : ℝ, QL.gaussianWeight s x / s * (2 * π * ε * s * x ^ 2 + ε) :=
        integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (by simpa using weighted) (.of_forall bound)
    _ = ∫ x, 2 * π * ε * s * x ^ 2 + ε ∂gaussianMeasure ℝ s := by simp [integral_gaussianMeasure s0,
        -gaussianMeasure_real]
    _ = ε * s ^ 3 + ε := by
        rw [integral_add square (integrable_const ε), integral_const_mul, gaussianMeasure_real,
          integral_sq_realGaussian]
        simp only [integral_const, probReal_univ, one_smul]
        field_simp
    _ ≤ ε * 2 ^ 3 + ε := by gcongr; linarith
    _ = _ := by ring

open MeasureTheory in
/-- Reg09 Claim 2.2, before the reduction modulo `1`. -/
theorem tv_realGaussian_le_of_le_two_mul {α β : ℝ} (hα : 0 < α) (le : α ≤ β) (le' : β ≤ 2 * α) :
    (realGaussian α).totalVariation (realGaussian β) ≤ 9 / 2 * (β / α - 1) := by
  set ε := β / α - 1
  have h0 : 0 ≤ ε := sub_nonneg.2 ((one_le_div hα).2 le)
  have h1 : ε ≤ 1 := by rw [sub_le_iff_le_add, div_le_iff₀ hα]; linarith
  have s0 : 0 < 1 + ε := by linarith
  have unscaled : (realGaussian 1).totalVariation (realGaussian (1 + ε)) ≤ 9 / 2 * ε := by
    have density {s : ℝ} (hs : 0 < s) :
        realGaussian s = volume.withDensity fun x => .ofReal (QL.gaussianWeight s x / s) := by
      simpa using gaussMeasure_eq_withDensity (F := ℝ) hs
    rw [Measure.tv_eq_half_integral_of_densities (density one_pos) (density s0) (by fun_prop) (by fun_prop)
      (fun _ => by positivity) fun _ => by positivity]
    simp only [div_one]
    linarith [integral_abs_sub_le h0 h1]
  have scaled := (Measure.tv_map_le _ _ (measurable_const_mul α)).trans unscaled
  rwa [realGaussian_map_const_mul, realGaussian_map_const_mul, mul_one,
    show α * (1 + ε) = β by simp only [ε]; field_simp; ring] at scaled

/-- Reg09 Claim 2.2, for samples. -/
theorem tv_sample_le [NeZero q] {α β : ℝ} (hα : 0 < α) (le : α ≤ β) (le' : β ≤ 2 * α) (s : Secret n q) :
    (sample P α s).totalVariation (sample P β s) ≤ 9 / 2 * (β / α - 1) := by
  have e (c) : (floorLaw (2 ^ P * α) c).totalVariation (floorLaw (2 ^ P * β) c) ≤ 9 / 2 * (β / α - 1) := by
    have digits : Measurable fun e : ℝ => ⌊c + 2 ^ P * e⌋ := Measurable.floor (by fun_prop)
    rw [← PMF.tv_toMeasure, toMeasure_floorLaw_mul, toMeasure_floorLaw_mul]
    exact (MeasureTheory.Measure.tv_map_le _ _ digits).trans (tv_realGaussian_le_of_le_two_mul hα le le')
  exact PMF.tv_bind_le_of_forall fun a _ => (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans (e _))

/-- `W` solves `LWE_(q,Ψ_α)` from `m` samples, with probability `2/3` for every secret. -/
@[expose]
def Solves {m p : ℕ} [NeZero q] (α : ℝ) (W : Samples (ZMod q) (ZMod (2 ^ p)) m n → PMF (Option (Secret n q))) : Prop :=
  ∀ s, 2 / 3 ≤ ((lweTorusAt m q p α s).bind W).prob {some s}

end QL.Reg09
