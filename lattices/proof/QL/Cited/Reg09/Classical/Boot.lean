/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Basic
import QL.Cited.Reg09.Classical.Routines
import QL.Run.Party.Texts.Lines
import QL.Text.Party.Laws
import QL.Algo.Lattice.Basis.Babai
import QL.Gauss.Int.Floor
import QL.LinAlg.Matrix.Denominator
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Mass.Basic
import QL.Lattice.Euclid.Section
import QL.Lattice.Euclid.Volume.Fundamental
import QL.Lattice.Euclid.Sub.Primitive
public import QL.LinAlg.Euclid.Norm

/-! # Reg09, Claim 2.1 and Lemma 3.2 (bootstrapping)

A sample `y` from `ν_r` is moved to the corner of the translate of `𝒫(L)` in which it lies. As in footnote 3 of [Reg09],
`y` is taken from a fine grid; the grid contains `L`. -/

public section

namespace QL.Reg09

open Common Cryptography Matrix Real MeasureTheory
open Euclid (successiveMinimum)

/-- Reg09 Claim 2.1 -/
theorem mul_gaussianWeight_le {F : Type} [NormedAddCommGroup F] {s t l : ℝ} (hs : 0 < s) {x y : F} (hx : ‖x‖ ≤ t)
    (hy : ‖x - y‖ ≤ l) : (1 - π * (2 * l * t + l ^ 2) / s ^ 2) * QL.gaussianWeight s x ≤ QL.gaussianWeight s y := by
  have hl := (norm_nonneg _).trans hy
  have h : ‖y‖ ≤ ‖x‖ + l := (norm_le_norm_add_norm_sub' y x).trans (by rw [norm_sub_rev]; gcongr)
  calc _ ≤ exp (-(π * (2 * l * ‖x‖ + l ^ 2) / s ^ 2)) * QL.gaussianWeight s x := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ (one_sub_le_exp_neg _)) (gaussianWeight_pos ..).le
        gcongr
    _ = exp (-π * ((‖x‖ + l) ^ 2 / s ^ 2)) := by
        rw [QL.gaussianWeight, ← exp_add]
        congr 1
        ring
    _ ≤ _ := by
        rw [QL.gaussianWeight, neg_mul, neg_mul]
        gcongr

variable {n N : ℕ} {B C : RatMatrix n n} {w : ℚ} {r l : ℝ}

/-! ## Reduction modulo a parallelepiped -/

theorem sub_modCell (h : HasIndependentColumns C) (x : RatVector n) :
    x - modCell C x = point C fun i => ⌊(C⁻¹ *ᵥ x) i⌋ := by
  rw [sub_eq_iff_eq_add, point, modCell, ← mulVec_add]
  simp [Pi.add_def, mul_nonsing_inv _ h.det_ne_zero.isUnit]

theorem modCell_add (h : HasIndependentColumns C) (a : Coef n) (x : RatVector n) :
    modCell C (point C a + x) = modCell C x := by
  simp [modCell, point, mulVec_add, nonsing_inv_mul _ h.det_ne_zero.isUnit]

theorem modCell_modCell (h : HasIndependentColumns C) (x : RatVector n) : modCell C (modCell C x) = modCell C x := by
  simp [modCell, nonsing_inv_mul _ h.det_ne_zero.isUnit]

/-- The diameter of the parallelepiped of the reduced basis. -/
theorem norm_modCell_le (h : HasIndependentColumns B) (x : RatVector n) :
    ‖toSpace (modCell (lllOf B) x)‖ ≤ n * (2 ^ n * successiveMinimum (latticeOf B) n) := by
  rw [modCell, pt_mulVec]
  refine (norm_sum_le ..).trans
    ((Finset.sum_le_card_nsmul _ _ (2 ^ n * successiveMinimum (latticeOf B) n) fun i _ => ?_).trans_eq
    (by simp))
  have fract : |((Int.fract (((lllOf B)⁻¹ *ᵥ x) i) : ℚ) : ℝ)| ≤ 1 :=
    mod_cast Int.abs_fract.trans_le (Int.fract_lt_one _).le
  grw [norm_smul, norm_eq_abs, fract, one_mul, norm_reduced_le h (List.mem_ofFn.2 ⟨i, rfl⟩)]
  gcongr
  exact sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩

/-! ## Lemma 3.2 -/

/-- The law of `bootDraw`, for `r² = w`: the coefficient vector of `y - (y mod 𝒫(L))`. -/
@[expose] noncomputable def boot (B : RatMatrix n n) (w : ℚ) : PMF (Coef n) :=
  (onGrid n (lllOf B).den w).map fun y => latCoef B (y - modCell (lllOf B) y)

variable {S : Interface}

theorem call_bootDraw (K) : (bootDraw (S := S) B (lllOf B) (lllOf B).den w).party.call K = boot B w := by
  simp [bootDraw, boot, PMF.map, Function.comp_def]

open Process in
theorem not_asked_bootDraw {ans y} : ¬(bootDraw (S := S) B C N w).party.Asked ans y := by
  intro o
  obtain o | ⟨_, -, o⟩ := asked_bind.1 (asked_party.1 o)
  exacts [not_asked_sample o, not_asked_step o]

section
variable {α : Type} {t : (ℚ → Text S (Coef n)) → Text S α}

theorem party_bootText (h : HasIndependentColumns B) :
    (bootText B t).party = (t (bootDraw B (lllOf B) (lllOf B).den)).party := by
  simp [bootText, (meets_basisText h).party_unfold]

open Process in
theorem asked_bootText {ans y} (h : (bootText B t).party.Asked ans y) :
    ∃ C : RatMatrix n n, (t (bootDraw B C C.den)).party.Asked ans y := by
  simp only [bootText, bind_eq, party_bind, party_step, ret_bind] at h
  obtain o | ⟨C, -, o⟩ := asked_bind.1 h
  exacts [(not_asked_inside (asked_party.1 o)).elim, ⟨C, o⟩]

open Process in
theorem out_bootText {ans a} (h : (bootText B t).party.CanReturn ans a) :
    ∃ C : RatMatrix n n, (t (bootDraw B C C.den)).party.CanReturn ans a := by
  simp only [bootText, bind_eq, party_bind, party_step, ret_bind] at h
  exact (out_bind.1 h).imp fun _ => And.right

end

open Process in
/-- The samples of one width are drawn without a call. -/
theorem not_asked_bootSamples {ans y} : ¬(bootText (S := S) B fun draw => times N (draw w)).party.Asked ans y :=
  fun h => have ⟨_, h⟩ := asked_bootText h; not_asked_bootDraw (asked_times (party_times .. ▸ h))

open Process in
theorem call_bootSamples (h : HasIndependentColumns B) (K) :
    (bootText (S := S) B fun draw => times N (draw w)).party.call K = (boot B w).samples N := by
  rw [party_bootText h, party_times, call_times, call_bootDraw]

/-- The distance in Lemma 3.2. -/
@[expose] noncomputable def bootErr (n : ℕ) : ℝ := 25 * n ^ 2 / 2 ^ n

theorem point_add (B : RatMatrix n n) (a b : Coef n) : point B (a + b) = point B a + point B b := by
  rw [point, point, point, ← mulVec_add]
  exact congrArg _ (funext fun i => Int.cast_add ..)

theorem real_gauss (h : HasIndependentColumns B) (hr : 0 < r) (c : Coef n) :
    (gauss B r).real c =
      QL.gaussianWeight r (toSpace (point B c)) / gaussianMass r (latticeOf B : Set (EuclideanSpace ℝ (Fin n))) := by
  have point_inj : Function.Injective fun a => toSpace (point B a) :=
    toSpace_injective.comp (point_injective h)
  have := latticeGaussian_real (isLat_latP B) hr 0 ⟨_, point_mem B c⟩
  rw [neg_zero, rhoCoset_zero, sub_zero] at this
  rw [← this, ← PMF.real_map_of_injective _ point_inj, gauss_map_point h hr]
  exact PMF.real_map_of_injective _ Subtype.val_injective ⟨_, point_mem B c⟩

/-- The estimate in Lemma 3.2, for points `x c` of `L` and a rounding `f` that commutes with `L`. -/
theorem tv_round_le {F C : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [AddCommGroup C] [MeasurableSpace C] [DiscreteMeasurableSpace C]
    {L : Submodule ℤ F} (hL : Euclid.IsDiscreteLattice L) (rank : latticeRank L = Module.finrank ℝ F) {x : C → F}
    (mem : ∀ c, x c ∈ L) (hr : 0 < r) {D : PMF C}
    (hD : ∀ c, D.real c = QL.gaussianWeight r (x c) / gaussianMass r (L : Set F)) {f : F → C}
    (hf : Measurable f) (shift : ∀ c y, f (x c + y) = c + f y) (near : ∀ y, ‖x (f y) - y‖ ≤ l) {μ : PMF C}
    (hμ : μ.toMeasure = (gaussianMeasure F r).map f) {t : ℝ} (ht : 0 ≤ t) :
    D.totalVariation μ ≤ π * (2 * l * t + l ^ 2) / r ^ 2 + D.prob {c | t < ‖x c‖} := by
  have discrete : DiscreteTopology L := hL
  have full : IsZLattice ℝ L := ⟨(hL.isFullRankLattice rank).top⟩
  have hl : 0 ≤ l := (norm_nonneg _).trans (near 0)
  set δ := π * (2 * l * t + l ^ 2) / r ^ 2
  have hδ : 0 ≤ δ := by positivity
  have short (c) (hc : ‖x c‖ ≤ t) : (1 - δ) * D.real c ≤ μ.real c := by
    rcases le_total 1 δ with big | small
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (PMF.real_nonneg ..)).trans (PMF.real_nonneg ..)
    have in_ball : f ⁻¹' {c} ⊆ Metric.closedBall (x c) l := fun y (hy : f y = c) =>
      mem_closedBall_iff_norm'.2 (by simpa only [hy] using near y)
    have finite : volume (f ⁻¹' {c}) ≠ ⊤ := ((measure_mono in_ball).trans_lt measure_closedBall_lt_top).ne
    have cell : Euclid.covolume L ≤ volume.real (f ⁻¹' {c}) := by
      refine (ENNReal.ofReal_le_iff_le_toReal finite).1 (Euclid.covol_le_volume fun y => ?_)
      exact ⟨x (c - f y) + y, by simp [shift], by simpa using mem _⟩
    have poisson := rank ▸ pow_div_covol_le_gaussianMass hL hr
    set k := Module.finrank ℝ F with hk
    calc (1 - δ) * D.real c ≤ (1 - δ) * (QL.gaussianWeight r (x c) / (r ^ k / Euclid.covolume L)) := by
          rw [hD]
          gcongr
      _ = Euclid.covolume L * ((1 - δ) * QL.gaussianWeight r (x c) / r ^ k) := by field_simp
      _ ≤ volume.real (f ⁻¹' {c}) * ((1 - δ) * QL.gaussianWeight r (x c) / r ^ k) := by
          gcongr
      _ ≤ ∫ y in f ⁻¹' {c}, QL.gaussianWeight r y / r ^ k := by
          refine setIntegral_ge_of_const_le_real (hf .of_discrete) finite (fun y hy => ?_)
            ((integrable_gaussianWeight hr).div_const _).integrableOn |>.trans_eq' (mul_comm ..)
          gcongr
          exact mul_gaussianWeight_le hr hc (mem_closedBall_iff_norm'.1 (in_ball hy))
      _ = μ.real c := by
          rw [← PMF.pr_singleton, ← PMF.real_toMeasure _ .of_discrete, hμ, map_measureReal_apply hf .of_discrete,
            gaussianMeasure_real_apply hr (hf .of_discrete), hk]
  simpa using PMF.tv_le_add_pr_of_mul_le (A := {c | t < ‖x c‖}) hδ le_rfl fun c hc => by
    simpa using short c (not_lt.1 hc)

/-- The point of the grid `N⁻¹ ℤⁿ` below `y`. -/
private noncomputable def snap (N : ℕ) (y : EuclideanSpace ℝ (Fin n)) : RatVector n :=
  fun i => (⌊(N : ℝ) * y i⌋ : ℤ) / N

private theorem measurable_comp_snap (g : RatVector n → Coef n) : Measurable fun y :
    EuclideanSpace ℝ (Fin n) => g (snap N y) :=
  (measurable_of_countable fun z : Coef n => g fun i => z i / N).comp
    (show Measurable fun (y : EuclideanSpace ℝ (Fin n)) i => ⌊(N : ℝ) * y i⌋ by fun_prop)

private theorem toMeasure_map_onGrid (g : RatVector n → Coef n) :
    ((onGrid n N w).map g).toMeasure = (gaussianMeasure (EuclideanSpace ℝ (Fin n)) √w).map fun y => g (snap N y) := by
  have digits : Measurable fun (y : Fin n → ℝ) i => ⌊(N : ℝ) * y i⌋ := by fun_prop
  have law : (PMF.pi fun _ : Fin n => floorLaw (N * √w) 0).toMeasure =
      (Measure.pi fun _ => realGaussian √w).map fun y i => ⌊(N : ℝ) * y i⌋ := by
    simpa only [zero_add] using toMeasure_pi_floorLaw_mul (fun _ : Fin n => N) (fun _ => √w) fun _ => 0
  rw [onGrid, PMF.map_comp, ← PMF.toMeasure_map _ _ (measurable_of_countable _), law,
    Measure.map_map (measurable_of_countable _) digits, gaussianMeasure_eq_pi,
    Measure.map_map (measurable_comp_snap g) (by fun_prop)]
  rfl

private theorem norm_snap_sub_le (hN : 0 < N) (y : EuclideanSpace ℝ (Fin n)) : ‖toSpace (snap N y) - y‖ ≤ n * (1 / N) :=
  by
  have coord_le (i) : |(toSpace (snap N y) - y) i| ≤ 1 / N := by
    have e : (toSpace (snap N y) - y) i = -(Int.fract (N * y i) / N) := by
      simp only [snap, castPoint_apply, eq_ratCast, Int.fract, PiLp.sub_apply]
      push_cast
      field
    rw [e, abs_neg, abs_div, Nat.abs_cast, abs_of_nonneg (Int.fract_nonneg _)]
    gcongr
    exact (Int.fract_lt_one _).le
  exact (PiLp.norm_le_sqrt_card_mul (by positivity) coord_le).trans
    (by rw [Fintype.card_fin]; gcongr; exact sqrt_natCast_le n)

/-- The grid contains the lattice. -/
private theorem snap_point_add (c : Coef n) (y : EuclideanSpace ℝ (Fin n)) :
    snap C.den (toSpace (point C c) + y) = point C c + snap C.den y := by
  funext i
  have integral : C.den * point C c i = (C.num *ᵥ c) i := by
    simp [point, mulVec, dotProduct, Finset.mul_sum, cast_num, mul_assoc]
  have real : (C.den : ℝ) * (toSpace (point C c) + y) i = (C.num *ᵥ c) i + C.den * y i := by
    rw [PiLp.add_apply, mul_add]
    exact congrArg (· + _) (show (C.den : ℝ) * (point C c i : ℚ) = _ from mod_cast integral)
  simp only [snap, real, Int.floor_intCast_add, Pi.add_apply, Int.cast_add, ← integral]
  field_simp

/-- The grid is fine. -/
private theorem one_div_den_le (h : HasIndependentColumns C) (i : Fin n) :
    1 / (C.den : ℝ) ≤ ‖toSpace (C.col i)‖ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero i)
  have den_pos : (0 : ℝ) < C.den := mod_cast C.den_pos
  have entry : (C.num j i : ℝ) = C.den * C j i := mod_cast C.cast_num j i
  have num_ne : C.num j i ≠ 0 := fun e => hj (by simpa [e, C.den_ne_zero] using C.cast_num j i)
  refine le_trans ?_ (PiLp.norm_apply_le _ j)
  rw [div_le_iff₀' den_pos]
  calc (1 : ℝ) ≤ |(C.num j i : ℝ)| := mod_cast Int.one_le_abs num_ne
    _ = _ := by rw [entry, abs_mul, Nat.abs_cast]; rfl

/-- The constants: `l/r ≤ 2 n/2ⁿ`. -/
private theorem err_le (hn : 1 ≤ n) (hr : 0 < r) (hl : 0 ≤ l) (le : l ≤ 2 * n / 2 ^ n * r) :
    π * (2 * l * (√n * r) + l ^ 2) / r ^ 2 + 1 / 4 ^ n ≤ bootErr n := by
  have ratio : l / r ≤ 2 * n / 2 ^ n := (div_le_iff₀ hr).2 le
  have main : π * (2 * l * (√n * r)) / r ^ 2 ≤ 16 * (n ^ 2 / 2 ^ n) :=
    calc _ = 2 * π * √n * (l / r) := by field_simp
      _ ≤ 2 * 4 * n * (2 * n / 2 ^ n) := by gcongr; exacts [pi_le_four, sqrt_natCast_le n]
      _ = _ := by ring
  have square : π * l ^ 2 / r ^ 2 ≤ 8 * (n ^ 2 / 2 ^ n) :=
    calc _ = π * (l / r) ^ 2 := by field_simp
      _ ≤ 4 * (2 * n / 2 ^ n) ^ 2 := by gcongr; exact pi_le_four
      _ = 16 / 2 ^ n * (n ^ 2 / 2 ^ n) := by ring
      _ ≤ 16 / 2 ^ 1 * (n ^ 2 / 2 ^ n) := by gcongr; exact one_le_two
      _ = _ := by norm_num
  have tail : (1 : ℝ) / 4 ^ n ≤ n ^ 2 / 2 ^ n := by logs
  rw [bootErr, mul_add, add_div, mul_div_assoc 25]
  linarith

/-- Reg09 Lemma 3.2, the distribution of the output. -/
theorem tv_boot_le (h : HasIndependentColumns B) (hn : 1 ≤ n)
    (lt : 2 ^ (2 * n) * successiveMinimum (latticeOf B) n < √w) :
    (boot B w).totalVariation (gauss B √w) ≤ bootErr n := by
  set C := lllOf B
  have hC : HasIndependentColumns C := h.isBasis_lllOf
  have same : latticeOf C = latticeOf B := h.latP_lllOf
  have hr : 0 < √w := lt.trans_le' (by positivity)
  set M := 2 ^ n * successiveMinimum (latticeOf B) n
  have short (i) : ‖toSpace (C.col i)‖ ≤ M :=
    (norm_reduced_le h (List.mem_ofFn.2 ⟨i, rfl⟩)).trans
      (by unfold M; gcongr; exact sqrt_le_self_iff.2 (.inr one_le_two))
  have corner (y) : point B (latCoef B (y - modCell C y)) = y - modCell C y :=
    point_latCoef h (by rw [sub_modCell hC, ← same]; exact point_mem C _)
  let f (y : EuclideanSpace ℝ (Fin n)) : Coef n := latCoef B (snap C.den y - modCell C (snap C.den y))
  have shift (c y) : f (toSpace (point B c) + y) = c + f y := by
    unfold f
    rw [← point_latCoef hC (same.ge (point_mem B c)), snap_point_add, modCell_add hC,
      point_latCoef hC (same.ge (point_mem B c)), add_sub_assoc, ← corner, ← point_add, latCoef_point h,
      latCoef_point h]
  have near (y) : ‖toSpace (point B (f y)) - y‖ ≤ 2 * n * M := by
    have grid : ‖toSpace (snap C.den y) - y‖ ≤ n * M := (norm_snap_sub_le C.den_pos y).trans
      (mul_le_mul_of_nonneg_left ((one_div_den_le hC ⟨0, hn⟩).trans (short _)) n.cast_nonneg)
    have diameter : ‖toSpace (modCell C (snap C.den y))‖ ≤ n * M := norm_modCell_le h _
    rw [corner, map_sub toSpace, sub_right_comm]
    linarith [norm_sub_le (toSpace (snap C.den y) - y) (toSpace (modCell C (snap C.den y)))]
  have wide : 2 * n * M ≤ 2 * n / 2 ^ n * √w :=
    calc 2 * n * M = 2 * n / 2 ^ n * (2 ^ (2 * n) * successiveMinimum (latticeOf B) n) := by
          simp only [M]
          field
      _ ≤ _ := by gcongr
  calc (boot B w).totalVariation (gauss B √w) = (gauss B √w).totalVariation (boot B w) := PMF.tv_comm ..
    _ ≤ π * (2 * (2 * n * M) * (√n * √w) + (2 * n * M) ^ 2) / √w ^ 2 +
          (gauss B √w).prob {c | √n * √w < ‖toSpace (point B c)‖} :=
        tv_round_le (isLat_latP B) (by simpa using h.rk_latP) (point_mem B) hr (real_gauss h hr)
          (measurable_comp_snap fun y => latCoef B (y - modCell C y)) shift near (toMeasure_map_onGrid _)
          (by positivity)
    _ ≤ π * (2 * (2 * n * M) * (√n * √w) + (2 * n * M) ^ 2) / √w ^ 2 + 1 / 4 ^ n := by
        gcongr
        exact pr_gauss_tail h hr
    _ ≤ bootErr n := err_le hn hr (by positivity) wide

end QL.Reg09
