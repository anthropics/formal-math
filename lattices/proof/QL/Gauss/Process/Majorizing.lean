/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import QL.Gauss.Inequality.Concentration
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Integrable
import QL.Gauss.Continuous.Std
import QL.Gauss.Process.Sudakov
import QL.Prob.Tail.Chaining

/-! # Talagrand's majorizing measure theorem, and its form for sets of linear forms -/

namespace QL.Chaining

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-! ## The Gaussian width of a finite set -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function `max_(x ∈ A) ⟨g, x⟩`. -/
noncomputable def supp (A : Finset E) (g : E) : ℝ := ⨆ x : A, ⟪g, (x : E)⟫

theorem le_supp {A : Finset E} {x} (hx : x ∈ A) (g : E) : ⟪g, x⟫ ≤ supp A g :=
  le_ciSup_of_le (Finite.bddAbove_range _) ⟨x, hx⟩ le_rfl

theorem exists_supp {A : Finset E} (hA : A.Nonempty) (g : E) : ∃ x ∈ A, supp A g = ⟪g, x⟫ :=
  have := hA.to_subtype
  have ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x : A => ⟪g, (x : E)⟫)
  ⟨x, x.2, hx.symm⟩

theorem lipschitzWith_supp_sub {A : Finset E} (hA : A.Nonempty) {t : E} {s : NNReal} (hs : ∀ x ∈ A, ‖x - t‖ ≤ s) :
    LipschitzWith s fun g => ⟪g, t⟫ - supp A g := by
  refine .of_le_add_mul _ fun g g' => ?_
  obtain ⟨x, hx, e⟩ := exists_supp hA g'
  have cauchy : ⟪g' - g, x - t⟫ ≤ s * dist g g' := by
    rw [dist_comm, dist_eq_norm, mul_comm]
    exact (real_inner_le_norm ..).trans (by gcongr; exact hs x hx)
  simp only [inner_sub_left, inner_sub_right] at cauchy
  linarith [le_supp hx g]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian width `E max_(x ∈ A) ⟨g, x⟩`. -/
noncomputable def width (A : Finset E) : ℝ := ∫ g, supp A g ∂stdGaussian E

theorem integrable_supp (A : Finset E) : Integrable (supp A) (stdGaussian E) :=
  integrable_iSup fun _ => integrable_inner_stdGaussian _

@[sign] theorem width_nonneg (A : Finset E) : 0 ≤ width A := integral_iSup_inner_nonneg _

theorem width_mono {A B : Finset E} (h : A ⊆ B) : width A ≤ width B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa [width, supp] using width_nonneg B
  exact integral_mono (integrable_supp A) (integrable_supp B) fun g =>
    have ⟨_, hx, e⟩ := exists_supp hA g; e ▸ le_supp (h hx) g

/-- The maxima `Z_i = max_(x ∈ H_i) ⟨g, x - t_i⟩` of `m` families of forms of norm at most `s` are simultaneously not
much below their means. -/
private theorem integral_iSup_width_sub_le {ι : Type} [Fintype ι] [Nonempty ι] (H : ι → Finset E)
    (hH : ∀ i, (H i).Nonempty) (t : ι → E) {s : ℝ} (hs : ∀ i, ∀ x ∈ H i, ‖x - t i‖ ≤ s) :
    ∫ g, ⨆ i, (width (H i) - (supp (H i) g - ⟪g, t i⟫)) ∂stdGaussian E ≤ s * √(2 * log (Fintype.card ι)) := by
  obtain ⟨x, hx⟩ := hH (Classical.arbitrary ι)
  lift s to NNReal using (norm_nonneg _).trans (hs _ x hx)
  have mean i : ∫ g, ⟪g, t i⟫ - supp (H i) g ∂stdGaussian E = -width (H i) := by
    rw [integral_sub (integrable_inner_stdGaussian _) (integrable_supp _), integral_inner_stdGaussian, zero_sub, width]
  refine le_of_eq_of_le ?_ (integral_iSup_sub_le fun i => lipschitzWith_supp_sub (hH i) (hs i))
  simp only [mean]
  congr! 4
  ring

/-! ## Talagrand's majorizing measure theorem, as a comparison of sub-Gaussian with Gaussian processes -/

/-- The width of a union of small sets around separated points. -/
private theorem growth {ι : Type} [Fintype ι] [Nonempty ι] (H : ι → Finset E) (hH : ∀ i, (H i).Nonempty)
    (t : ι → E) (x : E) {a b : ℝ} (ha : 0 < a) (hsep : Pairwise fun i j => a ≤ ‖t i - t j‖)
    (hx : ∀ i, ‖t i - x‖ ≤ 2 * a) (hs : ∀ i, ∀ y ∈ H i, ‖y - t i‖ ≤ a / 256) {A : Finset E} (hA : ∀ i, H i ⊆ A)
    (hb : ∀ i, b ≤ width (H i)) :
    b + a * √(log (Fintype.card ι)) / 45 ≤ width A := by
  have minoration := sudakov t x ha (by positivity) hsep hx
  have concentrated := integral_iSup_width_sub_le H hH t hs
  have int_rest : Integrable (fun g => ⨆ i, (width (H i) - (supp (H i) g - ⟪g, t i⟫))) (stdGaussian E) :=
    integrable_iSup fun i => (integrable_const _).sub ((integrable_supp _).sub (integrable_inner_stdGaussian _))
  have int_supp : Integrable (fun g => supp A g - b) (stdGaussian E) := (integrable_supp A).sub (integrable_const b)
  have compared := integral_mono (integrable_iSup fun i => integrable_inner_stdGaussian (t i)) (int_supp.add int_rest)
      fun g => ciSup_le fun i => by
    have := le_ciSup (f := fun i => width (H i) - (supp (H i) g - ⟪g, t i⟫)) (Finite.bddAbove_range _) i
    obtain ⟨y, hy, e⟩ := exists_supp (hH i) g
    have := le_supp (hA i hy) g
    simp only [Pi.add_apply]
    linarith [hb i]
  rw [integral_add' int_supp int_rest, integral_sub (integrable_supp A) (integrable_const b), integral_const]
    at compared
  simp only [probReal_univ, one_smul] at compared
  have centers : a * √(log (Fintype.card ι)) ≤ 32 * ∫ g, ⨆ i, ⟪g, t i⟫ ∂stdGaussian E :=
    le_of_mul_le_mul_left (by linarith) ha
  have : 0 ≤ a * √(log (Fintype.card ι)) := by positivity
  have root_two : a * √(log (Fintype.card ι)) * √2 ≤ a * √(log (Fintype.card ι)) * 2 := by
    gcongr
    exact sqrt_le_iff.2 (by norm_num)
  rw [sqrt_mul zero_le_two] at concentrated
  unfold width at *
  linarith

/-- The width of the part of `T` near `t`. -/
private noncomputable def near (T : Finset E) (t : E) (r : ℝ) : ℝ := width (T.filter (dist · t ≤ r))

/-- The potential: the widths of the parts of `T` near `t`, at eleven scales. -/
private noncomputable def potential (T : Finset E) (t : E) (ρ : ℝ) : ℝ :=
  270 * ∑ j ∈ Finset.range 11, near T t (4 * ρ / 2 ^ j) + 4 * ρ

omit [BorelSpace E] in
private theorem potential_sub (T : Finset E) (t : E) (ρ : ℝ) :
    potential T t ρ - potential T t (ρ / 2) = 270 * (near T t (4 * ρ) - near T t (ρ / 2 / 256)) + 2 * ρ := by
  have h := Finset.sum_range_sub' (fun j => near T t (4 * ρ / 2 ^ j)) 11
  have e (j : ℕ) : 4 * (ρ / 2) / 2 ^ j = 4 * ρ / 2 ^ (j + 1) := by ring
  rw [Finset.sum_sub_distrib, show 4 * ρ / 2 ^ 11 = ρ / 2 / 256 by ring, pow_zero, div_one] at h
  simp only [potential, e, ← h]
  ring

/-- The potential pays for the balls of the greedy cover. -/
private theorem labeled (T : Finset E) : Labeled T (potential T) := by
  intro x _ ρ hρ
  obtain ⟨m, c, hc, hsep, hcov⟩ :=
    greedy (T.filter (dist · x ≤ ρ)) (near T · (ρ / 2 / 256)) (a := ρ / 2) (by positivity)
  simp only [Finset.mem_filter] at hc hcov
  refine ⟨m, c, hc, fun t ht htx => ?_⟩
  obtain ⟨i, hi, hd, hφ⟩ := hcov t ⟨ht, htx⟩
  refine ⟨i, hi, hd, ?_⟩
  have hj (j : Fin (i + 1)) : j.1 < m := by omega
  have key : near T t (ρ / 2 / 256) + _ ≤ near T t (4 * ρ) :=
    growth (fun j : Fin (i + 1) => T.filter (dist · (c j) ≤ ρ / 2 / 256))
      (fun j => ⟨c j, by simp [(hc _ (hj j)).1]; positivity⟩) (fun j => c j) x (a := ρ / 2) (by positivity)
      (fun j k h => (hsep _ (hj j) _ (hj k) (Fin.val_ne_of_ne h)).le.trans_eq (dist_eq_norm ..))
      (fun j => by linarith [(hc _ (hj j)).2, dist_eq_norm (c j) x])
      (fun j y hy => dist_eq_norm y _ ▸ (Finset.mem_filter.1 hy).2)
      (fun j y hy => by
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, by linarith [hy.2, (hc _ (hj j)).2, dist_triangle4 y (c j) x t, dist_comm x t]⟩)
      fun j => hφ j (by omega)
  rw [Fintype.card_fin] at key
  push_cast at key
  have log_succ : (0 : ℝ) ≤ log (i + 1) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have root_le : √(log ((i + 1) * (i + 2))) ≤ 3 / 2 * √(log (i + 1)) + 1 := by
    have log_le : log ((i + 1) * (i + 2)) ≤ log ((i + 1) * ((i + 1) * 2)) := by
      gcongr; linarith [Nat.cast_nonneg (α := ℝ) i]
    rw [log_mul (y := _ * 2) (by positivity) (by positivity), log_mul (y := 2) (by positivity) (by positivity)]
      at log_le
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_sqrt log_succ, sqrt_nonneg (log (i + 1)), log_le_sub_one_of_pos two_pos]
  rw [potential_sub]
  nlinarith [mul_le_mul_of_nonneg_left root_le hρ.le]

private theorem dist_le_width {T : Finset E} {x y : E} (hx : x ∈ T) (hy : y ∈ T) : dist y x ≤ 20 * width T := by
  rcases eq_or_ne y x with rfl | h
  · simpa using width_nonneg T
  have apart : 0 < ‖y - x‖ := by simpa [sub_eq_zero]
  have minoration := sudakov (fun b : Bool => if b then y else x) x apart apart
    (by rintro (_ | _) (_ | _) <;> simp [norm_sub_rev x y]) (by rintro (_ | _) <;> simp)
  have compared := integral_mono (integrable_iSup fun b : Bool => integrable_inner_stdGaussian (if b then y else x))
      (integrable_supp T)
    fun g => ciSup_le fun b => le_supp (by split_ifs <;> assumption) g
  have root_log : 4 / 5 ≤ √(log 2) := le_sqrt_of_sq_le (by linarith [log_two_gt_d9])
  simp only [Fintype.card_bool, Nat.cast_ofNat] at minoration
  rw [dist_eq_norm, width]
  refine le_of_mul_le_mul_left ?_ apart
  nlinarith [mul_le_mul_of_nonneg_left root_log (sq_nonneg ‖y - x‖), mul_le_mul_of_nonneg_left compared apart.le]

/-- The comparison of [LMPV17, Theorem 4.1] for finite `T`, with the constant `C = 6180`: for every process `(Y_x)`
indexed by `T ⊂ E` with `‖Y_x - Y_y‖_ψ₂ ≤ M ‖x - y‖` we have `E sup_(x,y) |Y_x - Y_y| ≤ C M E sup_x ⟨g, x⟩`, where `g`
is a standard Gaussian vector. That `‖X‖_ψ₂ = inf {r > 0 | E exp(X²/r²) ≤ 2}` is at most `ρ` says that
`E exp(X²/r²) ≤ 2` for all `r > ρ`. For infinite `T` see `majorizing_inner`. -/
public theorem majorizingBound (T : Finset E) (Y : E → Ω → ℝ) {M : ℝ} (hM : 0 ≤ M) (hm : ∀ x ∈ T, Measurable (Y x))
    (hY : ∀ x ∈ T, ∀ y ∈ T, ∀ r, M * ‖x - y‖ < r → ∫⁻ a, .ofReal (exp ((Y x a - Y y a) ^ 2 / r ^ 2)) ∂μ ≤ 2) :
    ∫⁻ a, .ofReal (⨆ p : T × T, |Y p.1 a - Y p.2 a|) ∂μ ≤
      .ofReal (6180 * M * ∫ g, ⨆ x : T, ⟪g, (x : E)⟫ ∂stdGaussian E) := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  change _ ≤ ENNReal.ofReal (6180 * M * width T)
  have lim : Tendsto (fun ε => ENNReal.ofReal ((M + ε) * (6180 * width T + 12 * ε))) (𝓝[>] 0)
      (𝓝 (.ofReal (6180 * M * width T))) :=
    ENNReal.tendsto_ofReal ((Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  refine (chaining (labeled T) (fun t _ ρ hρ => ?_) (M := M + ε) (by positivity) hm
    (fun y hy z hz r hr h => hY y hy z hz _ ?_)
    hx (ρ := 20 * width T + ε) (B := 270 * (11 * width T) + 4 * (20 * width T + ε)) (by positivity)
    (fun t ht => by linarith [dist_le_width hx ht]) fun t _ => ?_).trans_eq (by congr 1; ring)
  · have := Finset.sum_nonneg (s := .range 11) fun j _ => show 0 ≤ near T t (4 * ρ / 2 ^ j) from width_nonneg _
    unfold potential; positivity
  · rw [dist_eq_norm] at h
    nlinarith [mul_le_mul_of_nonneg_left h hM, mul_pos hε hr]
  · unfold potential
    gcongr
    exact (Finset.sum_le_card_nsmul _ _ (width T) fun j _ => width_mono (Finset.filter_subset ..)).trans_eq (by simp)

variable {A : Ω → E} {M : ℝ}

/-- [LMPV17, Theorem 4.1] for a process `X_v = ⟨A, v⟩` indexed by a set `T ∋ 0` of vectors, whose increments have
`ψ₂`-norm at most `M ‖v - v'‖`: `E sup |X_v| ≤ C M E sup ⟨g, v⟩` for a standard Gaussian vector `g`. -/
public theorem majorizing_inner {T : Set E} (h0 : 0 ∈ T) (mA : Measurable A) (hM : 0 ≤ M)
    (hψ : ∀ v ∈ T, ∀ v' ∈ T, ∀ r, M * ‖v - v'‖ < r → ∫⁻ a, .ofReal (exp ((⟪A a, v⟫ - ⟪A a, v'⟫) ^ 2 / r ^ 2)) ∂μ ≤ 2) :
    ∫⁻ a, ⨆ v ∈ T, .ofReal |⟪A a, v⟫| ∂μ ≤ .ofReal (6180 * M) * ∫⁻ g, ⨆ v ∈ T, .ofReal ⟪g, v⟫ ∂stdGaussian E := by
  classical
  have : Nonempty T := ⟨0, h0⟩
  let u := TopologicalSpace.denseSeq T
  let F (m : ℕ) : Finset E := insert 0 ((Finset.range m).image fun i => (u i).1)
  have hF (m) : ∀ v ∈ F m, v ∈ T := by
    simp only [F, Finset.mem_insert, Finset.mem_image]
    rintro v (rfl | ⟨i, -, rfl⟩)
    exacts [h0, (u i).2]
  have hF0 (m) : 0 ∈ F m := Finset.mem_insert_self ..
  have hA (v) : Measurable fun a => ⟪A a, v⟫ := (by fun_prop : Continuous fun x => ⟪x, v⟫).measurable.comp mA
  have hU (a) : ⨆ v ∈ T, ENNReal.ofReal |⟪A a, v⟫| ≤ ⨆ m, ⨆ v ∈ F m, .ofReal |⟪A a, v⟫| :=
    iSup₂_le fun v hv => le_of_forall_lt fun t ht => by
      obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq T).exists_mem_open
        (s := {w : T | t < .ofReal |⟪A a, w.1⟫|})
        (isOpen_lt continuous_const (ENNReal.continuous_ofReal.comp (by fun_prop))) ⟨⟨v, hv⟩, ht⟩
      exact hi.trans_le (le_iSup_of_le (i + 1) (le_iSup₂_of_le (u i).1
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp))) le_rfl))
  refine (lintegral_mono hU).trans ((lintegral_iSup (fun m => .biSup _ (F m).countable_toSet fun v _ =>
    (continuous_abs.measurable.comp (hA v)).ennreal_ofReal) fun m n hmn a => biSup_mono fun v hv =>
      Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.range_mono hmn)) hv).trans_le
    (iSup_le fun m => ?_))
  have key := majorizingBound (μ := μ) (F m) (fun v a => ⟪A a, v⟫) hM (fun v _ => hA v) fun x hx y hy =>
    hψ x (hF m x hx) y (hF m y hy)
  refine le_trans (lintegral_mono fun a => iSup₂_le fun v hv => ?_) (key.trans ?_)
  · refine ENNReal.ofReal_le_ofReal (le_ciSup_of_le (Finite.bddAbove_range _) (⟨v, hv⟩, ⟨0, hF0 m⟩) ?_)
    simp
  · rw [ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ((ofReal_integral_le (integrable_supp (F m))).trans (lintegral_mono fun g => ?_)) _
    obtain ⟨x, hx, attained⟩ := exists_supp ⟨0, hF0 m⟩ g
    exact le_iSup₂_of_le x (hF m x hx) (ENNReal.ofReal_le_ofReal attained.le)

/-- PAPER. [LMPV17, Theorem 4.1], as the proof of P01 Lemma 29.11 applies it: for a process `X_v = v(A)` indexed by a
set `T ∋ 0` of linear forms, whose increments have `ψ₂`-norm at most `M ‖v - v'‖`; `C = 6180`. -/
public theorem majorizing_forms {Ω E : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A : Ω → E} {M : ℝ} {T : Set (StrongDual ℝ E)} (h0 : 0 ∈ T) (mA : Measurable A) (hM : 0 ≤ M)
    (hψ : ∀ v ∈ T, ∀ v' ∈ T, ∀ r, M * ‖v - v'‖ < r → ∫⁻ a, .ofReal (exp ((v (A a) - v' (A a)) ^ 2 / r ^ 2)) ∂μ ≤ 2) :
    ∫⁻ a, ⨆ v ∈ T, .ofReal |v (A a)| ∂μ ≤ .ofReal (6180 * M) * ∫⁻ g, ⨆ v ∈ T, .ofReal (v g) ∂stdGaussian E := by
  have e (x v) : inner ℝ x ((InnerProductSpace.toDual ℝ E).symm v) = v x := by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simpa only [iSup_image, e] using majorizing_inner (μ := μ) (T := (InnerProductSpace.toDual ℝ E).symm '' T)
    ⟨0, h0, map_zero _⟩ mA hM <| by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ r hr
      rw [← map_sub, LinearIsometryEquiv.norm_map] at hr
      simpa only [e] using hψ v hv v' hv' r hr

end QL.Chaining
