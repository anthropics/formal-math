/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Decoder.Coupling
import QL.P02.Background.Basic
import QL.Analysis.Matrix.OpNorm
import QL.Prob.Tail.Fractions
import QL.Num.Logs.Basic
import QL.Text.Alg.Semantics.Walk
import QL.Prob.Pmf.Bits
import QL.Prob.Tail.Chebyshev
import QL.Prob.Coupling.LiftsLaw

/-! # Paper 2, Section 21.2 and Appendix B.2: medians of means -/

public section

namespace QL.P02

open Real MeasureTheory ProbabilityTheory Euclid Matrix Alg
open scoped InnerProductSpace

/-! ## Definition 21.4 and Lemma 21.5: medians of means -/

section
variable {E : Type} [NormedAddCommGroup E]

/-- Two properties that each hold for more than half of the members of a list hold for a common member. -/
private theorem exists_of_majorities {W : Type} {l : List W} {f g : W → Bool} (hf : l.length < 2 * l.countP f)
    (hg : l.length < 2 * l.countP g) : ∃ y ∈ l, f y ∧ g y := by
  by_contra! apart
  have le : l.countP f ≤ l.countP fun y => !g y := List.countP_mono_left fun y hy h => by simpa using apart y hy h
  have total : l.length = l.countP g + l.countP fun y => !g y := by simpa using List.length_eq_countP_add_countP g
  omega

/-- The last step of the proof of Lemma 21.5. -/
theorem dist_median_le {W : Type} [Zero W] {near : W → W → Prop} {f : W → E} {e : ℝ}
    (hn : ∀ x y, near x y ↔ dist (f x) (f y) ≤ 2 * e) {l : List W} {z : E} {good : W → Bool}
    (hg : ∀ x, good x → dist (f x) z ≤ e) (most : l.length < 2 * l.countP good) :
    dist (f (median near l)) z ≤ 3 * e ∧ median near l ∈ l := by
  classical
  obtain ⟨x₀, mem₀, good₀⟩ : ∃ x ∈ l, good x := List.countP_pos_iff.1 (by omega)
  have central : l.length < 2 * l.countP fun y => near x₀ y := by
    refine most.trans_le (Nat.mul_le_mul_left 2 (List.countP_mono_left fun y _ good_y => ?_))
    rw [decide_eq_true_eq, hn]
    linarith [dist_triangle_right (f x₀) (f y) z, hg _ good₀, hg _ good_y]
  obtain ⟨x, found⟩ := Option.isSome_iff_exists.1
    ((List.find?_isSome (p := fun x => l.length < 2 * l.countP fun y => near x y)).2 ⟨x₀, mem₀, decide_eq_true central⟩)
  have central_x := List.find?_some found
  obtain ⟨y, -, near_y, good_y⟩ := exists_of_majorities (of_decide_eq_true central_x) most
  rw [median, found, Option.getD_some]
  refine ⟨?_, List.mem_of_find?_eq_some found⟩
  linarith [dist_triangle (f x) (f y) z, (hn x y).1 (of_decide_eq_true near_y), hg y good_y]

theorem median_mem_or {W : Type} [Zero W] (near : W → W → Prop) (l : List W) :
    median near l ∈ l ∨ median near l = 0 := by
  unfold median
  cases h : List.find? _ l with
  | none => exact .inr rfl
  | some x => exact .inl (List.mem_of_find?_eq_some h)

private theorem measurable_median [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {e : ℝ} {X : Type}
    [MeasurableSpace X] (l : List (X → E)) (hl : ∀ f ∈ l, Measurable f) :
    Measurable fun x => median (fun y z => dist y z ≤ 2 * e) (l.map (· x)) := by
  have count (l : List (X → E)) (hl : ∀ f ∈ l, Measurable f) {f : X → E} (hf : Measurable f) :
      Measurable fun x => (l.map (· x)).countP fun y => dist (f x) y ≤ 2 * e := by
    induction l with
    | nil => exact measurable_const
    | cons g l ih =>
      simp only [List.map_cons, List.countP_cons, decide_eq_true_eq]
      rw [List.forall_mem_cons] at hl
      exact (ih hl.2).add (.ite (measurableSet_le (hf.dist hl.1) measurable_const) measurable_const measurable_const)
  have find (l' : List (X → E)) (hl' : ∀ f ∈ l', Measurable f) : Measurable fun x => ((l'.map (· x)).find? fun y =>
      decide (l.length < 2 * (l.map (· x)).countP fun z => dist y z ≤ 2 * e)).getD 0 := by
    induction l' with
    | nil => exact measurable_const
    | cons g l' ih =>
      rw [List.forall_mem_cons] at hl'
      have central : MeasurableSet {x | l.length < 2 * (l.map (· x)).countP fun z => dist (g x) z ≤ 2 * e} :=
        measurableSet_lt measurable_const ((count l hl hl'.1).const_mul 2)
      convert @Measurable.ite _ _ _ _ _ _ _ (Classical.decPred _) central hl'.1 (ih hl'.2) using 2 with x
      rw [List.map_cons, List.find?_cons]
      split_ifs with h
      · rw [decide_eq_true h]; rfl
      · rw [decide_eq_false h]
  simpa only [median, List.length_map] using find l hl

variable {v e p : ℝ} {a N : ℕ}

/-- The second step of the proof of Lemma 21.5 (Hoeffding's inequality). -/
private theorem pr_majority_le (hp : 0 < p) (ha : 32 * log (1 / p) ≤ a) :
    (PMF.pi fun _ : Fin a => PMF.bernoulliReal (3 / 8)).prob {b | 2 * (Finset.univ.filter (b · = false)).card ≤ a} ≤
      p := by
  have bad : (PMF.bernoulliReal (3 / 8)).prob {b | ¬b = false} ≤ 1 / 2 - 1 / 8 := by
    simpa using (PMF.pr_bernoulliReal (x := 3 / 8) (by norm_num)).trans_le (by norm_num)
  have hoeffding := PMF.pr_pi_minority (fun _ : Fin a => PMF.bernoulliReal (3 / 8)) (by norm_num) fun _ => bad
  rw [Fintype.card_fin] at hoeffding
  have tail : exp (-a / 32) ≤ p := by
    rw [one_div, log_inv] at ha
    exact (le_log_iff_exp_le hp).1 (by linarith)
  exact hoeffding.trans (tail.trans_eq' (congrArg _ (by ring)))

/-- The second and the last step of the proof of Lemma 21.5. -/
theorem pr_median_far {M : Type} [Zero M] {φ : M → E} {near : M → M → Prop} {A : Fin a → Expect M}
    (hA : ∀ j, (A j).Affine) (hn : ∀ x y, near x y ↔ dist (φ x) (φ y) ≤ 2 * e) (hp : 0 < p)
    (ha : 32 * log (1 / p) ≤ a) {z : E} (one : ∀ j, ((A j).pr fun y => e < dist (φ y) z) ≤ .ofReal (3 / 8)) :
    ((Expect.seq A).pr fun y => 3 * e < dist (φ (median near (List.ofFn y))) z) ≤ .ofReal p := by
  have heads : PMF.bernoulliReal (3 / 8) true = .ofReal (3 / 8) := by
    rw [← PMF.pr_bernoulliReal (x := 3 / 8) (by norm_num), PMF.ofReal_pr, PMF.toOuterMeasure_apply_singleton,
      PMF.pr_bernoulliReal]
    norm_num
  have coins := Lifts.seq (fun j => (hA j).sub) le_rfl fun j => Lifts.of_pr_le (hA j) ((one j).trans heads.ge)
  have count (y : Fin a → M) (b : Fin a → Bool) (h : ∀ j, e < dist (φ (y j)) z → b j = true) :
      (Finset.univ.filter (b · = false)).card ≤ (List.ofFn y).countP fun y => dist (φ y) z ≤ e := by
    rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
    exact Finset.card_le_card (t := Finset.univ.filter _) fun j hj => by simpa using mt (h j) (by simpa using hj)
  have near_of_majority (y : Fin a → M) (b : Fin a → Bool) (h : ∀ j, e < dist (φ (y j)) z → b j = true)
      (most : a < 2 * (Finset.univ.filter (b · = false)).card) : dist (φ (median near (List.ofFn y))) z ≤ 3 * e := by
    have majority : (List.ofFn y).length < 2 * (List.ofFn y).countP fun y => dist (φ y) z ≤ e := by
      rw [List.length_ofFn]
      linarith [count y b h]
    exact (dist_median_le hn (fun _ => of_decide_eq_true) majority).1
  refine (coins.expect_pr_le (B := {b | 2 * (Finset.univ.filter (b · = false)).card ≤ a}) .of_discrete
    fun y b h far => not_lt.1 (mt (near_of_majority y b h) far.not_ge)).trans ?_
  rw [← PMF.toMeasure_pi, ← ofReal_measureReal, PMF.real_toMeasure _ .of_discrete]
  simpa using ENNReal.ofReal_le_ofReal (pr_majority_le hp ha)

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ζ : Measure E}
  [IsProbabilityMeasure ζ] (int : Integrable (fun z => ‖z‖ ^ 2) ζ) (le : ∫ z, ‖z‖ ^ 2 ∂ζ ≤ v)
include int le

variable (hv : 0 < v) (he : 0 < e) (hN : 5 * v / e ^ 2 ≤ N)
include hv he hN

/-- The first step of the proof of Lemma 21.5 (Chebyshev's inequality). -/
theorem batch_far_le :
    (Measure.pi fun _ : Fin N => ζ).real {x | 0.9 * e < dist ((N : ℝ)⁻¹ • ∑ j, x j) (∫ z, z ∂ζ)} ≤ 1 / 4 := by
  have pos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have memLp (_ : Fin N) : MemLp id 2 ζ := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 int
  have variance : ∫ x : Fin N → E, ‖∑ j, x j - (N : ℝ) • ∫ z, z ∂ζ‖ ^ 2 ∂(Measure.pi fun _ => ζ) ≤ N * v := by
    refine (integral_pi_norm_sum_sub_sq memLp _).trans_le ?_
    simpa [Nat.cast_smul_eq_nsmul, ← mul_sub] using
      mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans le) N.cast_nonneg
  have scale (x : Fin N → E) : ‖∑ j, x j - (N : ℝ) • ∫ z, z ∂ζ‖ = N * dist ((N : ℝ)⁻¹ • ∑ j, x j) (∫ z, z ∂ζ) := by
    rw [dist_eq_norm, ← norm_smul_of_nonneg pos.le, smul_sub, smul_inv_smul₀ pos.ne']
  have chebyshev := measureReal_le_norm_le (X := fun x : Fin N → E => ∑ j, x j - (N : ℝ) • ∫ z, z ∂ζ)
    (((memLp_pi_sum memLp).sub (memLp_const _)).integrable_norm_pow two_ne_zero) (ε := N * (0.9 * e)) (by positivity)
  refine (measureReal_mono fun x far => (mul_le_mul_of_nonneg_left (le_of_lt far) pos.le).trans_eq (scale x).symm).trans
    (chebyshev.trans ((div_le_iff₀ (by positivity)).2 (variance.trans ?_)))
  logs

/-- The mean of a batch is within `0.9 ε + γ` of `E Z` except with probability `1/4 + δ`, if it is within `γ` of a mean
of independent copies of `Z` except with probability `δ`. -/
theorem pr_batch_far {M : Type} {φ : M → E} {A : Expect M} {γ δ : ℝ} (h0 : 0 ≤ δ)
    (close : Lifts A (Measure.pi fun _ : Fin N => ζ) (fun y x => dist (φ y) ((N : ℝ)⁻¹ • ∑ j, x j) ≤ γ) δ) :
    (A.pr fun y => 0.9 * e + γ < dist (φ y) (∫ z, z ∂ζ)) ≤ .ofReal (1 / 4 + δ) := by
  refine (close.expect_pr_le (B := {x | 0.9 * e < dist ((N : ℝ)⁻¹ • ∑ j, x j) (∫ z, z ∂ζ)})
    (measurableSet_lt measurable_const (by fun_prop)) fun y x h far => ?_).trans ?_
  · exact Set.mem_ofPred.2 (by linarith [dist_triangle (φ y) ((N : ℝ)⁻¹ • ∑ j, x j) (∫ z, z ∂ζ)])
  · grw [ENNReal.ofReal_add (by norm_num) h0, ← ofReal_measureReal, batch_far_le int le hv he hN]

variable (hp : 0 < p)
include hp

/-- P02 Lemma 21.5, in the form that the algorithms use: the batches are given by their (upper) expectations, and their
means are those of independent copies of `Z`, up to the distance `1/8`. -/
theorem pr_boost {M : Type} [Zero M] {φ : M → E} {near : M → M → Prop} {A : Fin a → Expect M} (hA : ∀ j, (A j).Affine)
    (hn : ∀ x y, near x y ↔ dist (φ x) (φ y) ≤ 2 * e) (ha : 32 * log (1 / p) ≤ a) (close : ∀ j, Lifts (A j)
      (Measure.pi fun _ : Fin N => ζ) (fun y x => dist (φ y) ((N : ℝ)⁻¹ • ∑ j, x j) ≤ 0) (1 / 8)) :
    ((Expect.seq A).pr fun y => 3 * e < dist (φ (median near (List.ofFn y))) (∫ z, z ∂ζ)) ≤ .ofReal p := by
  have chebyshev (j) : ((A j).pr fun y => 0.9 * e < dist (φ y) (∫ z, z ∂ζ)) ≤ .ofReal (1 / 4 + 1 / 8) := by
    simpa only [add_zero] using pr_batch_far int le hv he hN (by norm_num) (close j)
  refine pr_median_far hA hn hp ha fun j =>
    ((hA j).pr_mono fun y far => ?_).trans ((chebyshev j).trans_eq (by norm_num))
  linarith

omit hN int le hv he hp in
/-- PAPER. P02 Lemma 21.5, as printed; `ζ` is the distribution of `Z` and `β i` that of the `i`-th batch. -/
theorem boost {ζ : Measure E} [IsProbabilityMeasure ζ] (int : Integrable (fun z => ‖z‖ ^ 2) ζ)
    (le : ∫ z, ‖z‖ ^ 2 ∂ζ ≤ v) (hv : 0 < v) (he : 0 < e) (hp : 0 < p) (_hp' : p < 1)
    (β : Fin ⌈32 * log (1 / p)⌉₊ → Measure (Fin ⌈5 * v / e ^ 2⌉₊ → E)) [∀ i, IsProbabilityMeasure (β i)]
    (close : ∀ i, (β i).totalVariation (Measure.pi fun _ => ζ) ≤ 1 / 8) :
    (Measure.pi β).real {x | 3 * e < dist (medianOfMeans e x) (∫ z, z ∂ζ)} ≤ p := by
  let mean (y : Fin ⌈5 * v / e ^ 2⌉₊ → E) : E := (⌈5 * v / e ^ 2⌉₊ : ℝ)⁻¹ • ∑ j, y j
  have coupled (i) : Lifts (fun f => lintegral (β i) (f ∘ mean)) (Measure.pi fun _ => ζ)
      (fun y x => dist y (mean x) ≤ 0) (1 / 8) := by
    refine (((Lifts.refl (β i)).of_tv le_rfl (close i)).comap mean ?_).le (zero_add _).le
    rintro _ x rfl
    rw [dist_self]
  have key := pr_boost int le hv he (Nat.le_ceil _) hp (φ := id) (near := fun y z => dist y z ≤ 2 * e)
    (fun i => (Expect.affine_lintegral (β i)).comap mean) (fun _ _ => .rfl) (Nat.le_ceil _) coupled
  have meas : Measurable fun x : Fin ⌈32 * log (1 / p)⌉₊ → Fin ⌈5 * v / e ^ 2⌉₊ → E => medianOfMeans e x := by
    simpa only [List.map_ofFn] using! measurable_median (e := e)
      (List.ofFn fun i (x : Fin ⌈32 * log (1 / p)⌉₊ → _) => mean (x i))
      (List.forall_mem_ofFn_iff.2 fun i => by fun_prop)
  refine ENNReal.toReal_le_of_le_ofReal hp.le (le_trans ?_ key)
  rw [← Expect.pr_lintegral _ (measurableSet_lt measurable_const (meas.dist measurable_const))]
  exact (Expect.lintegral_pi_le_seq β _).trans_eq (by rw [Expect.pr, ← Expect.seq_comap]; rfl)

end

/-! ## Section 21.2 and Appendix B.2: the medians of means of the algorithms -/

/-! ### One number that bounds the parameters -/

/-- The number `W` bounds the parameters. -/
structure Bounds (n m : ℕ) (α δ W : ℝ) : Prop where
  n_ge : (16 : ℝ) ≤ n
  m_ge : (1 : ℝ) ≤ m
  len : 2 * 10 ^ 5 * n ^ 3 * m * lenH m δ α ≤ varpi δ * W
  cube : 10 ^ 5 * n ^ 3 * m ≤ W
  alphaUp : alphaUp m δ α ≤ 2 * W

namespace Bounds

variable {n m : ℕ} {α δ W : ℝ} (h : Bounds n m α δ W)
include h

theorem sq_succ_le : 3 * (n + 1) ^ 2 ≤ W := by logs [h.cube, h.n_ge, h.m_ge]

theorem K0_le : K0 m n ≤ W := by logs [K0, h.cube, h.n_ge, h.m_ge]

theorem two_mul_le : 2 * (n + 1) ≤ W := by logs [h.sq_succ_le]

theorem n_le : n + 1 ≤ W := by linarith [h.two_mul_le, h.n_ge]

theorem m_le : m ≤ W := by logs [h.cube, h.n_ge, h.m_ge]

theorem ge : 10 ^ 6 ≤ W := by logs [h.cube, h.n_ge, h.m_ge]

end Bounds

section
variable {n m : ℕ} {α δ ε η χ₀ h W H : ℝ} (hc : Conv n m α δ ε η χ₀ h)
include hc

private theorem Conv.alphaUp_le (len : 10 ^ 5 * n ^ 3 * m * lenH m δ α ≤ δ * W) : alphaUp m δ α ≤ 2 * W := by
  have one_le := hc.one_le_lenH
  have W_pos : 0 < W := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) len) hc.δ_pos.le
  have W_ge : 10 ^ 5 * lenH m δ α ≤ W := by logs [hc.δ_le]
  have ratio : log (4 * m / δ) ≤ W / 2 := by logs
  have log_α : -log α ≤ lenH m δ α := by logs [lenH]
  have log_le : log (4 * m / (δ * α)) ≤ W ^ 2 := by logs
  unfold alphaUp
  gcongr
  exact sqrt_le_iff.2 ⟨by linarith, log_le⟩

theorem Conv.large (hH : 0 ≤ H) : Bounds n m α δ (ε⁻¹ + H) := by
  have len : 2 * 10 ^ 5 * n ^ 3 * m * lenH m δ α ≤ varpi δ * (ε⁻¹ + H) := by logs [hc.eps_mul_lenH_le]
  have len' : 10 ^ 5 * n ^ 3 * m * lenH m δ α ≤ δ * (ε⁻¹ + H) := by
    unfold varpi at len
    logs
  exact ⟨hc.n_real, hc.m_real, len, by logs [hc.one_le_lenH, hc.δ_le], hc.alphaUp_le len'⟩

/-- All error widths lie in `[α/2, 2 α⁺]`. -/
theorem Conv.width_mem {μ : ℝ} (hμ : μ ∈ Set.Icc 0 (h + η)) : exp μ * χ₀ ∈ Set.Icc (α / 2) (2 * alphaUp m δ α) := by
  have η_le : η ≤ 1 / 10 ^ 5 := hc.η_le_small
  exact ⟨by logs [hc.le_χ, hc.η_nonneg], by logs [hc.h_le, hc.χ_le, lenH]⟩

variable (hW : Bounds n m α δ W)
include hW

private theorem Conv.one_le_ray : 1 ≤ theta0 δ h / (24000 * n ^ 2) * W ^ 2 := by
  unfold theta0
  logs [hW.len, hW.ge, hc.h_le_mul, hc.one_le_lenH]

private theorem Conv.one_le_path : 1 ≤ varpi δ / (300 * n ^ 2) * W ^ 2 := by
  logs [hW.len, hW.ge, hc.one_le_lenH]

end

/-! ### Families of parameter triples -/

private theorem count_le {m N c t : ℕ} {W : ℝ} (hW : 10 ^ 6 ≤ W) (hm : m ≤ W) (hN : N ≤ W ^ 9) (hc : c ≤ 2)
    (h : t ≤ 2 * Nat.clog 2 (32 * (N * c))) : N + vecCount m N c t ≤ W ^ 20 := by
  have tries : t ≤ W ^ 9 := by logs
  logs [vecCount]

variable {K : Type} [Field K] [LinearOrder K] {S : Interface} {n k m q p c : ℕ} {X : Submodule ℤ (Vec (Fin n))}
  {O : Over X k q} {T : Test k m q p} {E : Fn S} {ans : AllowedAnswers S} {samp : K → Alg S (QVec n)}
  {law : K → PMF (QVec n)} {D : Draws S K k m q p} {ε η H W : ℝ} {P : Setup K n O.k' q} {F : Fam K n} {a b : Type}
  [Fintype a] [Fintype b] {stat : List (KMat K n) → Matrix a b K} {v e p₀ : K}

section
variable [FloorRing K] (hE : Upper E ans) {μ ν} (bit : Law E D.bit μ) (rerand : Law E D.rerand ν)
  (run : ∀ y, Law E (D.run y) (T.law y)) {k' : ℕ} {lab : QVec n → Fin k' → ZMod q} {τ : K}
include hE bit rerand run

private theorem wp_firstAccepting_ahead [Enc K] (t : ℕ) (σ χ : K) (u : Fin n → K) (g) :
    (rep t (drawExp D samp σ χ)).wp E 0 (fun xs => ((firstAccepting lab τ p σ χ u xs).subst D.run).wp E 0 g) ≤
      (acceptedScore D samp lab τ t σ χ u).wp E 0 g := by
  have hE' := hE.subst (S' := testSig k m q p) (h := D.run)
  simp only [firstAccepting, acceptedScore, wp_subst, wp_bind, rep]
  induction t with
  | zero => simp [hE.wp_mapA_nil, wp_forEachUntil_nil hE'.good, hE.wp_tries_zero]
  | succ t ih =>
    simp only [List.replicate_succ, hE.wp_mapA_cons, wp_forEachUntil_cons hE'.good, zero_add, wp_bind, wp_pure,
      hE.wp_tries_succ]
    rw [wp_experiment hE bit rerand run]
    refine wp_mono hE.good fun x _ => ?_
    refine (hE.wp_swap (run (expQuery lab p u x.1.1 x.2.2)) _).trans (wp_mono hE.good fun accepts _ => ?_)
    split
    exacts [wp_le_const fun _ _ => le_rfl, ih]

/-- The random choices of a median of means may be made in advance, as in `Dec_ω`. -/
theorem Setup.wp_estimate_ahead [Enc K] [Enumeration a] [Enumeration b] [Enc a] [Enc b] (P : Setup K n k' q)
    (F : Fam K n) (g) :
    (drawMom P.A D samp v e p₀ c F.h F.σ₀ F.χ).wp E 0
      (fun ω => ((estimate P.lab P.τ p F stat e ω).subst D.run).wp E 0 g) ≤
      (P.estimateNow D samp F c stat v e p₀).wp E 0 g := by
  have copy c t φ g : ((rep c (rep t (drawExp D samp (φ * F.σ₀) (F.χ φ)))).bind fun x => .pure (φ, x)).wp E 0 (fun x =>
      ((mapA x.2 (firstAccepting P.lab P.τ p (x.1 * F.σ₀) (F.χ x.1) (F.offset x.1))).subst D.run).wp E 0 g) ≤
      (rep c (acceptedScore D samp P.lab P.τ t (φ * F.σ₀) (F.χ φ) (F.offset φ))).wp E 0 g :=
    hE.wp_mapA_ahead (S' := testSig k m q p) run (fun _ => Finitary.lawful (by walk !) _)
      (fun _ => wp_firstAccepting_ahead hE bit rerand run t (φ * F.σ₀) (F.χ φ) (F.offset φ)) g
  have batch N t g : (drawBatch D samp N c t F.h F.σ₀ F.χ).wp E 0
      (fun ω => ((batchMean P.lab P.τ p F stat ω).subst D.run).wp E 0 g) ≤
      ((runBatch D samp P.lab P.τ N c t F).bind fun l => .step [21, 4, 1] (meanOf stat l)).wp E 0 g := by
    simp only [batchMean, wp_subst, wp_bind, wp_step, drawBatch, runBatch]
    refine wp_mono hE.good fun _ _ => ?_
    simpa only [wp_subst] using! hE.wp_mapA_ahead run (fun _ => Finitary.lawful (by walk !) _) (copy c t) _
  simpa only [wp_subst, wp_bind, wp_step, estimate, Setup.estimateNow] using!
    hE.wp_mapA_ahead run (fun _ => Finitary.lawful (by walk !) _) (fun _ => batch _ _) fun l => g (medianOf e l)

end

/-- The vectors `stat` of the `N` copies of a batch are within distance `γ` of the vectors `z j`. -/
@[expose] def StatRel [Emb K] (stat : List (KMat K n) → Matrix a b K) (N : ℕ) (γ : ℝ) (l : List (List (KMat K n)))
    (z : Fin N → Tens (Vec a) b) : Prop :=
  ∃ Ξ : Fin N → List (KMat K n), l = List.ofFn Ξ ∧ ∀ j, dist (ofMat ((stat (Ξ j)).map re)) (z j) ≤ γ

/-- Then so are the means. -/
theorem lifts_meanOf [Emb K] {N : ℕ} (hN : 0 < N) {γ δ : ℝ} {ν : Measure (Fin N → Tens (Vec a) b)}
    {batch : Alg S (List (List (KMat K n)))} (h : Lifts (batch.wp E 0) ν (StatRel stat N γ) δ) :
    Lifts ((batch.bind fun l => .pure (meanOf stat l)).wp E 0) ν
      (fun y z => dist (ofMat (y.map re)) ((N : ℝ)⁻¹ • ∑ j, z j) ≤ γ) δ := by
  refine h.map _ ?_
  rintro _ z ⟨Ξ, rfl, close⟩
  have mean : ofMat ((meanOf stat (List.ofFn Ξ)).map re) = (N : ℝ)⁻¹ • ∑ j, ofMat ((stat (Ξ j)).map re) := by
    ext j i
    simp [meanOf, List.map_ofFn, List.sum_ofFn, Matrix.sum_apply]
  rw [mean, dist_smul₀, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (mod_cast hN)]
  simpa using dist_sum_sum_le_of_le Finset.univ fun j _ => close j

variable [Emb K] [NeZero q]

variable (O T) in
/-- What is used of the family of parameter triples and of the function of the score matrices. -/
structure Family (F : Fam K n) (stat : List (KMat K n) → Matrix a b K) (c : ℕ) (η W : ℝ) (v e : K) (C : ℝ → Conf n)
    (x : ℝ → Vec (Fin n)) (Z : (Fin c → EMat n) → Matrix a b ℝ) : Prop where
  h_pos : 0 < F.h
  σ_pos : 0 < F.σ₀
  curve : IsCurve O T C
  le : ∀ μ ∈ Set.Icc 0 (re F.h), (C μ).χ ≤ W ^ 2
  off : ∀ μ, outcomeLaw O T (C μ) (x μ) = outcomeLaw O T (C μ) (C μ).offset
  near : ∀ φ μ, 1 ≤ φ → |log (re φ) - μ| ≤ η → Near (2 * η) (φ * F.σ₀) (F.χ φ) (F.offset φ) (C μ) (x μ)
  c_le : c ≤ 2
  measZ : Measurable Z
  lip : ∀ (Ξ' : Fin c → KMat K n) Ξ γ M, 1 ≤ M → γ ≤ M → (∀ s, MatRel γ M (Ξ' s) (Ξ s)) →
    frob ((stat (List.ofFn Ξ')).map re - Z Ξ) ≤ W ^ 2 * M * γ
  int : Integrable (fun A => frob (Z A) ^ 2) (copyLaw (re F.h) O T c C)
  mom : ∫ A, frob (Z A) ^ 2 ∂copyLaw (re F.h) O T c C ≤ re v
  v_pos : 0 < v
  v_le : re v ≤ W ^ 4
  e_ge : 1 ≤ re e * W ^ 2

namespace Family

variable {C : ℝ → Conf n} {x : ℝ → Vec (Fin n)} {Z : (Fin c → EMat n) → Matrix a b ℝ}
  (hF : Family O T F stat c η W v e C x Z)

/-- The distribution of `Z`. -/
noncomputable abbrev lawZ (_ : Family O T F stat c η W v e C x Z) : Measure (Tens (Vec a) b) :=
  (copyLaw (re F.h) O T c C).map fun A => ofMat (Z A)

include hF

theorem measurable_ofMat : Measurable fun A => ofMat (Z A) := continuous_ofMat.measurable.comp hF.measZ

instance : IsProbabilityMeasure hF.lawZ :=
  have := hF.curve.isProbabilityMeasure_copyLaw (re_pos.2 hF.h_pos) c
  inferInstance

theorem integrable_law : Integrable (fun z => ‖z‖ ^ 2) hF.lawZ :=
  (integrable_map_measure (by fun_prop) hF.measurable_ofMat.aemeasurable).2 (by simpa only [← norm_ofMat] using! hF.int)

theorem integral_law_le : ∫ z, ‖z‖ ^ 2 ∂hF.lawZ ≤ re v := by
  rw [integral_map hF.measurable_ofMat.aemeasurable (by fun_prop)]
  simpa only [← norm_ofMat] using hF.mom

theorem integral_law : ∫ z, z ∂hF.lawZ = ofMat (meanMat (copyLaw (re F.h) O T c C) Z) := by
  have int : Integrable (fun z => z) hF.lawZ :=
    ((memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hF.integrable_law).integrable one_le_two
  rw [integral_map hF.measurable_ofMat.aemeasurable (by fun_prop),
    ofMat_meanMat (int.comp_measurable hF.measurable_ofMat)]

theorem e_pos : 0 < re e := by
  by_contra! le
  nlinarith [hF.e_ge, sq_nonneg W]

section
variable (hP : P.Good O m ε η)
include hP

theorem le_size : 5 * re v / re e ^ 2 ≤ P.A.size v e := (hP.arith.size v e hF.v_pos.le).le

theorem size_pos : 0 < P.A.size v e :=
  Nat.cast_pos.1 ((div_pos (mul_pos (by norm_num) (re_pos.2 hF.v_pos)) (pow_pos hF.e_pos 2)).trans_le (hF.le_size hP))

private theorem size_le (hW : 10 ^ 6 ≤ W) : (P.A.size v e : ℝ) ≤ W ^ 9 := by
  have v_pos := re_pos.2 hF.v_pos
  have e_pos := hF.e_pos
  have ratio : 5 * re v / re e ^ 2 ≤ 5 * W ^ 8 := by logs [hF.v_le, hF.e_ge]
  logs [(hP.arith.size v e hF.v_pos.le).le_two_mul (by positivity)]

end

/-- The vectors `stat` of a batch of `N` copies, if the experiments are coupled with idealized ones for all factors. -/
theorem lifts_batch [Enc K] [FloorRing K] (hD : D.Good O.k' E ans T η) (η_nonneg : 0 ≤ η) {N t : ℕ}
    {R : KMat K n → EMat n → Prop} {δ : ℝ} (δ_nonneg : 0 ≤ δ)
    (agree : ∀ (φ : Fin N → K) (μ : Fin N → ℝ), (∀ j, μ j ∈ Set.Icc 0 (re F.h)) →
      (∀ j, re (φ j * F.σ₀) ∈ Set.Icc (re F.σ₀) ((1 + η) * exp (re F.h) * re F.σ₀)) →
      (∀ j, Near (2 * η) (φ j * F.σ₀) (F.χ (φ j)) (F.offset (φ j)) (C (μ j)) (x (μ j))) →
      Lifts ((runCopies samp c t D P.lab P.τ F φ).wp E 0)
        (Measure.pi fun j => Measure.pi fun _ : Fin c => accLaw O T (C (μ j))) (ScoresRel R) δ)
    {γ : ℝ} (lip : ∀ (Ξ' : Fin c → KMat K n) Ξ, (∀ s, R (Ξ' s) (Ξ s)) → frob ((stat (List.ofFn Ξ')).map re - Z Ξ) ≤ γ) :
    Lifts ((runBatch D samp P.lab P.τ N c t F).wp E 0) (Measure.pi fun _ => hF.lawZ) (StatRel stat N γ)
      (N * η + δ) := by
  have := isProbabilityMeasure_unifSeg (re_pos.2 hF.h_pos)
  have := hF.curve.isProbabilityMeasure_copyLaw (re_pos.2 hF.h_pos) c
  have width {φ : K} (one_le : 1 ≤ φ) (le : re φ ≤ (1 + η) * exp (re F.h)) :
      re (φ * F.σ₀) ∈ Set.Icc (re F.σ₀) ((1 + η) * exp (re F.h) * re F.σ₀) := by
    have σ_pos := re_pos.2 hF.σ_pos
    rw [map_mul]
    exact ⟨le_mul_of_one_le_left σ_pos.le (by simpa using re_le_re.2 one_le), by gcongr⟩
  have factors := Lifts.mapA (x := fun _ : Fin N => ()) (k := fun _ => D.factor F.h) hD.upper η_nonneg fun _ =>
    hD.factor _ hF.h_pos
  rw [List.ofFn_const] at factors
  have scores := factors.bind_kernel hD.upper (by positivity) δ_nonneg
    (measurable_measure_pi fun j => (hF.curve.measurable_pi c).fun_comp (measurable_pi_apply j))
    (k := fun l => mapA l fun φ => rep c (acceptedScore D samp P.lab P.τ t (φ * F.σ₀) (F.χ φ) (F.offset φ))) <| by
      rintro _ μ ⟨φ, rfl, h⟩
      obtain ⟨mem, factor⟩ := forall_and.1 h
      obtain ⟨close, range⟩ := forall_and.1 factor
      obtain ⟨ge, le⟩ := forall_and.1 range
      exact agree φ μ mem (fun j => width (ge j) (le j)) fun j => hF.near _ _ (ge j) (close j)
  rw [← Measure.pi_bind fun _ => hF.curve.measurable_pi c] at scores
  refine scores.map_right
    (measurePreserving_pi _ (fun _ => hF.lawZ) fun _ => hF.measurable_ofMat.measurePreserving _) ?_
  rintro _ Ξ ⟨Ξ', rfl, rel⟩
  exact ⟨_, rfl, fun j => (dist_ofMat ..).trans_le (lip _ _ (rel j))⟩

end Family

/-- The score matrices of a batch of a median of means for `v` and `ε`. -/
abbrev Setup.batchFor [Enc K] [FloorRing K] {k' : ℕ} (P : Setup K n k' q) (D : Draws S K k m q p)
    (samp : K → Alg S (QVec n))
    (F : Fam K n) (c : ℕ) (v e : K) : Alg S (List (List (KMat K n))) :=
  runBatch D samp P.lab P.τ (P.A.size v e) c (P.A.tries (P.A.size v e * c)) F

theorem Setup.Ready.large (hR : P.Ready O D samp law E ans T ε η H) : Bounds n m (re P.α) (re P.δ) (ε⁻¹ + H) :=
  hR.setup.conv.large hR.H_nonneg

namespace Family

variable [FloorRing K] {C : ℝ → Conf n} {x : ℝ → Vec (Fin n)} {Z : (Fin c → EMat n) → Matrix a b ℝ}
  (hF : Family O T F stat c η (ε⁻¹ + H) v e C x Z) (hR : P.Ready O D samp law E ans T ε η H)
  (acc : Accurate O.Y law (.Icc (re F.σ₀) ((1 + η) * exp (re F.h) * re F.σ₀)) (P.A.vecs m (P.A.size v e) c))
include hF hR acc

variable [Enc K]

/-- «Medians of means» (proof of Proposition B.2): the vectors of a batch change by at most `0.05 ε`, except with
probability `1/16 + 1/32 + 1/64` (sampler, no experiment accepts, coupling). -/
theorem lifts_batch_near :
    Lifts ((P.batchFor D samp F c v e).wp E 0)
      (Measure.pi fun _ => hF.lawZ) (StatRel stat (P.A.size v e) (0.05 * re e)) (1 / 16 + 1 / 32 + 1 / 64) := by
  have hW := hR.large
  obtain ⟨hP, hD, hs, hη, -⟩ := hR
  set W := ε⁻¹ + H
  have η_nonneg := hP.η_nonneg
  obtain ⟨j, hj⟩ := exists_digits hW.ge hη
  have bound_ge : (1 : ℝ) ≤ 14 * m * (n + j) ^ 2 := by logs [hW.m_ge, hj.pos]
  have entry : √(2⁻¹ ^ j) / (n + 1) ≤ √(2⁻¹ ^ j) := div_le_self (sqrt_nonneg _) (by simp)
  have hτ : |re P.τ - 2 * π| ≤ 4 * (2 * η) := by
    obtain ⟨lo, hi⟩ := hP.arith.τ
    exact abs_le.2 ⟨by nlinarith [pi_le_four], by nlinarith [pi_le_four]⟩
  have count := count_le hW.ge hW.m_le (hF.size_le hP hW.ge) hF.c_le (hP.arith.tries _).2
  have δ_nonneg : 0 ≤ 1 / 16 + P.A.vecs m (P.A.size v e) c * vecError n p j W η + 1 / 32 := by
    unfold vecError; positivity
  refine (hF.lifts_batch hD η_nonneg δ_nonneg (fun φ μ hμ hI near => lifts_scores_near hD hs η_nonneg acc hP.m_pos hI
    near (fun _ => hF.off _) (hP.arith.tries _).1 hP.lab hj hW.n_le hW.m_le (fun j => hF.le _ (hμ j)) hτ)
    fun Ξ' Ξ h => ?_).le ?_
  · grw [hF.lip _ _ _ _ bound_ge (by linarith [hj.sqrt_le]) h, entry]
    exact hj.stat_le hW.n_le hW.m_le hF.e_ge
  · linarith [hj.batchError_le hW.n_le count, hj.sqrt_le]

/-- «Medians of means»: the mean of a batch is within `0.95 ε` of `E Z`, except with probability
`1/4 + 1/16 + 1/32 + 1/64`. -/
theorem pr_batch_le : (pr E ((P.batchFor D samp F c v e).bind fun l => .pure (meanOf stat l)) fun y =>
    0.95 * re e < dist (ofMat (y.map re)) (∫ z, z ∂hF.lawZ)) ≤ .ofReal (1 / 4 + (1 / 16 + 1 / 32 + 1 / 64)) := by
  rw [show 0.95 * re e = 0.9 * re e + 0.05 * re e by ring]
  exact pr_batch_far hF.integrable_law hF.integral_law_le (re_pos.2 hF.v_pos) hF.e_pos (hF.le_size hR.setup)
    (by norm_num)
    (lifts_meanOf (hF.size_pos hR.setup) (hF.lifts_batch_near hR acc))

/-- The median of means is within distance `3ε` of `E Z`, except with probability `p₀`, by the last two steps of the
proof of Lemma 21.5. -/
theorem pr_estimateNow_le [Enumeration a] [Enumeration b] [Enc a] [Enc b] (hp : 0 < p₀) (hp' : p₀ < 1) :
    (pr E (P.estimateNow D samp F c stat v e p₀) fun y =>
    3 * re e < frob (y.map re - meanMat (copyLaw (re F.h) O T c C) Z)) ≤ .ofReal (re p₀) := by
  have hE := hR.draws.upper
  have e_pos := hF.e_pos
  have batches := (hR.setup.arith.batches p₀ hp hp').le
  have near (x y : Matrix a b K) :
      frobSq (x - y) ≤ (2 * e) ^ 2 ↔ dist (ofMat (x.map re)) (ofMat (y.map re)) ≤ 2 * re e := by
    rw [← re_le_re, re_frobSq, map_pow, map_mul, map_ofNat, dist_ofMat, Matrix.map_sub _ (map_sub _),
      pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]
  simp only [← dist_ofMat, ← hF.integral_law]
  rw [pr_def, Setup.estimateNow, wp_bind, rep, ← List.ofFn_const, hE.wp_mapA_ofFn]
  have margin : (1 / 4 + (1 / 16 + 1 / 32 + 1 / 64) : ℝ) < 1 / 4 + 1 / 8 := by norm_num
  have far := (prob_mono (P := fun y => re e < dist (ofMat (y.map re)) (∫ z, z ∂hF.lawZ)) fun y _ far => by
    linarith).trans ((hF.pr_batch_le hR acc).trans
      (ENNReal.ofReal_le_ofReal (margin.le.trans_eq (show _ = 3 / 8 by norm_num))))
  exact (pr_median_far (φ := fun y : Matrix a b K => ofMat (y.map re)) (fun _ => hE.affine) near (re_pos.2 hp)
    batches fun _ => far :)

end Family

/-! ### The triples of a segment and of a path -/

private theorem MatRel.frob_sub_le {γ M : ℝ} {A' : KMat K n} {A : EMat n} (h : MatRel γ M A' A) :
    frob (A'.map re - A) ≤ (n + 1) * γ := by
  simpa using! frob_le_card_mul (A := A'.map re - A) ((abs_nonneg _).trans (h 0 0).1) fun i j => (h i j).1

private theorem lip_ray {γ M : ℝ} (hW : 3 * (n + 1) ^ 2 ≤ W) (hM : 1 ≤ M) (hγ : γ ≤ M) {Ξ' : Fin 2 → KMat K n}
    {Ξ : Fin 2 → EMat n} (h : ∀ s, MatRel γ M (Ξ' s) (Ξ s)) :
    frob ((statMat (List.ofFn Ξ')).map re - (Ξ 0).trace • Ξ 1) ≤ W ^ 2 * M * γ := by
  have γ_nonneg := (abs_nonneg _).trans (h 0 0 0).1
  have trace_sub : |re (Ξ' 0).trace - (Ξ 0).trace| ≤ (n + 1) * γ := by
    rw [trace, trace, map_sum, ← Finset.sum_sub_distrib]
    exact mod_cast abs_sum_le_mul fun i => (h 0 i i).1
  have trace_le : |(Ξ 0).trace| ≤ (n + 1) * M := mod_cast abs_sum_le_mul fun i => (h 0 i i).2
  have entry (i j) : |re ((Ξ' 0).trace * Ξ' 1 i j) - (Ξ 0).trace * Ξ 1 i j| ≤ 3 * (n + 1) * M * γ := by
    obtain ⟨close, le⟩ := h 1 i j
    have le' : |re (Ξ' 1 i j)| ≤ 2 * M := by linarith [abs_sub_abs_le_abs_sub (re (Ξ' 1 i j)) (Ξ 1 i j)]
    rw [map_mul]
    exact ((norm_mul_sub_mul_le (R := ℝ)) trace_sub close trace_le le').trans_eq (by ring)
  calc _ ≤ (n + 1) * (3 * (n + 1) * M * γ) := (frob_le_card_mul (by positivity) entry).trans_eq (by simp)
    _ ≤ _ := by logs

private theorem lip_path {γ M : ℝ} (hW : 2 * (n + 1) ≤ W) (hM : 1 ≤ M) {h : K} (h_pos : 0 < re h) (h_le : re h ≤ W)
    {x : Fin n → K} (hx : ‖vecK x‖ ≤ 1) {Ξ' : Fin 1 → KMat K n} {Ξ : Fin 1 → EMat n} (rel : MatRel γ M (Ξ' 0) (Ξ 0)) :
    frob ((statPath h x (List.ofFn Ξ')).map re - re h • ((matJ (vecK x).ofLp)ᵀ * Ξ 0 * matK n)) ≤ W ^ 2 * M * γ := by
  have γ_nonneg := (abs_nonneg _).trans (rel 0 0).1
  have diff : (statPath h x (List.ofFn Ξ')).map re - re h • ((matJ (vecK x).ofLp)ᵀ * Ξ 0 * matK n) =
      re h • ((matJ (vecK x).ofLp)ᵀ * ((Ξ' 0).map re - Ξ 0) * matK n) := by
    ext i j
    simp [statPath, mul_apply, matK, Fin.sum_univ_castSucc]
    ring
  have root : √2 ≤ 2 := by interval
  have W_pos : 0 < W := h_pos.trans_le h_le
  rw [diff, frob_smul, abs_of_pos h_pos]
  calc _ ≤ W * (2 * ((n + 1) * γ)) := by
        grw [frob_mul_matK_le, frob_matJ_transpose_mul_le, rel.frob_sub_le, cOf_le hx, root, h_le]
    _ ≤ _ := by logs

private theorem logNear_factor {φ : K} {μ : ℝ} (hφ : 1 ≤ φ) (hμ : |log (re φ) - μ| ≤ η) :
    LogNear (2 * η / 2) (re φ) (exp μ) :=
  .of_abs_log_sub_le (re_pos.2 (one_pos.trans_le hφ)) (exp_pos μ) (by simpa using hμ)

variable (hR : P.Ready O D samp law E ans T ε η H) {σ₀ : K} {u : Vec (Fin n)} (seg : IsSeg X (re σ₀) u)
include hR seg

private theorem family_ray {x : Fin n → K}
    (hx : ∀ μ, let c := segConf (re P.χ₀) (re σ₀) u μ; outcomeLaw O T c (vecK x) = outcomeLaw O T c c.offset)
    {b : Type} [Fintype b] {stat : List (KMat K n) → Matrix (Fin (n + 1)) b K} {g : b → Fin (n + 1)} (hg : g.Injective)
    (hstat : ∀ l, stat l = (statMat l).submatrix id g) {e : K} (he : P.θ₀ / (24000 * n ^ 2) ≤ e) :
    Family O T (.ray P.h σ₀ P.χ₀ x) stat 2 η (ε⁻¹ + H) (K0 m n ^ 2) e (segConf (re P.χ₀) (re σ₀) u)
      (fun _ => vecK x) fun A => ((A 0).trace • A 1).submatrix id g := by
  have hc := hR.setup.conv
  have hW := hR.large
  have W_ge := hW.ge
  obtain ⟨-, int, mom⟩ := moments_copyLaw_seg (O := O) T hR.setup.isLat seg hc.χ_pos hc.h_pos
  have meas : Measurable fun A : Fin 2 → EMat n => ((A 0).trace • A 1).submatrix id g :=
    .of_eval fun i => .of_eval fun j => by
      simp only [submatrix_apply, Matrix.smul_apply, trace, diag, smul_eq_mul]
      fun_prop
  have sub_le (A : EMat n) : frob (A.submatrix id g) ^ 2 ≤ frob A ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (frob_submatrix_le A Function.injective_id hg) 2
  have int' := int.mono' ((measurable_frob meas).pow_const 2).aestronglyMeasurable
    (.of_forall fun A => (norm_of_nonneg (sq_nonneg _)).trans_le (sub_le _))
  exact {
    h_pos := re_pos.1 hc.h_pos
    σ_pos := re_pos.1 seg.pos
    curve := isCurve_seg T seg hc.χ_pos
    le μ hμ := (hc.width_mem ⟨hμ.1, hμ.2.trans (le_add_of_nonneg_right hc.η_nonneg)⟩).2.trans
      (by nlinarith [hW.alphaUp])
    off := hx
    near φ μ hφ hμ :=
      have factor := logNear_factor hφ hμ
      ⟨mul_pos (exp_pos μ) seg.pos, mul_pos (exp_pos μ) hc.χ_pos, map_mul re φ σ₀ ▸ factor.mul_const _,
        map_mul re φ P.χ₀ ▸ factor.mul_const _, seg.le, 0, by simpa using hc.η_nonneg, by simp [Fam.ray]⟩
    c_le := le_rfl
    measZ := meas
    lip Ξ' Ξ γ M hM hγ h := by
      refine le_trans (le_of_eq ?_)
        ((frob_submatrix_le _ Function.injective_id hg).trans (lip_ray hW.sq_succ_le hM hγ h))
      simp only [hstat, submatrix_sub, submatrix_map, Pi.sub_apply]
    int := int'
    mom := (integral_mono int' int fun A => sub_le _).trans (mom.trans_eq (by rw [map_pow, map_natCast]))
    v_pos := by unfold K0; positivity
    v_le := by
      grw [map_pow, map_natCast, hW.K0_le]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    e_ge := by
      grw [← re_le_re.2 he]
      simpa only [theta0, varpi, map_div₀, map_mul, map_pow, map_ofNat, map_natCast] using hc.one_le_ray hW }

private theorem family_path {x : Fin n → K} (hx : vecK x = u) {h χ : K} (h_pos : 0 < h) (h_le : re h ≤ H)
    (le_χ : P.χ₀ ≤ χ) (χ_le : re χ ≤ 2 * alphaUp m (re P.δ) (re P.α)) :
    Family O T (.path h σ₀ χ x) (statPath h x) 1 η (ε⁻¹ + H) (2 * h ^ 2 * K0 m n) (varpi P.δ / (300 * n ^ 2))
      (fun μ => ⟨exp μ * re σ₀, u, re χ⟩) (fun μ => Conf.offset ⟨exp μ * re σ₀, u, re χ⟩)
      fun A => re h • ((matJ u.ofLp)ᵀ * A 0 * matK n) := by
  have hc := hR.setup.conv
  have hW := hR.large
  have W_ge := hW.ge
  have η_nonneg := hc.η_nonneg
  have η_le : η ≤ 1 := by linarith [hc.η_le, hc.eps_le_small]
  have χ_pos : 0 < re χ := hc.χ_pos.trans_le (re_le_re.2 le_χ)
  have h_le_W : re h ≤ ε⁻¹ + H := h_le.trans (le_add_of_nonneg_left (inv_pos.2 hc.ε_pos).le)
  obtain ⟨-, int, mom⟩ := moments_copyLaw_path (O := O) T seg χ_pos (re_pos.2 h_pos)
  exact {
    h_pos := h_pos
    σ_pos := re_pos.1 seg.pos
    curve := isCurve_path T seg χ_pos
    le _ _ := χ_le.trans (by nlinarith [hW.alphaUp])
    off _ := rfl
    near φ μ hφ hμ := by
      have pos : 0 < exp μ * re σ₀ := mul_pos (exp_pos μ) seg.pos
      have ratio := (logNear_factor hφ hμ).mul_const (re σ₀)
      refine ⟨pos, χ_pos, map_mul re φ σ₀ ▸ ratio, .refl _, seg.le, _,
        (ratio.symm.abs_div_sub_one_le (ratio.pos pos).ne' (by linarith)).trans (by linarith), ?_⟩
      simp only [Fam.path, Conf.offset, vecK_smul, hx, map_div₀, map_mul, ← sub_smul, smul_smul]
      rw [mul_comm (_ - 1), mul_sub, mul_one, div_mul_div_cancel₀ pos.ne']
    c_le := one_le_two
    measZ := .of_eval fun i => .of_eval fun j => by
      simp only [Matrix.smul_apply, mul_apply, smul_eq_mul]
      fun_prop
    lip Ξ' Ξ γ M hM _ rel := hx ▸ lip_path hW.two_mul_le hM (re_pos.2 h_pos) h_le_W (hx ▸ seg.le) (rel 0)
    int := int
    mom := mom.trans_eq (by simp only [map_mul, map_pow, map_natCast, map_ofNat])
    v_pos := by unfold K0; positivity
    v_le := by
      have h_pos := re_pos.2 h_pos
      simp only [map_mul, map_pow, map_natCast, map_ofNat]
      generalize ε⁻¹ + H = W at *
      logs [hW.K0_le]
    e_ge := by simpa only [varpi, map_div₀, map_mul, map_pow, map_ofNat, map_natCast] using hc.one_le_path hW }

variable [FloorRing K] (hp : 0 < p₀) (hp' : p₀ < 1)
include hp hp'

variable [Enc K]

/-- The median of means of a stage, at an offset `x` at which the experiments behave as on the segment. -/
theorem pr_estimate_col {x : Fin n → K}
    (hx : ∀ μ, let c := segConf (re P.χ₀) (re σ₀) u μ; outcomeLaw O T c (vecK x) = outcomeLaw O T c c.offset)
    (acc : Accurate O.Y law (.Icc (re σ₀) ((1 + η) * exp (re P.h) * re σ₀))
      (P.A.vecs m (P.A.size (K0 m n ^ 2 : K) (P.θ₀ / 240)) 2)) :
    (pr E (P.estimateNow D samp (.ray P.h σ₀ P.χ₀ x) 2 statCol (K0 m n ^ 2) (P.θ₀ / 240) p₀) fun y =>
      re P.θ₀ / 80 < ‖WithLp.toLp 2 ((fun i => re (y i ())) -
        (segQ (re P.χ₀) (re P.h) O T (re σ₀) u).col (.last n))‖) ≤ .ofReal (re p₀) := by
  have hc := hR.setup.conv
  have n_ge : (1 : K) ≤ n := mod_cast hc.n_ge.trans' (by norm_num)
  have family := family_ray hR seg hx (stat := statCol) (g := fun _ : Unit => .last n) (fun _ _ _ => rfl) (fun _ => rfl)
    (e := P.θ₀ / 240) (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith))
  refine (prob_mono (hE := hR.draws.upper) fun y _ far => ?_).trans (family.pr_estimateNow_le hR acc hp hp')
  rw [← (moments_copyLaw_seg (O := O) T hR.setup.isLat seg hc.χ_pos hc.h_pos).1, EuclideanSpace.norm_eq] at far
  rw [map_div₀, map_ofNat, show 3 * (re P.θ₀ / 240) = re P.θ₀ / 80 by ring]
  simpa [frob_eq_sqrt, meanMat] using! far

/-- The median of means of step 1 of NearOrthogonal. -/
theorem pr_estimate_mat {x : Fin n → K} (hx : vecK x = (re P.χ₀ / re σ₀) • u)
    (acc : Accurate O.Y law (.Icc (re σ₀) ((1 + η) * exp (re P.h) * re σ₀))
      (P.A.vecs m (P.A.size (K0 m n ^ 2 : K) (P.θ₀ / (24000 * n ^ 2))) 2)) :
    (pr E (P.estimateNow D samp (.ray P.h σ₀ P.χ₀ x) 2 statMat (K0 m n ^ 2) (P.θ₀ / (24000 * n ^ 2)) p₀) fun Q =>
      re P.θ₀ / (8000 * n ^ 2) < frob (Q.map re - segQ (re P.χ₀) (re P.h) O T (re σ₀) u)) ≤
        .ofReal (re p₀) := by
  have hc := hR.setup.conv
  have offset (μ) : vecK x = (segConf (re P.χ₀) (re σ₀) u μ).offset :=
    hx.trans ((⟨re σ₀, u, re P.χ₀⟩ : Conf n).families μ).1.symm
  have family := family_ray hR seg (fun μ => congrArg _ (offset μ)) (stat := statMat) Function.injective_id
    (fun _ => rfl) le_rfl
  refine (prob_mono (hE := hR.draws.upper) fun y _ far => ?_).trans (family.pr_estimateNow_le hR acc hp hp')
  rw [← (moments_copyLaw_seg (O := O) T hR.setup.isLat seg hc.χ_pos hc.h_pos).1] at far
  simp only [map_div₀, map_ofNat, map_mul, map_pow, map_natCast]
  exact (show 3 * (re P.θ₀ / (24000 * n ^ 2)) = re P.θ₀ / (8000 * n ^ 2) by ring).trans_lt far

/-- The medians of means of step 2 of NearOrthogonal. -/
theorem pr_estimate_path {x : Fin n → K} (hx : vecK x = u) {h χ : K} (h_pos : 0 < h) (h_le : re h ≤ H)
    (le_χ : P.χ₀ ≤ χ) (χ_le : re χ ≤ 2 * alphaUp m (re P.δ) (re P.α))
    (acc : Accurate O.Y law (.Icc (re σ₀) ((1 + η) * exp (re h) * re σ₀))
      (P.A.vecs m (P.A.size (2 * h ^ 2 * K0 m n) (varpi P.δ / (300 * n ^ 2))) 1)) :
    (pr E (P.estimateNow D samp (.path h σ₀ χ x) 1 (statPath h x) (2 * h ^ 2 * K0 m n) (varpi P.δ / (300 * n ^ 2)) p₀)
      fun G => varpi (re P.δ) / (100 * n ^ 2) < frob (G.map re - pathG O T u (re σ₀) (re χ) (re h))) ≤
        .ofReal (re p₀) := by
  have χ_pos : 0 < re χ := hR.setup.conv.χ_pos.trans_le (re_le_re.2 le_χ)
  refine (prob_mono (hE := hR.draws.upper) fun y _ far => ?_).trans
    ((family_path hR seg hx h_pos h_le le_χ χ_le).pr_estimateNow_le hR acc hp hp')
  rw [← (moments_copyLaw_path (O := O) T seg χ_pos (re_pos.2 h_pos)).1] at far
  simp only [varpi, map_div₀, map_ofNat, map_mul, map_pow, map_natCast] at far ⊢
  exact (show 3 * (3 / 8 * re P.δ / (300 * n ^ 2)) = 3 / 8 * re P.δ / (100 * n ^ 2) by ring).trans_lt far

end QL.P02
