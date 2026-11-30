/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Levels.Pairs
import QL.Algo.Draw.Coins
import QL.P02.Decoder.Coupling
import QL.Prob.Measure.Kernel
import QL.Prob.Test.Solvers
import QL.P02.Iterate.Finite
import QL.P03.Levels.Perturb
public import QL.P03.Levels.Challenge
import QL.Num.Logs.Basic
import QL.Prob.Coupling.LiftsLaw
import QL.Prob.Measure.Interval

/-! # Paper 3, Appendix B.2: the pairs with random bits are close to the pairs with real numbers -/

public section

namespace QL.P03

open P02 Draw Alg Euclid MeasureTheory Real
open scoped InnerProductSpace

variable {n k k' m q p₀ p : ℕ} {α β γ : Type} [MeasurableSpace β] {δ δ' ε ε₁ η ι D : ℝ}

/-- The output of `t` and a variable with the law `ν` can be coupled so that `R` holds except with probability `δ`. -/
abbrev Approx (t : Alg coinSig α) (ν : Measure β) (R : α → β → Prop) (δ : ℝ) : Prop :=
  Lifts (t.wp (Laws.fair.fn 0) 0) ν R δ

/-- A marked line follows. -/
theorem Approx.step {α' : Type} [Enc α'] {t : Alg coinSig α} {ν : Measure β} {R δ} (h : Approx t ν R δ) {line}
    (φ : α → α') {Q : α' → β → Prop} (hQ : ∀ a b, R a b → Q (φ a) b) :
    Approx (t.bind fun a => .step line (φ a)) ν Q δ := h.comap φ hQ

theorem upper_fair : Upper (Laws.fair.fn 0) Laws.fair.ans := upper_laws _

theorem approx_tab {f : Fin n → Alg coinSig α} {ν : Fin n → Measure β} [∀ i, IsProbabilityMeasure (ν i)]
    {R : Fin n → α → β → Prop} (h0 : 0 ≤ δ) (h : ∀ i, Approx (f i) (ν i) (R i) δ) :
    Approx (tab f) (Measure.pi ν) (fun a y => ∀ i, R i (a i) (y i)) (n * δ) := by
  simpa only [Fintype.card_fin] using Lifts.tab upper_fair h0 h

/-! ## Discrete random choices -/

section
variable {t : Alg coinSig α} {μ μ' : PMF α} (h : t.Dist .fair μ') (le : μ'.totalVariation μ ≤ δ)
include h le

theorem approx_of_tv (φ : α → β) : Approx t (μ.map φ).toMeasure (fun a b => φ a = b ∧ a ∈ μ.support) δ := by
  simpa using h.lifts ((Lifts.toMeasure μ φ).and_support.pmf_of_tv le_rfl le)

variable (h0 : 0 ≤ δ') {Q : γ → β → Prop}
include h0

/-- The discrete choice is made first. -/
theorem approx_mix {s : α → Alg coinSig γ} {K : α → Measure β} (hs : ∀ a, Approx (s a) (K a) Q δ') :
    Approx (t.bind s) (μ.mix K) Q (δ + δ') := by
  have mix := Lifts.mix le h0 (fun _ => upper_fair.sub) fun a _ => hs a
  exact fun f g hg h1 hf => (h _).trans_le (mix f g hg h1 hf)

/-- The discrete choice is made last. -/
theorem approx_mix_last {α' : Type} {s : Alg coinSig α'} {o : α → α' → γ} {K : α → Measure β}
    (hs : ∀ a, Approx (s.bind fun x => .pure (o a x)) (K a) Q δ') :
    Approx (s.bind fun x => t.bind fun a => .pure (o a x)) (μ.mix K) Q (δ + δ') := by
  refine fun f g hg h1 hf => le_trans ?_ (approx_mix h le h0 hs f g hg h1 hf)
  calc _ = s.wp (Laws.fair.fn 0) 0 fun x => ∑' a, μ' a * f (o a x) := congrArg _ (funext fun x => h _)
    _ ≤ _ := upper_fair.wp_tsum μ' _
    _ = _ := (h _).symm

end

theorem approx_bits (p : ℕ) :
    Approx (Draw.bits p) (volume.restrict (Set.Ico (0 : ℝ) 1)) (fun a b => |b - a / 2 ^ p| ≤ 2⁻¹ ^ p) 0 := by
  have floor := Lifts.of_measurePreserving (measurePreserving_floor (Nat.one_le_two_pow (n := p)))
  refine (dist_bits p).lifts ((floor.and_ae le_rfl (ae_restrict_mem measurableSet_Ico)).mono ?_ le_rfl)
  rintro _ b ⟨rfl, hb, -⟩
  have pos : (0 : ℝ) < 2 ^ p := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_cancel_right₀ b pos.ne', ← sub_div, abs_div,
    mul_div_cancel_right₀ b pos.ne']
  logs [Nat.abs_sub_floor_le (mul_nonneg hb pos.le)]

theorem approx_cont_one (hp : 8 ≤ p) : Approx (cont p) (gaussianMeasure ℝ 1) (fun a b => |b - a| ≤ 2⁻¹ ^ p) (2⁻¹ ^ p) :=
  (dist_cont p).lifts (lifts_contLaw hp)

/-- Widths that differ by a factor in `[1 - η, 1 + η]`. -/
private theorem tv_width_le {ς ς' : ℝ} (h0 : 0 < ς) (hη : η ≤ 1 / 2) (h : |ς' - ς| ≤ η * ς) :
    (gaussianMeasure ℝ ς').totalVariation (gaussianMeasure ℝ ς) ≤ 2 * η := by
  obtain ⟨lower, upper⟩ := abs_le.1 h
  have η0 : 0 ≤ η := by nlinarith
  have pos : 0 < ς' := by nlinarith
  obtain le | le := le_total ς' ς
  · grw [tv_gaussianMeasure_le pos le, Module.finrank_self, Nat.cast_one, sqrt_one, one_mul, sub_le_iff_le_add,
      div_le_iff₀ pos]
    nlinarith [mul_nonneg η0 (sub_nonneg.2 hη), mul_nonneg (mul_nonneg η0 (sub_nonneg.2 hη)) h0.le]
  · grw [Measure.tv_comm, tv_gaussianMeasure_le h0 le, Module.finrank_self, Nat.cast_one, sqrt_one, one_mul,
      sub_le_iff_le_add, div_le_iff₀ h0]
    nlinarith

/-- A sample from `ν_ς`, with a rational approximation `ς'` of the width. -/
theorem approx_cont (hp : 8 ≤ p) {ς : ℝ} {ς' : ℚ} (h0 : 0 < ς) (h : |ς' - ς| ≤ 2⁻¹ ^ p * ς) :
    Approx (cont p) (gaussianMeasure ℝ ς) (fun a b => |b - ς' * a| ≤ 1.01 * ς * 2⁻¹ ^ p) (3 * 2⁻¹ ^ p) := by
  have small : (2⁻¹ : ℝ) ^ p ≤ 1 / 256 := by logs
  obtain ⟨lower, upper⟩ := abs_le.1 h
  have pos : (0 : ℝ) < ς' := by nlinarith
  have le : (ς' : ℝ) ≤ 1.01 * ς := by nlinarith
  have scale : MeasurePreserving ((ς' : ℝ) • ·) (gaussianMeasure ℝ 1) (gaussianMeasure ℝ ς') :=
    ⟨measurable_const_smul _, by rw [gaussianMeasure_map_smul, mul_one]⟩
  refine (((approx_cont_one hp).map_right scale fun a b near => ?_).of_tv (by positivity)
    (tv_width_le h0 (by linarith) h)).le (le_of_eq (by ring))
  grw [smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos pos, near, le]

/-! ## Pairs -/

/-- The first entries agree, and the second entries differ by at most `ι` modulo `1`. -/
@[expose] def Near (ι : ℝ) (y : PairQ k q) (y' : P02.Pair k q) : Prop :=
  y.1 = y'.1 ∧ ‖y'.2 - ((y.2 : ℝ) : UnitAddCircle)‖ ≤ ι

/-- After any shift by a multiple of `1/q` that depends on the first entry, and truncation to `p₀` digits, the output of
`t` agrees with a pair with the distribution `κ`, except with probability `ε`. -/
@[expose] def Close [NeZero q] (p₀ : ℕ) (t : Alg coinSig (PairQ k q)) (κ : Measure (P02.Pair k q)) (ε : ℝ) : Prop :=
  ∀ c : (Fin k → ZMod q) → ZMod q, Approx t κ (fun y y' => y.1 = y'.1 ∧
    truncQ p₀ (y.2 + (c y.1).val / q) = P02.trunc p₀ (y'.2 + ZMod.toAddCircle (c y'.1))) ε

/-- After any shift as in `Close`, the second entry has a density of at most `D`. -/
@[expose] def Dens [NeZero q] (κ : Measure (P02.Pair k q)) (D : ℝ) : Prop :=
  ∀ c : (Fin k → ZMod q) → ZMod q, DensityMod κ (fun y => y.2 + ZMod.toAddCircle (c y.1)) D

variable {t t₁ t₂ t₃ : Alg coinSig (PairQ k' q)} {κ κ₁ κ₂ κ₃ : Measure (P02.Pair k' q)}

theorem Close.mono [NeZero q] (h : Close p₀ t κ ε) (le : ε ≤ η) : Close p₀ t κ η := fun c => (h c).le le

theorem near_coe {a : Fin k → ZMod q} {b : ℚ} {b' : ℝ} (h : |b' - b| ≤ ι) : Near ι (a, b) (a, b') :=
  ⟨rfl, Common.norm_coe_sub_le.trans h⟩

/-- The truncations agree unless the second entry is near a discontinuity of the truncation. -/
theorem Close.of_near [NeZero q] (h : Approx t κ (Near ι) η) (hη : 0 ≤ η) (hι : 0 ≤ ι) (hD : 0 ≤ D) (dens : Dens κ D) :
    Close p₀ t κ (η + D * (2 * 2 ^ p₀ * ι)) := fun c => by
  refine (h.except hη (by positivity) (mod_cast (dens c).cellEdge_le (N := 2 ^ p₀) 0 hι)).mono ?_ le_rfl
  rintro ⟨a, b⟩ ⟨_, b'⟩ ⟨⟨rfl, near⟩, good⟩
  have exact : truncQ p₀ (b + (c a).val / q) = P02.trunc p₀ (((b : ℝ) : UnitAddCircle) + ZMod.toAddCircle (c a)) := by
    rw [ZMod.toAddCircle_apply, ← AddCircle.coe_add, Common.trunc_coe, truncQ, ← Rat.floor_cast (α := ℝ)]
    push_cast
    rfl
  exact ⟨rfl, exact.trans (Common.trunc_eq_of_notMem_cellEdge good (by simpa using near))⟩

private theorem measurable_shift (a : Fin k → ZMod q) (s : ℝ) :
    Measurable fun e : ℝ => (a, ((s + e : ℝ) : UnitAddCircle)) :=
  measurable_const.prodMk (AddCircle.measurable_mk'.comp (measurable_const_add s))

section
variable [NeZero q]

private theorem measurable_shifted (c : (Fin k → ZMod q) → ZMod q) :
    Measurable fun y : P02.Pair k q => y.2 + ZMod.toAddCircle (c y.1) :=
  have shift : Measurable fun a => ZMod.toAddCircle (c a) := .of_discrete
  measurable_snd.add (shift.comp measurable_fst)

theorem Dens.bind (μ : Measure β) [IsProbabilityMeasure μ] {K : β → Measure (P02.Pair k q)} (hK : Measurable K)
    (h : ∀ a, Dens (K a) D) : Dens (μ.bind K) D := fun c => .bind hK fun a => h a c

/-- The second entry is a shift of a variable whose density is at most `D`. -/
private theorem dens_map {ν : Measure β} {g : β → UnitAddCircle} (h : DensityMod ν g D) (a : Fin k → ZMod q)
    (s : UnitAddCircle) : Dens (ν.map fun b => (a, s + g b)) D := fun c => by
  refine .map ⟨have := h.measurable; by fun_prop, rfl⟩ (measurable_shifted c) ?_
  simpa only [add_right_comm s, add_assoc] using h.const_add (s + ZMod.toAddCircle (c a))

theorem dens_cgauss {ς : ℝ} (h : 0 < ς) (a : Fin k → ZMod q) (s : ℝ) :
    Dens ((gaussianMeasure ℝ ς).map fun e => (a, ((s + e : ℝ) : UnitAddCircle))) (1 + 1 / ς) :=
  gaussianMeasure_real ς ▸ dens_map (Common.densityMod_realGaussian h) a s

/-- P03 Appendix B.2: each of the `k` uniform elements of `ℤ_q` is within `2^(-p)` of the uniform law. -/
theorem approx_unifVec : Approx (unifVec k q p) (uniformLaw _).toMeasure Eq (k * 2⁻¹ ^ p) := by
  simpa only [PMF.map_id] using! (approx_of_tv (dist_many_unifMod q p k) (tv_many_unifMod q p k) id).mono
    (fun _ _ => And.left) le_rfl

/-- P03 Appendix B.2 for the uniform pairs; `k 2^(-p)` is the error. -/
theorem close_unifPairQ : Close p₀ (unifPairQ k q p) (unifPair k q) (2 * 2 ^ p₀ * 2⁻¹ ^ p + k * 2⁻¹ ^ p) := by
  have mod : MeasurePreserving (↑) (volume.restrict (Set.Ico (0 : ℝ) 1)) (volume : Measure UnitAddCircle) := by
    simpa [Measure.restrict_congr_set Ico_ae_eq_Ioc] using UnitAddCircle.measurePreserving_mk 0
  have near : Approx (unifPairQ k q p) (unifPair k q) (Near (2⁻¹ ^ p)) (k * 2⁻¹ ^ p + 0) := by
    refine approx_unifVec.bind upper_fair (by positivity) le_rfl ?_
    rintro a _ rfl
    refine ((approx_bits p).step _ fun _ _ h => near_coe ?_).map_right mod fun _ _ => id
    push_cast
    exact h
  have dens : Dens (unifPair k q) 1 := by
    simpa [unifPair, Measure.prod_def] using
      Dens.bind _ Measurable.of_discrete fun a => dens_map densityMod_volume a 0
  refine (Close.of_near near (by positivity) (by positivity) zero_le_one dens).mono (le_of_eq ?_)
  ring

theorem close_noisyQ (hp : 8 ≤ p) {ς : ℝ} {ς' : ℚ} (h0 : 0 < ς) (h2 : ς ≤ 2) (h : |ς' - ς| ≤ 2⁻¹ ^ p * ς)
    (a : Fin k → ZMod q) (s : ℚ) : Close p₀ (noisyQ p ς' a s)
      ((gaussianMeasure ℝ ς).map fun e => (a, ((s + e : ℝ) : UnitAddCircle))) (10 * 2 ^ p₀ * 2⁻¹ ^ p) := by
  have near : Approx (noisyQ p ς' a s) ((gaussianMeasure ℝ ς).map fun e => (a, ((s + e : ℝ) : UnitAddCircle)))
      (Near (1.01 * ς * 2⁻¹ ^ p)) (3 * 2⁻¹ ^ p) := by
    refine ((approx_cont hp h0 h).step _ fun _ _ h => near_coe ?_).map_right ⟨measurable_shift a s, rfl⟩ fun _ _ => id
    rwa [Rat.cast_add, Rat.cast_mul, add_sub_add_left_eq_sub]
  have one : (1 : ℝ) ≤ 2 ^ p₀ := one_le_pow₀ one_le_two
  refine (Close.of_near near (by positivity) (by positivity) (by positivity) (dens_cgauss h0 a s)).mono ?_
  calc _ = (3 + 2.02 * (ς + 1) * 2 ^ p₀) * 2⁻¹ ^ p := by
        rw [inv_pow]
        field
    _ ≤ 10 * 2 ^ p₀ * 2⁻¹ ^ p := by
      gcongr
      nlinarith

/-- P03 Appendix B.2 for the LWE samples; `k 2^(-p)` is the error. -/
theorem close_sampleQ (hp : 8 ≤ p) {ς : ℝ} {ς' : ℚ} (h0 : 0 < ς) (h2 : ς ≤ 2) (h : |ς' - ς| ≤ 2⁻¹ ^ p * ς) :
    Close p₀ (sampleQ k q p ς') (sample₀ k q ς) (10 * 2 ^ p₀ * 2⁻¹ ^ p + k * 2⁻¹ ^ p) := fun c => by
  rw [sample₀_eq, Measure.prod_def, add_comm]
  refine approx_unifVec.bind_kernel upper_fair (by positivity) (by positivity) .of_discrete ?_
  rintro a _ rfl
  simpa [Measure.map_map measurable_prodMk_left AddCircle.measurable_mk', Function.comp_def] using
    close_noisyQ hp h0 h2 h a 0 c

/-! ## The hybrid distribution -/

/-- The coordinates that are not read are set to zero. -/
private def cleared (k' : ℕ) (r : Rerand k m q) : Rerand k m q := .of k' (r.read k').1 (r.read k').2

private theorem exists_dist_rerandCoins : ∃ ρ, (rerandCoins k k' m q p).Dist .fair ρ ∧
    ρ.totalVariation ((uniformLaw _).map (cleared k')) ≤ (m * (k - k') + k : ℕ) * 2⁻¹ ^ p := by
  have vec (k) : (unifVec k q p).Dist .fair _ := dist_many_unifMod q p k
  have pair := Law.bind (.tab fun _ : Fin m => vec (k - k')) fun a _ => (vec k).map (a, ·)
  refine ⟨_, fun f => pair.map (fun x => Rerand.of k' x.1 x.2) f, ?_⟩
  rw [show cleared k' = (fun x => Rerand.of k' x.1 x.2) ∘ Rerand.read k' from rfl, ← PMF.map_comp,
    Rerand.map_read_uniformLaw, PMF.uniform_prod, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc]
  exact (PMF.tv_map_le ..).trans (PMF.tv_bind_bind_le (tv_pi_uniform_le (tv_many_unifMod ..) m) fun _ _ =>
    (PMF.tv_map_le ..).trans (tv_many_unifMod ..))

/-- P03 Appendix B.2: a circuit uses at most `(m + 1) k` uniform elements of `ℤ_q`: at most `k'` for each of the `m`
pairs, and `m (k - k') + k` for the re-randomization. -/
theorem uniform_count (hk : k' ≤ k) : m * k' + (m * (k - k') + k) = (m + 1) * k := by
  rw [← add_assoc, ← mul_add, Nat.add_sub_cancel' hk, add_one_mul]

/-- The input of `𝒯`: the pairs are re-randomized with the coins `r`, and truncated. -/
private noncomputable def readBy (p₀ : ℕ) (r : Rerand k m q) (y : Fin m → P02.Pair k' q) : Query k m q p₀ :=
  truncAll p₀ (rerandBy r.1 r.2 y)

private theorem measurable_readBy (r : Rerand k m q) : Measurable (readBy (k' := k') p₀ r) := by
  refine (Common.measurable_readAll (Common.measurable_trunc p₀)).comp (.of_eval fun j => .prodMk (by fun_prop) ?_)
  exact (measurable_shifted fun a => P02.extend a (r.1 j) ⬝ᵥ r.2).comp (measurable_pi_apply j)

private theorem readBy_cleared (r : Rerand k m q) (y : Fin m → P02.Pair k' q) :
    readBy p₀ (cleared k' r) y = readBy p₀ r y := by
  unfold readBy rerandBy Common.shiftPair
  simp only [Rerand.extend_congr (r := cleared k' r) (r' := r) (Rerand.read_of ..)]
  rfl

variable [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂] [IsProbabilityMeasure κ₃]

private theorem integral_mix_readBy (hm : 1 ≤ m) (T : Common.RandomFunction (Query k m q p₀) fun _ => Bool) :
    ∫ s, (T s).real (some true) ∂((uniformBelow m).mix fun i => ((uniformLaw _).map (cleared k')).mix fun r =>
      (hyb κ₁ κ₂ κ₃ m i).map (readBy p₀ r)) = accHyb T κ₁ κ₂ κ₃ := by
  simp only [PMF.integral_mix _ _ .of_finite, accHyb, integral_accR_eq_ex, PMF.ex_map_eq,
    integral_map (measurable_readBy _).aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  rw [PMF.expectation, tsum_eq_sum (s := .range m) (by simp +contextual [real_uniformBelow hm]), Finset.sum_range,
    Finset.sum_div]
  simp [real_uniformBelow hm, div_eq_inv_mul]
  exact Finset.sum_congr rfl fun _ _ => congrArg _ (congrArg _ (funext fun r => integral_congr_ae
    (.of_forall fun y => congrArg (fun s => (T s).real (some true)) (readBy_cleared r y))))

/-- The place `i` and the coins `r` are fixed. -/
private theorem approx_readBy (hε : 0 ≤ ε) (h₁ : Close p₀ t₁ κ₁ ε) (h₂ : Close p₀ t₂ κ₂ ε) (h₃ : Close p₀ t₃ κ₃ ε)
    (i : ℕ) (r : Rerand k m q) :
    Approx ((tab fun j : Fin m => if j.1 < i then t₁ else if j.1 = i then t₂ else t₃).bind fun y =>
      .pure (rerandQ p₀ r y)) ((hyb κ₁ κ₂ κ₃ m i).map (readBy p₀ r)) Eq (m * ε) := by
  have each (j : Fin m) : Close p₀ (if j.1 < i then t₁ else if j.1 = i then t₂ else t₃)
      (if j.1 < i then κ₁ else if j.1 = i then κ₂ else κ₃) ε := by
    split_ifs <;> assumption
  have all := approx_tab hε fun j => each j fun a => P02.extend a (r.1 j) ⬝ᵥ r.2
  refine (all.map _ fun y y' h => ?_).map_right ⟨measurable_readBy r, rfl⟩ fun _ _ => id
  exact Prod.ext (funext fun j => congrArg (P02.extend · _) (h j).1) (funext fun j => (h j).2)

/-- The errors `ε` in the `m` pairs, in the at most `(m + 1) k` uniform elements of `ℤ_q` and in the place add up. -/
theorem abs_accepts_hybQ_sub_le (hε : 0 ≤ ε) (h₁ : Close p₀ t₁ κ₁ (ε + k' * 2⁻¹ ^ p))
    (h₂ : Close p₀ t₂ κ₂ (ε + k' * 2⁻¹ ^ p)) (h₃ : Close p₀ t₃ κ₃ (ε + k' * 2⁻¹ ^ p)) (hk : k' ≤ k) (hm : 1 ≤ m)
    {μ} (hμ : (hybQ k m p₀ p t₁ t₂ t₃).Dist .fair μ)
    (T : Common.RandomFunction (Query k m q p₀) fun _ => Bool) :
    |T.accepts μ - accHyb T κ₁ κ₂ κ₃| ≤ m * ε + ((m + 1) * k + 1) * 2⁻¹ ^ p := by
  obtain ⟨ρ, hρ, tv⟩ := exists_dist_rerandCoins (k := k) (k' := k') (m := m) (q := q) (p := p)
  have approx : Approx (hybQ k m p₀ p t₁ t₂ t₃) _ _ _ := approx_mix (dist_unif m p) (tv_unifApx hm p) (by positivity)
    fun i => approx_mix_last hρ tv (by positivity) (approx_readBy (by positivity) h₁ h₂ h₃ i)
  have mem (s) : (T s).real (some true) ∈ Set.Icc 0 1 :=
    ⟨PMF.real_nonneg .., (PMF.pr_singleton ..).ge.trans (PMF.pr_le_one ..)⟩
  rw [Approx, hμ.wp_eq] at approx
  rw [T.accepts_eq_ex, ← integral_mix_readBy hm]
  refine (approx.abs_ex_sub_le (by positivity) (e := 0) .of_discrete measurable_zero (integrable_zero ..)
    (fun _ => le_rfl) mem mem (by simp)).trans_eq ?_
  have count : (m * k' + (m * (k - k') + k : ℕ) : ℝ) = (m + 1) * k := mod_cast uniform_count hk
  rw [← count]
  simp only [Pi.zero_apply, integral_zero]
  ring

end

/-! ## The densities of the second entries in Lemma 16.2 -/

section
variable [NeZero q] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {X : Submodule ℤ F} (O : Over X k q) {σ χ : ℝ}

/-- Given the rest, `G_ℝ` is Gaussian of a width `w ≥ 1/√2`. -/
private theorem dens_width (hχ : 0 < χ) {w : ℝ} (hw : 1 / √2 ≤ w) (x : F) (P : Ext F) :
    Dens ((gaussianMeasure ℝ w).bind fun r => pairAt O σ χ x (P + WithLp.toLp 2 (0, r))) (1 + √2 / χ) := by
  have pos : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hf : Measurable fun w : O.Y × ℝ => O.pair x w.1 (χ * (P.snd + w.2)) :=
    measurable_from_prod_countable_right fun z => (measurable_pair O x z).comp (by fun_prop)
  have point (r : ℝ) : pairAt O σ χ x (P + WithLp.toLp 2 (0, r)) =
      (barLaw O.Y σ P.fst).toMeasure.map fun z => O.pair x z (χ * (P.snd + r)) := by simp [pairAt_eq]
  have scale : gaussianMeasure ℝ (χ * w) = (gaussianMeasure ℝ w).map (χ • ·) := (gaussianMeasure_map_smul ..).symm
  have le : 1 / (χ * w) ≤ √2 / χ := by grw [← hw, mul_one_div, one_div_div]
  simp only [point, Measure.bind_map_comm _ _ hf]
  refine .bind _ .of_discrete fun z c => ?_
  have dens := dens_cgauss (mul_pos hχ pos) (O.lab z) (⟪x, (z : F)⟫_ℝ + χ * P.snd) c
  rw [scale, Measure.map_map (measurable_shift _ _) (measurable_const_smul χ)] at dens
  simp only [Over.pair, mul_add, ← add_assoc]
  exact dens.mono (by gcongr)

theorem dens_chEmb (hχ : 0 < χ) (x : F) (P : Ext F) : Dens (chEmb O σ χ x P) (1 + √2 / χ) := dens_width O hχ le_rfl x P

theorem dens_chTorus (hχ : 0 < χ) {ub : F} (hu : ‖ub‖ ≤ 1) (c : F) :
    Dens (chTorus O σ χ ub c) (1 + √2 / χ) := by
  have hw : 1 / √2 ≤ √(1 - 1 / 2 * ‖ub‖ ^ 2) := by logs [1 / 2 ≤ 1 - 1 / 2 * ‖ub‖ ^ 2]
  have hf : Measurable fun w : F × ℝ => mapJ (-ub) w.1 + WithLp.toLp 2 (0, w.2) := by fun_prop
  have hK : Measurable fun P => pairAt O σ χ ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + P) :=
    (measurable_pairAt O).fun_comp (by fun_prop)
  rw [chTorus, normal_sigma'_eq hu, Measure.bind_map _ hf hK, Measure.prod_bind _ _ (hK.fun_comp hf)]
  refine .bind _ (Measurable.measurable_bind_left (hK.comp hf)) fun v => ?_
  simpa only [← add_assoc] using dens_width O hχ hw ((χ / σ) • ub) (σ⁻¹ • mapJ ub c + mapJ (-ub) v)

end

/-! ## The pairs associated with lattice points -/

variable {B : QMat n} {O : Over (latM (matR B)) k q} {Y : List (QVec n)} {lab : QVec n → Fin O.k' → ZMod q} {σ χ : ℚ}
  (h : OverBy B O Y lab σ χ ε₁)
include h

theorem OverBy.toSmooth : Smooth O σ χ ε₁ where
  spans := isFullRankLattice_latM (Matrix.isUnit_det_map (Rat.castHom ℝ) h.det).ne_zero
  σ_pos := mod_cast h.wide.pos
  χ_pos := mod_cast h.χ_pos
  ε_pos := h.ε_pos
  ε_lt := h.ε_le.trans_lt one_half_lt_one
  eta_le := le_trans (mul_le_mul_of_nonneg_right (sqrt_le_iff.2 (by norm_num)) (eta_nonneg ..)) h.smooth

private theorem OverBy.lab_eq {z : QVec n} (hz : toSpace z ∈ O.Y) : lab z = O.lab ⟨_, hz⟩ :=
  (funext (h.lab z hz)).symm

variable (hp : 8 ≤ p)
include hp

private theorem OverBy.approx_klein {s : ℚ} (le : σ ^ 2 / 2 ≤ s) (c : QVec n) : Approx (klein Y s (-c) p)
    (latticeGaussian O.Y √s (toSpace c)).toMeasure (fun y z => toSpace (y + c) = z) (2⁻¹ ^ p) := by
  classical
  have ok : KleinOk Y s (-c) := h.wide.kleinOk le (-c)
  have hs : 0 < √s := sqrt_pos.2 (mod_cast ok.pos)
  let f (v : Vec (Fin n)) : O.Y := if hv : v + toSpace c ∈ O.Y then ⟨_, hv⟩ else 0
  have law : (exact Y √s (-c)).map (f ∘ toSpace) = latticeGaussian O.Y √s (toSpace c) := by
    have back : (f ∘ fun y : O.Y => y + -toSpace c) = id := funext fun z => by simp [f]
    rw [← PMF.map_comp, Draw.map_exact h.wide.indep hs, ← h.lat, cosetLaw, map_neg toSpace, neg_neg, PMF.map_comp,
      back,
      PMF.map_id]
  rw [← law]
  refine (approx_of_tv (dist_klein Y s (-c) p) (tv_kleinLaw ok hp) _).mono ?_ le_rfl
  rintro y _ ⟨rfl, hy⟩
  have mem : toSpace (y + c) ∈ O.Y := by
    rw [h.lat, ← mem_spanZ]
    simpa using (mem_support_exact h.wide.indep hs).1 hy
  rw [map_add] at mem
  simp [f, mem]

theorem OverBy.approx_pairAtQ (x : QVec n) {g : QVec (n + 1)} {G : Ext (Vec (Fin n))}
    (near : ‖G - toExt n (toSpace g)‖ ≤ ι) :
    Approx (pairAtQ Y lab σ χ p (drawData Y σ) x g) (pairAt O σ χ (toSpace x) G) (Near (χ * ι))
    (2⁻¹ ^ p + 2 * π * ι) := by
  obtain ⟨spans, hσ, hχ, -⟩ := h.toSmooth
  have fst : ‖toSpace (Fin.init g) - G.fst‖ ≤ ι := by
    rw [norm_sub_rev]
    exact (WithLp.norm_fst_le _ (G - _)).trans near
  have snd : |G.snd - g (.last n)| ≤ ι := (WithLp.norm_snd_le _ (G - _)).trans near
  have point := h.approx_klein hp le_rfl (σ • Fin.init g)
  rw [toSpace_smul, Rat.cast_div, Rat.cast_pow, sqrt_div (sq_nonneg _), sqrt_sq hσ.le, Rat.cast_ofNat] at point
  have tv : (barLaw O.Y σ (toSpace (Fin.init g))).toMeasure.totalVariation (barLaw O.Y σ G.fst).toMeasure ≤
      2 * π * ι := by
    grw [PMF.tv_toMeasure, tv_barLaw_le (spans_over O spans) hσ h.ε_pos h.ε_le h.smooth, fst]
  rw [pairAt_eq]
  simp only [pairAtQ, ortho_half]
  suffices unmarked : Approx ((klein Y (σ ^ 2 / 2) (-(σ • Fin.init g)) p).bind fun y => .step [23, 2, 7]
    (lab (y + σ • Fin.init g), x ⬝ᵥ (y + σ • Fin.init g) + χ * g (.last n))) _ _ _ from unmarked
  refine (Approx.step (point.of_tv (by positivity) tv) _ ?_).map_right ⟨.of_discrete, rfl⟩ fun _ _ => id
  rintro y ⟨_, hz⟩ rfl
  rw [h.lab_eq hz]
  refine near_coe ?_
  rw [inner_toSpace, Rat.cast_add, Rat.cast_mul, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hχ]
  gcongr

/-- The point `G` has a law `ρ` that is approximated within `ι`. -/
theorem OverBy.close_pairAtQ [NeZero q] (x : QVec n) {s : Alg coinSig α} {g : α → QVec (n + 1)} {ρ : Measure β}
    [IsProbabilityMeasure ρ] {G : β → Ext (Vec (Fin n))} (hG : Measurable G) (hη : 0 ≤ η) (hι : 0 ≤ ι)
    (dens : Dens (ρ.bind fun b => pairAt O σ χ (toSpace x) (G b)) (1 + √2 / χ))
    (hs : Approx s ρ (fun a b => ‖G b - toExt n (toSpace (g a))‖ ≤ ι) η) :
    Close p₀ (s.bind fun a => pairAtQ Y lab σ χ p (drawData Y σ) x (g a))
      (ρ.bind fun b => pairAt O σ χ (toSpace x) (G b)) (η + 2⁻¹ ^ p + (2 * π + 5 * 2 ^ p₀) * ι) := by
  have hχ : (0 : ℝ) < χ := mod_cast h.χ_pos
  have χ_le : (χ : ℝ) ≤ 1 := mod_cast h.χ_le
  have root : √2 ≤ 1.5 := sqrt_le_iff.2 (by norm_num)
  have near := hs.bind_kernel upper_fair hη (by positivity) ((measurable_pairAt O).fun_comp hG) fun a b =>
    h.approx_pairAtQ hp x
  refine (Close.of_near near (by positivity) (mul_nonneg hχ.le hι) (by positivity) dens).mono ?_
  calc _ = η + 2⁻¹ ^ p + (2 * π + 2 * (χ + √2) * 2 ^ p₀) * ι := by
        field
    _ ≤ η + 2⁻¹ ^ p + (2 * π + 5 * 2 ^ p₀) * ι := by
      gcongr
      linarith

/-- P03 Appendix B.2 for the pairs associated with `x`, `z ∼ D_(Y,σ)` and `e ∼ ν_χ`. -/
theorem OverBy.close_pairQ [NeZero q] (x : QVec n) :
    Close p₀ (pairQ Y lab χ p (drawData Y σ) x) (O.pairLaw (toSpace x) σ χ) (11 * 2 ^ p₀ * 2⁻¹ ^ p) := fun c => by
  obtain ⟨-, hσ, hχ, -⟩ := h.toSmooth
  have point := h.approx_klein hp (half_le_self (sq_nonneg σ)) 0
  have unit : (2⁻¹ : ℝ) ^ p ≤ 2 ^ p₀ * 2⁻¹ ^ p := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  rw [neg_zero, map_zero toSpace, Rat.cast_pow, sqrt_sq hσ.le] at point
  replace point : Approx (kleinOn Y (coords Y 0) p (Klein.ortho (gramL Y) (σ ^ 2)) 0) _ _ _ := point
  rw [coords_zero] at point
  rw [pairLaw_eq_bind]
  refine (point.bind_kernel upper_fair (by positivity) (by positivity) .of_discrete ?_).le
    (δ := _ + 10 * 2 ^ p₀ * 2⁻¹ ^ p) (by linarith)
  rintro y ⟨_, hz⟩ rfl
  simp only [add_zero] at hz ⊢
  simpa only [h.lab_eq hz, ← inner_toSpace] using!
    close_noisyQ hp hχ (mod_cast h.χ_le.trans one_le_two) (ς' := χ) (by simp [hχ.le]) (lab y) (x ⬝ᵥ y) c

end QL.P03
