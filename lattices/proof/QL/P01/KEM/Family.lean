/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.KEM.Laws
public import QL.P01.MLWE.Oracle
import QL.Num.Logs.Basic
import QL.NumberField.Cyclo.Divisors
public import QL.Text.Alg.Loops.Counter
public import QL.Text.Alg.Loops.Tab

/-! Section 12.5: the hypotheses of Theorem C in the parameter families for ML-KEM and ML-DSA; its bound for the
probability of failure is exponentially small in `n`. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.KEM

open MLWE MeasureTheory ProbabilityTheory Real

/-- The numbers `σ_s² = V`, `σ_e² = V'` and `B₀`. -/
@[expose] noncomputable def errOf (V V' B₀ : ℚ) (h : 0 < V ∧ V ≤ V' ∧ 1 ≤ B₀) : ErrParams where
  σs := √V
  σe := √V'
  B₀ := B₀
  σs_pos := sqrt_pos.2 (by num)
  σe_pos := sqrt_pos.2 (by num)
  scaling := by
    have pos : (0 : ℝ) < V := by num
    have le : (V : ℝ) ≤ V' := by num
    refine ⟨(one_le_div (sqrt_pos.2 pos)).2 (sqrt_le_sqrt le), V' / V, ?_⟩
    rw [div_pow, sq_sqrt pos.le, sq_sqrt (pos.le.trans le), Rat.cast_div]
  one_le := by num

theorem errOf_σs_sq {V V' B₀ : ℚ} (h) : (errOf V V' B₀ h).σs ^ 2 = V := sq_sqrt (by num)

theorem errOf_σe_sq {V V' B₀ : ℚ} (h) : (errOf V V' B₀ h).σe ^ 2 = V' := sq_sqrt (by num)

theorem errOf_ω_sq {V V' B₀ : ℚ} (h) : (errOf V V' B₀ h).ω ^ 2 = (V' / V : ℚ) := by
  rw [ErrParams.ω, div_pow, errOf_σs_sq, errOf_σe_sq, Rat.cast_div]

/-- The exponents `η / 5` and `η² k / x` in the bound of Theorem C exceed `0.7 / k'` by a margin. -/
@[mk_iff] structure Decays (k' k : ℕ) (η x : ℝ) : Prop where
  two_le : 2 ≤ k'
  lattice : 0.7 / k' + 1 / 2 ^ 11 ≤ η / 5
  norm : 0.7 / k' + 1 / 2 ^ 26 ≤ η ^ 2 * k / x

/-- The conditions of Table 12.1 for `c`, and those of Theorem C for `n ≥ 2^a₀`, in the whole family. -/
structure Family.Meets (F : Family) (E : ErrParams) (c : ℝ) (ωsq γ₀ η : ℚ) (a₀ k' : ℕ) : Prop where
  listed : F ∈ families
  one_le : 1 ≤ F.d
  samples : F.d ≤ F.m
  rank : F.d + F.m ≤ 15
  one_lt : 1 < γ₀
  pos : 0 < η
  le_one : η ≤ 1
  le_degree : 29 ≤ a₀
  degree_le : a₀ ≤ 30
  ω : E.ω ^ 2 = ωsq
  zero_le : F.lawS.real {0} ≤ 1 / 2
  /-- the bound of Theorem C (c) is at most `2^(-n/k')` -/
  tail : Decays k' (F.d + F.m) η (2 * E.B₀ ^ 4)
  round : ∀ {a q} {χ : ZMod q → ℤ}, F.Member a χ → E.B₀ * E.σs ≤ √(q / (2 ^ a : ℕ))
  rate : ∀ {a q} {χ : ZMod q → ℤ}, F.Member a χ →
    E.σ F.d F.m * √((F.d + F.m) * (2 ^ a : ℕ)) ≤ c * (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m))
  smallRate : ∀ {a q} {χ : ZMod q → ℤ}, F.Member a χ → SmallRate (2 ^ a) q F.d F.m E γ₀ η
  large : ∀ {a q} {χ : ZMod q → ℤ}, F.Member a χ → a₀ ≤ a → LargeModulus (2 ^ a) q F.d F.m E.ω (tZero (2 ^ a))
  rounded : ∀ {a q} {χ : ZMod q → ℤ}, F.Member a χ → ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Ω → Matrix (Fin F.m) (Fin F.d) (NegacyclicMod (2 ^ a) q)} {s e},
    Draws P F.lawS F.lawE A s e → RoundedHyp P E χ A s e ∧ IndepCoef P E s e ∧ pZero P E s e = 0

/-! ### The hypotheses of Theorem C on the coefficients -/

private theorem integral_unif_sq {q : ℕ} [NeZero q] (χ : ZMod q → ℤ) :
    ∫ y, (χ y : ℝ) ^ 2 ∂unif (ZMod q) = (∑ y ∈ Finset.range q, (χ y : ℝ) ^ 2) / q := by
  rw [integral_fintype .of_finite, Finset.sum_div]
  refine Finset.sum_nbij' (fun y => y.val) (fun y => y) (by simp [ZMod.val_lt]) (by simp) (by simp)
    (fun y hy => ZMod.val_cast_of_lt (by simpa using hy)) fun y _ => ?_
  simp [unif_real, div_eq_inv_mul]

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ τ : Measure ℤ} {B B' R : ℕ} {V V' M : ℚ}

namespace Centered

variable (hσ : Centered σ B V) {X : Ω → ℤ} (h : HasLaw X σ P)
include hσ h

private theorem ae_abs_le {b : ℝ} (hb : B ≤ b) : ∀ᵐ x ∂P, |(X x : ℝ)| ≤ b := by
  filter_upwards [(h.ae_iff (p := fun z => |z| ≤ B) (by fun_prop)).2 hσ.bound] with x hx
  exact le_trans (by exact_mod_cast hx) hb

private theorem ae_abs_add_le {q : ℕ} [NeZero q] {χ : ZMod q → ℤ} (hR : ∀ y, |χ y| ≤ R) {b : ℝ} (hb : B + R ≤ b) :
    ∀ᵐ z ∂P.prod (unif (ZMod q)), |((X z.1 + χ z.2 : ℤ) : ℝ)| ≤ b := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hσ.ae_abs_le h le_rfl)] with z hz
  calc |((X z.1 + χ z.2 : ℤ) : ℝ)| ≤ |(X z.1 : ℝ)| + |(χ z.2 : ℝ)| := by push_cast; exact abs_add_le ..
    _ ≤ B + R := add_le_add hz (by exact_mod_cast hR z.2)
    _ ≤ b := hb

private theorem integral_eq_zero : ∫ x, (X x : ℝ) ∂P = 0 :=
  (h.integral_comp (f := fun z : ℤ => (z : ℝ)) measurable_from_top.aestronglyMeasurable).trans hσ.mean

theorem integral_sq : ∫ x, (X x : ℝ) ^ 2 ∂P = V :=
  (h.integral_comp (f := fun z : ℤ => (z : ℝ) ^ 2) measurable_from_top.aestronglyMeasurable).trans hσ.moment

variable [IsProbabilityMeasure P]

private theorem memLp : MemLp (fun x => (X x : ℝ)) 2 P :=
  .of_bound (measurable_from_top.comp_aemeasurable h.aemeasurable).aestronglyMeasurable B (hσ.ae_abs_le h le_rfl)

private theorem moment_le {w : ℝ} (hw : V ≤ w ^ 2) : ModuleLattices.Moment P X w :=
  ⟨(hσ.memLp h).integrable_sq, (hσ.integral_sq h).trans_le hw⟩

private theorem integral_add_sq (c : ℤ) : ∫ x, ((X x + c : ℤ) : ℝ) ^ 2 ∂P = V + (c : ℝ) ^ 2 := by
  have square : Integrable (fun x => (X x : ℝ) ^ 2) P := (hσ.memLp h).integrable_sq
  have cross : Integrable (fun x => 2 * (X x : ℝ) * c) P :=
    (((hσ.memLp h).integrable one_le_two).const_mul 2).mul_const _
  have sum : Integrable (fun x => (X x : ℝ) ^ 2 + 2 * (X x : ℝ) * c) P := square.add cross
  simp only [Int.cast_add, add_sq]
  rw [integral_add sum (integrable_const _), integral_add square cross, integral_mul_const,
    integral_const_mul, hσ.integral_eq_zero h, hσ.integral_sq h]
  simp

/-- The second moments of `x'` and of `χ(y)` add, for `y` uniform and independent of `x'`. -/
private theorem moment_add_le {q : ℕ} [NeZero q] {χ : ZMod q → ℤ} (hR : ∀ y, |χ y| ≤ R)
    (hM : ∑ y ∈ Finset.range q, χ y ^ 2 ≤ M * q) {w : ℝ} (hw : V + M ≤ w ^ 2) :
    ModuleLattices.Moment (P.prod (unif (ZMod q))) (fun z => X z.1 + χ z.2) w := by
  have meas : AEMeasurable (fun z : Ω × ZMod q => (X z.1, z.2)) (P.prod (unif (ZMod q))) :=
    (h.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have meas_add : AEMeasurable (fun z : Ω × ZMod q => ((X z.1 + χ z.2 : ℤ) : ℝ)) (P.prod (unif (ZMod q))) :=
    ((Measurable.of_discrete (f := fun z : ℤ × ZMod q => ((z.1 + χ z.2 : ℤ) : ℝ))).comp_aemeasurable meas :)
  have integrable : Integrable (fun z : Ω × ZMod q => ((X z.1 + χ z.2 : ℤ) : ℝ) ^ 2) (P.prod (unif (ZMod q))) :=
    (MemLp.of_bound meas_add.aestronglyMeasurable _ (hσ.ae_abs_add_le h hR le_rfl)).integrable_sq
  refine ⟨integrable, ?_⟩
  calc _ = ∫ y, V + (χ y : ℝ) ^ 2 ∂unif (ZMod q) := by
        simp only [integral_prod_symm _ integrable, hσ.integral_add_sq h]
    _ = V + (∑ y ∈ Finset.range q, (χ y : ℝ) ^ 2) / q := by
        simp [integral_add (integrable_const _) .of_finite, integral_unif_sq]
    _ ≤ V + M := by
        gcongr
        rw [div_le_iff₀ (by num)]
        exact_mod_cast hM
    _ ≤ w ^ 2 := hw

/-- Conversely, a bound for the second moment of `x' + χ(y)` bounds the sum of the two. -/
theorem add_le_of_moment {q : ℕ} [NeZero q] {χ : ZMod q → ℤ} {w : ℝ}
    (moment : ModuleLattices.Moment (P.prod (unif (ZMod q))) (fun z => X z.1 + χ z.2) w) :
    V + (∑ y ∈ Finset.range q, (χ y : ℝ) ^ 2) / q ≤ w ^ 2 :=
  calc _ = ∫ y, V + (χ y : ℝ) ^ 2 ∂unif (ZMod q) := by
        simp [integral_add (integrable_const _) .of_finite, integral_unif_sq]
    _ = _ := by simp only [integral_prod_symm _ moment.1, hσ.integral_add_sq h]
    _ ≤ w ^ 2 := moment.2

end Centered

variable {n q d m : ℕ} [NeZero n] {A : Ω → Matrix (Fin m) (Fin d) (NegacyclicMod n q)} {s e} (h : Draws P σ τ A s e)
include h

private theorem Draws.meas (p) : AEMeasurable (fun x => coef (s x) (e x) p) P := by
  obtain ⟨i | i, j⟩ := p
  exacts [(h.lawS i j).aemeasurable, (h.lawE i j).aemeasurable]

variable (hσ : Centered σ B V) (hτ : Centered τ B' V') {E : ErrParams}
include hσ hτ

private theorem Draws.pZero_eq_zero (hB : B ≤ E.B₀ * E.σs) (hB' : B' ≤ E.B₀ * E.σe) : pZero P E s e = 0 := by
  have bounded : ∀ p, ∀ᵐ x ∂P, |(coef (s x) (e x) p : ℝ)| ≤ E.B₀ * E.width d m p.1
    | (.inl i, j) => hσ.ae_abs_le (h.lawS i j) hB
    | (.inr i, j) => hτ.ae_abs_le (h.lawE i j) hB'
  rw [pZero, measureReal_def, measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
  filter_upwards [ae_all_iff.2 bounded] with x hx ⟨p, hp⟩
  exact (hx p).not_gt hp

variable [IsProbabilityMeasure P]

/-- The hypotheses of Theorem C (c) from the laws. -/
private theorem Draws.roundedHyp [NeZero q] {χ : ZMod q → ℤ} (hR : ∀ y, |χ y| ≤ R)
    (hM : ∑ y ∈ Finset.range q, χ y ^ 2 ≤ M * q) (hs : V ≤ E.σs ^ 2) (he : V' + M ≤ E.σe ^ 2) (hB : B ≤ E.B₀ * E.σs)
    (hB' : B' + R ≤ E.B₀ * E.σe) (hq : E.B₀ * E.σs ≤ √(q / n)) : RoundedHyp P E χ A s e where
  meas := h.meas
  indep := h.indep
  indepA := h.indepA
  moment_s i j := hσ.moment_le (h.lawS i j) hs
  bound_s i j := hσ.ae_abs_le (h.lawS i j) hB
  small := hq
  moment_e i j := hτ.moment_add_le (h.lawE i j) hR hM he
  bound_e i j := hτ.ae_abs_add_le (h.lawE i j) hR hB'

/-- The first hypothesis of Theorem C from the laws. -/
private theorem Draws.indepCoef (hs : V ≤ E.σs ^ 2) (he : V' ≤ E.σe ^ 2) : IndepCoef P E s e where
  meas := h.meas
  indep := h.indep
  moment
    | (.inl i, j) => hσ.moment_le (h.lawS i j) hs
    | (.inr i, j) => hτ.moment_le (h.lawE i j) he

end

/-! ### The ratio `σ/q` and the modulus -/

/-- A bound of `σ` by `q^(m/k)`, raised to the power `2 k`. -/
theorem rate_iff (E : ErrParams) {d m : ℕ} (hk : d + m ≠ 0) {x c q : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hq : 0 ≤ q) :
    E.σ d m * x ≤ c * q ^ ((m : ℝ) / (d + m)) ↔
      (E.σs ^ 2) ^ d * (E.σe ^ 2) ^ m * (x ^ 2) ^ (d + m) ≤ (c ^ 2) ^ (d + m) * (q ^ 2) ^ m := by
  have k_ne : (d : ℝ) + m ≠ 0 := by exact_mod_cast hk
  have σs_pos := E.σs_pos
  have σe_pos := E.σe_pos
  have root_pow {y : ℝ} (hy : 0 ≤ y) (j : ℕ) : (y ^ ((j : ℝ) / (d + m))) ^ (2 * (d + m)) = (y ^ 2) ^ j := by
    rw [← rpow_mul_natCast hy, ← pow_mul, ← rpow_natCast]
    congr 1
    push_cast
    field_simp
  rw [ErrParams.σ, ← pow_le_pow_iff_left₀ (n := 2 * (d + m)) (by positivity) (by positivity) (by omega)]
  simp only [mul_pow, root_pow σs_pos.le, root_pow σe_pos.le, root_pow hq, pow_mul x, pow_mul c]

private theorem two_rpow_le {η : ℝ} (nonneg : 0 ≤ η) (le_one : η ≤ 1) : (1 - 7 / 20 * η) ^ 2 * 2 ^ η ≤ 1 := by logs

/-- The ratio `(7 a + 27) / (7 a + 20)` of consecutive bounds for `t₀` decreases. -/
private theorem growth_mono {a₀ a e j : ℕ} (ha : a₀ ≤ a) (h : (7 * a₀ + 27) ^ e ≤ 2 ^ j * (7 * a₀ + 20) ^ e) :
    (7 * a + 27 : ℝ) ^ e ≤ 2 ^ j * (7 * a + 20) ^ e := by
  logs [(7 * a + 27 : ℝ) * (7 * a₀ + 20) ≤ (7 * a + 20) * (7 * a₀ + 27)]

private theorem mul_pow_le_of_growth {C ρ : ℝ} {a₀ a e j : ℕ} (hC : 0 ≤ C) (ha : a₀ ≤ a)
    (base : C * (7 * a₀ + 20) ^ e ≤ (ρ * 2 ^ a₀) ^ j) (growth : (7 * a₀ + 27) ^ e ≤ 2 ^ j * (7 * a₀ + 20) ^ e) :
    C * (7 * a + 20) ^ e ≤ (ρ * 2 ^ a) ^ j := by
  induction a, ha using Nat.le_induction with
  | base => exact base
  | succ a ha ih =>
    rw [show (7 * (a + 1 : ℕ) + 20 : ℝ) = 7 * a + 27 by push_cast; ring, pow_succ', mul_left_comm, mul_pow]
    logs [growth_mono ha growth]

/-- Section 12.5, before Table 12.1, «(Large modulus) holds in the families for all sufficiently large `n`»: under
(Small ratio) `(q / ω)^(2 m) ≥ (σ_s² k n)^k`, whatever `ω` is. -/
theorem largeModulus_of_smallRate {a a₀ q d m : ℕ} {E : ErrParams} {γ₀ η V : ℝ} (hq : q.Prime) (ha : a₀ ≤ a)
    (hd : 1 ≤ d) (hγ : 1 ≤ γ₀) (hη : 0 ≤ η) (hV : 0 ≤ V) (moment : V ≤ E.σs ^ 2)
    (small : SmallRate (2 ^ a) q d m E γ₀ η)
    (base : 4 * (7 * a₀ + 20) ^ (2 * (d + m)) ≤ (V * (d + m) * 2 ^ a₀) ^ d)
    (growth : (7 * a₀ + 27) ^ (2 * (d + m)) ≤ 2 ^ d * (7 * a₀ + 20) ^ (2 * (d + m))) :
    LargeModulus (2 ^ a) q d m E.ω (tZero (2 ^ a)) := by
  have σs_pos := E.σs_pos
  have σe_pos := E.σe_pos
  have ω_pos : 0 < E.ω := div_pos σe_pos σs_pos
  have σ_pos : 0 < E.σ d m := by unfold ErrParams.σ; positivity
  have t_nonneg : 0 ≤ tZero (2 ^ a) := by unfold tZero; positivity
  have θ_nonneg : 0 ≤ thetaQ (2 ^ a) q := rpow_nonneg (by positivity) _
  have rate : E.σ d m * √((d + m) * (2 ^ a : ℕ)) ≤ 1 * (q : ℝ) ^ ((m : ℝ) / (d + m)) := by
    rw [smallRate_iff_mul_le (by omega) (by positivity) hq.ne_zero (by positivity)] at small
    rw [one_mul]
    exact small.trans' (le_mul_of_one_le_left (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_rpow one_le_two hη) hγ))
  have ratio : (E.σs ^ 2 * ((d + m) * 2 ^ a)) ^ (d + m) ≤ ((q / E.ω) ^ 2) ^ m := by
    rw [rate_iff E (by omega) (by positivity) one_pos.le (by positivity), sq_sqrt (by positivity)] at rate
    rw [div_pow, div_pow, le_div_iff₀ (by positivity), ErrParams.ω]
    refine le_of_eq_of_le ?_ (rate.trans_eq (by simp))
    rw [mul_pow, pow_add (E.σs ^ 2), div_pow, div_pow, Nat.cast_pow, Nat.cast_two]
    field_simp
  have square : (thetaQ (2 ^ a) q * tZero (2 ^ a) ^ (d + m)) ^ 2 ≤ (E.σs ^ 2 * ((d + m) * 2 ^ a)) ^ d :=
    calc _ = thetaQ (2 ^ a) q ^ 2 * tZero (2 ^ a) ^ (2 * (d + m)) := by ring
      _ ≤ 2 ^ 2 * (7 * a + 20) ^ (2 * (d + m)) := by
          gcongr
          exacts [thetaQ_le_two hq, tZero_two_pow_le a]
      _ ≤ (V * (d + m) * 2 ^ a) ^ d := mul_pow_le_of_growth (by positivity) ha (by linarith) growth
      _ ≤ _ := by rw [mul_assoc]; gcongr
  rw [LargeModulus, ← Nat.cast_add, ← Nat.cast_mul, le_rpow_div_iff (by omega) (by positivity) (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ = ((thetaQ (2 ^ a) q * tZero (2 ^ a) ^ (d + m)) ^ 2) ^ (d + m) := pow_right_comm ..
    _ ≤ ((E.σs ^ 2 * ((d + m) * 2 ^ a)) ^ d) ^ (d + m) := by gcongr
    _ = ((E.σs ^ 2 * ((d + m) * 2 ^ a)) ^ (d + m)) ^ d := pow_right_comm ..
    _ ≤ (((q / E.ω) ^ 2) ^ m) ^ d := by gcongr
    _ = _ := by ring

private theorem Family.Member.rate {F : Family} {a q : ℕ} {χ : ZMod q → ℤ} (hF : F.Member a χ) {V V' B₀ : ℚ} {h}
    (hd : 1 ≤ F.d) (hm : F.d ≤ F.m) {c : ℝ} (hc : 0 ≤ c) (H : (V : ℝ) ^ F.d * V' ^ F.m * (F.d + F.m) ^ (F.d + F.m) ≤
      (c ^ 2) ^ (F.d + F.m) * F.ratio ^ (2 * F.m) * 256 ^ (F.m - F.d)) :
    (errOf V V' B₀ h).σ F.d F.m * √((F.d + F.m) * (2 ^ a : ℕ)) ≤ c * (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m)) := by
  have hn : (256 : ℝ) ≤ (2 ^ a : ℕ) := by exact_mod_cast Nat.pow_le_pow_right two_pos hF.degree
  have hq : (F.ratio : ℝ) * (2 ^ a : ℕ) ≤ q := by exact_mod_cast hF.ratio
  have exponent : F.m - F.d + (F.d + F.m) = 2 * F.m := by omega
  rw [rate_iff _ (by omega) (by positivity) hc (by positivity), errOf_σs_sq, errOf_σe_sq, sq_sqrt (by positivity)]
  generalize ((2 ^ a : ℕ) : ℝ) = n at *
  calc _ = (V : ℝ) ^ F.d * V' ^ F.m * (F.d + F.m) ^ (F.d + F.m) * n ^ (F.d + F.m) := by rw [mul_pow, ← mul_assoc]
    _ ≤ (c ^ 2) ^ (F.d + F.m) * F.ratio ^ (2 * F.m) * 256 ^ (F.m - F.d) * n ^ (F.d + F.m) := by gcongr ?_ * _
    _ ≤ (c ^ 2) ^ (F.d + F.m) * F.ratio ^ (2 * F.m) * n ^ (F.m - F.d) * n ^ (F.d + F.m) := by gcongr
    _ = (c ^ 2) ^ (F.d + F.m) * (F.ratio * n) ^ (2 * F.m) := by rw [mul_assoc, ← pow_add, exponent, mul_pow, mul_assoc]
    _ ≤ (c ^ 2) ^ (F.d + F.m) * q ^ (2 * F.m) := by gcongr
    _ = _ := by rw [pow_mul]

private theorem Family.Member.large {F : Family} {a q : ℕ} {χ : ZMod q → ℤ} (hF : F.Member a χ) {ω w : ℝ} {a₀ : ℕ}
    (ha : a₀ ≤ a) (hd : 1 ≤ F.d) (hω : 0 < ω) (hw : ω ≤ w)
    (base : 2 ^ (F.d + F.m) * w ^ (F.d * F.m) * (7 * a₀ + 20) ^ (F.d + F.m) ^ 2 ≤ (F.ratio * 2 ^ a₀) ^ (F.d * F.m))
    (growth : (7 * a₀ + 27) ^ (F.d + F.m) ^ 2 ≤ 2 ^ (F.d * F.m) * (7 * a₀ + 20) ^ (F.d + F.m) ^ 2) :
    LargeModulus (2 ^ a) q F.d F.m ω (tZero (2 ^ a)) := by
  have w_pos : 0 < w := hω.trans_le hw
  have t_nonneg : 0 ≤ tZero (2 ^ a) := by unfold tZero; positivity
  have θ_nonneg : 0 ≤ thetaQ (2 ^ a) q := rpow_nonneg (by positivity) _
  have pow_le : (thetaQ (2 ^ a) q * tZero (2 ^ a) ^ (F.d + F.m)) ^ (F.d + F.m) ≤ (q / ω) ^ (F.d * F.m) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc _ = thetaQ (2 ^ a) q ^ (F.d + F.m) * ω ^ (F.d * F.m) * tZero (2 ^ a) ^ (F.d + F.m) ^ 2 := by ring
      _ ≤ 2 ^ (F.d + F.m) * w ^ (F.d * F.m) * (7 * a + 20) ^ (F.d + F.m) ^ 2 := by
          gcongr
          exacts [thetaQ_le_two hF.prime, tZero_two_pow_le a]
      _ ≤ (F.ratio * 2 ^ a) ^ (F.d * F.m) := mul_pow_le_of_growth (by positivity) ha base growth
      _ ≤ q ^ (F.d * F.m) := by
          gcongr
          exact_mod_cast hF.ratio
  rwa [LargeModulus, ← Nat.cast_add, ← Nat.cast_mul, le_rpow_div_iff (by omega) (by positivity) (by positivity)]

/-! ### The conditions as inequalities between rational numbers -/

/-- The inequalities between numbers that give `Family.Meets` for `errOf V V' B₀`. -/
structure Family.Checks (F : Family) (U U' : ℚ) (B B' R : ℕ) (w V V' B₀ : ℚ) (c : ℝ) (ωsq γ₀ η : ℚ) (a₀ k' : ℕ) :
    Prop where
  one_le : 1 ≤ F.d
  samples : F.d ≤ F.m
  rank : F.d + F.m ≤ 15
  nonneg : 0 ≤ c
  one_lt : 1 < γ₀
  pos : 0 < η
  le_one : η ≤ 1
  le_degree : 29 ≤ a₀
  degree_le : a₀ ≤ 30
  /-- `R` bounds the rounding errors -/
  le_lo : -R ≤ F.lo
  hi_le : F.hi ≤ R
  ω : V' / V = ωsq
  /-- `w` bounds the ratio `ω` -/
  ω_le : ωsq ≤ w ^ 2
  w_nonneg : 0 ≤ w
  /-- `U` and `U'` are the second moments of the two laws -/
  moment_s : U ≤ V
  moment_e : U' + 1.005 * F.moment ≤ V'
  moment_nonneg : 0 ≤ F.moment
  /-- `B` and `B'` are the bounds of the two laws -/
  bound_s : B ^ 2 ≤ B₀ ^ 2 * V
  bound_e : (B' + R) ^ 2 ≤ B₀ ^ 2 * V'
  round : B₀ ^ 2 * V ≤ F.ratio
  tail : Decays k' (F.d + F.m) η (2 * B₀ ^ 4)
  rate : (V : ℝ) ^ F.d * V' ^ F.m * (F.d + F.m) ^ (F.d + F.m) ≤
    (c ^ 2) ^ (F.d + F.m) * F.ratio ^ (2 * F.m) * 256 ^ (F.m - F.d)
  small : (V : ℝ) ^ F.d * V' ^ F.m * (F.d + F.m) ^ (F.d + F.m) ≤
    (((1 - 7 / 20 * η) ^ 2 / γ₀) ^ 2) ^ (F.d + F.m) * F.ratio ^ (2 * F.m) * 256 ^ (F.m - F.d)
  large : 2 ^ (F.d + F.m) * w ^ (F.d * F.m) * (7 * a₀ + 20) ^ (F.d + F.m) ^ 2 ≤ (F.ratio * 2 ^ a₀) ^ (F.d * F.m)
  growth : (7 * a₀ + 27) ^ (F.d + F.m) ^ 2 ≤ 2 ^ (F.d * F.m) * (7 * a₀ + 20) ^ (F.d + F.m) ^ 2

private theorem le_mul_sqrt {x b v : ℝ} (hb : 0 ≤ b) (h : x ^ 2 ≤ b ^ 2 * v) : x ≤ b * √v := by logs

section

variable {F : Family} {V V' B₀ U U' w ωsq γ₀ η : ℚ} {h : 0 < V ∧ V ≤ V' ∧ 1 ≤ B₀} {c : ℝ} {a₀ k' B B' R : ℕ}

namespace Family.Checks

variable (H : F.Checks U U' B B' R w V V' B₀ c ωsq γ₀ η a₀ k') {a q : ℕ} {χ : ZMod q → ℤ} (hF : F.Member a χ)
include H hF

private theorem mul_σs_le : (errOf V V' B₀ h).B₀ * (errOf V V' B₀ h).σs ≤ √(q / (2 ^ a : ℕ)) := by
  refine le_sqrt_of_sq_le ?_
  calc _ = (B₀ : ℝ) ^ 2 * V := by rw [mul_pow, errOf_σs_sq]; rfl
    _ ≤ q / (2 ^ a : ℕ) := by logs [H.round, hF.ratio]

private theorem smallRate : SmallRate (2 ^ a) q F.d F.m (errOf V V' B₀ h) γ₀ η := by
  have γ_pos : (0 : ℝ) < γ₀ := by num [H.one_lt]
  rw [smallRate_iff_mul_le (by num [H.one_le]) (by positivity) hF.prime.ne_zero γ_pos]
  calc _ ≤ 2 ^ (η : ℝ) * γ₀ * ((1 - 7 / 20 * η) ^ 2 / γ₀ * (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m))) := by
        gcongr _ * ?_
        exact hF.rate H.one_le H.samples (by positivity) H.small
    _ = (1 - 7 / 20 * η) ^ 2 * 2 ^ (η : ℝ) * (q : ℝ) ^ ((F.m : ℝ) / (F.d + F.m)) := by field_simp
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (two_rpow_le (by num [H.pos]) (by num [H.le_one]))

private theorem largeModulus (ha : a₀ ≤ a) :
    LargeModulus (2 ^ a) q F.d F.m (errOf V V' B₀ h).ω (tZero (2 ^ a)) := by
  have ω_le : (errOf V V' B₀ h).ω ≤ w := by
    refine le_of_sq_le_sq ?_ (by num [H.w_nonneg])
    rw [errOf_ω_sq, H.ω]
    exact_mod_cast H.ω_le
  exact hF.large ha H.one_le (one_pos.trans_le (errOf ..).scaling.one_le) ω_le (by exact_mod_cast H.large) H.growth

private theorem rounded (hS : Centered F.lawS B U) (hE : Centered F.lawE B' U') {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Matrix (Fin F.m) (Fin F.d) (NegacyclicMod (2 ^ a) q)} {s e}
    (hD : Draws P F.lawS F.lawE A s e) :
    RoundedHyp P (errOf V V' B₀ h) χ A s e ∧ IndepCoef P (errOf V V' B₀ h) s e ∧ pZero P (errOf V V' B₀ h) s e = 0 := by
  have := NeZero.mk hF.prime.ne_zero
  set E := errOf V V' B₀ h
  have round_le (y) : |χ y| ≤ R := abs_le.2 ⟨H.le_lo.trans (hF.range y).1, (hF.range y).2.trans H.hi_le⟩
  have moment_s : U ≤ E.σs ^ 2 := by rw [errOf_σs_sq]; exact_mod_cast H.moment_s
  have moment_e : U' + (1.005 * F.moment : ℚ) ≤ E.σe ^ 2 := by rw [errOf_σe_sq]; exact_mod_cast H.moment_e
  have moment_e' : U' ≤ E.σe ^ 2 := moment_e.trans' (by num [H.moment_nonneg])
  have bound_s : B ≤ E.B₀ * E.σs := le_mul_sqrt (b := B₀) (by num) (by exact_mod_cast H.bound_s)
  have bound_e : B' + R ≤ E.B₀ * E.σe := le_mul_sqrt (b := B₀) (by num) (by exact_mod_cast H.bound_e)
  have bound_e' : B' ≤ E.B₀ * E.σe := bound_e.trans' (by num)
  exact ⟨hD.roundedHyp hS hE round_le hF.moment moment_s moment_e bound_s bound_e (H.mul_σs_le hF),
    hD.indepCoef hS hE moment_s moment_e', hD.pZero_eq_zero hS hE bound_s bound_e'⟩

end Family.Checks

theorem Family.Checks.meets (H : F.Checks U U' B B' R w V V' B₀ c ωsq γ₀ η a₀ k') (listed : F ∈ families)
    (hS : Centered F.lawS B U) (hE : Centered F.lawE B' U') (h0 : F.lawS.real {0} ≤ 1 / 2) :
    F.Meets (errOf V V' B₀ h) c ωsq γ₀ η a₀ k' :=
  { H with
    listed
    ω := H.ω ▸ errOf_ω_sq h
    zero_le := h0
    round := H.mul_σs_le
    rate hF := hF.rate H.one_le H.samples H.nonneg H.rate
    smallRate := H.smallRate
    large := H.largeModulus
    rounded hF := H.rounded hF hS hE }

end

/-- Section 12.5, before Table 12.1, «not all members satisfy the hypotheses of Theorem 9.1»: the condition on
`3 σ √(kn)` fails for `m = d`, `q < 9 η₁ d n` and `σ² ≥ η₁ / 2`. -/
theorem not_rate_three {d n q η₁ : ℕ} (hq : q < 9 * η₁ * d * n) {σ : ℝ} (h0 : 0 ≤ σ) (hσ : (η₁ : ℝ) / 2 ≤ σ ^ 2) :
    ¬3 * σ * √((d + d) * n) ≤ (q : ℝ) ^ ((d : ℝ) / (d + d)) := by
  have d_pos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hq)
  have exponent : (d : ℝ) / (d + d) = 1 / 2 := by field_simp; ring
  rw [exponent, ← sqrt_eq_rpow, not_le, sqrt_lt (by positivity) (by positivity)]
  calc (q : ℝ) < 9 * η₁ * d * n := by exact_mod_cast hq
    _ = 9 * (η₁ / 2) * ((d + d) * n) := by ring
    _ ≤ 9 * σ ^ 2 * ((d + d) * n) := by gcongr
    _ = (3 * σ * √((d + d) * n)) ^ 2 := by rw [mul_pow, sq_sqrt (by positivity)]; ring

/-! ### The probability of failure -/

/-- A margin `δ` in the exponent absorbs the factor `C`. -/
private theorem mul_exp_le_quarter {C r c δ n : ℝ} (hn : 0 ≤ n) (hr : c + δ ≤ r) (hC : 4 * C ≤ exp (δ * n)) :
    C * exp (-r * n) ≤ exp (-c * n) / 4 := by logs [exp (δ * n) * exp (-r * n) ≤ exp (-c * n)]

private theorem lattice_factor_le {k : ℕ} {l n : ℝ} (hk : k ≤ 15) (hn : 2 ^ 29 ≤ n) (nonneg : 0 ≤ l) (hl : l ≤ n + 2) :
    4 * (12 * (3 / 2) ^ k * l) ≤ exp (1 / 2 ^ 11 * n) := by logs

/-- Each of the three terms is at most a quarter of `exp (-0.7 n / k')`. -/
theorem tail_le {d m k' a q : ℕ} {x η : ℝ} (hk : d + m ≤ 15) (h : Decays k' (d + m) η x) (ha : 29 ≤ a) (hq : 2 ≤ q)
    (hlog : q.log2 ≤ 2 ^ a) :
    12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
      2 * exp (-η ^ 2 * ((d + m) * (2 ^ a : ℕ)) / x) + 2 * (1 / 2) ^ 2 ^ a ≤ 2 ^ (-((2 ^ a : ℕ) : ℝ) / k') := by
  have log_le : log (2 * q) ≤ (2 ^ a : ℕ) + 2 :=
    (log_two_mul_le_of_log2 hq hlog).trans (mod_cast mul_le_of_le_one_right (by positivity) (by num))
  have hn : (2 : ℝ) ^ 29 ≤ (2 ^ a : ℕ) := by exact_mod_cast Nat.pow_le_pow_right two_pos ha
  have half_pow : (1 / 2 : ℝ) ^ 2 ^ a = exp (-log 2 * (2 ^ a : ℕ)) := by
    rw [mul_comm, exp_nat_mul, exp_neg, exp_log two_pos, one_div]
  rw [half_pow, ← Nat.cast_add]
  generalize ((2 ^ a : ℕ) : ℝ) = n at *
  have n_nonneg : 0 ≤ n := by num
  have rate_le : (0.7 : ℝ) / k' ≤ 0.7 / 2 := by gcongr; num [h.two_le]
  have eight_le : 4 * 2 ≤ exp (1 / 2 ^ 26 * n) := by linarith [add_one_le_exp (1 / 2 ^ 26 * n)]
  have lattice : 12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * n) ≤ exp (-(0.7 / k') * n) / 4 :=
    mul_exp_le_quarter n_nonneg h.lattice (lattice_factor_le hk hn (log_nonneg (by num)) log_le)
  have norm : 2 * exp (-(η ^ 2 * (d + m : ℕ) / x) * n) ≤ exp (-(0.7 / k') * n) / 4 :=
    mul_exp_le_quarter n_nonneg h.norm eight_le
  have zero : 2 * exp (-log 2 * n) ≤ exp (-(0.7 / k') * n) / 4 :=
    mul_exp_le_quarter n_nonneg (by linarith [log_two_gt_d9]) eight_le
  calc _ = 12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(η / 5) * n) + 2 * exp (-(η ^ 2 * (d + m : ℕ) / x) * n) +
        2 * exp (-log 2 * n) := by ring_nf
    _ ≤ exp (-(0.7 / k') * n) := by linarith [exp_pos (-(0.7 / k') * n)]
    _ ≤ _ := by logs [h.two_le]

namespace Family.Meets

variable {F : Family} {E : ErrParams} {c : ℝ} {ωsq γ₀ η : ℚ} {a₀ k' a q : ℕ} {χ : ZMod q → ℤ}
  (h : F.Meets E c ωsq γ₀ η a₀ k')
include h

theorem numbers (hq : 2 ≤ q) : Numbers F.d F.m q E.ω ωsq γ₀ η :=
  ⟨h.one_le, h.one_le.trans h.samples, hq, E.scaling.one_le, h.ω, h.one_lt, h.pos, h.le_one⟩

theorem numbers_sqrt (q : ℕ) (hq : 2 ≤ q) : Numbers F.d F.m q √ωsq ωsq γ₀ η := by
  rw [← h.ω, sqrt_sq (zero_le_one.trans (h.numbers hq).one_le)]
  exact h.numbers hq

theorem prob_zero_le {n : ℕ} [NeZero n] {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Ω → Matrix (Fin F.m) (Fin F.d) (NegacyclicMod n q)} {s e} (hD : Draws P F.lawS F.lawE A s e) :
    P.real {x | s x = 0} ≤ (1 / 2) ^ n :=
  (hD.prob_zero_le h.zero_le).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_mul_of_pos_left n h.one_le))

variable (mem : F.Member a χ) (ha : a₀ ≤ a) (hlog : q.log2 ≤ 2 ^ a) {Ω : Type} [MeasurableSpace Ω] [Finite Ω]
  [MeasurableSingletonClass Ω] {A : Ω → Matrix (Fin F.m) (Fin F.d) (NegacyclicMod (2 ^ a) q)} {s e}
  (hD : Draws (unif Ω) F.lawS F.lawE A s e) {good : Ω → Prop}
include mem ha hlog hD

/-- The last sentence of Section 12.5: the bound of Theorem C and the term for uniqueness, as a count. -/
theorem count_le {k'' : ℕ} {x : ℝ} {sure : Ω → Prop} (tail : Decays k'' (F.d + F.m) η x)
    (hp : (unif Ω).real {ω | ¬sure ω} ≤ 12 * (3 / 2) ^ (F.d + F.m) * log (2 * q) * exp (-(η / 5) * (2 ^ a : ℕ)) +
      2 * exp (-η ^ 2 * ((F.d + F.m) * (2 ^ a : ℕ)) / x) + (1 / 2) ^ 2 ^ a)
    (hg : ∀ ω, sure ω → OneSmall F.Bs F.Be (A ω) → good ω) :
    2 ^ 2 ^ a * Nat.card {ω // ¬good ω} ^ k'' ≤ Nat.card Ω ^ k'' := by
  have := NeZero.mk mem.prime.ne_zero
  have large : 29 ≤ a := h.le_degree.trans ha
  have not_one : (unif Ω).real {ω | ¬OneSmall F.Bs F.Be (A ω)} ≤ (1 / 2) ^ 2 ^ a :=
    (hD.uniform.measureReal_eq .of_discrete).trans_le (prob_not_oneSmall_le h.listed mem (by omega))
  have cover : {ω | ¬good ω} ⊆ {ω | ¬sure ω} ∪ {ω | ¬OneSmall F.Bs F.Be (A ω)} := fun ω bad =>
    not_and_or.1 fun both => bad (hg ω both.1 both.2)
  refine count_le_of_prob (one_le_two.trans tail.two_le) ?_
  calc _ ≤ (unif Ω).real {ω | ¬sure ω} + (unif Ω).real {ω | ¬OneSmall F.Bs F.Be (A ω)} :=
        (measureReal_mono cover).trans (measureReal_union_le ..)
    _ ≤ _ := by linarith [tail_le h.rank tail large mem.prime.two_le hlog]

/-- Theorem C (c) in a family, as a count. -/
theorem count_le_rounded [Nonempty Ω]
    (hg : ∀ ω, (listDecode (A ω) (MLWE.sample (A ω) (s ω) (roundedErr χ (A ω) (s ω) (e ω))) ωsq γ₀ η).Sure filtAns
      (Contains γ₀ (s ω, roundedErr χ (A ω) (s ω) (e ω))) → OneSmall F.Bs F.Be (A ω) → good ω) :
    2 ^ 2 ^ a * Nat.card {ω // ¬good ω} ^ k' ≤ Nat.card Ω ^ k' := by
  have := NeZero.mk mem.prime.ne_zero
  have bound := prob_listDecode_rounded (h.numbers mem.prime.two_le) (le_trans (by norm_num) mem.degree) mem.prime
    hD.uniform (h.rounded mem hD).1 (h.large mem ha) (h.smallRate mem)
  exact h.count_le mem ha hlog hD h.tail (bound.trans (add_le_add le_rfl (h.prob_zero_le hD))) hg

end Family.Meets

end QL.KEM
