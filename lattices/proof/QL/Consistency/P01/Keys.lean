/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Abstract
import QL.Analysis.Asymp.Tactic.Rules
public import QLStatement.P01.Performs
public import QLStatement.P01.Side.NTRU.Trapdoors
import QL.P01.LS15.Main
import QL.Lattice.Lwe.Torus
import Mathlib.NumberTheory.Bertrand
import QL.NumberField.Cyclo.Canonical
import QL.P01.NTRU.Text
import QL.P01.Witness.ModuleLWE
import QL.P01.Witness.Modules
import QL.Num.Logs.Basic
import QL.Prob.Uniform.Characters
import QL.Algebra.Negacyclic.Embed
import QL.Lattice.Torus.Haar
import QL.Prob.Measure.PiMix
import QL.Prob.Tail.Noisy

/-! # Paper 1, Part 2: small ranks, widths, noise rates and NTRU keys exist in every ring degree -/

public section

/-! ## At small noise rates polynomially many samples determine the secret of M-SLWE -/

namespace QL.LS15

open Euclid MeasureTheory ProbabilityTheory Real
open scoped ENNReal

variable {n q d m : ℕ} [NeZero n] {α : ℝ}

/-- An elliptical error with widths at most `α` has coefficients of norm below `α`, but for the probability `2^(-n)`. -/
private theorem ellipt_tail {r : Fin n → ℝ} (hr : ∀ j, 0 < r j ∧ r j ≤ α) : ellipt r {x | α ≤ ‖x‖} ≤ 2⁻¹ ^ n := by
  let Q (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ j, ‖canon x j‖ ^ 2 / r j ^ 2
  have density (x) : ∏ j, exp (-π * ‖canon x j‖ ^ 2 / r j ^ 2) = exp (-π * Q x) := by
    simp only [Q, ← exp_sum, Finset.mul_sum, mul_div_assoc]
  have measurable : Measurable fun x => ENNReal.ofReal (exp (-π * Q x)) := by unfold Q canon; fun_prop
  have half (x) : Q ((2 : ℝ)⁻¹ • x) = Q x / 4 := by
    have (j : Fin n) : canon ((2 : ℝ)⁻¹ • x) j = (2 : ℝ)⁻¹ • canon x j := by simp [canon, Finset.mul_sum, mul_assoc]
    simp only [Q, this, norm_smul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by norm_num; ring
  have large (x) (hx : α ≤ ‖x‖) : n ≤ Q x := by
    have pos := (hr 0).1.trans_le (hr 0).2
    calc (n : ℝ) ≤ n * ‖x‖ ^ 2 / α ^ 2 := by rw [le_div_iff₀ (by positivity)]; gcongr
      _ = ∑ j, ‖canon x j‖ ^ 2 / α ^ 2 := by
        rw [← Finset.sum_div, ← EuclideanSpace.norm_sq_eq, norm_canon, mul_pow, sq_sqrt n.cast_nonneg]
      _ ≤ _ := by
        unfold Q
        gcongr with j
        exacts [pow_pos (hr j).1 2, (hr j).1.le, (hr j).2]
  have tail : ∫⁻ x in {x | α ≤ ‖x‖}, .ofReal (exp (-π * Q x)) ≤ 2⁻¹ ^ n * ∫⁻ x, .ofReal (exp (-π * Q x)) :=
    calc _ ≤ ∫⁻ x in {x | α ≤ ‖x‖}, 4⁻¹ ^ n * .ofReal (exp (-π * Q ((2 : ℝ)⁻¹ • x))) := by
          refine setLIntegral_mono' (by measurability) fun x hx => ?_
          rw [half, show -π * Q x = -(3 / 4 * π) * Q x + -π * (Q x / 4) by ring, exp_add,
            ENNReal.ofReal_mul (exp_nonneg _)]
          gcongr
          refine (ENNReal.ofReal_le_ofReal (q := 4⁻¹ ^ n) (by logs [large x hx])).trans_eq
            (by simp [ENNReal.ofReal_inv_of_pos, ENNReal.inv_pow])
      _ ≤ 4⁻¹ ^ n * ∫⁻ x, .ofReal (exp (-π * Q ((2 : ℝ)⁻¹ • x))) := by
          rw [← lintegral_const_mul' _ _ (by simp)]
          exact setLIntegral_le_lintegral ..
      _ = 4⁻¹ ^ n * (2 ^ n * ∫⁻ x, .ofReal (exp (-π * Q x))) := by
          rw [← lintegral_map measurable (measurable_const_smul _), Measure.map_addHaar_smul _ (by norm_num)]
          simp
      _ = _ := by
          rw [← mul_assoc, ← mul_pow, show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp),
            mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  simp only [ellipt, density]
  rw [cond_apply .univ, Set.univ_inter, withDensity_apply _ .univ, withDensity_apply _ (by measurability),
    Measure.restrict_univ, ← ENNReal.div_eq_inv_mul]
  exact ENNReal.div_le_of_le_mul tail

/-- The coefficient `k`, times `n`. -/
private noncomputable def coordinate (k : Fin n) : Torus n →+ UnitAddCircle :=
  QuotientAddGroup.lift _ (.mk' (fun x => (n * x k : ℝ)) fun _ _ => by simp [mul_add]) fun x hx =>
    have ⟨z, hz⟩ := hx k
    coe_unitAddCircle_eq_zero.2 ⟨z, by simpa using hz⟩

private theorem norm_coordinate_lt (k : Fin n) {t : Torus n} {r : ℝ} (h : ‖t‖ < r) : ‖coordinate k t‖ < n * r := by
  obtain ⟨y, rfl, short⟩ := QuotientAddGroup.norm_lt_iff.1 h
  calc _ ≤ ‖n * y k‖ := QuotientAddGroup.norm_mk_le_norm
    _ < n * r := by
      rw [norm_mul, Real.norm_natCast]
      gcongr
      exact (PiLp.norm_apply_le y k).trans_lt short

variable [Fact q.Prime]

/-- The coefficient `k` of `∑ aᵢ sᵢ`, divided by `q`, as a character in `a`. -/
private noncomputable def character (s : Vec n q d) (k : Fin n) : Vec n q d →+ UnitAddCircle :=
  ZMod.toAddCircle.comp (.mk' (fun a : Vec n q d => (∑ i, ofCoefficients (a i) * ofCoefficients (s i)).coefficients k)
    fun _ _ => by simp [map_add, add_mul, Finset.sum_add_distrib])

private theorem coordinate_phase (k : Fin n) (a s : Vec n q d) : coordinate k (phase a s) = character s k a :=
  (congrArg (fun x : ℝ => (x : UnitAddCircle)) (by simp [field])).trans
    (ZMod.toAddCircle_apply _).symm

private theorem exists_character_ne_zero {s : Vec n q d} (hs : s ≠ 0) : ∃ k, character s k ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hi
  refine ⟨k, fun zero =>
    hk (ZMod.toAddCircle_eq_zero.1 (.trans ?_ (DFunLike.congr_fun zero (Pi.single i (Negacyclic.coefficients 1)))))⟩
  simp [character, Pi.single_apply, apply_ite, ite_apply]

/-- The sample `z` fits the secret `s`. -/
private def Fits (α : ℝ) (s : Vec n q d) (z : Sample n q d) : Prop := ‖z.2 - phase z.1 s‖ < α

private theorem measurable_fits (s : Vec n q d) : Measurable (Fits α s) :=
  measurableSet_setOfPred.1 (measurableSet_lt (measurable_from_prod_countable_right fun a =>
    (measurable_sub_const (phase a s)).norm) measurable_const)

/-- If a sample fits `s` and `s + δ`, then the characters of `δ` are near zero. -/
private theorem near_of_fits (hα : α ≤ 1 / (16 * n)) {s δ : Vec n q d} {z : Sample n q d} (h : Fits α s z)
    (h' : Fits α (s + δ) z) (k) : ‖character δ k z.1‖ < 1 / 8 :=
  calc _ = ‖coordinate k (z.2 - phase z.1 s) - coordinate k (z.2 - phase z.1 (s + δ))‖ := by
        simp [coordinate_phase, character, map_add, mul_add, Finset.sum_add_distrib]
    _ < n * α + n * α := (norm_sub_le ..).trans_lt (add_lt_add (norm_coordinate_lt k h) (norm_coordinate_lt k h'))
    _ ≤ _ := by logs

/-- The first components of the samples at which all characters of some `δ ≠ 0` are near zero are rare. -/
private theorem pr_crowded_le : (uniformLaw (Fin m → Vec n q d)).prob
    {a | ∃ δ ∈ Finset.univ.erase 0, ∀ k i, ‖character δ k (a i)‖ < 1 / 8} ≤ q ^ (n * d) * (1 / 2) ^ m := by
  refine (PMF.pr_exists_le _ _ (x := (1 / 2) ^ m) fun δ hδ => ?_).trans ?_
  · obtain ⟨k, ne⟩ := exists_character_ne_zero (Finset.ne_of_mem_erase hδ)
    calc _ ≤ (uniformLaw _).prob {a : Fin m → Vec n q d | ∀ i, a i ∈ {x | ‖character δ k x‖ < 1 / 8}} :=
          PMF.pr_mono _ fun a near => by exact near k
      _ ≤ _ := by
          rw [← PMF.pi_uniform, PMF.pr_pi_forall, Fin.prod_const]
          exact pow_le_pow_left₀ (PMF.pr_nonneg ..) (PMF.pr_norm_char_lt_eighth _ ne) m
  · gcongr
    exact_mod_cast Finset.card_erase_le.trans (by simp [pow_mul])

/-- For a prime `q` and `α ≤ 1/(16 n)` the secret is the only one that all samples fit. -/
theorem determined_of_le {n q : ℕ} [NeZero n] [Fact q.Prime] (hα : α ≤ 1 / (16 * n)) (many : 4 * q ^ (n * d) ≤ 2 ^ m)
    (few : 4 * m ≤ 2 ^ n) :
    Determined n q d α m (1 / 2) := by
  have fits : Measurable fun (z : Fin m → Sample n q d) s => ∀ i, Fits α s (z i) :=
    measurable_pi_iff.2 fun s => .forall fun i => (measurable_fits s).comp (measurable_pi_apply i)
  have decode := (Measurable.of_discrete (f := fun P : Vec n q d → Prop => Classical.epsilon P)).comp fits
  refine ⟨m, le_rfl, .deterministic _ decode, inferInstance, fun s ψ hψ => ?_⟩
  have := isProbabilityMeasure_of_mem_Psi hψ
  have : IsProbabilityMeasure (sampleLaw s ψ) := inferInstanceAs (IsProbabilityMeasure (Measure.map ..))
  have noise : ψ.real {e | α ≤ ‖e‖} ≤ (1 / 2) ^ n := by
    obtain ⟨r, hr, rfl⟩ := hψ
    rw [elliptMod, Measure.real, Measure.map_apply measurable_pr (by measurability)]
    simpa using! ENNReal.toReal_mono (by simp) ((measure_mono fun x hx =>
      le_trans hx (QuotientAddGroup.norm_mk_le_norm ..)).trans (ellipt_tail fun j => ⟨(hr j).1, (hr j).2.1⟩))
  have quarter {a b : ℕ} (h : 4 * a ≤ 2 ^ b) : (a * (1 / 2) ^ b : ℝ) ≤ 1 / 4 := by logs
  have wrong := real_noisy_or_mem_le ψ (phase · s) α
    {a | ∃ δ ∈ Finset.univ.erase 0, ∀ k (i : Fin m), ‖character δ k (a i)‖ < 1 / 8}
  grw [noise, pr_crowded_le, quarter few, ← Nat.cast_pow, quarter many, toMeasure_uniform] at wrong
  rw [success, Measure.deterministic_comp_eq_map, map_measureReal_apply decode (measurableSet_singleton s),
    ← sub_le_sub_iff_left 1, ← probReal_compl_eq_one_sub (decode (measurableSet_singleton s))]
  refine (measureReal_mono fun z hz => ?_).trans (wrong.trans_eq (by norm_num))
  refine (em (∀ i, Fits α s (z i))).symm.imp (by simp [Fits]) fun all => ⟨_ - s, by simpa [sub_eq_zero] using hz, ?_⟩
  have found := Classical.epsilon_spec (p := fun s => ∀ i, Fits α s (z i)) ⟨s, all⟩
  exact fun k i => near_of_fits hα (all i) ((add_sub_cancel s _).symm ▸ found i) k

/-- The hypotheses of `AllRates` can be met, for `f(n) ≤ n` and every `n = 2^a ≥ 32`. -/
theorem exists_determined {a : ℕ} (ha : 5 ≤ a) {f : ℝ} (hf : f ≤ (2 ^ a : ℕ)) :
    ∃ q α, InRange 1 q f α ∧ Determined (2 ^ a) q 1 α ((2 ^ a) ^ 2) (1 / 2) := by
  have degree : 2 * a + 7 ≤ 2 ^ a := Nat.le_induction (by norm_num) (fun a _ ih => by omega) a ha
  obtain ⟨q, prime, large, small⟩ := Nat.exists_prime_lt_and_le_two_mul (32 * (2 ^ a) ^ 2) (by positivity)
  have := Fact.mk prime
  have many : 4 * q ^ (2 ^ a * 1) ≤ 2 ^ (2 ^ a) ^ 2 := by logs [q ≤ 2 ^ (2 * a + 6)]
  have few : 4 * (2 ^ a) ^ 2 ≤ 2 ^ 2 ^ a := by logs
  refine ⟨q, _, ⟨by positivity, by logs, ?_⟩, determined_of_le le_rfl many few⟩
  grw [hf]
  logs

end QL.LS15

/-! ## Ranks and widths -/

namespace QL.Consistency

open Filter Real ModuleLattices

/-- The abstract: module lattices of every rank `k ≤ lg^b n`. -/
theorem exists_isSmall {a b k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) (small : k ≤ a ^ b) :
    ∃ Λ : ModuleLattice, Λ.k = k ∧ Λ.IsSmall b a :=
  let ⟨Λ, degree, rank⟩ := (exists_moduleLattice a).1 k hk
  ⟨Λ, rank, degree, ha, rank ▸ small⟩

/-- Theorem B (d): every module lattice, center and `ε` have a width that is admitted. -/
theorem exists_isDgsInput (Λ : ModuleLattice) (c : Fin Λ.r → ℚ) {ε : ℚ} (pos : 0 < ε) (le : ε ≤ 1 / 2) :
    ∃ sq, IsDgsInput ⟨Λ.n, Λ.r, Λ.query.q, c, ε, sq⟩ :=
  let ⟨s, wide⟩ := exists_nat_ge (minWidth ε Λ.r * Euclid.determinantSmoothing (spannedLattice Λ.b))
  ⟨s ^ 2, Λ, c, ε, _, s, rfl, pos, le, by push_cast; rfl, wide⟩

/-! ## Noise rates -/

/-- `log √n = ω(√(log n))` -/
theorem isOmegaSqrtLog_log : LS15.IsOmegaSqrtLog fun n => log √n := by asymp [LS15.IsOmegaSqrtLog]

/-- Proposition 13.5 (b) and the sentence on noise rates in the abstract: for `f(n) = log √n` both ranges of `α` occur,
at every `n ≥ 32`. -/
theorem exists_rates {a : ℕ} (ha : 5 ≤ a) (d : ℕ) : let f := log √(2 ^ a : ℕ)
    (∃ q α, LS15.InRange d q f α ∧ f / √(2 ^ a : ℕ) < α) ∧
      ∃ q α, LS15.InRange 1 q f α ∧ LS15.Determined (2 ^ a) q 1 α ((2 ^ a) ^ 2) (1 / 2) := by
  intro f
  have lt : f < √(2 ^ a : ℕ) := by logs [f]
  obtain ⟨α, low, high⟩ := exists_between ((div_lt_one (by positivity)).2 lt)
  have pos : 0 < α := lt_of_le_of_lt (by logs [f]) low
  obtain ⟨q, large⟩ := exists_nat_gt (2 * √d * f / α)
  exact ⟨⟨q, α, ⟨pos, high, (div_lt_iff₀' pos).1 large⟩, low⟩, LS15.exists_determined ha (by logs)⟩

open ProbabilityTheory in
/-- The abstract, plain Module-LWE: for all `c` and `d` there are instances in all large degrees, with any `s` and `e`
whose coefficients are at most `1`. -/
theorem eventually_exists_isPlainInstance (c d : ℕ) : ∀ᶠ n in atTop, ∀ [NeZero n] (s e : Matrix (Fin d) (Fin n) ℤ),
    (∀ p, |allCoeffs s e p| ≤ 1) → ∃ (q : ℕ) (_ : NeZero q) (u : _),
      IsPlainInstance (uniformOn Set.univ) c q 1 id (fun _ => s) (fun _ => e) u := by
  filter_upwards [eventually_ge_atTop (2 * (c * d + 1)), eventually_ge_atTop 4] with n large four _ s e small
  obtain ⟨q, prime, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul ((c * d + 1) * n) (by positivity)
  have le : q ≤ 2 ^ n := high.trans <| ((mul_assoc ..).symm.trans_le (Nat.mul_le_mul_right n large)).trans <|
    (by simpa [sq] using Nat.mul_pow_le_pow_of_base (c := 1) (k := 2) four)
  have := NeZero.mk prime.ne_zero
  exact ⟨q, this, exists_isPlainInstance prime (by nlinarith) le (mod_cast small)⟩

/-! ## NTRU -/

/-- Corollary 13.8: `(1, g)` is a secret key of `h = g` if `1 + ‖g‖² < q`. -/
theorem exists_isSecretKey {a : ℕ} {q : ℤ} {g : Fin (2 ^ a) → ℤ} (short : 1 + normSq g < q) :
    ∃ f, IsSecretKey q g f g := by
  have one : ofCoefficients (Pi.single 0 1 : Fin (2 ^ a) → ℤ) = 1 := by
    simp [ofCoefficients, Negacyclic.ofCoefficients]
  refine ⟨Pi.single 0 1, .of_normSq_lt (by simp) (by simp [InNTRU, one]) ?_⟩
  simpa [normSq, Pi.single_apply] using short

open NTRU in
/-- The text after Corollary 13.8: `(1, 1)` is a trapdoor of `h = 1` for `γ = 2` and `q ≥ 4 n`, on a line. -/
theorem exists_isTrapdoor {a q : ℕ} (hq : 4 * 2 ^ a ≤ q) : √2 < 2 ∧ IsTrapdoor 2 (1 : NegacyclicMod (2 ^ a) q) 1 1 ∧
    ∃ L, Euclid.IsLine (2 ^ a) (zetaVec _ (2 ^ a)) L (lat (1 : NegacyclicMod (2 ^ a) q)) ∧ vec 1 1 ∈ L := by
  have norm : ‖embed (1 : Negacyclic ℤ (2 ^ a))‖ = 1 := by simpa using congrArg norm (embed_zeta_pow (n := 2 ^ a) 0)
  have short : √(2 ^ a : ℕ) * ‖embed (1 : Negacyclic ℤ (2 ^ a))‖ ≤ √q / 2 := by logs
  have trapdoor : IsTrapdoor 2 (1 : NegacyclicMod (2 ^ a) q) 1 1 :=
    ⟨by simp [ntru, NTRU.pair], fun e => one_ne_zero (congrFun e (.inl 0)), short, short⟩
  have ne : q ≠ 0 := by positivity [show 0 < q from lt_of_lt_of_le (by positivity) hq]
  exact ⟨(sqrt_lt' two_pos).2 (by norm_num), trapdoor, _, (eq_line_iff ne trapdoor.mem trapdoor.ne_zero).1 rfl⟩

/-- The search NTRU module problem has instances in every degree. -/
theorem exists_moduleInstance (a : ℕ) : ∃ i : NTRU.ModuleInstance, i.a = a := by
  obtain ⟨lt, trapdoor, -⟩ := exists_isTrapdoor (a := a) le_rfl
  have ne : 4 * 2 ^ a ≠ 0 := by positivity
  obtain ⟨isLine, mem⟩ := (NTRU.eq_line_iff ne trapdoor.mem trapdoor.ne_zero).1 rfl
  refine ⟨⟨a, 4 * 2 ^ a, 1, LinearMap.eqLocus (.funLeft ℤ ℤ (Fin.castAdd _)) (.funLeft ℤ ℤ (Fin.natAdd _)), 1,
    by linarith [Nat.one_le_two_pow (n := a)], 2, 1, 1, _, lt, trapdoor, one_mul _, isLine, mem,
    fun u v => .trans ?_ (NTRU.vec_mem_line ne trapdoor.mem trapdoor.ne_zero).symm⟩, rfl⟩
  have same : Fin.append u.coefficients v.coefficients ∘ Fin.castAdd _ =
      Fin.append u.coefficients v.coefficients ∘ Fin.natAdd _ ↔ u = v := by
    simp only [Function.comp_def, Fin.append_left, Fin.append_right, Negacyclic.coefficients_injective.eq_iff]
  refine same.trans ⟨?_, fun h => by simpa using h.2⟩
  rintro rfl
  simp [NTRU.ntru, NTRU.pair]

end QL.Consistency
