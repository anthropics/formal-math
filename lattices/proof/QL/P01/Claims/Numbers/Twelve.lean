/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.KEM.Codec
import QL.Analysis.Asymp.Tactic.Rules
import QL.Lattice.Module.Ideals
import QL.P01.MLWE.Lattice
import QL.P01.Decode.Lattice.VJ
public import QL.P01.Claims.Numbers.Rates
public import QLStatement.P01.Side.Range
import QL.Data.Sizes.Rules
import QL.Host.Device.Formats
import QL.P01.Zero.Trusted.Written
import QL.Num.Logs.Basic
import QL.Prob.Measure.Indep
import QL.NumberField.Cyclo.Divisors
import QL.Lattice.Filtration.NdMax
import QL.Host.Device.Formats

/-! # Claims in the running text of Section 12

Lattices, rounded samples, ranks, the range of parameters of Theorem C, the parameter families. -/

public section

open scoped QL.P01.ModuleLWE

namespace QL.Text

section

open Real Euclid MLWE MeasureTheory ProbabilityTheory Matrix Negacyclic

variable {a q d m : ℕ}

/-! ## Lattices -/

/-- PAPER. Section 12, beginning: the subgroups of finite index of `R^k` that are invariant under `ζ` are module
lattices; their inner products are rational, as Definition 9.3 requires. -/
theorem isModLat_isRational_of_invariant {k : ℕ} {M : AddSubgroup (Fin k → Negacyclic ℤ (2 ^ a))} (hM : M.FiniteIndex)
    (hζ : ∀ z ∈ M, zeta ℤ (2 ^ a) • z ∈ M) :
    IsModLat (2 ^ a) k (M.toIntSubmodule.map (embedVec 1)) (zetaVec (Fin k) (2 ^ a)) ∧
      IsRational (M.toIntSubmodule.map (embedVec 1)) := by
  refine ⟨isModLat_of_invariant hM hζ, ?_⟩
  rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
  exact ⟨∑ p : Fin k × Fin (2 ^ a), (y p.1).coefficients p.2 * (x p.1).coefficients p.2, by
    simp [PiLp.inner_apply, embedVec]⟩

/-- Text after Proposition 12.7: lower bounds for the determinants of all sublattices of `Λ_A^ω` and of its dual. -/
theorem almost_covol [NeZero q] (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {ω t₀ η : ℝ} (hω : 1 ≤ ω) (ht : IsT0 a q t₀)
    (hl : LargeModulus (2 ^ a) q d m ω t₀) (hη : 0 < η) :
    (unif (Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q))).real {A |
      ¬((∀ W ≤ latA ω A, (exp (-η) * lamq d m q ω) ^ latticeRank W ≤ covolume W) ∧
        ∀ W ≤ dual (latA ω A), (exp (-η) / lamq d m q ω) ^ latticeRank W ≤ covolume W)} ≤
      12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-η * (2 ^ a : ℕ)) := by
  refine (measureReal_mono fun A => mt ?_).trans (almost hd hm hq hω ht hl hη)
  rintro ⟨lat, first, -, last⟩
  have ω_pos : 0 < ω := one_pos.trans_le hω
  have module := isModLat_latA (NeZero.ne q) ω_pos.ne' A
  have rank_pos : 1 ≤ latticeRank (latA ω A) := lat.one_le_rk (module.ne_bot (by omega))
  refine ⟨fun W hW => le_trans ?_ (lat.minNormalizedDet_pow_le hW), fun W hW => le_trans ?_
    (lat.isLat_dual.minNormalizedDet_pow_le hW)⟩
  · rw [lat.minNormalizedDet_eq_ndj (module.ne_bot (by omega))]
    gcongr
  · rw [lat.isLat_dual.minNormalizedDet_eq_ndj (module.dual.ne_bot (by omega)), ndj_dual lat le_rfl rank_pos,
      Nat.add_sub_cancel,
      module.rk_eq, exp_neg, ← one_div, div_div]
    gcongr

/-! ## Rounded samples -/

/-- The coefficient of `ζ^j` in the entry `i` of `A s`. -/
noncomputable abbrev productCoef {n : ℕ} [NeZero n] (s : Fin d → Negacyclic ℤ n) (i : Fin m) (j : Fin n)
    (A : Matrix (Fin m) (Fin d) (NegacyclicMod n q)) : ZMod q := ((A *ᵥ reduceVector q s) i).coefficients j

/-- Text after Theorem C: conditionally on `s`, the coefficients of the `ζ^j` with `j < n/2` (`low = true`) in an entry
of `A s` are independent, and so are those with `j ≥ n/2`. -/
theorem iIndepFun_half [NeZero q] (ha : 1 ≤ a) (hq : q.Prime) {s : Fin d → Negacyclic ℤ (2 ^ a)} {b : ℝ}
    (hb : ∀ i j, |((s i).coefficients j : ℝ)| ≤ b) (hbq : b ≤ √(q / (2 ^ a : ℕ))) (low : Bool) (i : Fin m) :
    iIndepFun (fun j : Half (2 ^ a) low => productCoef (q := q) s i j) (unif _) := by
  obtain rfl | hs := eq_or_ne s 0
  · have constants :=
      iIndepFun_of_hasLaw (Z := fun _ => ()) (Z' := fun _ : Matrix (Fin m) (Fin d) (NegacyclicMod (2 ^ a) q) => ())
      (P' := unif _) (hasLaw_dirac_of_ae_eq .rfl) (hasLaw_dirac_of_ae_eq .rfl)
      (g := fun (_ : Half (2 ^ a) low) _ => (0 : ZMod q)) (fun _ => measurable_const)
      (iIndepFun_pi (μ := fun _ => .dirac ()) fun _ => aemeasurable_const)
    refine constants.congr fun j => .of_eq (funext fun A => ?_)
    simp [productCoef, mulVec, dotProduct, reduceVector]
  · have entries := hasLaw_halfOf_sample (m := m) ha hq hs hb hbq 0 low
    rw [unif_pi] at entries
    have entry := (measurePreserving_eval (fun _ : Fin m => unif (Half (2 ^ a) low → ZMod q)) i).hasLaw.fun_comp entries
    rw [unif_pi] at entry
    have := iIndepFun_of_hasLaw .id entry (g := fun j y => y j) (fun _ => measurable_pi_apply _)
      (iIndepFun_pi fun _ => aemeasurable_id)
    refine this.congr fun j => .of_eq (funext fun A => ?_)
    simp [halfOf, MLWE.sample, productCoef, reduceVector]

/-- Text after Theorem C: the coefficients of an entry of `A s` need not be independent. For `n = q = 2` and
`s = 1 + ζ`, whose coefficients are at most `(q/n)^(1/2)`, the two coefficients are equal. -/
theorem not_iIndepFun_productCoef :
    ∃ s : Fin 1 → Negacyclic ℤ (2 ^ 1), (∀ i j, |((s i).coefficients j : ℝ)| ≤ √(2 / (2 ^ 1 : ℕ))) ∧
    ¬iIndepFun (productCoef (q := 2) (m := 1) s 0) (unif _) := by
  let s : Fin 1 → Negacyclic ℤ (2 ^ 1) := fun _ => 1 + zeta ℤ _
  have coef_s (i j) : (s i).coefficients j = 1 := by
    have := coefficients_zeta_pow (S := ℤ) (1 : Fin (2 ^ 1))
    fin_cases j <;> simp_all [s, coefficients_one]
  have product (A : Matrix (Fin 1) (Fin 1) (NegacyclicMod (2 ^ 1) 2)) (j) :
      productCoef s 0 j A = (A 0 0).coefficients 0 + (A 0 0).coefficients 1 := by
    have neg (x : ZMod 2) : -x = x := ZMod.neg_eq_self_mod_two x
    simp only [productCoef, mulVec, dotProduct, Fin.sum_univ_one, reduceVector, coefficients_mul, coefficients_reduce,
      coef_s]
    simp [neg, Fin.sum_univ_succ]
  refine ⟨s, fun i j => by simp [coef_s], fun indep => ?_⟩
  have split := (indep.indepFun zero_ne_one).measure_inter_preimage_eq_mul {0} {1} .of_discrete .of_discrete
  have disjoint : productCoef (q := 2) (m := 1) s 0 0 ⁻¹' {0} ∩ productCoef s 0 1 ⁻¹' {1} = ∅ := by
    ext A
    simp +contextual [product]
  rw [disjoint, measure_empty, zero_eq_mul, uniformOn_eq_zero_iff Set.finite_univ,
    uniformOn_eq_zero_iff Set.finite_univ, Set.univ_inter, Set.univ_inter] at split
  refine split.elim (Set.Nonempty.ne_empty ⟨0, ?_⟩) (Set.Nonempty.ne_empty ⟨1, ?_⟩)
  · simp [product]
  · simp [product, coefficients_one]

end

/-! ## The range of parameters of Theorem C (Section 12.5) -/

open Real MLWE Filter Topology MeasureTheory ProbabilityTheory Machine

variable {n q d m : ℕ} {a η ε : ℝ} {E : ErrParams}

private theorem σ_sq (hd : d ≠ 0) : E.σ d d ^ 2 = E.σs * E.σe := by
  have : (d : ℝ) / (d + d) = 1 / 2 := by field_simp; norm_num
  rw [ErrParams.σ, this, ← sqrt_eq_rpow, ← sqrt_eq_rpow, mul_pow, sq_sqrt E.σs_pos.le, sq_sqrt E.σe_pos.le]

/-- As `η` and `γ₀ - 1` may be arbitrarily small, `σ √(k n) ≤ (1 - ε) q^(m/k)` implies (Small ratio). -/
theorem exists_smallRate (hε : 0 < ε) :
    ∃ γ₀ η : ℚ, 1 < γ₀ ∧ 0 < η ∧ η ≤ 1 ∧ ∀ (n q d m : ℕ) (E : ErrParams), d + m ≠ 0 → n ≠ 0 →
    q ≠ 0 → E.σ d m * √((d + m) * n) ≤ (1 - ε) * (q : ℝ) ^ ((m : ℝ) / (d + m)) → SmallRate n q d m E γ₀ η := by
  have hc : ContinuousAt (fun x : ℝ => 2 ^ x * (1 + x) * (1 - ε)) 0 := by fun_prop (disch := norm_num)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (gt_mem_nhds (show _ < 1 by simpa)))
  obtain ⟨x, x0, x1⟩ := exists_rat_btwn (lt_min δ0 one_pos)
  have hx := hδ (y := x) (by rw [dist_zero_right, norm_of_nonneg x0.le]; exact x1.trans_le (min_le_left _ _))
  refine ⟨1 + x, x, by simpa using x0, by simpa using x0, by exact_mod_cast x1.le.trans (min_le_right _ _),
    fun n q d m E hk hn hq h => (smallRate_iff_mul_le hk hn hq (by push_cast; positivity)).2 ?_⟩
  push_cast
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hx.le

/-- The input of the program of Theorem C has at most `2^(O(log² n))` bits. -/
private theorem exists_leafCount_le (d m c : ℕ) (γ₀ η : ℚ) :
    ∃ c' : ℕ, ∀ a q : ℕ, 1 ≤ a → q ≠ 0 → log q ≤ 2 ^ (c * a ^ 2) →
    ∀ ωsq : ℚ, leafCount ωsq ≤ 2 ^ (c * a ^ 2) →
      ∀ (A : Fin (m * d) → Fin (2 ^ a) → Fin q) (u : Fin m → Fin (2 ^ a) → Fin q),
      leafCount ((2 ^ a, d, m, q, γ₀, η, ωsq), ModuleLattices.lift A, ModuleLattices.lift u) ≤ 2 ^ (c' * a ^ 2) := by
  let Γ : Ctx := ⟨{a : ℕ // 1 ≤ a}, fun _ => .nil, fun a => 2 ^ ((c + 1) * a.1 ^ 2)⟩
  have hn : PBd Γ fun a => 2 ^ a.1 := PBd.sz.of_le fun a => Nat.pow_le_pow_right two_pos (by nlinarith [a.2])
  have hc : PBd Γ fun a => 2 ^ (c * a.1 ^ 2) := PBd.sz.of_le fun a => Nat.pow_le_pow_right two_pos (by nlinarith)
  have small :
      Small Γ (fun a => (ℕ × ℕ × ℕ × ℕ × ℚ × ℚ × ℚ) × ModuleLattices.Rows (m * d) (2 ^ a.1) × ModuleLattices.Rows m
        (2 ^ a.1))
      fun a x => ∃ q ωsq, q ≤ 2 ^ (2 * 2 ^ (c * a.1 ^ 2)) ∧ leafCount ωsq ≤ 2 ^ (c * a.1 ^ 2) ∧
        x.1 = (2 ^ a.1, d, m, q, γ₀, η, ωsq) ∧ (∀ i j, |x.2.1 i j| ≤ q) ∧ ∀ i j, |x.2.2 i j| ≤ q := by
    size
  obtain ⟨b, hb, le⟩ := small
  obtain ⟨e, he⟩ := hb.exists_le
  refine ⟨(c + 1) * 2 * e, fun a q ha h0 hl ωsq hω A u => ?_⟩
  have hq : q ≤ 2 ^ (2 * 2 ^ (c * a ^ 2)) := by logs
  have two_le : 2 ^ 1 ≤ 2 ^ ((c + 1) * a ^ 2) := Nat.pow_le_pow_right two_pos (Nat.mul_pos c.succ_pos (by positivity))
  calc _ ≤ b ⟨a, ha⟩ := le _ _ ⟨q, ωsq, hq, hω, rfl, by simp [ModuleLattices.lift], by simp [ModuleLattices.lift]⟩
    _ ≤ (2 ^ ((c + 1) * a ^ 2) + 2) ^ e := he ⟨a, ha⟩
    _ ≤ ((2 ^ ((c + 1) * a ^ 2)) ^ 2) ^ e := by gcongr; nlinarith
    _ = _ := by ring

/-- For fixed ranks the number of steps is `2^(O(log² n))`. -/
private theorem exists_steps_le (C c : ℕ) {k : ℕ} (_hk : 1 ≤ k) :
    ∃ c' : ℕ, ∀ a, 1 ≤ a → ModuleLattices.steps C (2 ^ a) k (2 ^ (c * a ^ 2)) ≤ 2 ^ (c' * a ^ 2) := by
  refine ⟨(2 * k ^ 2 + k ^ 4) ^ 2 * (4 * (C + 2) ^ 3) + (6 + c) * (C + 2), fun a ha => ?_⟩
  have budget_le := le_budget_pow (C := C + 2) (C' := (C + 2 : ℕ)) (c := 4 * (C + 2) ^ 3) (n := 2 ^ a)
    (k := k) Nat.one_le_two_pow (by positivity) (by push_cast; nlinarith [show (0 : ℝ) ≤ (C + 2) ^ 3 by positivity])
  refine (ModuleLattices.steps_mono Nat.one_le_two_pow Nat.one_le_two_pow (Nat.le_add_right C 2)).trans
    ((mul_le_mul_of_nonneg_right budget_le (by positivity)).trans ?_)
  norm_cast
  rw [budget, Nat.log2_two_pow, show 64 = 2 ^ 6 from rfl, ← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  have rank_le : k ^ 2 * (a + 1) + k ^ 4 ≤ (2 * k ^ 2 + k ^ 4) * a := by
    nlinarith [Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 4)]
  have bits_le : 6 + c * a ^ 2 ≤ (6 + c) * a ^ 2 := by nlinarith [Nat.one_le_pow 2 _ ha]
  grw [rank_le, bits_le]
  exact le_of_eq (by ring)

/-- The two terms of the bound in Theorem C (a) other than `p₀` tend to zero. -/
private theorem tendsto_prob_bound (k c : ℕ) (hk : 1 ≤ k) (hη : 0 < η) {B : ℝ} (hB : 0 < B) : Tendsto (fun a : ℕ =>
    12 * (3 / 2) ^ k * (1 + 2 ^ (c * a ^ 2)) * exp (-(η / 5) * (2 ^ a : ℕ)) + exp (-η ^ 2 * (k * (2 ^ a : ℕ)) / B ^ 4))
    atTop (𝓝 0) := by
  have lattice : Tendsto (fun a : ℕ => 12 * (3 / 2) ^ k * (1 + 2 ^ (c * a ^ 2)) * exp (-(η / 5) * (2 ^ a : ℕ)))
      atTop (𝓝 0) := by asymp
  have solution : Tendsto (fun a : ℕ => exp (-η ^ 2 * (k * (2 ^ a : ℕ)) / B ^ 4)) atTop (𝓝 0) := by asymp
  simpa using lattice.add solution

/-- Under (Small ratio) the two terms other than `p₀` tend to zero, and the number of steps is `2^(O(log² n))`. -/
theorem solvedIn {P V : Crypto.Prog Empty Empty} {C : ℕ} {ϱ} (hP : ModuleLattices.ListMLWE P C V ϱ) {γ₀ η : ℚ}
    (pos : 0 < η) {range : ModuleLattices.Numbers → ℝ → ℝ → Prop} (small : ∀ (x : ModuleLattices.Numbers) σs σe B₀,
      (x.d, x.m, x.γ₀, x.η) = (d, m, γ₀, η) → x.Widths σs σe B₀ → range x σs σe → x.LowRate σs σe B₀) :
    ModuleLattices.SolvedIn P d m γ₀ η range := by
  intro c B
  obtain ⟨c₁, bits⟩ := exists_leafCount_le d m c γ₀ η
  obtain ⟨c', time⟩ := exists_steps_le C c₁ (one_le_kStar (d + m) γ₀)
  refine ⟨c₁, c', fun δ hδ => ?_⟩
  obtain h0 | h0 := (d + m).eq_zero_or_pos
  · refine .of_forall fun a x _ _ _ _ _ _ _ _ _ _ _ numbers => ?_
    simp only [Prod.mk.injEq] at numbers
    have := x.one_le_d
    omega
  filter_upwards [(tendsto_prob_bound (η := η) (d + m) c h0 (by exact_mod_cast pos)
    (lt_max_of_lt_left one_pos : 0 < max 1 B)).eventually (gt_mem_nhds hδ), eventually_ge_atTop 1] with a lim a1
  intro x σs σe B₀ Ω _ μ _ A s e u numbers widths hB hl hb large rate hA hse hu
  simp only [Prod.mk.injEq] at numbers
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := numbers
  have hq := x.two_le
  have hκ : 1 ≤ 2 ^ (c₁ * x.a ^ 2) := Nat.one_le_two_pow
  have hr : x.Rate σs σe B₀ := ⟨small x _ _ _ rfl widths rate, large⟩
  refine ⟨fun ω => ?_, (measureReal_mono fun ω => mt fun h : ModuleLattices.Computes P C x _ _ =>
    (h _ hκ).mono (time _ a1) fun _ ⟨l, answer, listed, _⟩ => ⟨l, answer, listed⟩).trans
      ((hP.contains x _ _ _ Ω μ A s e _ hr hA hse hu).trans ?_)⟩
  · have := bits x.a x.q a1 (by omega) hl x.ωsq ((leafCount_le_length_bitsOf _).trans hb) (A ω) (u ω)
    have e := length_bitsOf (x.data, ModuleLattices.lift (A ω), ModuleLattices.lift (u ω))
    simp only [Gives, bitsOf_eq] at e ⊢
    exact ⟨_, begins_word (by dsimp only [ModuleLattices.Numbers.data, ModuleLattices.Numbers.n] at this e ⊢; omega)⟩
  · rw [x.bad_eq]
    refine add_le_add_left (le_trans (add_le_add ?_ ?_) lim.le) _
    · push_cast
      gcongr
      rw [log_mul two_ne_zero (by positivity)]
      linarith [log_two_lt_d9]
    · have := widths.one_le
      push_cast
      rw [exp_le_exp, neg_mul, neg_div, neg_div, neg_le_neg_iff]
      gcongr
      exact hB.trans (le_max_right _ _)

/-- For `m = d` the condition is `q ≥ (1 - ε)⁻² k σ_s σ_e n`. -/
theorem range_iff_of_eq (hd : 1 ≤ d) (hε : ε < 1) : E.σ d d * √((d + d) * n) ≤ (1 - ε) * (q : ℝ) ^ ((d : ℝ) / (d + d)) ↔
    (1 - ε) ^ (-2 : ℤ) * (d + d) * E.σs * E.σe * n ≤ q := by
  rw [show (d : ℝ) / (d + d) = 1 / 2 by field_simp; norm_num, ← sqrt_eq_rpow,
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, σ_sq (by omega), sq_sqrt (by positivity),
    sq_sqrt (by positivity), zpow_neg, mul_assoc _ _ E.σs, mul_assoc _ _ E.σe,
    mul_assoc _ _ (n : ℝ), inv_mul_le_iff₀ (by positivity), zpow_ofNat]
  exact iff_of_eq (congrArg (· ≤ _) (by ring))

/-- Ring-LWE with one sample lies in the range if `q ≥ (2 + ε) σ_s σ_e n`. -/
theorem exists_range_one (hε : 0 < ε) : ∃ ε' > (0 : ℝ), ∀ (n q : ℕ) (E : ErrParams), (2 + ε) * E.σs * E.σe * n ≤ q →
    E.σ 1 1 * √((((1 : ℕ) : ℝ) + (1 : ℕ)) * n) ≤ (1 - ε') * (q : ℝ) ^ (((1 : ℕ) : ℝ) / ((1 : ℕ) + (1 : ℕ))) := by
  have lt_one : √(2 / (2 + ε)) < 1 := by rw [sqrt_lt' one_pos, one_pow, div_lt_one (by positivity)]; linarith
  refine ⟨1 - √(2 / (2 + ε)),
    sub_pos.2 lt_one, fun n q E h => (range_iff_of_eq le_rfl (sub_lt_self _ (by positivity))).2 ?_⟩
  rw [sub_sub_cancel, zpow_neg, zpow_ofNat, sq_sqrt (by positivity)]
  exact le_of_eq_of_le (by push_cast; field_simp; norm_num) h

/-- For `q ≥ 33 σ_s σ_e n` unique decoding suffices, with canonical filtrations of module lattices of rank at most
three. -/
theorem exists_unique_one : ∃ γ₀ : ℚ, 2 < γ₀ ∧ decodingRank (1 + 1) γ₀ = 3 ∧ ∀ (n q : ℕ) (E : ErrParams), n ≠ 0 →
    33 * E.σs * E.σe * n ≤ q → SmallRate n q 1 1 E γ₀ 1 := by
  refine ⟨203 / 100, by norm_num, by rw [decodingRank, leastJ_eq_one (by norm_num)]; rfl, fun n q E hn h => ?_⟩
  have h0 := mul_pos E.σs_pos E.σe_pos
  have hn' : (0 : ℝ) < n := by positivity
  have hq : q ≠ 0 := by
    rintro rfl
    push_cast at h
    nlinarith [mul_pos h0 hn']
  rw [smallRate_iff_mul_le (by simp) hn hq (by norm_num), show ((1 : ℕ) : ℝ) / ((1 : ℕ) + (1 : ℕ)) = 1 / 2 by norm_num,
    ← sqrt_eq_rpow, le_sqrt (by positivity) (by positivity), mul_pow, mul_pow (E.σ 1 1), σ_sq one_ne_zero,
    sq_sqrt (by positivity)]
  norm_num
  nlinarith [mul_pos h0 hn']

/-- PAPER. In Corollary 12.10: the ranks are `c' d + 1`, and `log m_* ≤ C' (a d log n)⁴`. It holds for every admissible
`c'`, not only for the largest one. -/
theorem log_mStar_le (C : ℕ) : ∃ C' : ℝ, ∀ (l q d c : ℕ) (γ₀ : ℚ) (a : ℝ), 1 ≤ d → 2 ≤ q → 2 ≤ c → 3 ≤ γ₀ → 1 ≤ a →
    thetaQ (2 ^ l) q * tZero (2 ^ l) ^ c ≤ √q → (q : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ a →
    let k := decodingRank (d + (c - 1) * d) γ₀
    k = c * d + 1 ∧ log (ModuleLattices.samplingRank C (2 ^ l) k) ≤ C' * (a * d * log (2 ^ l : ℕ)) ^ 4 := by
  refine ⟨2 * C, fun l q d c γ₀ a hd hq hc hγ ha h hqa => ?_⟩
  intro k
  have hk : k = c * d + 1 := by
    have : d + (c - 1) * d = c * d := by rw [add_comm, ← add_one_mul, Nat.sub_add_cancel (by omega)]
    simp only [k, decodingRank, leastJ_eq_one (show (2 : ℝ) < γ₀ by exact_mod_cast lt_of_lt_of_le (by norm_num) hγ),
      this]
    omega
  have c_le := le_log_of_le hq h (by linarith) hqa
  have hl : (1 : ℝ) ≤ l := by
    rcases l.eq_zero_or_pos with rfl | hl
    · simp at c_le; linarith
    · exact_mod_cast hl
  refine ⟨hk, ?_⟩
  rw [ModuleLattices.log_mStar Nat.one_le_two_pow, log_mul two_ne_zero (by positivity)]
  have two : log 2 ≤ log (2 ^ l : ℕ) := by logs
  clear hqa h
  generalize log ((2 ^ l : ℕ) : ℝ) = L at *
  have rank : (k : ℝ) ≤ a * d * L := by rw [hk]; logs
  have large : 12 ≤ a * d * L := by logs
  have degree : L ≤ a * d * L := by logs
  generalize a * d * L = x at *
  have first : (k : ℝ) ^ 2 * (log 2 + L) ≤ x ^ 4 := by logs
  have second : (k : ℝ) ^ 4 * log 2 ≤ x ^ 4 := by logs
  nlinarith [C.cast_nonneg (α := ℝ)]

/-- PAPER. For fixed `a` and `γ₀` the factor in the third case of Corollary 12.10 (c) is polylogarithmic in `n = 2^l`
for prime `q` and polylogarithmic `d`. -/
theorem factor_le_log_pow (a γ₀ : ℝ) (b : ℕ) : ∃ b' : ℕ, ∀ᶠ l in atTop, ∀ q d : ℕ, q.Prime → d ≤ log (2 ^ l : ℕ) ^ b →
    γ₀ * thetaQ (2 ^ l) q * tZero (2 ^ l) ^ 3 * √(a * d * log (2 ^ l : ℕ)) ≤ log (2 ^ l : ℕ) ^ b' := by
  refine ⟨b + 5, ?_⟩
  have bound : ∀ᶠ l in atTop, ∀ (θ : ℝ) (d : ℕ), 1 ≤ θ → θ ≤ 2 → d ≤ log (2 ^ l : ℕ) ^ b →
      γ₀ * θ * tZero (2 ^ l) ^ 3 * √(a * d * log (2 ^ l : ℕ)) ≤ log (2 ^ l : ℕ) ^ (b + 5) := by asymp [tZero]
  exact bound.mono fun l bound q d hq => bound _ d (one_le_thetaQ hq.ne_zero) (thetaQ_le_two hq)

/-- PAPER. For fixed `a` and `γ₀` the factor in the third case of Corollary 12.10 (c) is `d^(1/2) n^(o(1))` for all
`q ≤ n^a`. -/
theorem factor_le_rpow (ha : 0 < a) (γ₀ : ℝ) (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ q d : ℕ, q ≠ 0 → (q : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ a →
    γ₀ * thetaQ (2 ^ l) q * tZero (2 ^ l) ^ 3 * √(a * d * log (2 ^ l : ℕ)) ≤ √d * ((2 ^ l : ℕ) : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := exists_card_divisors_le (show 0 < ε / 2 / a by positivity)
  have room : ∀ᶠ n : ℕ in atTop, |γ₀| * (|C| * n ^ (ε / 2)) * tZero n ^ 3 * √(a * log n) ≤ n ^ ε := by asymp [tZero]
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually room] with l room q d hq hqa
  have hθ := one_le_thetaQ (a := l) hq
  have θ_le : thetaQ (2 ^ l) q ≤ |C| * ((2 ^ l : ℕ) : ℝ) ^ (ε / 2) :=
    (thetaQ_le_card_divisors hq).trans ((hC q).trans (by gcongr; exacts [le_abs_self C, by logs]))
  have t_nonneg : 0 ≤ tZero (2 ^ l) := by unfold tZero; positivity
  rw [mul_right_comm a, sqrt_mul' _ d.cast_nonneg, ← mul_assoc, mul_comm]
  gcongr
  grw [le_abs_self γ₀, θ_le, room]

end QL.Text

namespace QL.KEM

open Real

variable {a q : ℕ}

/-- A residue is determined by its compression and its rounding error. -/
theorem le_mul_two_pow [NeZero q] {du R : ℕ} (h : ∀ x : ZMod q, |roundErr du x| ≤ R) : q ≤ (2 * R + 1) * 2 ^ du := by
  have card := Finset.card_le_card_of_injOn (s := .univ) (t := Finset.Icc (-R : ℤ) R ×ˢ Finset.range (2 ^ du))
    (fun x : ZMod q => (roundErr du x, compress du x))
    (fun x _ => by simpa using ⟨abs_le.1 (h x), compress_lt x⟩) fun x _ y _ same => by
      obtain ⟨error, compressed⟩ := Prod.mk.inj same
      rw [← sub_left_inj (a := (roundErr du x : ZMod q)), ← decompress_compress, compressed, decompress_compress, error]
  have length : ((R : ℤ) + 1 + R).toNat = 2 * R + 1 := by omega
  simpa [length] using card

/-- PAPER. Section 12.5, «Parameter families», second item: in the families of ciphertexts `d_u` grows with `q`. -/
theorem le_two_pow_du {k η₁ R du : ℕ} {M : ℚ} (h : (kemCipher k η₁ R M).Member a fun y : ZMod q => -roundErr du y) :
    (q : ℝ) / (2 * R + 1) ≤ 2 ^ du := by
  have := NeZero.mk h.prime.ne_zero
  rw [div_le_iff₀' (by positivity)]
  exact_mod_cast le_mul_two_pow fun x => abs_neg (roundErr du x) ▸ abs_le.2 (h.range x)

end QL.KEM
