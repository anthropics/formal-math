/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.AverageCase.Remarks
public import QL.P03.Estimate.Numbers
import QL.P03.PartOne.Written
import QL.Analysis.Asymp.Tactic.Rules
import QL.Num.Logs.Basic
public import QLStatement.P03.Side.Front

/-! # Paper 3: sentences of the abstract, of the overview and of Sections 5 and 11 on Part 1 -/

public section

namespace QL.P03

open QL.Common Real Matrix Filter

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-! ## The converse of Theorem A -/

/-- `exp(-π τ² ‖d‖²) ≥ n^(-π c²)` for `‖d‖ ≤ c √(log n) / τ`. -/
private theorem inv_rpow_le_exp {n : ℕ} {c τ x : ℝ} (hn : 0 < n) (hτ : 0 < τ) (hx : 0 ≤ x)
    (short : x ≤ c * √(log n) / τ) : 1 / n ^ (π * c ^ 2) ≤ exp (-π * τ ^ 2 * x ^ 2) := by
  have sq_le : (τ * x) ^ 2 ≤ c ^ 2 * log n := by
    rw [← sq_sqrt (log_natCast_nonneg n), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀' hτ).1 short) 2
  logs

/-- A number within `r 2^(-p)` of `exp(-π τ² ‖d‖²) / 2` is inverse polynomial if `d` is short and `p` is large. -/
theorem inv_le_of_short {n p : ℕ} {d : RatVector n} {a c r τ : ℝ} (ne : d ≠ 0) (hτ : 0 < τ)
    (near : |a - exp (-π * τ ^ 2 * ‖toSpace d‖ ^ 2) / 2| ≤ r * 2⁻¹ ^ p) (short : ‖toSpace d‖ ≤ c * √(log n) / τ)
    (fine : 4 * r * n ^ (π * c ^ 2) ≤ 2 ^ p) : 1 / (4 * n ^ (π * c ^ 2)) ≤ a := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun zero => ne (by subst zero; exact Subsingleton.elim ..)
  have rounding : r * 2⁻¹ ^ p ≤ 1 / n ^ (π * c ^ 2) / 4 := by
    rw [inv_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [mul_comm, ← div_div]
  linarith [(abs_le.1 near).1, inv_rpow_le_exp hn hτ (norm_nonneg _) short]

/-- No assumption. P03 abstract. -/
theorem Converse.short {M C} (h : Converse G M C) : ConverseShort G M C := by
  obtain ⟨D, computed, tests⟩ := h
  refine ⟨D, computed, fun n B d p c τ hB hτ ⟨mem, ne, short⟩ fine => ?_⟩
  obtain ⟨test, acc, law, -, adv⟩ := tests n B d p hB mem ne
  exact ⟨test, acc, law, inv_le_of_short ne hτ (adv τ hτ) short fine⟩

/-! ## Polynomial factors in Corollary 12.1 -/

variable {C n m q c : ℕ} {α2 δ : ℚ} {t : ℝ}

private theorem le_pow (hu : cvpTime m α2 δ ≤ n ^ c) :
    (m : ℝ) ≤ n ^ c ∧ 1 / (δ : ℝ) ≤ n ^ c ∧ 1 / (α2 : ℝ) ≤ n ^ c := by
  have le_ceil (x : ℚ) (hx : ⌈1 / x⌉₊ ≤ n ^ c) : 1 / (x : ℝ) ≤ n ^ c := mod_cast Nat.ceil_le.1 hx
  unfold cvpTime at hu
  exact ⟨mod_cast (by omega : m ≤ n ^ c), le_ceil δ (by omega), le_ceil α2 (by omega)⟩

/-- The approximation factor of Corollary 12.1 is polynomial in `n`. -/
theorem CvpParams.cvpFactor_le_pow (h : CvpParams C n m q α2 δ) (hu : cvpTime m α2 δ ≤ n ^ c) (hC : C ≤ n) :
    cvpFactor C n m √α2 δ ≤ n ^ (5 * c + 2) := by
  obtain ⟨samples, advantage, rate⟩ := le_pow hu
  obtain ⟨n2, m2, -, α_pos, α_lt, δ_pos, δ_le, -⟩ := h
  have inner : logb 2 (n * m / (√α2 * δ) : ℝ) ≤ n * n ^ (3 * c) := (logb_le_self (by positivity)).trans (by logs)
  have outer : logb 2 (m / δ : ℝ) ≤ n ^ (2 * c) := (logb_le_self (by positivity)).trans (by logs)
  have root_le : √(n * m * logb 2 (n * m / (√α2 * δ)) : ℝ) ≤ n * n ^ (2 * c) := by logs
  grw [cvpFactor, outer, root_le]
  logs

/-- For `m ≥ (1 + t)(n + 1) lg q` and large `n`, the number `ε` of Corollary 12.1 (b) is at most `δ`. -/
theorem CvpParams.hashErr_le_delta (h : CvpParams C n m q α2 δ) (hu : cvpTime m α2 δ ≤ n ^ c) (ht : 0 < t)
    (large : 2 * c / t * logb 2 n ≤ n) (hm : (1 + t) * (n + 1) * logb 2 q ≤ m) : hashErr n m q ≤ δ := by
  have exponent : c * logb 2 n ≤ t * n / 2 := by logs [h.n2]
  calc _ ≤ (q : ℝ) ^ (-t * n / 2) := hashErr_le ht (one_le_two.trans h.q2) hm
    _ ≤ 2 ^ (-t * n / 2) := by logs [h.q2]
    _ ≤ 2 ^ (-(c * logb 2 n)) := rpow_le_rpow_of_exponent_le one_le_two (by linarith only [exponent])
    _ ≤ δ := by logs [(le_pow hu).2.1, h.δ0, h.n2]

omit [Enc G] in
/-- For large `n` the advantage `4 δ` suffices for part (b). -/
private theorem eventually_breaks (C c : ℕ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ (m q : ℕ) [NeZero q] (α2 δ : ℚ) (D : Common.QuantumCircuit G), CvpParams C n m q α2 δ →
      cvpTime m α2 δ ≤ n ^ c → (1 + t) * (n + 1) * logb 2 q ≤ m → BreaksRegev n m q √α2 (4 * δ) D →
        BreaksRegev n m q √α2 (2 * δ + 2 * hashErr n m q) D := by
  have growth : ∀ᶠ n : ℕ in atTop, 2 * c / t * logb 2 n ≤ n := by asymp
  filter_upwards [growth] with n large m q _ α2 δ D p hu hm ⟨test, acc, law, adv⟩
  exact ⟨test, acc, law, le_trans (by linarith [p.hashErr_le_delta hu ht large hm]) adv⟩

/-- No assumption. P03 Overview, «Further results», on the quantum machine. -/
theorem polynomialFactors {S S' P₁ P P₁' P' : QRunner} {Q e Q₁ Q₂} (svp : SvpFromTests G S S' C Q e Q₁ Q₂)
    (lwe : CvpFromLWE G P₁ P C Q e Q₁ Q₂) (regev : CvpFromRegev G P₁' P' C Q e Q₁ Q₂) :
    PolynomialFactors G S P S' P' C := by
  intro c
  obtain ⟨_, _, _, _, _, _, -, -, -, -, svp⟩ := svp
  obtain ⟨_, _, _, _, _, _, -, -, -, -, lwe⟩ := lwe
  obtain ⟨_, _, _, _, _, _, -, -, -, -, regev⟩ := regev
  refine ⟨5 * c + 2, (eventually_ge_atTop C).mono fun n hC m q g _ _ α2 δ D p hu hD => ?_, fun t ht => ?_⟩
  · have : NeZero m := ⟨(two_pos.trans_le p.m2).ne'⟩
    have factor := p.cvpFactor_le_pow hu hC
    exact ⟨solves_of_sub ((svp n m q α2 δ D p).1 g hD).1 (sub_SVP factor),
      solves_of_sub (lwe n m q g α2 δ D p hD).1.2 (sub_CVP factor)⟩
  filter_upwards [eventually_ge_atTop C, eventually_breaks (G := G) C c ht]
    with n hC breaks m q _ α2 δ D u p hu hm hD
  have : NeZero m := ⟨(two_pos.trans_le p.m2).ne'⟩
  have factor := p.cvpFactor_le_pow hu hC
  replace hD := breaks m q α2 δ D p hu hm hD
  exact ⟨solves_of_sub ((svp n m q α2 δ D p).2 hD).1 (sub_SVP factor),
    solves_of_sub (regev n m q α2 δ D p hD).1.2 (sub_CVP factor)⟩

/-- No assumption. P03 Overview, «Further results», over the gates of the given circuit. -/
theorem polynomialFactorsOver {S S' P₁ P P₁' P' : Runners} {Q e Q₁ Q₂} (svp : SvpOverGates G S S' C Q e Q₁ Q₂)
    (lwe : LweOverGates G P₁ P C Q e Q₁ Q₂) (regev : RegevOverGates G P₁' P' C Q e Q₁ Q₂) :
    PolynomialFactorsOver G S P S' P' C := by
  intro c
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, svp⟩ := svp
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, lwe⟩ := lwe
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, regev⟩ := regev
  refine ⟨5 * c + 2, (eventually_ge_atTop C).mono fun n hC m q g _ _ α2 δ D p hu hD => ?_, fun t ht => ?_⟩
  · have : NeZero m := ⟨(two_pos.trans_le p.m2).ne'⟩
    have factor := p.cvpFactor_le_pow hu hC
    exact ⟨((svp n m q α2 δ D p).1 g hD).1.of_sub (sub_SVP factor),
      (lwe n m q g α2 δ D p hD).1.2.of_sub (sub_CVP factor)⟩
  filter_upwards [eventually_ge_atTop C, eventually_breaks (G := G) C c ht]
    with n hC breaks m q _ α2 δ D u p hu hm hD
  have : NeZero m := ⟨(two_pos.trans_le p.m2).ne'⟩
  have factor := p.cvpFactor_le_pow hu hC
  replace hD := breaks m q α2 δ D p hu hm hD
  exact ⟨((svp n m q α2 δ D p).2 hD).1.of_sub (sub_SVP factor),
    (regev n m q α2 δ D p hD).1.2.of_sub (sub_CVP factor)⟩

/-- PAPER. P03 Section 5.1: for large `g` the error approximates the continuous one; rounding to the nearest multiple of
`1/g` moves it by at most `1/2g`. -/
theorem abs_round_div_sub_le {g : ℕ} (hg : 1 ≤ g) (x : ℝ) : |round (g * x) / g - x| ≤ 1 / (2 * g) := by
  have pos : (0 : ℝ) < g := Nat.cast_pos.2 hg
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos, ← div_div, abs_sub_comm]
  gcongr
  exact abs_sub_round _

/-- PAPER. P03 Section 5.1: if `m` is of the order of `n log q`, then the lower bound `C √m log (2m/δ)` for `α q` is
larger than `2 √n` by a factor of the order of `√(log q) log (2m/δ)`. -/
theorem bound_div_mem {a b C δ : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C * log (2 * m / δ))
    (hm : (m : ℝ) ∈ Set.Icc (a * (n * log q)) (b * (n * log q))) :
    C * √m * log (2 * m / δ) / (2 * √n) ∈
      Set.Icc (C * √a / 2 * (√(log q) * log (2 * m / δ))) (C * √b / 2 * (√(log q) * log (2 * m / δ))) := by
  have root (c : ℝ) : C * √c / 2 * (√(log q) * log (2 * m / δ)) =
      C * log (2 * m / δ) * √(c * (n * log q)) / (2 * √n) := by
    rw [sqrt_mul' _ (by positivity), sqrt_mul n.cast_nonneg]
    field
  rw [root, root, mul_right_comm C √m]
  constructor <;> gcongr
  exacts [hm.1, hm.2]

/-! ## Section 11, after Equation 11.1 -/

/-- P03 Section 11: the numbers `N`, `θ`, `m̄`, `H²`, `J`, `r`, `κ` and `C_J` are computed in time polynomial in `n` and
the size of `δ`. -/
theorem exists_numbers : ∃ᵈ s : MadeAfter, s.oalg.Untold ∧ ∀ n δ, 1 ≤ n → 0 < δ → δ ≤ 1 → s.oalg.Maps n (n, δ)
    (bigN n, theta n δ, mbar n δ, hSq n δ, bigJ n δ, (1 / (2 * bigJ n δ) : ℚ), kappa n δ, cJ (bigJ n δ)) := by
  have given : Poly (told (fun x : {x : ℕ × ℚ // Range x.1 x.2} => x.1.1) fun x => x.1) fun x =>
    (UnaryNumber.mk x.1.1, x.1) := .given
  have range (x : {x : ℕ × ℚ // Range x.1 x.2}) := x.2
  have numbers : Poly (told (fun x : {x : ℕ × ℚ // Range x.1 x.2} => x.1.1) fun x => x.1) fun ⟨(n, δ), _⟩ =>
      (bigN n, theta n δ, mbar n δ, hSq n δ, bigJ n δ, (1 / (2 * bigJ n δ) : ℚ), kappa n δ, cJ (bigJ n δ)) := by
    have hδ := given.snd.snd
    have hJ := poly_bigJ given.fst (δ := fun x : {x : ℕ × ℚ // Range x.1 x.2} => x.1.2) hδ range
    poly [kappa]
  obtain ⟨s, finds⟩ := numbers.exists_returns
  obtain ⟨g, rank⟩ := exists_ticker_given (u := fun x : {x : ℕ × ℚ // Range x.1 x.2} => x.1.1) (x := fun x => x.1)
    (of_input (·.fst))
  exact ⟨(g, s), MadeAfter.untold _, fun n δ hn hδ hδ' =>
    (finds ⟨(n, δ), hn, hδ, hδ'⟩).after (rank ⟨(n, δ), hn, hδ, hδ'⟩)⟩

end QL.P03
