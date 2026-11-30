/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Side.Exponents
import QL.P03.Linear.Text
import QL.Close.Short.FP
import QL.P03.Linear.BlackBox
public import QL.P03.Linear.Notions
import QL.P03.Linear.BetterFrom
public import QLStatement.P03.Side.Coins
import QL.Host.Stacks.Coinless
import QL.Num.Logs.Basic

/-! # Paper 3, abstract, overview and Section 21: the instances of Theorem 21.2 and Corollary 21.3 in the text -/

public section

namespace QL.P03

open QL.Common Real

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-- Definition 21.1 for a classical algorithm with coins. -/
theorem coinsIdle : CoinsIdle G := fun _ _ _ _ _ h i b V hi le hV => RandomizedTime.silence (h i b V hi le hV)

/-! ## Other parameters, easier problems -/

section
variable {ι κ : Type} [Enc ι] [Enc κ] {I I' : ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] {dom dom' : ι → Prop}
  {P Q : ∀ i, Search (I i) (O i)} {P' Q' : ∀ i, Search (I' i) (O' i)}

/-- Fewer parameters, an easier problem, a better solver. -/
theorem QuasiLinearReduction.mono (h : QuasiLinearReduction G dom P P') (mem : ∀ i, dom' i → dom i)
    (easier : ∀ i, dom' i → (Q i).Sub (P i)) (better : ∀ i, dom' i → (P' i).Sub (Q' i)) :
    QuasiLinearReduction G dom' Q Q' := by
  obtain ⟨M, d, red⟩ := h
  refine ⟨M, d, fun i b V hi le hV => ?_⟩
  exact (red i b V (mem i hi) le (hV.mono (better i hi) le_rfl)).mono le_rfl le_rfl fun U returned =>
    ⟨returned.1.mono (easier i hi) le_rfl, returned.2⟩

/-- Fewer parameters. -/
theorem BlackBox.restrict (h : BlackBox G dom P P') (mem : ∀ i, dom' i → dom i) : BlackBox G dom' P P' := by
  obtain ⟨R, d, red⟩ | ⟨R, red⟩ := h
  exacts [.inl ⟨R, d, fun i x V hi => red i x V (mem i hi)⟩, .inr ⟨R, fun i hi => red i (mem i hi)⟩]

/-- The parameter of the given reduction is computed from another parameter. -/
theorem QuasiLinearReduction.comap [Gates.Kitted G] {n : ι → ℕ} {O : ∀ i, RatMatrix (n i) (n i) → Type}
    [∀ i x, Enc (O i x)] {P : ∀ i, Search (RatMatrix (n i) (n i)) (O i)} (h : QuasiLinearReduction G dom P P')
    {par : κ → ι} {new : κ → Prop} (mem : ∀ j, new j → dom (par j)) (hn : Poly (.of κ) fun j => n (par j))
    (hp : Poly (Roomy new fun j => n (par j)) fun p => par p.1.i) :
    QuasiLinearReduction G new (fun j => P (par j)) fun j => P' (par j) := by
  obtain ⟨M, d, red⟩ := h
  obtain ⟨_, _, _, called⟩ := red.exists_called
  have call := called.rewrite hp Roomy.polyU_bound fun p => mem _ p.1.mem
  obtain ⟨s, e, red', -⟩ := call.exists_prog_roomy (P := fun j => P (par j)) (P' := fun j => P' (par j)) hn
    (((Roomy.polyU_bound.un_add hp.bitsOf.un_length).un_add (.un_const 2)).un_pow d) called.spec
  exact ⟨_, _, red'⟩

end

/-! ## Corollary 21.3 for `K = 1` -/

variable [Gates.Lawful G] [Gates.Turned G]

section
variable {a c θ : ℝ} {d n₀ : ℕ}

/-- The three constants are replaced by one. -/
private noncomputable def oneConst (a c : ℝ) (d : ℕ) : ℝ := max (max a c) (max d 1)

private theorem one_le_oneConst : 1 ≤ oneConst a c d := le_max_of_le_right (le_max_right ..)

private theorem InBetter.of_oneConst {i : ℕ × ℕ} (h : InBetter 1 (oneConst a c d) (max n₀ 1) i) :
    InBetter 1 c n₀ i :=
  ⟨(le_max_left ..).trans h.1,
    (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right ..)) (logb_natCast_nonneg _)).trans h.2.1, h.2.2⟩

private theorem factor_le {i : ℕ × ℕ} (h : InBetter 1 (oneConst a c d) (max n₀ 1) i) :
    (i.1 : ℝ) ^ a * (2 ^ i.2) ^ θ ≤ i.1 ^ oneConst a c d * (2 ^ i.2) ^ max θ 0 := by
  have one_le : (1 : ℝ) ≤ i.1 := mod_cast (le_max_right ..).trans h.1
  gcongr
  exacts [le_max_of_le_left (le_max_left ..), one_le_pow₀ one_le_two, le_max_left ..]

private theorem rank_le {n r : ℕ} (h : r ≤ n + d) : r ≤ 1 * (n : ℝ) + oneConst a c d := by
  have d_le : (d : ℝ) ≤ oneConst a c d := le_max_of_le_right (le_max_left ..)
  have cast : (r : ℝ) ≤ n + d := mod_cast h
  linarith

/-- P03 Overview, «Further results», Section 14, Section 21: no reduction with linear overhead to ranks `r ≤ n + d` has,
for all powers of two `γ ∈ [n^c, 2^n]`, an exponent below `2` (Theorem 4.7, `r = n`) or below `1/2` (Corollary 18.9,
`r = n + 1`), unless the conclusion of Theorem 21.2 holds. -/
theorem quasiPolynomial_of_exponent {r : ℕ × ℕ → ℕ} (hr : ∀ i, InBetter 1 c n₀ i → 1 ≤ r i ∧ r i ≤ i.1 + d)
    (h : θ < 2 ∧ QuasiLinearReduction G (InBetter 1 c n₀) (fun i => SVP i.1 (i.1 ^ a * (2 ^ i.2) ^ θ))
        (fun i => SIVP (r i) (2 ^ i.2)) ∨
      θ < 2 ∧ QuasiLinearReduction G (InBetter 1 c n₀) (fun i => SVP i.1 (i.1 ^ a * (2 ^ i.2) ^ θ))
        (fun i => GapSVPAll (r i) (2 ^ i.2)) ∨
      θ < 1 / 2 ∧ QuasiLinearReduction G (InBetter 1 c n₀) (fun i => SIVP i.1 (i.1 ^ a * (2 ^ i.2) ^ θ))
        fun i => SVP (r i) (2 ^ i.2)) : QuasiPolynomial := by
  refine (betterFrom (G := G) 1 (oneConst a c d) (max θ 0) (max n₀ 1) r le_rfl one_le_oneConst (le_max_right ..)
    (fun i hi => (hr i hi.of_oneConst).imp_right rank_le) ?_).2
  obtain ⟨lt, red⟩ | ⟨lt, red⟩ | ⟨lt, red⟩ := h
  · exact .inl ⟨by simpa using lt,
      red.mono (fun _ => InBetter.of_oneConst) (fun _ hi => sub_SVP (factor_le hi)) fun _ _ => .refl _⟩
  · exact .inr (.inl ⟨by simpa using lt,
      red.mono (fun _ => InBetter.of_oneConst) (fun _ hi => sub_SVP (factor_le hi)) fun _ _ => .refl _⟩)
  · exact .inr (.inr ⟨by linarith [max_lt lt one_half_pos],
      red.mono (fun _ => InBetter.of_oneConst) (fun _ hi => sub_SIVP (factor_le hi)) fun _ _ => .refl _⟩)

private theorem sub_all {I : ℕ → Type} {O : ∀ r, I r → Type} {A : ∀ r, Search (I r) (O r)} {n : ℕ} :
    (Search.all (fun r => 1 ≤ r ∧ r ≤ n + d) A).Sub (.all (fun r : ℕ => 1 ≤ r ∧ r ≤ 1 * (n : ℝ) + oneConst a c d) A) :=
  fun _ h => ⟨⟨h.1.imp_right rank_le, h.2⟩, fun _ sol => sol⟩

/-- The same for solvers that take instances of all ranks up to `n + d`. -/
theorem quasiPolynomial_of_exponent_all
    (h : θ < 2 ∧ QuasiLinearReduction G (InBetter 1 c n₀) (fun i => SVP i.1 (i.1 ^ a * (2 ^ i.2) ^ θ))
        (fun i => .all (fun r => 1 ≤ r ∧ r ≤ i.1 + d) (SIVP · (2 ^ i.2))) ∨
      θ < 1 / 2 ∧ QuasiLinearReduction G (InBetter 1 c n₀) (fun i => SIVP i.1 (i.1 ^ a * (2 ^ i.2) ^ θ))
        fun i => .all (fun r => 1 ≤ r ∧ r ≤ i.1 + d) (SVP · (2 ^ i.2))) : QuasiPolynomial := by
  refine (betterFromAll (G := G) 1 (oneConst a c d) (max θ 0) (max n₀ 1) le_rfl one_le_oneConst (le_max_right ..) ?_).2
  obtain ⟨lt, red⟩ | ⟨lt, red⟩ := h
  · exact .inl ⟨by simpa using lt,
      red.mono (fun _ => InBetter.of_oneConst) (fun _ hi => sub_SVP (factor_le hi)) fun _ _ => sub_all⟩
  · exact .inr (.inr ⟨by linarith [max_lt lt one_half_pos],
      red.mono (fun _ => InBetter.of_oneConst) (fun _ hi => sub_SIVP (factor_le hi)) fun _ _ => sub_all⟩)

/-- PAPER. P03 Overview, «Questions from the literature», Section 21: a reduction with linear overhead from `SVP_γ` to
`SIVP_γ` or to `GapSVP_γ` in the same rank, for all powers of two `γ ∈ [n^c, 2^n]`, has `θ₁ = K = 1`; so the conclusion
of Theorem 21.2 holds. -/
theorem quasiPolynomial_of_sameRank {𝒢 : GateSet} (standard : 𝒢.Standard)
    (h : QuasiLinearReduction 𝒢.Gate (InBetter 1 c n₀) (fun i => SVP i.1 (2 ^ i.2)) (fun i => SIVP i.1 (2 ^ i.2)) ∨
      QuasiLinearReduction 𝒢.Gate (InBetter 1 c n₀) (fun i => SVP i.1 (2 ^ i.2)) fun i => GapSVPAll i.1 (2 ^ i.2)) :
    QuasiPolynomial := by
  obtain ⟨_, fits⟩ := standard.exists_kit
  have turned := fits.turning
  have mem (i) (hi : InBetter 1 c (max n₀ 1) i) : InBetter 1 c n₀ i := ⟨(le_max_left ..).trans hi.1, hi.2⟩
  have same (i : ℕ × ℕ) : (SVP i.1 (i.1 ^ (0 : ℝ) * (2 ^ i.2) ^ (1 : ℝ))).Sub (SVP i.1 (2 ^ i.2)) := sub_SVP (by simp)
  refine quasiPolynomial_of_exponent (G := 𝒢.Gate) (a := 0) (c := c) (θ := 1) (d := 0) (n₀ := max n₀ 1) (r := (·.1))
    (fun i hi => ⟨(le_max_right ..).trans hi.1, le_rfl⟩) ?_
  obtain red | red := h
  · exact .inl ⟨one_lt_two, red.mono mem (fun i _ => same i) fun _ _ => .refl _⟩
  · exact .inr (.inl ⟨one_lt_two, red.mono mem (fun i _ => same i) fun _ _ => .refl _⟩)

/-- PAPER. P02 Overview, «Questions from the literature» (the last question from the literature): the same for black-box
reductions. -/
theorem quasiPolynomial_of_sameRank_blackBox {𝒢 : GateSet} (standard : 𝒢.Standard)
    (h : BlackBox 𝒢.Gate (InBetter 1 c n₀) (fun i => SVP i.1 (2 ^ i.2)) (fun i => SIVP i.1 (2 ^ i.2)) ∨
      BlackBox 𝒢.Gate (InBetter 1 c n₀) (fun i => SVP i.1 (2 ^ i.2)) fun i => GapSVPAll i.1 (2 ^ i.2)) :
    QuasiPolynomial := by
  obtain ⟨_, fits⟩ := standard.exists_kit
  have turned := fits.turning
  have one_le (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  refine quasiPolynomial_of_sameRank standard (h.imp (fromBlackBox ?_) (fromBlackBox ?_)) <;>
    refine tame_of_fits (g := (·.2)) (fun _ _ h => h) (fun _ h => h.2.2) (fun i _ => ?_) fun _ => ?_
  exacts [total_SIVP (one_le _), fits_SIVP le_rfl, total_GapSVPAll (one_le _), fits_bool _ (two_le_solBd _)]

end

/-! ## All factors `γ ∈ [n^c, 2^n]` -/

section
variable {c : ℝ} {n₀ : ℕ}

private theorem InBetter.inFactors {i : ℕ × ℕ} (h : InBetter 1 c (max n₀ 1) i) : InFactors c n₀ (i.1, 2 ^ i.2) := by
  obtain ⟨large, lg_le, exp_le⟩ := h
  have pos : 1 ≤ i.1 := (le_max_right ..).trans large
  exact ⟨(le_max_left ..).trans large, by logs, pow_le_pow_right₀ one_le_two (by simpa using exp_le)⟩

/-- Not vacuous: the range contains all large ranks. -/
theorem eventually_inFactors (c : ℝ) (n₀ : ℕ) : ∀ᶠ n in Filter.atTop, InFactors c n₀ (n, 2 ^ n) :=
  (eventually_inBetter le_rfl c (max n₀ 1)).mono fun _ => InBetter.inFactors

omit [Gates.Lawful G] [Gates.Turned G] in
/-- A reduction for all factors is one for the powers of two. -/
private theorem QuasiLinearReduction.powers [Gates.Kitted G] {O : ∀ i : ℕ × ℚ, RatMatrix i.1 i.1 → Type}
    [∀ i x, Enc (O i x)] {I' : ℕ × ℚ → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
    {P : ∀ i : ℕ × ℚ, Search (RatMatrix i.1 i.1) (O i)} {P' : ∀ i, Search (I' i) (O' i)}
    (h : QuasiLinearReduction G (InFactors c n₀) P P') : QuasiLinearReduction G (InBetter 1 c (max n₀ 1))
      (fun j => P (j.1, 2 ^ j.2)) fun j => P' (j.1, 2 ^ j.2) := by
  refine h.comap (n := (·.1)) (par := fun j : ℕ × ℕ => (j.1, 2 ^ j.2)) (fun _ => InBetter.inFactors)
    (Poly.self (δ := ℕ × ℕ)).fst (Roomy.poly_param.fst.mk ?_)
  refine (Poly.const 2).rat_pow
    (.of_le Roomy.poly_param.snd (Roomy.polyU_rank (Poly.self (δ := ℕ × ℕ)).fst) fun p => ?_)
  simpa using p.1.mem.2.2

/-- The overview (P03 Overview, «Further results») for all factors. -/
theorem exponentsStay : ExponentsStay (QuasiLinearReduction G) := by
  rintro a c θ d n₀ ranks svp sivp (⟨r, hr, h⟩ | h)
  · refine quasiPolynomial_of_exponent (G := G) (a := a) (θ := θ) (r := fun j => r (j.1, 2 ^ j.2))
      (fun j hj => hr _ hj.inFactors) ?_
    obtain ⟨lt, red⟩ | ⟨lt, red⟩ := h
    · exact .inl ⟨lt, by simpa [svp] using red.powers⟩
    · exact .inr (.inr ⟨lt, by simpa [sivp] using red.powers⟩)
  · refine quasiPolynomial_of_exponent_all (G := G) (a := a) (c := c) (θ := θ) (d := d) (n₀ := max n₀ 1) ?_
    refine h.imp (.imp_right fun red => ?_) (.imp_right fun red => ?_)
    · simpa [svp, ranks] using red.powers
    · simpa [sivp, ranks] using red.powers

theorem InFactors.mono {i} (h : InFactors (max c 0) (max n₀ 1) i) : InFactors c n₀ i ∧ (1 : ℝ) ≤ i.2 := by
  obtain ⟨large, le, le'⟩ := h
  have one_le : (1 : ℝ) ≤ i.1 := mod_cast (le_max_right ..).trans large
  exact ⟨⟨(le_max_left ..).trans large, (rpow_le_rpow_of_exponent_le one_le (le_max_left ..)).trans le, le'⟩,
    (one_le_rpow one_le (le_max_right ..)).trans le⟩

private theorem InFactors.expo_le {i} (h : InFactors c n₀ i) : ceilLog i.2 ≤ (1 : ℝ) * i.1 := by
  simpa using ceilLog_le_iff.2 (show i.2 ≤ 2 ^ i.1 from mod_cast h.2.2)

/-- A black-box reduction is one with linear overhead, for the factors `γ ≥ 1`. -/
private theorem BlackBox.quasiLinear {O : ∀ i : ℕ × ℚ, RatMatrix i.1 i.1 → Type} [∀ i x, Enc (O i x)]
    [∀ i x, Enc.Injective (O i x)] {I' : ℕ × ℚ → Type} {O' : ∀ i, I' i → Type} [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)]
    [∀ i, Enc.Injective (I' i)] [∀ i x, Enc.Injective (O' i x)] {P : ∀ i : ℕ × ℚ, Search (RatMatrix i.1 i.1) (O i)}
    {P' : ∀ i, Search (I' i) (O' i)} (h : BlackBox G (InFactors c n₀) P P')
    (basis : ∀ i x, (P i).IsInstance x → HasIndependentColumns x)
    (total : ∀ i, InFactors c n₀ i → (1 : ℝ) ≤ i.2 → (P' i).Total) (fits : ∀ i, (P' i).Fits (solBd (ceilLog i.2))) :
    QuasiLinearReduction G (InFactors (max c 0) (max n₀ 1)) P P' :=
  fromBlackBox (tame_of_fits basis (fun _ hi => hi.expo_le) (fun i hi => total i hi.mono.1 hi.mono.2) fits)
    (h.restrict fun _ hi => hi.mono.1)

/-- P03; P02 Section 12.3, last sentence. -/
theorem exponentsStay_blackBox : ExponentsStay (BlackBox G) := by
  have bound (γ : ℚ) : (γ : ℝ) ≤ 2 ^ ceilLog γ := ceilLog_ratCast (K := ℝ) γ ▸ le_two_pow_ceilLog (γ : ℝ)
  intro a c θ d n₀ ranks svp sivp h
  refine exponentsStay (G := G) a (max c 0) θ d (max n₀ 1) ?_
  obtain ⟨r, hr, h⟩ | ⟨lt, red⟩ | ⟨lt, red⟩ := h
  · refine .inl ⟨r, fun i hi => hr i hi.mono.1, h.imp (.imp_right fun red => ?_) (.imp_right fun red => ?_)⟩
    · exact red.quasiLinear (fun _ _ h => h) (fun _ _ => total_SIVP) fun _ => fits_SIVP (bound _)
    · exact red.quasiLinear (fun _ _ h => h) (fun i hi => total_SVP (hr i hi).1) fun _ =>
        fits_SVP (bound _)
  · exact .inr (.inl ⟨lt, red.quasiLinear (fun _ _ h => h)
      (fun _ _ one_le => Search.total_all fun _ _ => total_SIVP one_le)
      fun i => Search.Fits.all (A := (SIVP · i.2)) fun _ _ => fits_SIVP (bound _)⟩)
  · exact .inr (.inr ⟨lt, red.quasiLinear (fun _ _ h => h)
      (fun _ _ one_le => Search.total_all fun _ rank => total_SVP rank.1 one_le)
      fun i => Search.Fits.all (A := (SVP · i.2)) fun _ _ => fits_SVP (bound _)⟩)

end

/-! ## Theorem 21.2 against Proposition 20.4 -/

/-- PAPER. P03 Overview, «Further results», Section 21: a reduction with linear overhead that has a constant `θ < 1` in
place of the factor `1 + ε` of Proposition 20.4 is, in the rank `n = N`, one as in the hypothesis of Theorem 21.2, whose
conclusion then holds. -/
theorem quasiPolynomial_of_move {𝒢 : GateSet} (standard : 𝒢.Standard) {K θ : ℝ} {C : ℕ} (hK : 1 ≤ K) (hθ : θ < 1)
    (h : QuasiLinearReduction 𝒢.Gate (InMove K C) (fun i => SIVP i.2.2 (2 ^ (θ * (i.2.2 / i.1) * i.2.1)))
      fun i => SIVP i.1 (2 ^ i.2.1)) :
    (∃ ε c : ℝ, 0 < ε ∧ ε < 1 ∧ 1 ≤ c ∧ Improves (QuasiLinearReduction 𝒢.Gate) ε c) ∧ QuasiPolynomial := by
  obtain ⟨_, fits⟩ := standard.exists_kit
  have turned := fits.turning
  obtain ⟨t, le_t, t_lt⟩ := exists_rat_btwn (max_lt hθ one_pos)
  have t_pos : (0 : ℝ) < t := (le_max_right ..).trans_lt le_t
  let dom := InStep (C + 1) (C + 2)
  have two_le i (hi : dom i) : (2 : ℝ) ≤ i.1 := mod_cast (Nat.le_add_left ..).trans hi.1
  have ratio i (hi : dom i) : (i.1 / i.1 : ℝ) = 1 := div_self (two_pos.trans_le (two_le i hi)).ne'
  have mem i (hi : dom i) : InMove K C (i.1, i.2, i.1) :=
    ⟨(Nat.le_add_right ..).trans hi.1, by linarith [hi.2.1, logb_natCast_nonneg i.1], hi.2.2,
      div_le_self i.1.cast_nonneg hK, le_mul_of_one_le_left i.1.cast_nonneg hK⟩
  have same := h.comap (n := (·.2.2)) mem Poly.self.fst
    (Roomy.poly_param.fst.mk (Roomy.poly_param.snd.mk Roomy.poly_param.fst))
  have improves : Improves (QuasiLinearReduction 𝒢.Gate) (1 - t) (C + 1) := by
    refine ⟨C + 2, (·.1), fun i => ⌈t * i.2⌉₊, Poly.fp (x := fun i : Subtype dom => i.1) (by poly), fun i hi => ?_,
      same.mono (fun _ => id) (fun i hi => sub_SIVP ?_) fun _ _ => .refl _⟩
    · refine ⟨div_le_self i.1.cast_nonneg (by num), le_mul_of_one_le_left i.1.cast_nonneg (by num), ?_⟩
      rw [ratio i hi]
      logs [two_le i hi]
    · rw [ratio i hi]
      logs
  have one_le : (1 : ℝ) ≤ C + 1 := by num
  exact ⟨⟨_, _, sub_pos.2 t_lt, sub_lt_self _ t_pos, one_le, improves⟩,
    better _ _ (sub_pos.2 t_lt) (sub_lt_self _ t_pos) one_le improves⟩

end QL.P03
