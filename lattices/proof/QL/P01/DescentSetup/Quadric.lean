/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.DescentSetup.LowRank
import QL.Text.Alg.Loops.Intervals
import QL.LinAlg.Positive.NormLe
import QL.P01.DescentSetup.Forms
import QL.Num.Logs.Basic
import QL.LinAlg.Positive.Sup

/-! # A form that vanishes at the flag vectors (Definition 22.5, Proposition 22.6); the algorithm of Proposition 22.19

`Θ` is the number of Definition 22.2, `r = Θ¹¹`, `𝗄 = r Θ = Θ¹²`, `μ = λ^{1/2}` and `I = r Θ μ = Θ¹² μ`. -/

public section

namespace QL.Descent

open Matrix Alg
open scoped MatrixOrder ENNReal

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)]
  [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)]

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ)

/-- `λ (Q_ψ - ψ²)`. -/
@[expose] noncomputable def vanishing (Θ μ : ℚ) (χ : ι → EN k) : Matrix ι ι (EN k) :=
  ((μ ^ 2 : ℚ) : EN k) • (C.Q (Calculus.psi Θ μ χ) - sqf (Calculus.psi Θ μ χ))

/-- `K_0 = λ Q_ψ + X`. -/
@[expose] noncomputable def K₀ (Θ μ : ℚ) (χ : ι → EN k) (X : Matrix ι ι (EN k)) : Matrix ι ι (EN k) :=
  ((μ ^ 2 : ℚ) : EN k) • C.Q (Calculus.psi Θ μ χ) + X

/-- The numbers `λ^{1/2} ≃ (Θ e^Ω)^{1/2}` and `ϱ_α ≃ Θ^{1/2} ε_α s_α^{1/2}`. -/
structure Numbers (Θ : ℚ) (c : MForm (EN k) ι) (cs : ∀ α, MForm (EN k) (κ α)) (μ : ℚ) (ρ : 𝒜 → ℚ) : Prop where
  root : Near μ √(Θ * expOmega Θ c)
  rho : ∀ α, α ≠ ⊥ → Near (ρ α) (√Θ * C.eps α * √(cs α).s)

variable {C} {a₀ Θ μ : ℚ} {c : MForm (EN k) ι} {cs : ∀ α, MForm (EN k) (κ α)} {ρ : 𝒜 → ℚ} {χ : ι → EN k}
  {ζ : ∀ α, κ α → EN k}

omit [∀ α, DecidableEq (κ α)] in
/-- Step 3: the `α` with `2 ≤ |α| < e_*` form an interval of `𝒜_m^+`, the difference of two final segments. -/
theorem Valid.coe_lowSet (h : C.Valid) : ↑C.lowSet = {α | 2 ≤ C.size α} \ {α | eStar C.t ≤ C.size α} := by
  ext α
  simp [lowSet, ← h.size_lt_two]
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- Proof of Proposition 22.6: `Θ e^Ω ≤ λ ≤ 16 Θ e^Ω`. -/
theorem sq_mem_of_near (hμ : Near μ √(Θ * expOmega Θ c)) :
    Θ * expOmega Θ c ≤ μ ^ 2 ∧ μ ^ 2 ≤ 16 * (Θ * expOmega Θ c) := by
  have sq_eq := Real.sq_sqrt (Real.sqrt_pos.1 hμ.base_pos).le
  rify
  constructor
  · exact sq_eq.ge.trans (pow_le_pow_left₀ hμ.base_pos.le hμ.le 2)
  · exact (pow_le_pow_left₀ hμ.pos.le hμ.le_four 2).trans_eq (by rw [mul_pow, sq_eq]; norm_num)

omit [Fintype υ] [Fintype 𝒜] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)]
  [Fintype ι] in
theorem chiSq_eq (hΘ : Θ ≠ 0) (hμ : μ ≠ 0) :
    chiSq Θ χ = ((μ ^ 2 : ℚ) : EN k) • sqf (Calculus.psi Θ μ χ) := by
  rw [psi, sqf, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul, ← Rat.cast_mul, ← Rat.cast_mul, chiSq]
  congr 2
  field_simp

omit [Fintype υ] [DecidableEq ι'] in
/-- Step 1: `s^{1/2} = Θ¹¹ e^{Ω/2}` and `I ≥ Θ^{12.5} e^{Ω/2}`; hence `I/4 ≥ 2^{t_g} Θ_0(N, n_Z) s^{1/2}`, as
Proposition 19.3 requires of `ϱ = I/4`. -/
theorem StepIn.theta0_le (hΘ : C.Large a₀ Θ) (hx : C.StepIn Θ c cs) (hn : C.Numbers Θ c cs μ ρ) :
    Theta0 (2 ^ k) C.nZ * 2 ^ C.t * √c.s ≤ (Θ ^ 12 * μ / 4 : ℚ) := by
  have sqrt_s_eq : √c.s = Θ ^ 11 * √(expOmega Θ c) := by logs [hx.majL.s_pos, hΘ.pos, expOmega]
  have le_I : Θ ^ 12 * √Θ * √(expOmega Θ c) ≤ Θ ^ 12 * μ := by logs [hn.root.le, hn.root.base_pos, hΘ.pos]
  have one_le : 1 ≤ √Θ := Real.one_le_sqrt.2 (mod_cast hΘ.one_le)
  have chi : 4 * 2 ^ C.t * Theta0 (2 ^ k) C.nZ ≤ Θ := mod_cast hΘ.chi
  calc _ = 4 * 2 ^ C.t * Theta0 (2 ^ k) C.nZ * (Θ ^ 11 * √(expOmega Θ c)) / 4 := by rw [sqrt_s_eq]; ring
    _ ≤ Θ * (Θ ^ 11 * √(expOmega Θ c)) / 4 := by have := hΘ.pos; gcongr
    _ = Θ ^ 12 * 1 * √(expOmega Θ c) / 4 := by ring
    _ ≤ Θ ^ 12 * √Θ * √(expOmega Θ c) / 4 := by gcongr
    _ ≤ _ := by push_cast; gcongr

/-- Step 2: (17.3) and Definition 21.10 for a set `B ⊆ 𝒫_j` on which `w_α = m ε_α`. -/
private theorem StepIn.sum_eps_le (h : C.Valid) (hx : C.StepIn Θ c cs) {B : Finset 𝒜} {m : ℚ} (hm : 0 < m)
    (hB : ∀ α ∈ B, α ≠ ⊥ ∧ C.w α = m * C.eps α) : ∑ α ∈ B, C.eps α * √(cs α).s ≤ expOmega Θ c / m := by
  have hw (α) : (0 : ℝ) ≤ C.w α := by
    unfold w
    split_ifs <;> positivity
  rw [le_div_iff₀' (mod_cast hm), Finset.mul_sum]
  refine le_trans ((Finset.sum_le_sum fun α hα => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun α hα => by simpa using (hB α hα).1) fun α _ _ => by have := hw α; positivity)) hx.sum_le
  rw [Real.exp_half, (hx.maj α (hB α hα).1).exp_logBound, (hB α hα).2, Rat.cast_mul, mul_assoc]

omit [Fintype υ] [Fintype 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] in
/-- Step 2: `ϱ_α ≤ 4 Θ^{1/2} ε_α s_α^{1/2}`, summed. -/
private theorem Numbers.two_mul_sum_le (hn : C.Numbers Θ c cs μ ρ) {B : Finset 𝒜} (hB : ∀ α ∈ B, α ≠ ⊥) {x : ℝ}
    (hle : ∑ α ∈ B, C.eps α * √(cs α).s ≤ x) : 2 * ∑ α ∈ B, (ρ α : ℝ) ≤ 8 * √Θ * x :=
  calc _ ≤ 2 * ∑ α ∈ B, 4 * √Θ * (C.eps α * √(cs α).s) := by
        gcongr with α hα
        exact (hn.rho α (hB α hα)).le_four.trans_eq (by ring)
    _ = 8 * √Θ * ∑ α ∈ B, C.eps α * √(cs α).s := by rw [← Finset.mul_sum]; ring
    _ ≤ _ := by gcongr

omit [Fintype υ] [Fintype 𝒜] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] [DecidableEq ι] in
/-- Step 2: `8 Θ^{1/2} e^Ω ≤ 2⁻⁴ λ`. -/
private theorem Numbers.eight_mul_le (hΘ : C.Large a₀ Θ) (hn : C.Numbers Θ c cs μ ρ) :
    8 * √Θ * expOmega Θ c ≤ μ ^ 2 / 2 ^ 4 := by
  have large : 2 ^ 7 ≤ √Θ := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hΘ.two_pow_le)
  have pos : (0 : ℝ) < expOmega Θ c := pos_of_mul_pos_right (Real.sqrt_pos.1 hn.root.base_pos) hΘ.pos.le
  calc _ = 2 ^ 7 * √Θ * expOmega Θ c / 2 ^ 4 := by ring
    _ ≤ √Θ * √Θ * expOmega Θ c / 2 ^ 4 := by gcongr
    _ ≤ _ := by
        rw [Real.mul_self_sqrt hΘ.pos.le]
        gcongr
        exact_mod_cast (sq_mem_of_near hn.root).1

theorem Valid.given (h : C.Valid) (hΘ : C.Large a₀ Θ) {B : Finset 𝒜} (maj : ∀ α ∈ B, (C.fil.L α).IsMajorized (cs α))
    (le : ∀ α ∈ B, √Θ * C.eps α * √(cs α).s ≤ ρ α) : C.fil.Given cs ρ B C.nZ where
  one_le := mod_cast h.one_le_nZ
  card_le α _ v := mod_cast h.card_Z α v
  maj := maj
  le α hα := h.theta0_le hΘ (le α hα)

variable (h : C.Valid) (hΘ : C.Large a₀ Θ) (hx : C.StepIn Θ c cs) (hn : C.Numbers Θ c cs μ ρ)
include h hΘ hx hn

/-- Step 2, the display: the errors of the randomized roundings. The bound for `|α| ≥ e_*` is `(3j)^{-t_g}` times that
for `|α| < e_*` (the text before Lemma 22.18). -/
theorem StepIn.errors : 2 * ∑ α ∈ C.lowSet, ρ α ≤ μ ^ 2 / 2 ^ 4 ∧
    2 * ∑ α ∈ C.highSet, ρ α ≤ μ ^ 2 / 2 ^ 4 / (3 * C.j) ^ C.t ∧
    μ ^ 2 / 2 ^ 4 / (3 * C.j) ^ C.t ≤ C.lam₀ (μ ^ 2) := by
  have card_le : (Fintype.card ι : ℚ) ≤ (3 * C.j) ^ C.t := mod_cast h.card_le
  have card_pos : (0 : ℚ) < Fintype.card ι := mod_cast two_pos.trans_le h.two_le_card
  have low : ∑ α ∈ C.lowSet, C.eps α * √(cs α).s ≤ expOmega Θ c := by
    simpa using hx.sum_eps_le h (m := 1) one_pos fun α hα => by simp_all [lowSet, w]
  have high : ∑ α ∈ C.highSet, C.eps α * √(cs α).s ≤ expOmega Θ c / (3 * C.j) ^ C.t := by
    simpa using hx.sum_eps_le h (B := C.highSet) (m := (3 * C.j) ^ C.t) (card_pos.trans_le card_le) fun α hα =>
      ⟨h.ne_bot hα, ite_eq_right (by simpa [highSet] using hα)⟩
  have eight_mul_le := hn.eight_mul_le hΘ
  refine ⟨?_, ?_, by rw [lam₀, ← div_div]; gcongr⟩ <;> rify
  · exact (hn.two_mul_sum_le (fun α hα => (Finset.mem_filter.1 hα).2.1) low).trans eight_mul_le
  · calc _ ≤ 8 * √Θ * (expOmega Θ c / (3 * C.j) ^ C.t) := hn.two_mul_sum_le (fun _ => h.ne_bot) high
      _ ≤ _ := by rw [← mul_div_assoc]; gcongr

/-- Step 2: `ϱ_α ≤ 2⁻⁵ λ` for all `α`, and `ϱ_α ≤ λ_0` if `|α| ≥ e_*`. -/
private theorem StepIn.rho_le {α : 𝒜} (hα : α ≠ ⊥) :
    ρ α ≤ μ ^ 2 / 2 ^ 5 ∧ (eStar C.t ≤ C.size α → ρ α ≤ C.lam₀ (μ ^ 2)) := by
  have le_sum {B : Finset 𝒜} (hB : ∀ β ∈ B, β ≠ ⊥) (hα : α ∈ B) : ρ α ≤ ∑ β ∈ B, ρ β :=
    Finset.single_le_sum (fun β hβ => mod_cast (hn.rho β (hB β hβ)).pos.le) hα
  have pos : 0 < ρ α := mod_cast (hn.rho α hα).pos
  obtain ⟨low, high, le_lam₀⟩ := hx.errors h hΘ hn
  have lam₀_le : C.lam₀ (μ ^ 2) ≤ μ ^ 2 / 2 ^ 4 := by
    rw [lam₀, ← div_div]
    exact div_le_self (by positivity) (mod_cast one_le_two.trans h.two_le_card)
  have le_high (hs : eStar C.t ≤ C.size α) :=
    le_sum (B := C.highSet) (fun _ => h.ne_bot) (by simpa [highSet] using hs)
  refine ⟨?_, fun hs => by linarith [le_high hs]⟩
  rcases lt_or_ge (C.size α) (eStar C.t) with hs | hs
  · linarith [le_sum (B := C.lowSet) (fun β hβ => (Finset.mem_filter.1 hβ).2.1) (by simp [lowSet, *])]
  · linarith [le_high hs]

omit hx [∀ α, DecidableEq (κ α)] in
/-- Step 4: `ε_α s_α^{1/2} ≤ ϱ_α`. -/
theorem Numbers.le_rho {α : 𝒜} (hα : α ≠ ⊥) : C.eps α * √(cs α).s ≤ ρ α := by
  refine le_trans ?_ (hn.rho α hα).le
  rw [mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_sqrt.2 (mod_cast hΘ.one_le))

variable (hχ : C.L.Rounded C.lift₀ C.L'.T (Θ ^ 12 * μ / 4) (((Θ ^ 12 * μ : ℚ) : EN k) • C.psi₀) χ)
include hχ

omit h hx [Fintype υ] [Fintype 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] in
/-- Step 1: Lemma 22.17 applies to `ψ = χ/I`. -/
theorem Numbers.absLe_psi : AbsLe (C.lift₀ (Calculus.psi Θ μ χ - C.psi₀)) (((1 / 4 : ℚ) : EN k) • C.L'.T) := by
  have hI : 0 < Θ ^ 12 * μ := mul_pos (pow_pos (mod_cast hΘ.pos) _) (mod_cast hn.root.pos)
  generalize hI' : Θ ^ 12 * μ = I at hI hχ
  have e : C.lift₀ (Calculus.psi Θ μ χ - C.psi₀) = ((1 / I : ℚ) : EN k) • C.lift₀ (χ - (I : EN k) • C.psi₀) := by
    rw [← map_smul, smul_sub, smul_smul, ← Rat.cast_mul, one_div_mul_cancel hI.ne', Rat.cast_one, one_smul, psi, hI']
  have := hχ.le.smul (a := 1 / I) (by positivity)
  rwa [← e, smul_smul, ← Rat.cast_mul, show 1 / I * (I / 4) = 1 / 4 by field_simp] at this

omit hx [∀ α, DecidableEq (κ α)] in
/-- Step 3: `λ (Q_ψ - ψ²) ∈ 𝒮²`. -/
theorem Valid.vanishing_mem : C.vanishing Θ μ χ ∈ C.ord 2 :=
  Submodule.smul_mem _ _ (h.reference (hn.absLe_psi hΘ hχ)).2.2.1

variable (hζ : C.fil.Passed C.L.T C.lowSet ρ (C.vanishing Θ μ χ) ζ)
include hζ

omit hx [∀ α, DecidableEq (κ α)] in
/-- Step 3: Lemma 19.5 applies. An interval is the difference of two final segments, the form in which the lemma is
proved (`orders_upper`); that this one is an interval that contains `(2)` is `Scene.lowSet_interval`. -/
private theorem Valid.orders : C.L.HasIntegralValues (C.fil.rounded C.lowSet ζ) ∧ C.fil.rounded C.lowSet ζ ∈ C.ord 2 ∧
    C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ ∈ C.ord 2 ∧
    C.fil.rounded C.lowSet ζ - C.vanishing Θ μ χ - C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ ∈ C.high ∧
    ∀ v, NormLe (C.L.metric.gram v) ((C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ).map v)
    (2 * ∑ α ∈ C.lowSet, (ρ α : ℝ)) :=
  h.filtered.orders_upper C.L.over (h.isUpperSet 2) h.coe_lowSet (h.vanishing_mem hΘ hn hχ) hζ

/-- Step 3: `(9/16 - 1/16) λ T ≤ K_0 ≤ (25/16 + 1/16) λ T` for `K_0 = λ Q_ψ + X`, as `‖X‖ ≤ 2⁻⁴ λ`. -/
private theorem StepIn.K₀_between (v : Place (EN k)) :
    ((9 / 16 - 1 / 16) * μ ^ 2 : ℝ) • C.L.T.map v ≤
      (C.K₀ Θ μ χ (C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ)).map v ∧
    (C.K₀ Θ μ χ (C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ)).map v ≤
      ((25 / 16 + 1 / 16) * μ ^ 2 : ℝ) • C.L.T.map v := by
  obtain ⟨-, -, mem, -, norm⟩ := h.orders hΘ hn hχ hζ
  obtain ⟨lo, hi, -⟩ := h.reference (hn.absLe_psi hΘ hχ)
  obtain ⟨X_le, neg_X_le⟩ := (normLe_iff (C.L.totPos v) ((h.mem_space.1 (ord_le_space 2 mem)).map v)).1 <|
    (C.L.over v ▸ norm v).mono (σ := μ ^ 2 / 2 ^ 4) (by simpa using (Rat.cast_le (K := ℝ)).2 (hx.errors h hΘ hn).1)
  have le_Q := smul_le_smul_of_nonneg_left (smul_totLe_iff.1 lo v) (sq_nonneg (μ : ℝ))
  have Q_le := smul_le_smul_of_nonneg_left (totLe_smul_iff.1 hi v) (sq_nonneg (μ : ℝ))
  rw [K₀, Matrix.map_add _ (map_add v), map_ratCast_smul, Rat.cast_pow]
  constructor
  · linear_combination (norm := (apply le_of_eq; push_cast; module)) le_Q + neg_X_le
  · linear_combination (norm := (apply le_of_eq; push_cast; module)) Q_le + X_le

/-- Step 3: Proposition 22.19 applies. -/
theorem StepIn.lowIn : C.LowIn Θ (μ ^ 2) (C.fil.rounded C.lowSet ζ) (chiSq Θ χ)
    (C.K₀ Θ μ χ (C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ)) cs ρ := by
  obtain ⟨val, hF, hX, mem, -⟩ := h.orders hΘ hn hχ hζ
  obtain ⟨-, -, hQ, -⟩ := h.reference (hn.absLe_psi hΘ hχ)
  obtain ⟨-, high, le_lam₀⟩ := hx.errors h hΘ hn
  have symm {F} (hF : F ∈ C.ord 2) : F.IsSymm := h.mem_space.1 (ord_le_space 2 hF)
  have hμ : 0 < μ := mod_cast hn.root.pos
  have between := hx.K₀_between h hΘ hn hχ hζ
  refine ⟨by positivity, symm hF, val, (isSymm_sqf χ).smul _, .add (.smul ?_ _) (symm hX), ?_,
    smul_totLe_iff.2 fun v => ?_, totLe_smul_iff.2 fun v => ?_, fun α hα => hx.maj α (h.ne_bot hα),
    fun α hα => (hn.rho α (h.ne_bot hα)).le, high.trans le_lam₀⟩
  · simpa using (symm hQ).add (isSymm_sqf (Calculus.psi Θ μ χ))
  · convert mem using 1
    rw [chiSq_eq (mod_cast hΘ.pos.ne') hμ.ne', K₀, vanishing, smul_sub]
    abel
  · exact le_of_eq_of_le (by push_cast; module) (between v).1
  · exact (between v).2.trans
      (smul_le_smul_of_nonneg_right (by push_cast; nlinarith) (C.L.totPos v).posSemidef.nonneg)

variable {q G : Matrix ι ι (EN k)} (hq : C.IsLowRank Θ (μ ^ 2) (C.fil.rounded C.lowSet ζ) (chiSq Θ χ)
  (C.K₀ Θ μ χ (C.fil.error C.lowSet (C.vanishing Θ μ χ) ζ)) q G)
include hq

/-- Step 4, the two cases: `ϱ_α T(y, y) ≤ K(y, y)` if `R_β(y ⊗ y) = 0` for `β > α`. For `|α| < e_*` we have
`K(y, y) = K_0(y, y) ≥ λ T(y, y)/2`, and otherwise `K ≥ λ_0 T`. -/
theorem StepIn.rho_mul_le {y : ι → EN k} {α : 𝒜} (hα : α ≠ ⊥) (top : ∀ β, α < β → C.R β *ᵥ tensorOfTwo y y = 0)
    (v : Place (EN k)) : ρ α * v (y ⬝ᵥ C.L.T *ᵥ y) ≤ v (y ⬝ᵥ (q + chiSq Θ χ) *ᵥ y) := by
  have hT : 0 ≤ v (y ⬝ᵥ C.L.T *ᵥ y) := C.L.over.squaredNormAt_eq v y ▸ C.L.metric.squaredNormAt_nonneg v y
  have lo {x : ℚ} {K} (hK : TotLe ((x : EN k) • C.L.T) K) : x * v (y ⬝ᵥ C.L.T *ᵥ y) ≤ v (y ⬝ᵥ K *ᵥ y) := by
    simpa [quad_apply, ← map_form, smul_mulVec] using quad_mono (smul_totLe_iff.1 hK v) (atPlace v y)
  obtain ⟨all, high⟩ := hx.rho_le h hΘ hn hα
  by_cases hs : C.size α < eStar C.t
  · have K_eq := h.apply_eq_zero hq.mem fun β hβ =>
      top β (lt_of_not_ge fun e => (h.size_mono e).not_gt (hs.trans_le hβ))
    rw [sub_mulVec, dotProduct_sub, sub_eq_zero] at K_eq
    refine le_trans ?_ (K_eq ▸ lo (hx.lowIn h hΘ hn hχ hζ).lo)
    gcongr
    exact all.trans (by linarith [sq_nonneg μ])
  · refine le_trans ?_ (lo hq.lo)
    gcongr
    exact high (not_lt.1 hs)

/-- Proof of Proposition 22.6, the output (Steps 3 and 4). -/
theorem StepIn.isQuadric : C.IsQuadric Θ μ q χ G := by
  have mem : q ∈ C.ord 2 := by simpa using add_mem (high_le_ord_two hq.sub_mem) (h.orders hΘ hn hχ hζ).2.1
  obtain ⟨-, -, -, ref⟩ := h.reference (hn.absLe_psi hΘ hχ)
  have hI : (0 : ℝ) < Θ ^ 12 * μ := mul_pos (pow_pos hΘ.pos _) hn.root.pos
  have e (v : Place (EN k)) : atPlace v χ = (Θ ^ 12 * μ : ℝ) • atPlace v (Calculus.psi Θ μ χ) := by
    rw [psi, map_smulₛₗ, map_ratCast, smul_smul]
    push_cast
    rw [mul_one_div_cancel hI.ne', one_smul]
  refine ⟨h.mem_space.1 (ord_le_space 2 mem), hq.val, hχ.mem, hq.pos, (h.mem_ord_two q (ord_le_space 2 mem)).1 mem,
    fun v => supFun_le (by positivity) fun p hp => ?_, fun v x hx => ?_, hq.trace, fun y hy hd => ?_⟩
  · rw [e, map_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hI.le, mul_comm]
    exact mul_le_mul_of_nonneg_right ((ref v).1 p hp) hI.le
  · rw [e, smul_dotProduct, smul_eq_mul, abs_mul, abs_of_pos hI, mul_comm]
    exact mul_le_mul_of_nonneg_left ((ref v).2 x hx) hI.le
  exact h.pure_of_deg_pos hx.maj hq.pos hy hd fun α hα top v => (mul_le_mul_of_nonneg_right (hn.le_rho h hΘ hα)
    (C.L.over.squaredNormAt_eq v y ▸ C.L.metric.squaredNormAt_nonneg v y)).trans
    (hx.rho_mul_le h hΘ hn hχ hζ hq hα top v)

omit hx hΘ hn hχ hζ hq [∀ α, DecidableEq (κ α)] in
/-- The text after Proposition 22.6: a line of positive degree with respect to `K` is spanned by a flag vector, by (Flag
vectors) of Proposition 21.13; so `q` vanishes on it. -/
theorem IsQuadric.flag_of_deg_pos (quadric : C.IsQuadric Θ μ q χ G) {y : ι → EN k} (h0 : y ≠ 0)
    (hy : 0 < (Metric.ofE _ quadric.pos).degree (C.L.line y).1) :
    C.IsFlag y ∧ ∀ x ∈ (C.L.line y).1, ∀ x' ∈ (C.L.line y).1, x ⬝ᵥ q *ᵥ x' = 0 := by
  have flag := h.flag_of_pure y h0 (quadric.lines y h0 hy)
  refine ⟨flag, fun x hx x' hx' => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx.2
  obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.1 hx'.2
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, quadric.flag y flag, smul_zero, smul_zero]

end Calculus

/-! ## The algorithms of Proposition 22.19 and Proposition 22.6 -/

theorem rounds_cost_le (n τ x : ℝ≥0∞) : τ + n * (τ + 2 * (τ + x)) ≤ (1 + 3 * n) * (τ + x) := by
  calc _ ≤ (τ + x) + n * ((τ + x) + 2 * (τ + x)) := by gcongr <;> exact le_self_add
    _ = _ := by ring

variable [Enumeration ι] [∀ α, Enumeration (κ α)] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

theorem near_numRounds {Θ : ℚ} {R : ℕ} (h : 1 ≤ Θ * R) : Near (2 ^ numRounds Θ R) (Θ * R) := by
  simpa [numRounds, simNat] using simNat_spec (B := (Θ * R : ℚ)) (mod_cast h)

/-- `i₀` is monotone in `R` up to the factor 4 of Convention 17.6. -/
theorem numRounds_le {Θ : ℚ} {R R' : ℕ} (h : 1 ≤ Θ * R) (hΘ : 0 ≤ Θ) (le : R ≤ R') :
    numRounds Θ R ≤ numRounds Θ R' + 2 := by
  have mono : Θ * R ≤ Θ * R' := by gcongr
  logs [(near_numRounds h).le_four, (near_numRounds (h.trans mono)).le]

omit [Pow2Rule.Sound] in
theorem numSk_pos {Θ : ℚ} : 0 < numSk Θ := Nat.two_pow_pos _

namespace Calculus

variable (C : Calculus (EN k) ι ι' υ 𝒜 κ) [Enc ι] [Enumeration ι'] [Enc ι'] [∀ α, Enc (κ α)]

/-- `D` bounds the dimensions `N rk Σ` and `N rk Σ_α`, `α ∈ 𝒫_j`, of the sampling instances, and `Σ_α ≠ 0`. -/
@[expose] def DimLe (_ : Calculus (EN k) ι ι' υ 𝒜 κ) (D : ℕ) : Prop :=
  2 ^ k * Fintype.card ι ≤ D ∧ ∀ α, α ≠ ⊥ → 0 < Fintype.card (κ α) ∧ 2 ^ k * Fintype.card (κ α) ≤ D

variable {C} {a₀ Θ : ℚ} {cs : ∀ α, MForm (EN k) (κ α)} {D : ℕ} {p : SamplingAndCoins.Query → ℝ≥0∞} {τ x : ℝ≥0∞}
  (h : C.Valid) (hΘ : C.Large a₀ Θ)
include h hΘ

section LowRank

variable {lam : ℚ} {F Ψ K₀ : Matrix ι ι (EN k)} {ρ : 𝒜 → ℚ} (hx : C.LowIn Θ lam F Ψ K₀ cs ρ)
include hx

section
omit [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)]

section
omit [Pow2Rule] [Pow2Rule.Sound]

omit hΘ in
/-- A round of Step 1 keeps `SumInv`; the new summand has short functionals. -/
theorem LowIn.sumRound_sure {n i : ℕ} (hn : 0 < n) {s : Matrix ι ι (EN k) × Matrix ι ι (EN k)}
    (hs : C.SumInv n lam K₀ i s) :
    Sure ⊤ (C.sumRound n lam (C.K₁ lam K₀) i s) fun s' => C.SumInv n lam K₀ (i + 1) s' ∧
      ∃ f : Fin n → ι → EN k, (∀ j, C.Short (3 * lam) (f j)) ∧ s' = C.sumStep lam K₀ i s (meanSq f) :=
  have hb := hs.between h hx
  .step_bind <| (h.sketch_sure hn (by linarith [hx.lam_pos]) hb.1 hb.2).bind fun o ⟨⟨sketch, forms⟩, short⟩ => by
    rw [forms]
    exact .step ⟨hs.step h hx sketch, o.1, short, rfl⟩

omit hΘ in
/-- Step 1 of the proof of Proposition 22.19. -/
theorem LowIn.sum_sure {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Sure ⊤ (forEach (List.range m) (0, 0) (C.sumRound n lam (C.K₁ lam K₀))) (C.SumInv n lam K₀ m) :=
  .forRange _ hx.sumInv_zero fun _ _ _ hs => (hx.sumRound_sure h hn hs).mono fun _ => And.left

omit hΘ hx [Part3.Apps] [∀ α, DecidableEq (κ α)] in
/-- The randomized rounding on `Σ` for `ι_0`. -/
theorem Valid.rounding_sure (c ϱ ψ) :
    Sure ⊤ (C.L.rounding c C.lift₀ C.L'.T ϱ ψ) (C.L.Rounded C.lift₀ C.L'.T ϱ ψ) :=
  NLat.rounding_sure _ _ _ _ _ _ h.net.symm h.net.pos.isSymm

end

end

section
omit [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] [Enumeration ι'] [Enc ι']

omit hΘ hx in
private theorem Valid.orders_wp {B : Finset 𝒜} (hg : C.fil.Given cs ρ B C.nZ) (hp : ∀ q, p q ≤ x)
    (F : Matrix ι ι (EN k)) : (C.fil.orders C.L.T cs ρ B F).wp (gauss.fn p) τ 0 ≤ (1 + 3 * B.card) * (τ + x) :=
  (h.filtered.orders_wp C.L.over hg fun q _ => hp q).trans (rounds_cost_le ..)

omit [Enumeration ι] [Enc ι] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] in
theorem LowIn.given : C.fil.Given cs ρ C.highSet C.nZ := h.given hΘ hx.maj hx.le_ρ

omit h hΘ hx [Fintype υ] [DecidableEq ι'] [Fintype 𝒜] in
theorem DimLe.onInstance (hD : C.DimLe D) {B : Finset 𝒜} (hB : ∀ α ∈ B, α ≠ ⊥)
    (hm : ∀ α ∈ B, (C.fil.L α).IsMajorized (cs α)) (F : Matrix ι ι (EN k)) :
    Asks ⊤ (C.fil.orders C.L.T cs ρ B F) (OnInstance D) :=
  Filtered.orders_onInstance C.L.totPos.isSymm hm fun α hα => hD.2 α (hB α hα)

end

/-- Proof of Proposition 22.19: the output, for every sampling oracle. -/
theorem LowIn.lowRank_sure : Sure ⊤ (C.lowRank Θ lam F Ψ K₀ cs ρ) fun r => C.IsLowRank Θ lam F Ψ K₀ r.1 r.2 := by
  have one_le := hΘ.one_le
  have hR : (1 : ℚ) ≤ Fintype.card ι := by exact_mod_cast one_le_two.trans h.two_le_card
  refine .step_bind <| .step_bind <| (hx.sum_sure h numSk_pos _).bind fun s hs => .step_bind <| .step_bind <|
    (C.fil.orders_abides _ _ _ _ _ C.L.totPos.isSymm).sure.bind fun o ⟨χ, hχ, e⟩ => .step_bind (.step ?_)
  rw [e]
  exact hs.isLowRank h hΘ hx (near_numSk one_le) (near_numRounds (one_le_mul_of_one_le_of_one_le one_le hR)) hχ

omit hΘ [Pow2Rule.Sound] in
theorem LowIn.lowRank_asks (hD : C.DimLe D) : Asks ⊤ (C.lowRank Θ lam F Ψ K₀ cs ρ) (OnInstance D) := by
  have round (i s) : Asks ⊤ (C.sumRound (numSk Θ) lam (C.K₁ lam K₀) i s) (OnInstance D) :=
    .step_bind (.bind ((C.sketch_asks _ _ _).mono fun _ e => e ▸ trivial) fun _ _ => .step)
  refine .step_bind <| .step_bind <|
    .bind (Abides.forRange ⊤ trivial fun i _ s _ => ⟨fun _ _ => trivial, round i s⟩).asks fun _ _ => ?_
  exact .step_bind <| .step_bind <| .bind (hD.onInstance (fun _ => h.ne_bot) hx.maj _) fun _ _ => .step_bind .step

theorem LowIn.lowRank_wp (hp : ∀ q, p q ≤ x) : (C.lowRank Θ lam F Ψ K₀ cs ρ).wp (gauss.fn p) τ 0 ≤
    (2 + 3 * numRounds Θ (Fintype.card ι) + 3 * C.highSet.card) * (τ + x) := by
  have round (i s) (hs : C.SumInv (numSk Θ) lam K₀ i s) :
      (C.sumRound (numSk Θ) lam (C.K₁ lam K₀) i s).wp (gauss.fn p) τ 0 ≤ 2 * (τ + x) := by
    obtain ⟨lo, hi⟩ := hs.between h hx
    refine (h.sketch_wp hΘ (by linarith [hx.lam_pos]) lo hi (near_numSk hΘ.one_le).le p τ).trans ?_
    gcongr
    exact hp _
  have rounds := Spends.forRange (n := numRounds Θ (Fintype.card ι)) _ hx.sumInv_zero fun i _ s hs =>
    ((Spends.of_cost (round i s hs)).and (hx.sumRound_sure h numSk_pos hs)).imp fun _ inv => inv.2.1
  refine (wp_bind_le (r' := (1 + 3 * C.highSet.card) * (τ + x)) (gauss.good_top p)
    (rounds.cost.trans ((le_of_eq (by simp; ring)).trans (rounds_cost_le (numRounds Θ (Fintype.card ι)) τ x)))
    fun s _ => ?_).trans_eq (by ring)
  exact h.orders_wp (hx.given h hΘ) hp _

end LowRank

variable {c : MForm (EN k) ι} (hx : C.StepIn Θ c cs)
include hx

section
omit [Enumeration ι'] [Enc ι']

omit [Enumeration ι] [Enc ι] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] in
theorem StepIn.numbers : C.Numbers Θ c cs (lamRoot Θ c) (C.rho Θ cs) := by
  have Θ_pos := one_pos.trans_le hΘ.one_le
  have s_pos := hx.majL.s_pos
  refine ⟨by exact_mod_cast near_nearSqrt (q := Θ * expOmega Θ c) (by unfold expOmega; positivity), fun α hα => ?_⟩
  have sα_pos := (hx.maj α hα).s_pos
  rw [show √Θ * C.eps α * √(cs α).s = √(Θ * C.eps α ^ 2 * (cs α).s : ℚ) by logs [h.eps_pos α]]
  exact near_nearSqrt (by positivity)

omit [Enumeration ι] [Enc ι] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] in
theorem StepIn.given : C.fil.Given cs (C.rho Θ cs) C.lowSet C.nZ :=
  h.given hΘ (fun α hα => hx.maj α (Finset.mem_filter.1 hα).2.1) fun α hα =>
    ((hx.numbers h hΘ).rho α (Finset.mem_filter.1 hα).2.1).le

private theorem StepIn.orders_sure {χ : ι → EN k} (hχ : C.L.Rounded C.lift₀ C.L'.T (Θ ^ 12 * lamRoot Θ c / 4)
    (((Θ ^ 12 * lamRoot Θ c : ℚ) : EN k) • C.psi₀) χ) {Q} (hQ : Q = C.Q (psi Θ (lamRoot Θ c) χ)) :
    let lam : EN k := (lamRoot Θ c ^ 2 : ℚ)
    Sure ⊤ (C.fil.orders C.L.T cs (C.rho Θ cs) C.lowSet (lam • (Q - sqf (psi Θ (lamRoot Θ c) χ)))) fun o =>
      C.LowIn Θ (lamRoot Θ c ^ 2) o.1 (chiSq Θ χ) (lam • Q + o.2) cs (C.rho Θ cs) ∧ ∀ q G,
        C.IsLowRank Θ (lamRoot Θ c ^ 2) o.1 (chiSq Θ χ) (lam • Q + o.2) q G → C.IsQuadric Θ (lamRoot Θ c) q χ G :=
  hQ ▸ (C.fil.orders_abides _ _ _ _ _ C.L.totPos.isSymm).sure.mono fun _ ⟨_, hζ, forms⟩ => forms ▸
    ⟨hx.lowIn h hΘ (hx.numbers h hΘ) hχ hζ, fun _ _ => hx.isQuadric h hΘ (hx.numbers h hΘ) hχ hζ⟩

end

variable [Enumeration 𝒜] [Enc 𝒜]

/-- Proof of Proposition 22.6: the output, for every sampling oracle. -/
theorem StepIn.quadric_sure :
    Sure ⊤ (C.quadric Θ (lamRoot Θ c) c cs) fun o => C.IsQuadric Θ (lamRoot Θ c) o.1 o.2.1 o.2.2 :=
  .step_bind <| (h.rounding_sure _ _ _).bind fun _ hχ =>
    .step_bind <| .step_bind <| .step_bind <| (hx.orders_sure h hΘ hχ (h.Q_eq _)).bind fun _ ho =>
      .step_bind <| (ho.1.lowRank_sure h hΘ).bind fun _ hr => .pure (ho.2 _ _ hr)

theorem StepIn.quadric_asks (hD : C.DimLe D) : Asks ⊤ (C.quadric Θ (lamRoot Θ c) c cs) (OnInstance D) := by
  refine .step_bind <|
    .bind (NLat.rounding_onInstance _ hx.majL (two_pos.trans_le h.two_le_card) hD.1) fun χ oχ => ?_
  refine .step_bind <| .step_bind <| .step_bind <|
    .bind (hD.onInstance (fun _ hα => (Finset.mem_filter.1 hα).2.1) (hx.given h hΘ).maj _) fun o oo => ?_
  exact .step_bind <|
    .bind ((hx.orders_sure h hΘ (h.rounding_sure _ _ _ χ oχ) (h.Q_eq _) o oo).1.lowRank_asks h hD) fun _ _ => .pure

theorem StepIn.quadric_wp (hp : ∀ q, p q ≤ x) : (C.quadric Θ (lamRoot Θ c) c cs).wp (gauss.fn p) τ 0 ≤
    (5 + 3 * numRounds Θ (Fintype.card ι) + 3 * Fintype.card 𝒜) * (τ + x) := by
  have card_le : (C.highSet.card + C.lowSet.card : ℝ≥0∞) ≤ Fintype.card 𝒜 := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (by simp [highSet, lowSet, Finset.disjoint_left]; omega)]
    exact_mod_cast Finset.card_le_univ _
  have rounding (χ₀) :
      (C.L.rounding c C.lift₀ C.L'.T (Θ ^ 12 * lamRoot Θ c / 4) χ₀).wp (gauss.fn p) τ 0 ≤ 2 * (τ + x) :=
    (NLat.rounding_wp _ hx.majL h.net (hx.theta0_le hΘ (hx.numbers h hΘ)) p τ).trans (by gcongr; exact hp _)
  refine (wp_bind_le (gauss.good_top p) (rounding _) fun χ oχ =>
    wp_bind_le (gauss.good_top p) (h.orders_wp (hx.given h hΘ) hp _) fun o oo =>
    (hx.orders_sure h hΘ (h.rounding_sure _ _ _ χ oχ) (h.Q_eq _) o oo).1.lowRank_wp h hΘ hp).trans ?_
  calc _ = (5 + 3 * numRounds Θ (Fintype.card ι) + 3 * (C.highSet.card + C.lowSet.card)) * (τ + x) := by ring
    _ ≤ _ := by gcongr

end Calculus

end QL.Descent
