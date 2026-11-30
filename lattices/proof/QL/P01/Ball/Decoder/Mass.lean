/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ball.Decoder.Shells
import QL.Gauss.Form.Tail
import QL.Num.Special.Exp
import QL.Num.Interval.Tactic
import QL.LinAlg.Matrix.Inverse

/-! # Bounds for Gaussian masses (Lemma 28.2)

The columns of `P` are a basis of `L`; `ρ_{1/(2s)}(z)/ρ_{1/(2s)}(L)` is the distribution `formLaw ((2 s)² Pᵀ H P) 0`,
and `ρ_{1/s}(Λ ∖ 0)` is `formMass (s² H) 0 - 1`. -/

public section

namespace QL.Ball

open Real Matrix QL.Sampler

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `(Tr A)^(1/2) + (2 x ‖A‖)^(1/2) ≤ ϱ (8π)^(1/2) s`. (Width for radius `ϱ`) is the case `x = 14 log(2/ε)`. -/
@[expose] def WidthFor (G H : Matrix ι ι ℝ) (ϱ s x : ℝ) : Prop :=
  √(H⁻¹ * G).trace + √(2 * x * topEigen G H) ≤ ϱ * √(8 * π) * s

/-- The hypothesis of Lemma 28.2 is `Width` for the width `2 ϱ s`. -/
theorem widthFor_iff {G H : Matrix ι ι ℝ} {ϱ s x : ℝ} (hG : G.PosDef) (hH : H.PosDef) (hx : 0 ≤ x) :
    WidthFor G H ϱ s x ↔ Width G H (2 * ϱ * s) x := by
  rw [width_iff hG hH hx, WidthFor, show 8 * π = 2 ^ 2 * (2 * π) by ring, sqrt_mul (by positivity) (2 * π),
    sqrt_sq two_pos.le]
  ring_nf

variable {G : Matrix ι ι ℤ} {H P : Matrix ι ι ℝ} {ϱ s x : ℝ}

/-- Proof of 28.2, first paragraph: `⟨·,·⟩` may be replaced by `s² ⟨·,·⟩`. -/
private theorem WidthFor.scale {G : Matrix ι ι ℝ} (h : WidthFor G H ϱ s x) (hG : G.PosDef) (hH : H.PosDef) (hs : 0 < s)
    (hx : 0 ≤ x) : WidthFor G (s ^ 2 • H) ϱ 1 x :=
  (widthFor_iff hG (hH.smul (pow_pos hs 2)) hx).2 (((widthFor_iff hG hH hx).1 h).scale' hH hs)

/-- Proof of 28.2, Step 2: `s'²/(2π) ((Tr A)^(1/2) + (2 x ‖A‖)^(1/2))² ≤ 4 ϱ² s'²`, by the hypothesis. -/
private theorem WidthFor.threshold {G : Matrix ι ι ℝ} (h : WidthFor G H ϱ 1 x) (s' : ℝ) :
    s' ^ 2 / (2 * π) * (√(H⁻¹ * G).trace + √(2 * x * topEigen G H)) ^ 2 ≤ 4 * ϱ ^ 2 * s' ^ 2 := by
  have := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_one, mul_pow, sq_sqrt (by positivity)] at this
  exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp; ring)

/-- Proof of 28.2, Step 2: Lemma A.2 (b) for the operator `A`, the center `0` and a width `s'`. -/
private theorem WidthFor.tail (h : WidthFor (realM G) H ϱ 1 x) (hG : Matrix.PosDef G) (hH : H.PosDef) (h₀ : 1 / 2 ≤ ϱ)
    (hx : 18 ≤ x) (hP : P.det ≠ 0) {s' : ℝ} (hs : 0 < s') :
    (formLaw ((s' ^ 2)⁻¹ • (Pᵀ * H * P)) 0).prob
      {k | 4 * ϱ ^ 2 * s' ^ 2 ≤ quad (realM G) (P *ᵥ fun i => (k i : ℝ))} ≤ exp (-x) := by
  have hp := posDef_realM hG
  have hA := posSemidef_topEigen_smul_sub hp hH
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · rw [Set.eq_empty_of_forall_notMem (s := {k | _}) fun k hk => ?_, PMF.pr_empty]
    · positivity
    · refine absurd (show _ ≤ _ from hk) (not_le.2 ?_)
      simp only [quad_apply, dotProduct, Fintype.sum_empty]
      positivity
  have norm_pos : 0 < topEigen (realM G) H := by
    have diagonal := hA.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at diagonal
    exact pos_of_mul_pos_left ((hp.diag_pos (i := i)).trans_le (sub_nonneg.1 diagonal)) (hH.diag_pos (i := i)).le
  have hS := (hH.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hP)).smul (inv_pos.2 (pow_pos hs 2))
  have trace_eq : (((s' ^ 2)⁻¹ • (Pᴴ * H * P))⁻¹ * (Pᵀ * realM G * P)).trace = s' ^ 2 * (H⁻¹ * realM G).trace := by
    rw [Matrix.inv_smul_of_ne (by positivity), inv_inv, smul_mul, trace_smul, smul_eq_mul,
      conjTranspose_eq_transpose_of_trivial, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, trace_mul_comm,
      ← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hP.isUnit, ← Matrix.mul_assoc,
      nonsing_inv_mul_cancel_right Pᵀ _ (by simpa using hP)]
  have norm_le : ((s' ^ 2 * topEigen (realM G) H) • (s' ^ 2)⁻¹ • (Pᴴ * H * P) - Pᵀ * realM G * P).PosSemidef := by
    rw [smul_smul, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul]
    convert hA.conjTranspose_mul_mul_same P using 1
    simp [Matrix.mul_sub, Matrix.sub_mul]
  have tail := formLaw_quad_tail (B := Pᵀ * realM G * P) (x := x) hS (hp.posSemidef.conjTranspose_mul_mul_same P)
    trace_eq.le (by positivity) norm_le (by linarith) 0
  rw [div_self (formMass_pos hS 0).ne', one_mul, mul_left_comm, sqrt_mul (sq_nonneg _), sqrt_mul (sq_nonneg _),
    sqrt_sq hs.le, ← mul_add, mul_pow, mul_div_right_comm] at tail
  refine (PMF.pr_mono _ fun k hk => ?_).trans tail
  simpa only [Set.mem_ofPred_eq, quad_conj, Pi.zero_apply, sub_zero] using (h.threshold s').trans hk

/-- Lemma 28.2 (b): the case `s' = 1/2`. -/
theorem WidthFor.ball (h : WidthFor (realM G) H ϱ s x) (hG : Matrix.PosDef G) (hH : H.PosDef) (hs : 0 < s)
    (h₀ : 1 / 2 ≤ ϱ)
    (hx : 18 ≤ x) (hP : P.det ≠ 0) :
    (formLaw ((2 * s) ^ 2 • (Pᵀ * H * P)) 0).prob {k | ϱ ^ 2 ≤ quad (realM G) (P *ᵥ fun i => (k i : ℝ))} ≤
      exp (-x) := by
  have := (h.scale (posDef_realM hG) hH hs (by linarith)).tail hG (hH.smul (pow_pos hs 2)) h₀ hx hP one_half_pos
  rwa [Matrix.mul_smul, smul_mul, smul_smul, show ((1 / 2 : ℝ) ^ 2)⁻¹ * s ^ 2 = (2 * s) ^ 2 by ring,
    show 4 * ϱ ^ 2 * (1 / 2) ^ 2 = ϱ ^ 2 by ring] at this

/-- Proof of 28.2, Step 4: `π/t ≥ x/4 + 3v/2` for `τ = Tr A`, `t = ‖A‖`, `v = (τ/t)^(1/2)`. -/
private theorem le_pi_div {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 < t) (hx : 18 ≤ x) (h : √τ + √(2 * x * t) ≤ √(8 * π)) :
    x / 4 + 3 / 2 * √(τ / t) ≤ π / t := by
  have divided : √(τ / t) + √(2 * x) ≤ √(8 * π / t) := by
    rw [sqrt_div hτ, sqrt_div (by positivity), le_div_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity),
      ← sqrt_mul (by linarith)]
    exact h
  have six_le : 6 ≤ √(2 * x) := le_sqrt_of_sq_le (by linarith)
  have squared : 2 * x + 2 * 6 * √(τ / t) ≤ 8 * (π / t) :=
    calc 2 * x + 2 * 6 * √(τ / t) ≤ 2 * x + 2 * √(2 * x) * √(τ / t) := by gcongr
      _ ≤ (√(τ / t) + √(2 * x)) ^ 2 := by
          rw [add_sq, sq_sqrt (by linarith : 0 ≤ 2 * x)]
          linarith [sq_nonneg √(τ / t)]
      _ ≤ √(8 * π / t) ^ 2 := by gcongr
      _ = 8 * (π / t) := by rw [sq_sqrt (by positivity), mul_div_assoc]
  linarith

/-- Proof of 28.2, Step 4: `u ↦ u^h e^(-πu)` is decreasing for `u ≥ h/π`. -/
private theorem antitoneOn_pow_mul_exp {n : ℕ} (hn : 0 < n) :
    AntitoneOn (fun u : ℝ => u ^ n * exp (-π * u)) (Set.Ici (n / π)) := by
  intro u (hu : _ ≤ u) w _ huw
  have u_pos : 0 < u := lt_of_lt_of_le (by positivity) hu
  have rate : n / u ≤ π := by rwa [div_le_comm₀ u_pos pi_pos]
  have ratio : w / u ≤ exp ((w - u) / u) := by
    simpa [sub_div, u_pos.ne'] using add_one_le_exp ((w - u) / u)
  calc w ^ n * exp (-π * w) = u ^ n * ((w / u) ^ n * exp (-π * w)) := by rw [div_pow]; field_simp
    _ ≤ u ^ n * (exp ((w - u) / u) ^ n * exp (-π * w)) := by gcongr; exact div_nonneg (by linarith) u_pos.le
    _ = u ^ n * exp (n / u * (w - u) + -π * w) := by rw [← exp_nat_mul, ← exp_add]; ring_nf
    _ ≤ u ^ n * exp (π * (w - u) + -π * w) := by gcongr
    _ = u ^ n * exp (-π * u) := by ring_nf

/-- Proof of 28.2, Step 4: `v^(2h) e^(-3jv/2) ≤ (4h/(3je))^(2h)`. -/
private theorem pow_mul_exp_le {v : ℝ} (hv : 0 ≤ v) {j n : ℕ} (hj : 0 < j) (hn : 0 < n) :
    v ^ (2 * n) * exp (-(3 * j * v / 2)) ≤ (4 * n / (3 * j * exp 1)) ^ (2 * n) := by
  convert pow_mul_exp_neg_le (a := 3 * j / 2) hv (by positivity) (n := 2 * n) (by omega) using 2
  · ring_nf
  · push_cast
    field_simp
    norm_num

/-- `S_j`, the sum of `ρ₁(y)` over all `y ∈ Λ` with `b(y, y) = j`. -/
private noncomputable def shellMass (G : Matrix ι ι ℤ) (H : Matrix ι ι ℝ) (j : ℕ) : ℝ :=
  gaussianSum fun y : shell G j => quad H fun i => (y.1 i : ℝ)

/-- Proof of 28.2, Step 4: `S_j ≤ 2 j^h (4h/(3je))^(2h) e^(-jx/4)` with `h = 2j - 1`. -/
private theorem shellMass_le (h : WidthFor (realM G) H 1 1 x) (hG : Matrix.PosDef G) (hH : H.PosDef) (hx : 18 ≤ x)
    {j n : ℕ}
    (hj : 1 ≤ j) (hn : n = 2 * j - 1) :
    shellMass G H j ≤ 2 * j ^ n * (4 * n / (3 * j * exp 1)) ^ (2 * n) * exp (-(j * x / 4)) := by
  rw [shellMass, gaussianSum]
  rcases isEmpty_or_nonempty (shell G j) with _ | ⟨⟨y₀⟩⟩
  · rw [tsum_empty]; positivity
  have hp := posDef_realM hG
  have hτ := Matrix.trace_inv_mul_nonneg hH hp.posSemidef
  have shells := hn ▸ tsum_shell_le hG hH hj
  have hj0 : (0 : ℝ) < j := Nat.cast_pos.2 hj
  have hn0 : 0 < n := by omega
  have ht : 0 < topEigen (realM G) H :=
    pos_of_mul_pos_left (hj0.trans_le (le_topEigen_mul hG hH y₀.2)) (Matrix.PosSemidef.quad_nonneg hH.posSemidef _)
  have norm_le_trace := topEigen_le_trace hp hH
  have norm_ge (y : shell G j) := (div_le_iff₀' ht).2 (le_topEigen_mul hG hH y.2)
  have pi_div_ge := le_pi_div hτ ht hx (by simpa only [WidthFor, one_mul, mul_one] using h)
  set τ := (H⁻¹ * realM G).trace
  set t := topEigen (realM G) H
  set v := √(τ / t) with hv
  have one_le_v : 1 ≤ v := one_le_sqrt.2 ((one_le_div ht).2 norm_le_trace)
  have two_le : 2 ≤ π / t := by linarith
  have decreasing : n / π ≤ j / t :=
    calc (n : ℝ) / π ≤ 2 * j / π := by gcongr; exact_mod_cast (by omega : n ≤ 2 * j)
      _ ≤ π / t * j / π := by gcongr
      _ = j / t := by field_simp
  have term_le (y : shell G j) : exp (-π * quad H fun i => (y.1 i : ℝ)) ≤
      (quad H fun i => (y.1 i : ℝ))⁻¹ ^ n * ((j / t) ^ n * exp (-(j * π / t))) := by
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) (norm_ge y)) _),
      show -(j * π / t) = -π * (j / t) by ring]
    exact antitoneOn_pow_mul_exp hn0 decreasing (decreasing.trans (norm_ge y)) (norm_ge y)
  have : Finite (shell G j) := (finite_shell hG j).to_subtype
  calc _ ≤ ∑' y : shell G j, (quad H fun i => (y.1 i : ℝ))⁻¹ ^ n * ((j / t) ^ n * exp (-(j * π / t))) :=
        Summable.tsum_le_tsum term_le .of_finite .of_finite
    _ ≤ 2 * τ ^ n * ((j / t) ^ n * exp (-(j * π / t))) := by
        rw [tsum_mul_right]
        gcongr
    _ = 2 * j ^ n * (v ^ (2 * n) * exp (-(j * π / t))) := by
        rw [pow_mul, hv, sq_sqrt (by positivity), div_pow, div_pow]
        ring
    _ ≤ 2 * j ^ n * (v ^ (2 * n) * exp (-(3 * j * v / 2)) * exp (-(j * x / 4))) := by
        rw [mul_assoc (v ^ _), ← exp_add]
        gcongr
        rw [mul_div_assoc]
        nlinarith [mul_le_mul_of_nonneg_left pi_div_ge hj0.le]
    _ ≤ _ := by
        rw [mul_assoc (2 * _)]
        gcongr
        exact pow_mul_exp_le (zero_le_one.trans one_le_v) hj hn0

/-- Proof of 28.2, Step 5: the coefficients are less than `0.49`, `2.6` and `65`. -/
private theorem coeff_lt : 2 * 1 ^ 1 * (4 * 1 / (3 * 1 * exp 1)) ^ (2 * 1) < 0.49 ∧
    2 * 2 ^ 3 * (4 * 3 / (3 * 2 * exp 1)) ^ (2 * 3) < 2.6 ∧ 2 * 3 ^ 5 * (4 * 5 / (3 * 3 * exp 1)) ^ (2 * 5) < 65 := by
  interval

/-- Proof of 28.2, Step 5: `e^(-4.5) < 0.0112`. -/
private theorem exp_neg_lt : exp (-4.5) < 0.0112 := by interval

/-- Proof of 28.2, Step 5: `e^(-x/4) ≤ e^(-4.5) < 0.0112`. -/
private theorem exp_quarter_lt (hx : 18 ≤ x) : exp (-x / 4) < 0.0112 :=
  (exp_le_exp.2 (by linarith)).trans_lt exp_neg_lt

/-- Proof of 28.2, Step 5: `S₁ + S₂ + S₃ ≤ 0.53 e^(-x/4)`. -/
private theorem sum_shellMass_le (h : WidthFor (realM G) H 1 1 x) (hG : Matrix.PosDef G) (hH : H.PosDef) (hx : 18 ≤ x) :
    shellMass G H 1 + shellMass G H 2 + shellMass G H 3 ≤ 0.53 * exp (-x / 4) := by
  have first := shellMass_le h hG hH hx (j := 1) (n := 1) le_rfl rfl
  have second := shellMass_le h hG hH hx (j := 2) (n := 3) one_le_two rfl
  have third := shellMass_le h hG hH hx (j := 3) (n := 5) (by norm_num) rfl
  have power (j : ℕ) : exp (-(j * x / 4)) = exp (-x / 4) ^ j := by rw [← exp_nat_mul]; ring_nf
  rw [power] at first second third
  push_cast at first second third
  have small := (exp_quarter_lt hx).le
  have pos := exp_pos (-x / 4)
  obtain ⟨coeff_one, coeff_two, coeff_three⟩ := coeff_lt
  generalize exp (-x / 4) = E at *
  calc _ ≤ 0.49 * E ^ 1 + 2.6 * E ^ 2 + 65 * E ^ 3 := by
        gcongr
        exacts [first.trans (by gcongr), second.trans (by gcongr), third.trans (by gcongr)]
    _ = (0.49 + 2.6 * E + 65 * E ^ 2) * E := by ring
    _ ≤ (0.49 + 2.6 * 0.0112 + 65 * 0.0112 ^ 2) * E := by gcongr
    _ ≤ 0.53 * E := by gcongr; norm_num

/-- Proof of 28.2, Step 3: `δ ≤ S₁ + S₂ + S₃ + e^(-x) (1 + δ)` for `δ = ρ₁(Λ ∖ 0)`. -/
private theorem mass_le (h : WidthFor (realM G) H 1 1 x) (hG : Matrix.PosDef G) (hH : H.PosDef) (hx : 18 ≤ x) :
    formMass H 0 - 1 ≤ shellMass G H 1 + shellMass G H 2 + shellMass G H 3 + exp (-x) * formMass H 0 := by
  have mass_pos := formMass_pos hH 0
  have tail := h.tail hG hH (by norm_num) hx (P := 1) (by simp) one_pos
  rw [transpose_one, Matrix.one_mul, Matrix.mul_one, one_pow, inv_one, one_smul, mul_one, mul_one] at tail
  have shell_share j : (formLaw H 0).prob (shell G j) = shellMass G H j / formMass H 0 := by
    rw [formLaw, pr_gaussianLaw (gaussSummable_form hH 0), ← formMass, shellMass]
    simp
  have zero_share : (formLaw H 0).prob {0}ᶜ = (formMass H 0 - 1) / formMass H 0 := by
    have norm_zero : (quad H fun i => ((0 : ι → ℤ) i : ℝ) - (0 : ι → ℝ) i) = 0 := by simp [quad_apply, dotProduct]
    rw [PMF.pr_compl, PMF.pr_singleton, formLaw_real hH, one_sub_div mass_pos.ne', norm_zero, mul_zero, exp_zero]
  have cover : ({0}ᶜ : Set (ι → ℤ)) ⊆ {k | 4 ≤ quad (realM G) (1 *ᵥ fun i => (k i : ℝ))} ∪
      (shell G 1 ∪ (shell G 2 ∪ shell G 3)) := fun y hy => by
    have pos := hG.quad_pos (x := y) hy
    have cast : (quad (realM G) fun i => (y i : ℝ)) = (quad G y : ℤ) := quad_map (Int.castRingHom ℝ) G y
    simp only [Set.mem_union, Set.mem_ofPred_eq, shell, one_mulVec, cast]
    exact or_iff_not_imp_right.2 fun other => mod_cast (by omega : 4 ≤ quad G y)
  have shares : (formMass H 0 - 1) / formMass H 0 ≤
      exp (-x) + (shellMass G H 1 + shellMass G H 2 + shellMass G H 3) / formMass H 0 :=
    calc _ = (formLaw H 0).prob {0}ᶜ := zero_share.symm
      _ ≤ exp (-x) + ((formLaw H 0).prob (shell G 1) +
            ((formLaw H 0).prob (shell G 2) + (formLaw H 0).prob (shell G 3))) := by
          grw [(formLaw H 0).pr_mono cover, PMF.pr_union_le, PMF.pr_union_le, PMF.pr_union_le, tail]
      _ = _ := by rw [shell_share, shell_share, shell_share]; ring
  rw [div_le_iff₀ mass_pos, add_mul, div_mul_cancel₀ _ mass_pos.ne'] at shares
  linarith

/-- Lemma 28.2 (a). -/
theorem WidthFor.mass (h : WidthFor (realM G) H ϱ s x) (hG : Matrix.PosDef G) (hH : H.PosDef) (hs : 0 < s) (h₁ : ϱ ≤ 1)
    (hx : 18 ≤ x) : formMass (s ^ 2 • H) 0 - 1 ≤ exp (-x / 4) := by
  have radius_one : WidthFor (realM G) H 1 s x := h.trans (by gcongr)
  have width_one := radius_one.scale (posDef_realM hG) hH hs (by linarith)
  have hS := hH.smul (pow_pos hs 2)
  have step_three := mass_le width_one hG hS hx
  have shells := sum_shellMass_le width_one hG hS hx
  have small := (exp_quarter_lt hx).le
  have pos := exp_pos (-x / 4)
  have tail_le : exp (-x) ≤ 0.0112 ^ 3 * exp (-x / 4) :=
    calc exp (-x) = exp (-x / 4) ^ 3 * exp (-x / 4) := by rw [← pow_succ, ← exp_nat_mul]; ring_nf
      _ ≤ _ := by gcongr
  have denominator_pos : 0 < 1 - exp (-x) := by linarith
  calc _ ≤ (0.53 * exp (-x / 4) + exp (-x)) / (1 - exp (-x)) := by rw [le_div_iff₀ denominator_pos]; linarith
    _ ≤ _ := by rw [div_le_iff₀ denominator_pos]; nlinarith

/-- The union bound for countably many events. -/
private theorem pr_le_tsum_of_cover {α β : Type*} [Countable β] (μ : PMF α) {A : Set α} {E : β → Set α}
    (hA : ∀ a ∈ A, ∃ b, a ∈ E b) {f : β → ℝ} (hf : Summable f) (h : ∀ b, μ.prob (E b) ≤ f b) :
    μ.prob A ≤ ∑' b, f b := by
  have h0 (b) : 0 ≤ f b := (μ.pr_nonneg _).trans (h b)
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg h0) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg h0 hf]
  refine (MeasureTheory.measure_mono (t := ⋃ b, E b) fun a ha => Set.mem_iUnion.2 (hA a ha)).trans
    ((MeasureTheory.measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b => ?_))
  exact (ENNReal.le_ofReal_iff_toReal_le (μ.toOuterMeasure_ne_top _) (h0 b)).2 (h b)

omit [DecidableEq ι] in
/-- Proof of 28.2, Step 1: `‖z‖² + ‖z - y‖² = 2 ‖z - y/2‖² + ‖y‖²/2`. -/
private theorem quad_add_quad_sub (z y : ι → ℝ) :
    quad H z + quad H (z - y) = 2 * quad H (z - (2⁻¹ : ℝ) • y) + quad H y / 2 := by
  have parallelogram := quad_add_add_quad_sub H (z - (2⁻¹ : ℝ) • y) ((2⁻¹ : ℝ) • y)
  rw [sub_add_cancel, sub_sub, ← add_smul, show (2⁻¹ + 2⁻¹ : ℝ) = 1 by norm_num, one_smul, quad_smul_vec]
    at parallelogram
  linarith

omit [DecidableEq ι] in
/-- Proof of 28.2, Step 1, the display, for the exponents: `4 ‖z‖² ≥ 2 ‖z‖² + 2 ‖z - y‖² = ‖y‖² + 4 ‖z - y/2‖²`. -/
private theorem quad_add_le_of_nearer {z y : ι → ℝ} (nearer : quad H (z - y) ≤ quad H z) :
    quad H y + 4 * quad H (z - (2⁻¹ : ℝ) • y) ≤ 4 * quad H z :=
  calc _ = 2 * quad H z + 2 * quad H (z - y) := by linarith [quad_add_quad_sub (H := H) z y]
    _ ≤ _ := by linarith

/-- Lemma 28.2 (c); it does not use the hypothesis on the width. -/
theorem pr_nearer_le (hH : H.PosDef) (hs : 0 < s) (hP : P.det ≠ 0) :
    (formLaw ((2 * s) ^ 2 • (Pᵀ * H * P)) 0).prob {k | ∃ y : ι → ℤ, y ≠ 0 ∧
      quad H ((P *ᵥ fun i => (k i : ℝ)) - fun i => (y i : ℝ)) ≤ quad H (P *ᵥ fun i => (k i : ℝ))} ≤
        formMass (s ^ 2 • H) 0 - 1 := by
  have hT : ((2 * s) ^ 2 • (Pᵀ * H * P)).PosDef :=
    (hH.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero hP)).smul (by positivity)
  have hS := hH.smul (pow_pos hs 2)
  rw [formMass_zero_sub_one hS]
  refine pr_le_tsum_of_cover _ (E := fun y : {y : ι → ℤ // y ≠ 0} => {k |
    quad H ((P *ᵥ fun i => (k i : ℝ)) - fun i => (y.1 i : ℝ)) ≤ quad H (P *ᵥ fun i => (k i : ℝ))})
    (fun k hk => hk.elim fun y hy => ⟨⟨y, hy.1⟩, hy.2⟩) ((gaussSummable_form_zero hS).subtype _) fun y => ?_
  let half : ι → ℝ := (2⁻¹ : ℝ) • fun i => (y.1 i : ℝ)
  have shifted_le : formMass ((2 * s) ^ 2 • (Pᵀ * H * P)) (P⁻¹ *ᵥ half) ≤ formMass ((2 * s) ^ 2 • (Pᵀ * H * P)) 0 :=
    formMass_le_zero hT _
  refine (pr_gaussianLaw_le (gaussSummable_form hT 0) (gaussSummable_form hT (P⁻¹ *ᵥ half))
    (t := quad (s ^ 2 • H) fun i => (y.1 i : ℝ)) fun k hk => ?_).trans ?_
  · simp only [map_smul, Pi.smul_apply, smul_eq_mul, quad_conj, Pi.zero_apply, sub_zero]
    rw [show (fun i => (k i : ℝ) - (P⁻¹ *ᵥ half) i) = (fun i => (k i : ℝ)) - P⁻¹ *ᵥ half from rfl, mulVec_sub,
      mulVec_inv_cancel P hP.isUnit]
    have scaled := mul_le_mul_of_nonneg_left (quad_add_le_of_nearer hk) (sq_nonneg s)
    unfold half
    linarith
  · rw [mul_div_assoc]
    exact mul_le_of_le_one_right (exp_pos _).le (div_le_one_of_le₀ shifted_le (formMass_pos hT 0).le)

end QL.Ball
