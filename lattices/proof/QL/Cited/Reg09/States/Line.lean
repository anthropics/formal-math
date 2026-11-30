/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.Reg09Circuit
public import QL.Quantum.Built.Prepare.Grover
public import QL.Algo.Draw.Gaussian.Cdf
public import QL.Prob.Laws.Given
import QL.Quantum.Stages.Rules.Forms
public import QL.Prob.Distance.Proportional
public import QL.Ket.Distance.Gap
import QL.Gauss.Int.Law

/-! # Reg09, proof of Lemma 3.12: the one-dimensional Gaussian state (14)

The width is `r = √w`. The sums that the method of Grover and Rudolph asks for are replaced by differences of the normal
distribution function. -/

public section

open Crypto Crypto.Quantum Matrix Real

theorem PMF.real_map_of_notMem {α β : Type} (μ : PMF α) {f : α → β} {b : β} (h : b ∉ Set.range f) :
    (μ.map f).real b = 0 := (μ.real_map f b).trans (PMF.pr_eq_zero fun a _ e => h ⟨a, e⟩)

namespace QL.Ket

variable {A B Z : Type} [Fintype A]

theorem funMatrix_mulVec_root [DecidableEq B] {f : A → B} (hf : f.Injective) (μ : PMF A) :
    funMatrix f *ᵥ squareRootState μ = squareRootState (μ.map f) := funext fun b => by
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [funMatrix_mulVec_apply hf, squareRootState, squareRootState, PMF.real_map_of_injective _ hf]
  · rw [funMatrix_mulVec_of_ne fun a e => hb ⟨a, e.symm⟩, squareRootState, μ.real_map_of_notMem hb]
    simp

theorem tensorOfFamily_root [DecidableEq A] (μ : A → PMF B) :
    tensorOfFamily (fun a => squareRootState (μ a)) = squareRootState (PMF.pi μ) :=
  funext fun x => by
  rw [tensorOfFamily_apply, squareRootState, PMF.real_pi, sqrt_prod _ fun _ _ => PMF.real_nonneg ..]
  simp [squareRootState]

omit [Fintype A] in
theorem tensorOfTwo_root (μ : PMF A) (ν : PMF B) :
    tensorOfTwo (squareRootState μ) (squareRootState ν) = squareRootState (μ.bind fun a => ν.map (a, ·)) :=
  funext fun _ => by
    rw [tensorOfTwo_apply, squareRootState, squareRootState, squareRootState, PMF.real_bind_map_prod,
      sqrt_mul (PMF.real_nonneg ..), Complex.ofReal_mul]

theorem isometry_replicateCol {ψ : A → ℂ} (h : nsq ψ = 1) : (replicateCol Unit ψ)ᴴ * replicateCol Unit ψ = 1 := by
  ext
  simpa [mul_apply, ← braket_self, braket, dotProduct] using congrArg Complex.ofReal h

theorem replicateCol_mulVec_ket (ψ : B → ℂ) : replicateCol Unit ψ *ᵥ ket () = ψ := funext fun _ => by simp [mulVec]

/-- From the distance of weights to that of states, one of them with infinitely many coordinates. -/
theorem gap_root_le [DecidableEq A] {enc : A → Z} (he : enc.Injective) (μ : PMF A) (ν : PMF Z) :
    gap id enc (squareRootState μ) (squareRootState ν) ≤ √(2 * (μ.map enc).totalVariation ν) := by
  have held : squareRootState μ = funMatrix id *ᵥ (squareRootState (μ.map enc) ∘ enc) := funext fun a => by
    simp [show funMatrix (id : A → A) = 1 from funMatrix_id, squareRootState, PMF.real_map_of_injective _ he]
  refine (gap_le_of_support Function.injective_id he (hasSum_norm_root_sq ν).summable
    (Φ' := squareRootState (μ.map enc))
    fun z hz => ?_).trans ?_
  · simp [squareRootState, μ.real_map_of_notMem hz]
  · simpa [← held, knorm, nsq] using sqrt_tsum_root_sub_le ..

end QL.Ket

namespace QL.Reg09

open Ket Draw

variable (n β q : ℕ) (w : ℚ)

/-- The normal distribution function at `x/⌊r⌋`, which is near `r⁻¹ ∑_(y < x) e^(-π (y/r)²)`. -/
@[expose] noncomputable def lineCdf (x : ℤ) : ℚ := app (cdf (x / ⌊w⌋₊.sqrt : ℚ)) (5 * n + 2 * β + 1)

/-- The same, up to a constant, for the sum over the first `t` integers `y` with `|y| ≤ √n r`. -/
@[expose] noncomputable def lineSum (t : ℕ) : ℚ := lineCdf n β w ((min t (2 * reach n w + 1) : ℕ) - reach n w)

/-- The state that the circuit for (14) prepares; the rotations have errors of at most `16/2^q`. -/
@[expose] noncomputable def line : Bits (lineBits n β) × Spare → ℂ :=
  (bisection q (lineBits n β) (lineSum n β w)).op *ᵥ ket 0

/-- The squares of the amplitudes in (14). -/
@[expose] noncomputable def lineLaw (r : ℝ) : PMF ℤ := (integerGaussian r).given {x | |(x : ℝ)| ≤ √n * r}

variable {n β q w}

theorem abs_le_reach (hw : 0 ≤ w) {x : ℤ} : |x| ≤ reach n w ↔ |(x : ℝ)| ≤ √n * √w := by
  rw [Int.abs_eq_natAbs, Nat.cast_le, reach, Nat.le_sqrt', Nat.le_floor_iff (by positivity),
    ← sqrt_mul n.cast_nonneg, le_sqrt (abs_nonneg _) (by positivity), ← Rat.cast_le (K := ℝ)]
  simp

theorem lineVal_injective : (lineVal n β w).Injective := fun _ _ e =>
  (Bits.equivFin _).injective (Fin.ext (by simpa [lineVal] using e))

theorem abs_lineVal_le (hβ : 2 * reach n w < 2 ^ lineBits n β) (x) : |lineVal n β w x| ≤ 2 ^ lineBits n β := by
  have := x.val_lt
  rw [lineVal, abs_le]
  zify at *
  omega

theorem two_mul_reach_lt (hβ : w < 2 ^ β) : 2 * reach n w < 2 ^ lineBits n β := by
  have hn : (n : ℚ) < 2 ^ n := mod_cast n.lt_two_pow_self
  have : ⌊n * w⌋₊ < 2 ^ (β + n) := (Nat.floor_lt' (by positivity)).2 <| by
    push_cast
    calc n * w ≤ n * 2 ^ β := by gcongr
      _ < _ := by rw [pow_add, mul_comm]; gcongr
  have := ⌊n * w⌋₊.sqrt_le_self
  rw [reach, lineBits, pow_succ]
  omega

theorem mem_range_lineVal (hβ : w < 2 ^ β) {x : ℤ} (hx : |x| ≤ reach n w) : x ∈ Set.range (lineVal n β w) := by
  have := two_mul_reach_lt (n := n) hβ
  rw [abs_le] at hx
  refine ⟨.ofNat _ (x + reach n w).toNat, ?_⟩
  rw [lineVal, Bits.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

theorem pr_window_pos {r : ℝ} (hr : 0 < r) : 0 < (integerGaussian r).prob {x | |(x : ℝ)| ≤ √n * r} :=
  PMF.pr_pos _ ⟨0, by simp; positivity, PMF.mem_support_iff_real.2
    ((div_pos (exp_pos _) (intMass_pos hr 0)).trans_eq (integerGaussian_real hr 0).symm).ne'⟩

/-- A term of the sum and the integral over an interval of length one; `s = ⌊r⌋`. -/
private theorem abs_cdf_sub_sub_le {r s x : ℝ} (hn : 1 ≤ n) (hs : 19 * n ≤ s) (le : s ≤ r) (lt : r ≤ s + 1)
    (hx : |x| ≤ √n * r) : |cdf ((x + 1) / s) - cdf (x / s) - exp (-π * (x ^ 2 / r ^ 2)) / s| ≤
      38 * n / s * (exp (-π * (x ^ 2 / r ^ 2)) / s) := by
  have one_le : (1 : ℝ) ≤ n := mod_cast hn
  have s_pos : 0 < s := by linarith
  have r_pos : 0 < r := by linarith
  have root_le : 1 ≤ √n := one_le_sqrt.2 one_le
  have center : |x / r| ≤ √n := by rwa [abs_div, abs_of_pos r_pos, div_le_iff₀ r_pos]
  have near {u} (hu : u ∈ Set.uIoc (x / s) ((x + 1) / s)) : |u - x / r| ≤ 2 * √n / s := by
    rw [Set.uIoc_of_le (by gcongr; linarith), add_div] at hu
    calc _ ≤ |u - x / s| + |x / s - x / r| := abs_sub_le ..
      _ = |u - x / s| + |x / r| * ((r - s) / s) := by
          rw [← abs_of_nonneg (a := (r - s) / s) (by bound), ← abs_mul]
          congr 2
          field_simp
      _ ≤ √n / s + √n * (1 / s) := by
          gcongr
          · exact (abs_le.2 ⟨by linarith [hu.1, one_div_pos.2 s_pos], by linarith [hu.2]⟩).trans
              (div_le_div_of_nonneg_right root_le s_pos.le)
          · linarith
      _ = _ := by ring
  have exponent {u} (hu : u ∈ Set.uIoc (x / s) ((x + 1) / s)) : |π * ((x / r) ^ 2 - u ^ 2)| ≤ 19 * n / s := by
    have small : 2 * √n / s ≤ √n := (div_le_iff₀ s_pos).2 (by nlinarith)
    have sum : |x / r + u| ≤ 3 * √n := by
      rw [show x / r + u = 2 * (x / r) + (u - x / r) by ring]
      grw [abs_add_le, abs_mul, abs_two, center, near hu, small]
      linarith
    calc _ = π * (|x / r + u| * |u - x / r|) := by rw [sq_sub_sq, abs_mul, abs_mul, abs_of_pos pi_pos, abs_sub_comm]
      _ ≤ 3.15 * (3 * √n * (2 * √n / s)) := by gcongr; exacts [pi_lt_d2.le, near hu]
      _ = 18.9 * √n ^ 2 / s := by ring
      _ ≤ _ := by
        rw [sq_sqrt n.cast_nonneg]
        gcongr
        norm_num
  have length : (x + 1) / s - x / s = 1 / s := by ring
  have := intervalIntegral.norm_integral_le_of_norm_le_const (C := 38 * n / s * exp (-π * (x ^ 2 / r ^ 2)))
    (f := fun u => exp (-π * u ^ 2) - exp (-π * (x ^ 2 / r ^ 2))) fun u hu => by
      rw [show exp (-π * u ^ 2) - exp (-π * (x ^ 2 / r ^ 2)) =
        (exp (π * ((x / r) ^ 2 - u ^ 2)) - 1) * exp (-π * (x ^ 2 / r ^ 2)) by
          rw [sub_mul, ← exp_add, one_mul, div_pow]; congr 2; ring, norm_mul, norm_of_nonneg (exp_pos _).le]
      gcongr
      refine (abs_exp_sub_one_le ((exponent hu).trans ((div_le_one s_pos).2 hs))).trans ?_
      grw [exponent hu]
      exact le_of_eq (by ring)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) ..) intervalIntegrable_const,
    intervalIntegral.integral_const, ← gaussPrimitive_sub, length, abs_of_pos (one_div_pos.2 s_pos)] at this
  rw [cdf_eq, cdf_eq]
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans_eq (by ring))
  rw [smul_eq_mul]
  ring

/-- The weight of `x` has a small relative error. -/
private theorem abs_weight_sub_le (hn : 1 ≤ n) (hs : 19 * n ≤ ⌊w⌋₊.sqrt) (hβ : w < 2 ^ β) {x : ℤ}
    (hx : |x| ≤ reach n w) :
    |(lineCdf n β w (x + 1) - lineCdf n β w x : ℚ) - exp (-π * (x ^ 2 / √w ^ 2)) / ⌊w⌋₊.sqrt| ≤
      39 * n / ⌊w⌋₊.sqrt * (exp (-π * (x ^ 2 / √w ^ 2)) / ⌊w⌋₊.sqrt) := by
  have hw : 0 ≤ w := (Nat.floor_pos.1 (Nat.sqrt_pos.1 (by omega))).trans' zero_le_one
  have le := (Real.sqrt_natFloor_mem w).1
  have lt := (Real.sqrt_natFloor_mem w).2.le
  have s_le : (⌊w⌋₊.sqrt : ℝ) ≤ 2 ^ β := by
    exact_mod_cast ⌊w⌋₊.sqrt_le_self.trans ((Nat.floor_lt hw).2 (mod_cast hβ)).le
  rw [abs_le_reach hw] at hx
  rw [lineCdf, lineCdf]
  generalize ⌊w⌋₊.sqrt = s at *
  have s_pos : (0 : ℝ) < s := mod_cast (by omega : 0 < s)
  have integral := abs_cdf_sub_sub_le hn (mod_cast hs) le lt hx
  have large : 2⁻¹ ^ (5 * n) ≤ exp (-π * (x ^ 2 / √w ^ 2)) := by
    have : x ^ 2 / √w ^ 2 ≤ n := by
      rw [div_le_iff₀ (pow_pos (s_pos.trans_le le) 2), ← sq_sqrt n.cast_nonneg, ← mul_pow, ← sq_abs]
      gcongr
    rw [neg_mul]
    refine half_pow_le_exp_neg ?_
    grw [this, pi_lt_d2.le]
    push_cast
    linarith [n.cast_nonneg (α := ℝ)]
  have rounding : 2 * 2⁻¹ ^ (5 * n + 2 * β + 1) ≤ n / s * (exp (-π * (x ^ 2 / √w ^ 2)) / s) :=
    calc (2 : ℝ) * 2⁻¹ ^ (5 * n + 2 * β + 1) = 1 / 2 ^ β * (2⁻¹ ^ (5 * n) / 2 ^ β) := by
          simp only [pow_add, pow_mul' _ 2, inv_pow]; field_simp
      _ ≤ _ := by gcongr; exact_mod_cast hn
  have up := abs_le.1 (app_spec (cdf ((x + 1 : ℤ) / s : ℚ)) (5 * n + 2 * β + 1))
  have down := abs_le.1 (app_spec (cdf (x / s : ℚ)) (5 * n + 2 * β + 1))
  rw [Rat.cast_sub]
  generalize (app (cdf ((x + 1 : ℤ) / s : ℚ)) _ : ℝ) = a at up ⊢
  generalize (app (cdf (x / s : ℚ)) _ : ℝ) = b at down ⊢
  push_cast at up down
  rw [show (39 * n / s : ℝ) = 38 * n / s + n / s by ring, add_mul]
  rw [abs_le] at integral ⊢
  constructor <;> linarith

/-- Probabilities that are nearly proportional to those in (14). -/
private theorem tv_lineLaw_le_of {μ : PMF ℤ} {r c η : ℝ} (hr : 0 < r) (hη : 0 ≤ η)
    (near : ∀ x : ℤ, |(x : ℝ)| ≤ √n * r →
      |μ.real x - c * exp (-π * (x ^ 2 / r ^ 2))| ≤ η * (c * exp (-π * (x ^ 2 / r ^ 2))))
    (zero : ∀ x : ℤ, ¬|(x : ℝ)| ≤ √n * r → μ.real x = 0) : μ.totalVariation (lineLaw n r) ≤ 2 * η := by
  have mass := intMass_pos hr 0
  refine (Proportional.of_real_mem (M := c * intMass r 0 * (integerGaussian r).prob {x | |(x : ℝ)| ≤ √n * r}) hη
    fun x => ?_).tv_le_two_mul hη
  have given : (integerGaussian r).prob {x | |(x : ℝ)| ≤ √n * r} * (lineLaw n r).real x = _ := PMF.pr_mul_real_given
  simp only [mul_assoc, given]
  split
  next hx =>
    rw [integerGaussian_real hr, mul_div_cancel₀ _ mass.ne']
    have := abs_le.1 (near x hx)
    constructor <;> linarith
  next hx => simp [zero x hx]

private theorem lineAmp_sq {x : Bits (lineBits n β)} (hx : |lineVal n β w x| ≤ reach n w) :
    lineAmp n β w x ^ 2 = exp (-π * (lineVal n β w x ^ 2 / √w ^ 2)) := by
  rw [lineAmp, ite_eq_left hx, ← exp_nat_mul, div_pow, mul_pow, sq_sqrt zero_le_two]
  congr 1
  ring

theorem isSums_lineSum (hn : 1 ≤ n) (hs : 19 * n ≤ ⌊w⌋₊.sqrt) (hβ : w < 2 ^ β) :
    IsSums n β w (lineSum n β w) (39 * n / ⌊w⌋₊.sqrt) := by
  refine ⟨1 / ⌊w⌋₊.sqrt, one_div_pos.2 (mod_cast (by omega)), fun x => ?_⟩
  by_cases inside : |lineVal n β w x| ≤ reach n w
  · have weight := abs_weight_sub_le hn hs hβ inside
    rw [lineAmp_sq inside, one_div_mul_eq_div]
    rw [lineVal, abs_le] at inside
    rwa [lineSum, lineSum, min_eq_left (by omega), min_eq_left (by omega), Nat.cast_succ, add_sub_right_comm, ← lineVal]
  · rw [lineAmp, ite_eq_right inside]
    rw [lineVal, abs_le] at inside
    rw [lineSum, lineSum, min_eq_right (by omega), min_eq_right (by omega)]
    simp

section
variable {F : ℕ → ℚ} {δ : ℝ}

/-- Sums with a relative error below `1` increase; `beyond` speaks of the places that no register holds. -/
theorem IsSums.grows (sums : IsSums n β w F δ) (lt : δ < 1) (hβ : w < 2 ^ β)
    (beyond : ∀ t, 2 ^ lineBits n β ≤ t → F t ≤ F (t + 1)) : Monotone F ∧ F 0 < F (2 ^ lineBits n β) := by
  obtain ⟨c, pos, close⟩ := sums
  have room := two_mul_reach_lt (n := n) hβ
  have weight {t : ℕ} (ht : t < 2 ^ lineBits n β) :
      (1 - δ) * (c * lineAmp n β w (.ofNat _ t) ^ 2) ≤ (F (t + 1) - F t : ℚ) := by
    have := (abs_le.1 (close (.ofNat _ t))).1
    rw [Bits.val_ofNat, Nat.mod_eq_of_lt ht] at this
    linarith
  have mono : Monotone F := monotone_nat_of_le_succ fun t => by
    obtain ht | ht := lt_or_ge t (2 ^ lineBits n β)
    · rw [← sub_nonneg, ← Rat.cast_nonneg (K := ℝ)]
      exact le_trans (mul_nonneg (sub_pos.2 lt).le (by positivity)) (weight ht)
    · exact beyond t ht
  have center : lineVal n β w (.ofNat _ (reach n w)) = 0 := by
    rw [lineVal, Bits.val_ofNat, Nat.mod_eq_of_lt (by omega), sub_self]
  have jump : F (reach n w) < F (reach n w + 1) := by
    rw [← sub_pos, ← Rat.cast_pos (K := ℝ)]
    refine lt_of_lt_of_le (mul_pos (sub_pos.2 lt) ?_) (weight (by omega))
    simpa [lineAmp, center] using pos
  exact ⟨mono, (mono (Nat.zero_le _)).trans_lt (jump.trans_le (mono (by omega)))⟩

theorem lineSum_grows (sums : IsSums n β w (lineSum n β w) δ) (lt : δ < 1) (hβ : w < 2 ^ β) :
    Monotone (lineSum n β w) ∧ lineSum n β w 0 < lineSum n β w (2 ^ lineBits n β) :=
  sums.grows lt hβ fun t ht => by
    have room := two_mul_reach_lt (n := n) hβ
    rw [lineSum, lineSum, min_eq_right (by omega), min_eq_right (by omega)]

/-- With exact rotations, the squares of the amplitudes are close to those in (14). -/
private theorem IsSums.tv_lineLaw_le (sums : IsSums n β w F δ) (hδ : 0 ≤ δ) (hw : 0 < w) (hβ : w < 2 ^ β)
    (mono : Monotone F) (pos : F 0 < F (2 ^ lineBits n β)) :
    ((born ((bisection q (lineBits n β) F).ideal *ᵥ ket 0)).map (lineVal n β w)).totalVariation (lineLaw n √w) ≤
      2 * δ := by
  obtain ⟨c, -, close⟩ := sums
  have total : (0 : ℝ) < (F (2 ^ lineBits n β) - F 0 : ℚ) := mod_cast sub_pos.2 pos
  have unit := (nsq_mulVec_of_isometry _ (good_bisection q _ F).ideal _).trans (nsq_ket (0 : Bits (lineBits n β)))
  have real (z) : (born ((bisection q (lineBits n β) F).ideal *ᵥ ket 0)).real z =
      (F (z.val + 1) - F z.val : ℚ) / (F (2 ^ lineBits n β) - F 0 : ℚ) := by
    rw [born_real unit, ideal_bisection_mulVec mono pos, Complex.norm_of_nonneg (sqrt_nonneg _), sq_sqrt, Rat.cast_div]
    exact_mod_cast div_nonneg (sub_nonneg.2 (mono (Nat.le_succ _))) (sub_pos.2 pos).le
  refine tv_lineLaw_le_of (sqrt_pos.2 (mod_cast hw)) (c := c / (F (2 ^ lineBits n β) - F 0 : ℚ)) hδ
    (fun x hx => ?_) fun x hx => ?_
  · rw [← abs_le_reach hw.le] at hx
    obtain ⟨z, rfl⟩ := mem_range_lineVal hβ hx
    rw [PMF.real_map_of_injective _ lineVal_injective, real, ← lineAmp_sq hx, div_mul_eq_mul_div, ← sub_div, abs_div,
      abs_of_pos total, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (close z) total.le
  · rw [← abs_le_reach hw.le] at hx
    by_cases hz : ∃ z, lineVal n β w z = x
    · obtain ⟨z, rfl⟩ := hz
      have flat : ((F (z.val + 1) - F z.val : ℚ) : ℝ) = 0 := by simpa [lineAmp, hx] using close z
      rw [PMF.real_map_of_injective _ lineVal_injective, real, flat, zero_div]
    · exact PMF.real_map_of_notMem _ hz

end

/-- The state (14), with the errors in the rotations and in the sums. -/
theorem exists_line (hn : 1 ≤ n) (hw : 1 ≤ w) (hβ : w < 2 ^ β) : ∃ μ : PMF (Bits (lineBits n β)),
    knorm (line n β q w - squareRootState (μ.map (·, 0))) ≤ lineBits n β * (16 / 2 ^ q) ∧
      (μ.map (lineVal n β w)).totalVariation (lineLaw n √w) ≤ 78 * n / ⌊w⌋₊.sqrt := by
  refine ⟨born ((bisection q (lineBits n β) (lineSum n β w)).ideal *ᵥ ket 0), ?_, ?_⟩
  · have near := (good_bisection q _ (lineSum n β w)).near.funMatrix (ket (0 : Bits (lineBits n β)))
    rw [funMatrix_mulVec_single, knorm_eq_sqrt (ket _), nsq_ket, sqrt_one, mul_one] at near
    rwa [← funMatrix_mulVec_root (Prod.mk_left_injective _), bisection, halving, ByBits.root_born_qubitwise]
  obtain small | large := le_or_gt 1 (78 * n / ⌊w⌋₊.sqrt : ℝ)
  · exact (PMF.tv_le_one ..).trans small
  have s_pos : (0 : ℝ) < ⌊w⌋₊.sqrt := mod_cast Nat.sqrt_pos.2 (Nat.floor_pos.2 hw)
  have many : (78 * n : ℝ) < ⌊w⌋₊.sqrt := (div_lt_one s_pos).1 large
  have nonneg := n.cast_nonneg (α := ℝ)
  have sums := isSums_lineSum hn (mod_cast (by linarith : (19 * n : ℝ) ≤ ⌊w⌋₊.sqrt)) hβ
  obtain ⟨mono, pos⟩ := lineSum_grows sums ((div_lt_one s_pos).2 (by linarith)) hβ
  exact (sums.tv_lineLaw_le (by positivity) (one_pos.trans_le hw) hβ mono pos).trans_eq (by ring)

derive_poly reach lineVal

theorem mat_lineCircuit {n β : ℕ} {w : ℚ} :
    (lineCircuit n β (lineSum n β w)).mat = replicateCol Unit (line n β (2 * β + n + 5) w) := by
  rw [lineCircuit, Staged.mat_map_seq, ByBits.mat_qubitByQubit]
  ext
  simp [line, bisection, halving]
  rfl

/-- The state is created efficiently. -/
theorem qStg_lineCircuit {Q : QCtx} {n β : Q.par.ι → ℕ} {w : Q.all.ι → ℚ} (hQ : Q.Ok) (hn : PolyU Q.par n)
    (hβ : PolyU Q.par β) (hw : Poly Q.all w) :
    QStg Q False ⊤ ⊤ fun j => lineCircuit (n (Q.π j)) (β (Q.π j)) (lineSum (n (Q.π j)) (β (Q.π j)) (w j)) := by
  have hg : PolyU Q.par fun i => lineBits (n i) (β i) := by poly [lineBits]
  have sums : Poly (Q.on fun _ => ℕ) fun p => lineSum (n (Q.π p.1)) (β (Q.π p.1)) (w p.1) p.2.1 := by
    refine (polyA_cdf ?_).at ?_ <;> poly
  have rotations := QStg.bisection (rev := False) (q := fun i => 2 * β i + n i + 5)
    (F := fun j => lineSum (n (Q.π j)) (β (Q.π j)) (w j)) hQ (by poly) hg sums
  exact rotations.onZero (hQ.poly ((Poly.pi_zero (.fin hg) (.const _)).mk ByBits.poly_anc_zero))

end QL.Reg09
