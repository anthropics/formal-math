/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Reals
public import QL.P03.Extrapolate.Decode
import QL.Data.Real.Rounding
import QL.Data.Sizes.Rules
import QL.P03.ExtrapolateWeights
public import QL.P03.Quotient.Params
import QL.P03.Quotient.Frame
import QL.Num.Logs.Basic

/-! # Paper 3, Section 11: the numbers `H²`, `J`, `κ`, `h_τ`, `h₀`, `h_ψ` -/

public section

namespace QL.P03

open P02 Real

variable {n m : ℕ} {δ τ2 : ℚ}

theorem sqrtUp_spec (h : 1 ≤ m) : √m ≤ sqrtUp m ∧ sqrtUp m ≤ √2 * √m := by
  have upper : sqrtUp m ^ 2 ≤ 2 * m := by
    have : (m - 1).sqrt ^ 2 + 1 ≤ m := by have := (m - 1).sqrt_le'; omega
    rw [sqrtUp_eq, Nat.ceil_natCast]
    nlinarith [two_mul_le_add_sq ((m - 1).sqrt : ℤ) 1]
  exact ⟨by simpa using (sqrtUp_bounds m).1, by logs⟩

/-- `⌈log₄ ⌈q⌉⌉` is the least `h ≥ 0` with `4^h ≥ q`. -/
private theorem clog_le_iff (q : ℚ) (h : ℕ) : Nat.clog 4 ⌈q⌉₊ ≤ h ↔ q ≤ 4 ^ h := by
  rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le]
  norm_cast

private theorem le_four_pow_iff (q : ℚ) (h : ℕ) : q ≤ 4 ^ h ↔ √q ≤ 2 ^ h := by
  rw [sqrt_le_left (by positivity), ← pow_mul, mul_comm, pow_mul, ← Rat.cast_le (K := ℝ)]
  norm_num

/-- PAPER. P03 Section 11.3: `h_τ ≥ 0` is the least integer with `4^(h_τ) ≥ τ²`. -/
theorem isLeast_hTau (τ2 : ℚ) : IsLeast {h : ℕ | τ2 ≤ 4 ^ h} (hTau τ2) :=
  ⟨(clog_le_iff ..).1 le_rfl, fun _ => (clog_le_iff ..).2⟩

theorem sqrt_le_two_pow_hTau : √τ2 ≤ 2 ^ hTau τ2 := (le_four_pow_iff ..).1 (isLeast_hTau τ2).1

/-- `H²` lies between `log (8 n / δ) / π` and this number plus `1/4`. -/
private theorem hSq_mem [Reals] : 0 ≤ hSq n δ - log (8 * n / δ) / π ∧ hSq n δ - log (8 * n / δ) / π ≤ 1 / 4 := by
  have near := abs_le.1 (app_spec _ (h := Reals.height (8 * n / δ)) 3)
  rw [hSq, Rat.cast_add]
  generalize app _ (h := Reals.height (8 * n / δ)) 3 = a at *
  push_cast at *
  constructor <;> linarith

namespace Range

variable (h : Range n δ)
include h

theorem log_two_le_ell : log 2 ≤ ell n δ := h.real.log_two_le

@[sign] theorem ell_pos : 0 < ell n δ := (log_pos one_lt_two).trans_le h.log_two_le_ell

private theorem half_le : 0.69 ≤ ell n δ := h.real.le_ell

/-- `m̄ ≥ 1` and `m̄ = O(n ℓ)`. -/
theorem mbar_le : 1 ≤ mbar n δ ∧ mbar n δ ≤ 40 * n * ell n δ :=
  ⟨le_trans (by norm_num) h.eight_le_mbar, mbar_re (δ := δ) ▸ h.real.mbar_le_ell⟩

omit h in
/-- PAPER. P03 Section 11.3: `h₀` is the least integer with `2^(h₀) ≥ 2^(2n + h_τ + 4) (n m̄)^(1/2) / θ`; this bound
exceeds `1`, so that no negative integer is missed. -/
theorem isLeast_hZero (h : Range n δ) (τ2 : ℚ) : IsLeast
    {h₀ : ℕ | 2 ^ (2 * n + hTau τ2 + 4) * √(n * mbar n δ) / (theta n δ : ℚ) ≤ 2 ^ h₀} (hZero n τ2 δ) ∧
      1 < 2 ^ (2 * n + hTau τ2 + 4) * √(n * mbar n δ) / (theta n δ : ℚ) := by
  have root : √((4 : ℚ) ^ (2 * n + hTau τ2 + 4) * (n * mbar n δ) / theta n δ ^ 2 : ℚ) =
      2 ^ (2 * n + hTau τ2 + 4) * √(n * mbar n δ) / (theta n δ : ℚ) := by logs [h.theta_pos, h.one_le, h.mbar_le.1]
  refine ⟨?_, by logs [h.theta_pos, h.theta_le, h.one_le, h.mbar_le.1]⟩
  simp only [← root, ← le_four_pow_iff, ← clog_le_iff]
  exact ⟨Nat.le_refl _, fun _ => id⟩

theorem le_two_pow_hZero : 2 ^ (2 * n + hTau τ2 + 4) * √(n * mbar n δ) / (theta n δ : ℚ) ≤ 2 ^ hZero n τ2 δ :=
  (h.isLeast_hZero τ2).1.1

variable [Reals]

/-- `H²` is a rational number as in (8.2). -/
theorem params : Params n δ (hSq n δ) := by
  obtain ⟨lower, upper⟩ := hSq_mem (n := n) (δ := δ)
  have e : π * re (hSq n δ) - log (8 * n / re δ) = π * (hSq n δ - log (8 * n / δ) / π) := by
    simp only [re_rat]
    field_simp
  refine ⟨h, e ▸ mul_nonneg pi_pos.le lower, e ▸ ?_⟩
  nlinarith [pi_le_four, pi_pos]

/-- `H² = O(ℓ)` -/
theorem hSq_le : hSq n δ ≤ 2 * ell n δ := by
  have split : log (8 * n / δ : ℝ) = 2 * log 2 + ell n δ := h.real.log_eight_mul
  have quot : log (8 * n / δ : ℝ) / π ≤ ell n δ := by logs [h.log_two_le_ell]
  linarith [(hSq_mem (n := n) (δ := δ)).2, h.half_le]

/-- By (9.2), the integer part of `10 ℓ` satisfies (11.1). -/
private theorem floor_mem : ⌊10 * ell n δ⌋₊ ∈
    {J | 1 ≤ J ∧ 4900 * mbar n δ * epsJ J ^ 2 ≤ theta n δ ^ 2 ∧ hSq n δ ≤ J} := by
  have l := h.half_le
  have lo : 8 * ell n δ ≤ ⌊10 * ell n δ⌋₊ := by linarith [Nat.lt_floor_add_one (10 * ell n δ)]
  obtain ⟨one, fine⟩ := (fineJ_iff h.real.theta_pos.le).1 (h.real.fineJ_of_le lo)
  rw [mbar_re, ← re_theta, re_rat] at fine
  exact ⟨one, mod_cast fine, (Rat.cast_le (K := ℝ)).1 (by push_cast; linarith [h.hSq_le])⟩

/-- (11.1), with the first inequality squared, as it is tested. -/
theorem bigJ_spec : 1 ≤ bigJ n δ ∧ 4900 * mbar n δ * epsJ (bigJ n δ) ^ 2 ≤ theta n δ ^ 2 ∧ hSq n δ ≤ bigJ n δ :=
  Nat.sInf_mem ⟨_, h.floor_mem⟩

omit h in
/-- PAPER. P03 Equation 11.1 in the printed form. -/
theorem isLeast_bigJ (h : Range n δ) :
    IsLeast {J : ℕ | 1 ≤ J ∧ (epsJ J : ℝ) ≤ (theta n δ : ℚ) / (70 * √(mbar n δ)) ∧ hSq n δ ≤ J} (bigJ n δ) := by
  have printed (J : ℕ) : (1 ≤ J ∧ (epsJ J : ℝ) ≤ (theta n δ : ℚ) / (70 * √(mbar n δ))) ↔
      1 ≤ J ∧ 4900 * mbar n δ * epsJ J ^ 2 ≤ theta n δ ^ 2 := by
    rw [← fineJ_iff_le_div h.mbar_le.1, fineJ_iff (mod_cast h.theta_pos.le)]
    norm_cast
  simp only [← and_assoc, printed]
  simp only [and_assoc]
  exact ⟨h.bigJ_spec, fun _ => Nat.sInf_le⟩

/-- (10.1) holds for `m ≤ m̄`. -/
theorem fineJ (hm : m ≤ mbar n δ) : FineJ (bigJ n δ) (theta n δ : ℚ) m := by
  obtain ⟨h₁, h₂, -⟩ := h.bigJ_spec
  exact ((fineJ_iff (mod_cast h.theta_pos.le)).2 ⟨h₁, mod_cast h₂⟩).mono hm

/-- `J = O(ℓ)` -/
theorem bigJ_le : bigJ n δ ≤ 10 * ell n δ :=
  (Nat.cast_le.2 (Nat.sInf_le h.floor_mem)).trans (Nat.floor_le (by linarith [h.half_le]))

/-- `κ = O(ℓ)` -/
theorem kappa_le : kappa n δ ≤ 22 * ell n δ := by
  rw [kappa]
  push_cast
  linarith [h.bigJ_le, h.half_le]

/-- `r H ≤ 1/2`, as `H² ≤ J ≤ J²`. -/
theorem sqrt_hSq_le : 1 / (2 * bigJ n δ) * √(hSq n δ) ≤ 1 / 2 := by
  obtain ⟨one_le, -, le⟩ := h.bigJ_spec
  have root : √(hSq n δ) ≤ bigJ n δ := sqrt_le_iff.2
    ⟨by positivity, mod_cast le.trans (mod_cast Nat.le_self_pow two_ne_zero _)⟩
  grw [root]
  exact le_of_eq (by field)

/-- `H² ≤ κ` -/
theorem hSq_le_kappa : hSq n δ ≤ kappa n δ := h.bigJ_spec.2.2.trans (mod_cast by unfold kappa; omega)

/-- `C_J = O(log (2 ℓ))`, as `C_J ≤ 2 (1 + ln J)` and `J = O(ℓ)`. -/
theorem cJ_le : 1 + cJ (bigJ n δ) ≤ 30 * log (2 * ell n δ) := by
  have one_le := h.bigJ_spec.1
  calc _ ≤ 1 + 2 * (1 + log (10 * ell n δ)) := by grw [P03.cJ_le one_le, h.bigJ_le]
    _ ≤ _ := by logs [h.half_le]

omit h in
/-- PAPER. P03 Section 11: `H²` is as in (8.2); `1/θ = O(n²/δ)`, `m̄ = O(n ℓ)`, `H² = O(ℓ)`, `J = O(ℓ)`, `r H ≤ 1/2` and
`C_J = O(log (2ℓ))`, where `r = 1/2J`. -/
theorem orders (h : Range n δ) :
    let ℓ := log (2 * n / δ)
    Params n δ (hSq n δ) ∧ 1 / theta n δ = 9 * (n ^ 2 / δ) ∧ mbar n δ ≤ 40 * n * ℓ ∧ hSq n δ ≤ 2 * ℓ ∧
      bigJ n δ ≤ 10 * ℓ ∧ 1 / (2 * bigJ n δ) * √(hSq n δ) ≤ 1 / 2 ∧ cJ (bigJ n δ) ≤ 30 * log (2 * ℓ) :=
  ⟨h.params, inv_theta, h.mbar_le.2, h.hSq_le, h.bigJ_le, h.sqrt_hSq_le,
    (le_add_of_nonneg_left zero_le_one).trans h.cJ_le⟩

end Range

/-! ## These numbers are computed in polynomial time -/

variable {Γ : Ctx} {n J : Γ.ι → ℕ} {δ : Γ.ι → ℚ}

@[poly] theorem poly_range (hn : PolyU Γ n) (hδ : Poly Γ δ) : Poly Γ fun i => Range (n i) (δ i) :=
  Poly.congr_iff (R := fun i => 0 < n i ∧ 0 < δ i ∧ δ i ≤ 1) (by poly) fun _ =>
    ⟨fun ⟨rank, pos, le⟩ => ⟨rank, pos, le⟩, fun h => ⟨h.one_le, h.pos, h.le_one⟩⟩

@[poly] theorem poly_theta (hn : PolyU Γ n) (hδ : Poly Γ δ) : Poly Γ fun i => theta (n i) (δ i) := by poly [theta]

derive_poly unary mbar given (K := ℚ)
derive_poly alpha vth epsJ cJ [weight, vartheta] given unary J
derive_poly hSq [pi_ne_zero]
derive_poly unary bigN hTau hZero hPsi hRep

/-- `J` is found by a search up to `⌈10 ℓ⌉`; `m̄`, `θ` and `H²` are computed before it. -/
@[poly] theorem poly_bigJ (hn : PolyU Γ n) (hδ : Poly Γ δ) (h : ∀ i, Range (n i) (δ i)) :
    PolyU Γ fun i => bigJ (n i) (δ i) := by
  have ex i : ∃ J, 1 ≤ J ∧ 4900 * mbar (n i) (δ i) * epsJ J ^ 2 ≤ theta (n i) (δ i) ^ 2 ∧ hSq (n i) (δ i) ≤ J :=
    ⟨_, (h i).bigJ_spec⟩
  have find_eq i : Nat.find (ex i) = bigJ (n i) (δ i) := .symm ((Nat.sInf_def (ex i)).trans (by congr))
  have bound : PBd Γ fun i => ⌈10 * log ((2 * n i / δ i : ℚ) : ℝ)⌉₊ := by poly
  have rows : Poly Γ fun i => mbar (n i) (δ i) := by poly
  have level := poly_theta hn hδ
  have height := hSq.poly hn.toPoly hδ
  change Poly Γ fun i => UnaryNumber.mk (bigJ (n i) (δ i))
  refine (Poly.un_natFind (h := ex) (bound.of_le fun i => ?_) (by poly)).congr fun i =>
    congrArg UnaryNumber.mk (find_eq i)
  rw [find_eq, ← Nat.cast_le (α := ℝ)]
  exact (h i).bigJ_le.trans ((Nat.le_ceil _).trans_eq' (by simp [ell]))

derive_poly unary kappa given (Range n δ)

end QL.P03
