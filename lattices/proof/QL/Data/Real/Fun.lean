/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Basic
import QL.Data.Real.Rounding

/-! # The elementary functions are approximated in polynomial time -/

public section

open Real

namespace QL.PolyA

open HasApp

variable {Γ : Ctx} {f g : Γ.ι → ℝ} {n : Γ.ι → ℕ} {q : Γ.ι → ℚ}

attribute [local poly high] Poly.un_succ

/-! ### Exponential and logarithm -/

/-- Only an upper bound for the exponent is needed. -/
@[poly high] theorem expRat (hq : Poly Γ q) (h : PBd Γ fun i => ⌈(q i : ℝ)⌉₊) : PolyA Γ fun i =>
    app (Real.exp (q i)) := by
  have cut : Poly Γ.prec fun p => Max.max (q p.1) (-((p.2.1.n + 1 : ℕ) + 1)) := by poly
  have terms : PolyU Γ.prec fun p => ⌈|Max.max (q p.1) (-((p.2.1.n + 1 : ℕ) + 1))|⌉₊ :=
    .of_bd cut.rat_abs.rat_natCeil ((h.weaken.add prec_succ.un_succ.bd).of_le fun p => Nat.ceil_le.2 <| by
      have le : q p.1 ≤ ⌈(q p.1 : ℝ)⌉₊ := mod_cast Nat.le_ceil (q p.1 : ℝ)
      push_cast
      grind)
  have sum : Poly Γ.prec fun p => expSeries (6 * ⌈|Max.max (q p.1) (-((p.2.1.n + 1 : ℕ) + 1))|⌉₊ + (p.2.1.n + 1 + 1) +
    1)
      (Max.max (q p.1) (-((p.2.1.n + 1 : ℕ) + 1))) := by poly
  refine dyadic ?_ (.un_const 0) (fun _ _ => rfl) ⟨_, (PBd.const 2).mul h, fun i => ?_⟩
  · exact scaled_self sum prec_succ
  exact (abs_exp _).trans_le ((exp_le_exp.2 (Nat.le_ceil _)).trans (exp_natCast_le_two_pow _))

section
variable [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i))
include hf

/-- The exponent of a polynomially bounded number is logarithmic. -/
private theorem expAbove_of_bd (h : PBdR Γ f) : PolyU Γ fun i => QL.expAbove (f i) :=
  have ⟨m, hm, le⟩ := h
  hf.expAbove_of_le ⟨_, hm.lg, fun i => (le i).trans (mod_cast (m i).lt_size_self.le)⟩

@[poly] theorem exp (h : PBd Γ fun i => ⌈f i⌉₊) : PolyA Γ fun i => app (Real.exp (f i)) := by
  have near := hf.weaken.at (prec_succ_add ((Poly.un_const 2).un_mul (hf.natAbove h).un_succ))
  refine (expRat near ((h.weaken.add (.const 1)).of_le fun p => Nat.ceil_le.2 ?_)).at prec_succ
  push_cast
  linarith [Nat.le_ceil (f p.1), (abs_le.1 ((app_spec (f p.1) _).trans (half_pow_le_one
    (p.2.1.n + 1 + 2 * (QL.natAbove (f p.1) + 1))))).2]

theorem exp_of_nonpos (h : ∀ i, f i ≤ 0) : PolyA Γ fun i => app (Real.exp (f i)) :=
  hf.exp ((PBd.const 0).of_le fun i => Nat.ceil_le.2 (mod_cast h i))

end

@[poly high] theorem logRat (h : Poly Γ q) : PolyA Γ fun i => app (Real.log (q i)) := by
  have value : Poly Γ.prec fun p => app (Real.log (q p.1)) p.2.1.n :=
    .ite' (h.weaken.eq (.const 0)) (.const 0) (poly_lnWithin polyU_prec h.weaken.rat_abs)
  obtain ⟨m, hm, le⟩ := PLog.ratCast h
  refine dyadic (z := fun i k => scaled (k + 1) (app (Real.log (q i)) k)) (scaled_self value prec_succ) (.un_const 0)
    (fun i k => ?_)
    ⟨_, hm.lg, fun i => (le i).trans (mod_cast (m i).lt_size_self.le)⟩
  change (if q i = 0 then 0 else lnWithin k |q i|) = toPlaces (k + 1) (if q i = 0 then 0 else lnWithin k |q i|)
  split <;> simp [lnWithin, toPlaces]

@[poly high] theorem logNat (h : Poly Γ n) : PolyA Γ fun i => app (Real.log (n i)) := logRat h.rat_natCast

theorem logOfNat (c : ℕ) [c.AtLeastTwo] : PolyA Γ fun _ => app (Real.log ofNat(c)) := logNat (.const c)

@[poly] theorem log [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i)) (h0 : ∀ i, f i ≠ 0)
    (h : PLog Γ f) : PolyA Γ fun i => app (Real.log (f i)) :=
  on ((logRat (hf.weaken.at (prec_succ_add (hf.expBelow h0 h).un_succ))).at prec_succ) h0

section
variable [∀ i, HasApp (Real.log (f i))] (hf : PolyA Γ fun i => app (Real.log (f i)))
include hf

@[poly] theorem logb [∀ i, HasApp (Real.log (g i))⁻¹] (hg : PolyA Γ fun i => app (Real.log (g i))⁻¹) :
    PolyA Γ fun i => app (logb (g i) (f i)) := hf.div hg

@[poly] theorem rpow [∀ i, HasApp (g i)] (hg : PolyA Γ fun i => app (g i)) (h0 : ∀ i, 0 < f i)
    (h : PLog Γ f) (h' : PBdR Γ g) : PolyA Γ fun i => app (f i ^ g i) :=
  on ((hf.mul_of hg (hf.expAbove_of_bd h) (hg.expAbove_of_bd h')).exp (PBdR.mul h h').ceil) h0

end

@[poly high] theorem inv_log_two : PolyA Γ fun _ => app (Real.log 2)⁻¹ :=
  (logOfNat 2).inv (fun _ => (log_pos one_lt_two).ne') (PLog.log (PLog.ofNat 2) fun _ => le_rfl)

/-! ### Trigonometric functions -/

private theorem abs_inv_le {x : ℝ} (h : 1 ≤ x) : |x⁻¹| ≤ 2 ^ 0 := by
  rw [abs_inv, pow_zero]
  exact inv_le_one_of_one_le₀ (h.trans (le_abs_self x))

private theorem abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ 2 ^ 1 := (abs_arctan_le_two x).trans_eq (pow_one _).symm

private theorem sign : PolyA Γ.prec fun p => app ((-1) ^ p.2.1.n) := one.neg.pow_of_le 0 (by simp) polyU_prec

section
variable [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i))
include hf

private theorem div_sqrt [∀ i, HasApp (g i)] (hg : PolyA Γ fun i => app (g i)) :
    PolyA Γ fun i => app (f i / (1 + √(g i))) :=
  have one_le (i) : 1 ≤ 1 + √(g i) := le_add_of_nonneg_right (sqrt_nonneg _)
  hf.mul_of_le ((one.add hg.sqrt).inv_of_one_le one_le) 0 fun i => abs_inv_le (one_le i)

private theorem tanHalf : PolyA Γ fun i => app (tanHalf (f i)) := hf.div_sqrt (one.add (hf.pow (.un_const 2)))

private theorem arctanSmall {h : ∀ i, |f i| ≤ 2⁻¹} : PolyA Γ fun i => @app _ (arctanSmall (f i) (h i)) := by
  have odd : PolyU Γ.prec fun p => 2 * p.2.1.n + 1 := by poly
  have power : PolyA Γ.prec fun p => app (f p.1 ^ (2 * p.2.1.n + 1)) :=
    hf.weaken.pow_of_le 0 (fun p => (h p.1).trans (by norm_num)) odd
  delta HasApp.arctanSmall
  exact series ((sign.mul power).div_natCast odd.toPoly) (.un_const 0) (.of_abs_le 1 fun _ => abs_arctan_le _)

@[poly] theorem arctan : PolyA Γ fun i => app (arctan (f i)) := by
  have small (i) : |Real.tanHalf (Real.tanHalf (f i))| ≤ 2⁻¹ := by
    linarith [abs_tanHalf_le_one (f i), abs_tanHalf_le_half (Real.tanHalf (f i))]
  have double_le (x : ℝ) : |2 * Real.arctan x| ≤ 2 ^ 2 := by
    rw [abs_mul, abs_two]
    linarith [abs_arctan_le x]
  let _ (i) : HasApp (Real.arctan (Real.tanHalf (Real.tanHalf (f i)))) := HasApp.arctanSmall _ (small i)
  have quarter : PolyA Γ fun i => app (Real.arctan (Real.tanHalf (Real.tanHalf (f i)))) :=
    hf.tanHalf.tanHalf.arctanSmall
  have whole : PolyA Γ fun i => app (2 * (2 * Real.arctan (Real.tanHalf (Real.tanHalf (f i))))) :=
    (ofNat 2).mul_of_le ((ofNat 2).mul_of_le quarter 1 fun _ => abs_arctan_le _) 2 fun _ => double_le _
  delta HasApp.arctan
  simpa only [app_ofEq]

end

@[poly] theorem pi : PolyA Γ fun _ => app π := by
  have sum_le : |Real.arctan 2⁻¹ + Real.arctan 3⁻¹| ≤ 2 ^ 2 := by
    linarith [abs_add_le (Real.arctan 2⁻¹) (Real.arctan 3⁻¹), abs_arctan_le 2⁻¹, abs_arctan_le 3⁻¹]
  let _ : HasApp (Real.arctan 2⁻¹) := HasApp.arctanSmall _ (by norm_num [abs_le])
  let _ : HasApp (Real.arctan 3⁻¹) := HasApp.arctanSmall _ (by norm_num [abs_le])
  have half : PolyA Γ fun _ => app (Real.arctan 2⁻¹) := (invOfNat 2).arctanSmall
  have third : PolyA Γ fun _ => app (Real.arctan 3⁻¹) := (invOfNat 3).arctanSmall
  have whole : PolyA Γ fun _ => app (4 * (Real.arctan 2⁻¹ + Real.arctan 3⁻¹)) :=
    (ofNat 4).mul_of_le (half.add third) 2 fun _ => sum_le
  delta HasApp.pi
  exact ofEq whole

variable [∀ i, HasApp (f i)] (hf : PolyA Γ fun i => app (f i))
include hf

@[poly high] theorem mul_pi : PolyA Γ fun i => app (f i * π) :=
  hf.mul_of_le pi 2 fun _ => (abs_of_pos pi_pos).trans_le (by linarith [pi_le_four])

private theorem modTwoPi : PolyA Γ fun i => app (modTwoPi (f i)) := by
  have period : PolyA Γ fun _ => app (2 * π) := (ofNat 2).mul_pi
  have one_le : 1 ≤ 2 * π := by linarith [two_le_pi]
  have period_le : |2 * π| ≤ 2 ^ 3 := (abs_of_pos two_pi_pos).trans_le (by linarith [pi_le_four])
  have inverse : PolyA Γ fun _ => app (2 * π)⁻¹ :=
    period.inv_of_one_le fun _ => one_le
  have turns : PolyA Γ fun i => app (f i / (2 * π)) := hf.mul_of_le inverse 0 fun _ => abs_inv_le one_le
  exact hf.sub ((intCast (turns.at (.un_const 0)).rat_round).mul_of_le period 3 fun _ => period_le)

@[poly] theorem cos : PolyA Γ fun i => app (cos (f i)) := by
  have even : PolyU Γ.prec fun p => 2 * p.2.1.n := by poly
  have reduce_le (i) : |HasApp.modTwoPi (f i)| ≤ 2 ^ 4 := by
    have near := abs_sub_round_two_pi ((app_spec (f i / (2 * π)) 0).trans_eq (pow_zero _))
    rw [Rat.round_cast] at near
    linarith
  have power : PolyA Γ.prec fun p => app (HasApp.modTwoPi (f p.1) ^ (2 * p.2.1.n)) :=
    hf.modTwoPi.weaken.pow_of_le 4 (fun p => reduce_le p.1) even
  delta HasApp.cos
  simp only [app_ofEq]
  exact series ((sign.mul power).div_natCast even.nat_factorial) (.un_const 36) (.of_abs_le 0 fun _ => abs_cos_le_one _)

@[poly] theorem sin : PolyA Γ fun i => app (sin (f i)) := by
  delta HasApp.sin
  exact ofEq ((pi.div (invOfNat 2)).sub hf).cos

@[poly] theorem arcsin : PolyA Γ fun i => app (arcsin (f i)) := by
  have clamped := hf.projIcc (h := fun _ => neg_le_self zero_le_one) one.neg one
  have tangent := clamped.div_sqrt (one.sub (clamped.pow (.un_const 2)))
  delta HasApp.arcsin
  exact (ofNat 2).mul_of_le tangent.arctan 1 fun _ => abs_arctan_le _

@[poly] theorem arccos : PolyA Γ fun i => app (arccos (f i)) := (pi.div (invOfNat 2)).sub hf.arcsin

attribute [poly high] logOfNat

end QL.PolyA
