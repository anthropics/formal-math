/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Real.Fun
public import QL.P01.Numbers.Near
import QL.Num.Logs.Basic

/-! # Approximations of logarithms and exponentials; the number `x ≃ B` (Convention 17.6) -/

public noncomputable section

open Real

namespace QL

theorem inv_two_pow_placesFor_le {ε : ℚ} (h : 0 < ε) : (2⁻¹ : ℝ) ^ placesFor ε ≤ ε := by
  have num : (1 : ℝ) ≤ ε.num := by exact_mod_cast Rat.num_pos.2 h
  have den : (ε.den : ℝ) ≤ 2 ^ placesFor ε := by exact_mod_cast ε.den.lt_size_self.le
  rw [Rat.cast_def, inv_pow, ← one_div]
  gcongr

theorem abs_logWithin_sub_le [∀ r : ℚ, HasApp (log r)] (r : ℚ) {ε : ℚ} (h : 0 < ε) :
    |logWithin r ε - log r| ≤ ε :=
  (app_spec ..).trans (inv_two_pow_placesFor_le h)

theorem abs_expWithin_sub_le [∀ y : ℚ, HasApp (exp y)] (y : ℚ) {ε : ℚ} (h : 0 < ε) :
    |expWithin y ε - exp y| ≤ ε * exp y := by
  have le_exp : (2⁻¹ : ℝ) ^ (2 * ⌈|y|⌉₊) ≤ exp y := by logs [neg_abs_le y]
  exact (app_spec ..).trans (by logs [inv_two_pow_placesFor_le h])

instance HasApp.logExp (x : ℝ) [HasApp x] : HasApp (Real.log (Real.exp x)) := .ofEq (log_exp x).symm

instance HasApp.logPow (x : ℝ) [HasApp (Real.log x)] (n : ℕ) : HasApp (Real.log (x ^ n)) := .ofEq (log_pow x n).symm

instance HasApp.logRoot (n : ℕ) (q : ℚ) : HasApp (Real.log (ratRoot n q)) := logExp (Real.log q / n)

theorem ratRoot_pos (n : ℕ) (q : ℚ) : 0 < ratRoot n q := exp_pos _

theorem ratRoot_eq (n : ℕ) {q : ℚ} (h : 0 < q) : ratRoot n q = (q : ℝ) ^ (1 / n : ℝ) := by
  rw [ratRoot, rpow_def_of_pos (mod_cast h), mul_one_div]

/-! ## The number `x ≃ B` -/

/-- The interval `[e^(a + 1/4), 2 e^(a - 1/4)]` lies in `[B, 2 B]`, and it is long, as `e^(1/2) ≤ 5/3`. -/
theorem expWindow_mem [∀ y : ℚ, HasApp (exp y)] {a : ℚ} {B : ℝ} (hB : 0 < B) (h : |a - log B| ≤ 1 / 4) :
    B ≤ expWindow a ∧ expWindow a ≤ 2 * B := by
  have lower : B ≤ exp (a + 1 / 4) := by logs
  have long : exp (a + 1 / 4) ≤ 5 / 3 * B := by logs
  have error := abs_le.1 (abs_expWithin_sub_le (a + 1 / 4) (ε := 1 / 11) (by norm_num))
  rw [expWindow]
  push_cast at error ⊢
  constructor <;> linarith

section
variable [Pow2Rule] (B : ℝ) {_ : HasApp (log B)}

theorem simeq_pos : 0 < simeq B := zpow_pos two_pos _

theorem cast_simeq : (simeq B : ℝ) = 2 ^ simExp B := by simp [simeq]

variable {B} [Pow2Rule.Sound]

theorem simeq_spec (h : 0 < B) : Near (simeq B) B := Pow2Rule.Sound.near B h

theorem simExp_nonneg (h : 1 ≤ B) : 0 ≤ simExp B :=
  (one_le_zpow_iff_right₀ one_lt_two).1 (cast_simeq B ▸ h.trans (simeq_spec (one_pos.trans_le h)).le)

theorem cast_simNat (h : 1 ≤ B) : (simNat B : ℚ) = simeq B := by
  rw [simNat, simeq, Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (simExp_nonneg h), Nat.cast_ofNat]

theorem simNat_spec (h : 1 ≤ B) : Near (simNat B) B := by
  simpa [← cast_simNat h] using simeq_spec (one_pos.trans_le h)

end

/-- The printed rule gives a power of two in `[B, 4B]`. -/
instance Pow2Rule.sound_printed [∀ y : ℚ, HasApp (exp y)] : @Sound printed := by
  let := printed
  refine ⟨fun B _ h => ?_⟩
  obtain ⟨lower, upper⟩ := expWindow_mem h ((app_spec (log B) 2).trans_eq (by norm_num))
  have pos : 0 < expWindow (app (log B) 2) := mod_cast h.trans_le lower
  have le_near : expWindow (app (log B) 2) ≤ simeq B := mod_cast Int.self_le_zpow_clog (b := 2) one_lt_two _
  have near_lt : simeq B * 2⁻¹ < expWindow (app (log B) 2) := by
    simpa [zpow_sub_one₀] using! Int.zpow_pred_clog_lt_self (b := 2) one_lt_two pos
  rw [← Rat.cast_le (K := ℝ)] at le_near
  rw [← Rat.cast_lt (K := ℝ)] at near_lt
  push_cast at near_lt
  exact ⟨⟨_, cast_simeq B⟩, by linarith, by linarith⟩

/-- Every choice `x(B)` of powers of two in `[B, 4B]` is made by a sound rule. -/
theorem Pow2Rule.exists_sound {x : ℝ → ℝ} (h : ∀ B, 0 < B → Near (x B) B) :
    ∃ (_ : Pow2Rule) (_ : Sound), ∀ (B : ℝ) [HasApp (log B)], 0 < B → simeq B = x B := by
  choose! e he using fun B hB => (h B hB).pow
  let : Pow2Rule := ⟨fun B _ => e B⟩
  have value (B : ℝ) [HasApp (log B)] (hB : 0 < B) : simeq B = x B := (cast_simeq B).trans (he B hB).symm
  exact ⟨this, ⟨fun B _ hB => value B hB ▸ h B hB⟩, value⟩

attribute [local instance] Pow2Rule.printed

/-- For the printed rule the number depends on `log B` only. -/
theorem near_simeq (B : ℝ) [HasApp (log B)] : Near (simeq B) (exp (log B)) := simeq_spec (B := exp (log B)) (exp_pos _)

/-! ## Polynomial time -/

theorem PLog.near {Γ : Ctx} {x y : Γ.ι → ℝ} (h : PLog Γ y) (e : ∀ i, Near (x i) (y i)) : PLog Γ x := by
  refine PBdR.of_le (by poly : PBdR Γ fun i => |Real.log (y i)| + Real.log 4) fun i => ?_
  have lower := (e i).le_log
  have upper := (e i).log_le
  grind

@[poly high] theorem PolyA.log_exp {Γ : Ctx} {f : Γ.ι → ℝ} [∀ i, HasApp (f i)] (h : PolyA Γ fun i => app (f i)) :
    PolyA Γ fun i => app (Real.log (Real.exp (f i))) := h

@[poly high] theorem PolyA.log_pow {Γ : Ctx} {f : Γ.ι → ℝ} {n : Γ.ι → ℕ} [∀ i, HasApp (Real.log (f i))]
    (h : PolyA Γ fun i => app (Real.log (f i))) (hn : Poly Γ n) : PolyA Γ fun i => app (Real.log (f i ^ n i)) :=
  (natCast hn).mul h

section
variable {Γ : Ctx} {r y ε : Γ.ι → ℚ}

@[poly] theorem PolyA.log_ratRoot (n : ℕ) (hr : Poly Γ r) : PolyA Γ fun i => app (Real.log (ratRoot n (r i))) :=
  ((logRat hr).div_natCast (.const n)).log_exp

@[poly] theorem PBdR.log_ratRoot (n : ℕ) (hr : Poly Γ r) : PLog Γ fun i => ratRoot n (r i) :=
  (PLog.ratCast hr).div_natCast.log_exp

@[poly] theorem PolyU.placesFor (h : Poly Γ ε) : PolyU Γ fun i => placesFor (ε i) := h.rat_den.un_size

@[poly] theorem Poly.logWithin (hr : Poly Γ r) (h : Poly Γ ε) : Poly Γ fun i => logWithin (r i) (ε i) :=
  (PolyA.logRat hr).at (PolyU.placesFor h)

@[poly] theorem Poly.expWithin (hy : Poly Γ y) (hb : PBd Γ fun i => ⌈|y i|⌉₊) (h : Poly Γ ε) :
    Poly Γ fun i => expWithin (y i) (ε i) :=
  (PolyA.expRat hy (hb.of_le fun i => Nat.ceil_le.2 (mod_cast (le_abs_self _).trans (Nat.le_ceil |y i|)))).at
    (((un_const 2).un_mul (.of_bd hy.rat_abs.rat_natCeil hb)).un_add (PolyU.placesFor h))

end

section
variable {Γ : Ctx} {B : Γ.ι → ℝ} [∀ i, HasApp (log (B i))] (hB : PolyA Γ fun i => QL.app (log (B i)))
  (h : PLog Γ fun i => B i)
include hB h

/-- First remark after D.2: `B~` is computed in time polynomial in `|log B|`. -/
private theorem Poly.expWindow_app : Poly Γ fun i => expWindow (QL.app (log (B i)) 2) := by
  have exponent : PBd Γ fun i => ⌈|QL.app (log (B i)) 2 + 1 / 4|⌉₊ := by
    exact (h.abs.add .one).ceil.of_le fun i => Nat.ceil_le.2 (by logs [app_spec (log (B i)) 2])
  exact (const _).rat_mul (((hB.at (.un_const 2)).rat_add (const _)).expWithin exponent (const _))

@[poly] theorem Poly.simExp : Poly Γ fun i => simExp (B i) := (const 2).rat_clog (expWindow_app hB h)

omit hB in
theorem PBd.natAbs_simExp : PBd Γ fun i => (simExp (B i)).natAbs := by
  obtain ⟨n, hn, le⟩ := h.log_exp.near (x := fun i => simeq (B i)) fun i => near_simeq (B i)
  refine ((PBd.const 2).mul hn).of_le fun i => Nat.cast_le (α := ℝ).1 ?_
  have bound : |log (simeq (B i))| ≤ n i := le i
  rw [cast_simeq, log_zpow, abs_mul] at bound
  logs

@[poly] theorem PolyU.natAbs_simExp : PolyU Γ fun i => (simExp (B i)).natAbs :=
  (Poly.simExp hB h).un_natAbs (.natAbs_simExp h)

@[poly] theorem Poly.simeq : Poly Γ fun i => simeq (B i) :=
  (const 2).rat_zpow (simExp hB h) (PolyU.natAbs_simExp hB h).bd

@[poly] theorem Poly.simNat : Poly Γ fun i => simNat (B i) :=
  (const 2).nat_pow ((simExp hB h).un_toNat ((PolyU.natAbs_simExp hB h).bd.of_le fun _ => by omega))

end

/-- The logarithm is approximated by means of approximations of `B`. -/
theorem Poly.simeq_of_app {Γ : Ctx} {B : Γ.ι → ℝ} [∀ i, HasApp (B i)] (h : PLog Γ fun i => B i)
    (hB : PolyA Γ fun i => QL.app (B i)) (h0 : ∀ i, B i ≠ 0) : Poly Γ fun i => QL.simeq (B i) :=
  simeq (hB.log h0 h) h

end QL
