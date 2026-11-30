/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Rat
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import QL.Num.Logs.Basic

/-! # Real numbers with a polynomial bound, or with polynomially many digits -/

public section

namespace QL

open Real

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {f g : Γ.ι → ℝ} {n : Γ.ι → ℕ} {q : Γ.ι → ℚ}

section Estimates
variable {x : ℝ} {m : ℕ}

private theorem abs_log_le (lower : 2⁻¹ ^ m ≤ |x|) (upper : |x| ≤ 2 ^ m) : |log x| ≤ m := by
  rw [← log_abs]
  logs

private theorem mem_of_abs_log_le (h0 : x ≠ 0) (h : |log x| ≤ m) : 2⁻¹ ^ (m * 2) ≤ |x| ∧ |x| ≤ 2 ^ (m * 2) := by
  rw [← log_abs] at h
  logs [abs_pos.2 h0]

end Estimates

/-! ## Polynomial bounds -/

/-- `|f i|` is polynomially bounded. -/
@[expose] def PBdR (Γ : Ctx) (f : Γ.ι → ℝ) : Prop := Γ.Bdd fun i n => |f i| ≤ n

namespace PBdR

theorem of_le (h : PBdR Γ g) (e : ∀ i, |f i| ≤ |g i|) : PBdR Γ f := h.imp fun i _ => (e i).trans

local_rules [congr, le, weaken, weakenSub] PBdR

theorem of_abs_le (c : ℕ) (h : ∀ i, |f i| ≤ c) : PBdR Γ f := ⟨_, .const c, h⟩

@[poly] theorem zero : PBdR Γ fun _ => 0 := of_abs_le 0 (by simp)

@[poly] theorem one : PBdR Γ fun _ => 1 := of_abs_le 1 (by simp)

@[poly] theorem ofNat (c : ℕ) [c.AtLeastTwo] : PBdR Γ fun _ => ofNat(c) := of_abs_le c fun _ => (Nat.abs_cast c).le

@[poly] theorem natCast (h : PBd Γ n) : PBdR Γ fun i => n i := ⟨_, h, fun _ => (Nat.abs_cast _).le⟩

@[poly] theorem add (h : PBdR Γ f) (h' : PBdR Γ g) : PBdR Γ fun i => f i + g i :=
  h.map₂ h' (fun _ m n le le' => by grw [abs_add_le, le, le', Nat.cast_add m n]) .add

@[poly] theorem neg (h : PBdR Γ f) : PBdR Γ fun i => -f i := h.of_le fun _ => (abs_neg _).le

@[poly] theorem sub (h : PBdR Γ f) (h' : PBdR Γ g) : PBdR Γ fun i => f i - g i :=
  (h.add h'.neg).congr fun _ => (sub_eq_add_neg ..).symm

@[poly] theorem mul (h : PBdR Γ f) (h' : PBdR Γ g) : PBdR Γ fun i => f i * g i :=
  h.map₂ h' (fun _ m n le le' => by grw [abs_mul, le, le', Nat.cast_mul m n]) .mul

@[poly] theorem pow (h : PBdR Γ f) (c : ℕ) : PBdR Γ fun i => f i ^ c :=
  h.map (fun _ n le => by grw [abs_pow, le, Nat.cast_pow n c]) (·.pow c)

@[poly] theorem abs (h : PBdR Γ f) : PBdR Γ fun i => |f i| := h.of_le fun _ => (abs_abs _).le

@[poly] theorem max (h : PBdR Γ f) (h' : PBdR Γ g) : PBdR Γ fun i => max (f i) (g i) :=
  (h.abs.add h'.abs).of_le fun i => by grind

@[poly] theorem sqrt (h : PBdR Γ f) : PBdR Γ fun i => √(f i) :=
  (h.abs.add one).of_le fun _ =>
    (abs_of_nonneg (sqrt_nonneg _)).trans_le ((sqrt_le_abs_add_one _).trans (le_abs_self _))

@[poly] theorem div (h : PBdR Γ f) (h' : ∀ i, g i = 0 ∨ 1 ≤ |g i|) : PBdR Γ fun i => f i / g i := by
  refine h.of_le fun i => ?_
  obtain zero | one_le := h' i
  · simp [zero]
  · rw [abs_div]
    exact div_le_self (abs_nonneg _) one_le

@[poly high] theorem div_natCast (h : PBdR Γ f) : PBdR Γ fun i => f i / n i := by
  refine h.div fun i => ?_
  rw [Nat.abs_cast]
  norm_cast
  omega

@[poly high] theorem div_ofNat (h : PBdR Γ f) (c : ℕ) [c.AtLeastTwo] : PBdR Γ fun i => f i / ofNat(c) :=
  h.div_natCast (n := fun _ => c)

@[poly] theorem ceil (h : PBdR Γ f) : PBd Γ fun i => ⌈f i⌉₊ :=
  have ⟨_, hn, le⟩ := h
  hn.of_le fun i => Nat.ceil_le.2 ((le_abs_self _).trans (le i))

theorem of_mem_Icc (h : PBdR Γ g) (e : ∀ i, 0 ≤ f i ∧ f i ≤ g i) : PBdR Γ f :=
  h.of_le fun i => abs_le_abs_of_nonneg (e i).1 (e i).2

end PBdR

/-! ## Numbers of polynomial bit length -/

/-- `|f i| ≤ 2 ^ m i` for a polynomially bounded `m`. -/
@[expose] def PExp (Γ : Ctx) (f : Γ.ι → ℝ) : Prop := Γ.Bdd fun i m => |f i| ≤ 2 ^ m

namespace PExp

theorem of_le (h : PExp Γ g) (le : ∀ i, |f i| ≤ |g i|) : PExp Γ f := h.imp fun i _ => (le i).trans

local_rules PExp

@[poly] theorem natCast (h : PBd Γ n) : PExp Γ fun i => n i :=
  ⟨n, h, fun _ => (Nat.abs_cast _).trans_le (Nat.cast_le_two_pow _)⟩

@[poly] theorem mul (h : PExp Γ f) (h' : PExp Γ g) : PExp Γ fun i => f i * g i :=
  h.map₂ h' (fun _ a b le le' => by grw [abs_mul, le, le', pow_add _ a b]) .add

@[poly] theorem pow (h : PExp Γ f) (hn : PBd Γ n) : PExp Γ fun i => f i ^ n i :=
  h.map (fun i a le => by grw [abs_pow, le, pow_mul _ a (n i)]) (·.mul hn)

@[poly] theorem add (h : PExp Γ f) (h' : PExp Γ g) : PExp Γ fun i => f i + g i :=
  (h.and h').map (fun _ m le => by grw [abs_add_le, le.1, le.2, pow_succ _ m, mul_two]) (·.add (.const 1))

theorem of_abs_le (c : ℕ) (h : ∀ i, |f i| ≤ 2 ^ c) : PExp Γ f := ⟨_, .const c, h⟩

/-- An approximation has at most one binary digit more. -/
theorem near {k : Γ.ι → ℕ} (h : PExp Γ f) (e : ∀ i, |g i - f i| ≤ 2⁻¹ ^ k i) : PExp Γ g :=
  h.map (fun i _ => norm_le_two_pow_succ (E := ℝ) (e i)) (·.add (.const 1))

end PExp

/-! ## Numbers that are neither too large nor too small -/

/-- The logarithm of `|f i|` is polynomially bounded. -/
abbrev PLog (Γ : Ctx) (f : Γ.ι → ℝ) : Prop := PBdR Γ fun i => log (f i)

namespace PLog

theorem of_pow (h : PBd Γ n) (e : ∀ i, f i = 0 ∨ 2⁻¹ ^ n i ≤ |f i| ∧ |f i| ≤ 2 ^ n i) :
    PLog Γ f := by
  refine ⟨_, h, fun i => ?_⟩
  obtain zero | ⟨lower, upper⟩ := e i
  · simp [zero]
  · exact abs_log_le lower upper

/-- The logarithm of a number with a lower and an upper bound. -/
theorem of_between (hn : PBd Γ n) (lower : ∀ i, 2⁻¹ ^ n i ≤ |f i|) (upper : PExp Γ f) : PLog Γ f :=
  have ⟨_, hm, upper⟩ := upper
  of_pow (hn.add hm) fun i => .inr ⟨(half_pow_le le_self_add).trans (lower i),
    (upper i).trans (pow_le_pow_right₀ one_le_two le_add_self)⟩

@[poly high] theorem ratCast (h : Poly Γ q) : PLog Γ fun i => q i := by
  refine of_pow h.leafCount fun i => (eq_or_ne (q i) 0).imp (by simp) fun h0 => ⟨?_, ?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).2 (inv_two_pow_leafCount_lt_abs h0).le
  · simpa using (Rat.cast_le (K := ℝ)).2 (rat_abs_lt_two_pow_leafCount _).le

@[poly high] theorem natCast (h : Poly Γ n) : PLog Γ fun i => n i := by simpa using ratCast h.rat_natCast

@[poly high] theorem _root_.QL.PBdR.log_exp (h : PBdR Γ f) : PLog Γ fun i => Real.exp (f i) := by simpa [PLog]

@[poly high] theorem mul (h : PLog Γ f) (h' : PLog Γ g) :
    PLog Γ fun i => f i * g i := by
  refine (h.abs.add h'.abs).of_le fun i => le_trans ?_ (le_abs_self _)
  by_cases f i = 0 <;> by_cases g i = 0 <;> simp [*, Real.log_mul, abs_add_le]

@[poly high] theorem inv (h : PLog Γ f) : PLog Γ fun i => (f i)⁻¹ := by simpa [PLog] using h.neg

@[poly high] theorem div (h : PLog Γ f) (h' : PLog Γ g) :
    PLog Γ fun i => f i / g i := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

@[poly high] theorem pow (h : PLog Γ f) (hn : PBd Γ n) : PLog Γ fun i => f i ^ n i := by
  simpa [PLog] using (PBdR.natCast hn).mul h

@[poly high] theorem rpow (h : PLog Γ f) (h0 : ∀ i, 0 < f i) (h' : PBdR Γ g) :
    PLog Γ fun i => f i ^ g i :=
  (h'.mul h).congr fun i => (Real.log_rpow (h0 i) _).symm

@[poly high] theorem sqrt (h : PLog Γ f) : PLog Γ fun i => √(f i) := by
  refine h.of_le fun i => ?_
  obtain nonneg | nonpos := le_total 0 (f i)
  · rw [Real.log_sqrt nonneg, abs_div, abs_two]
    exact half_le_self (abs_nonneg _)
  · simp [sqrt_eq_zero_of_nonpos nonpos]

@[poly high] theorem one : PLog Γ fun _ => 1 := by simpa [PLog] using PBdR.zero

@[poly high] theorem ofNat (c : ℕ) [c.AtLeastTwo] : PLog Γ fun _ => ofNat(c) := natCast (.const c)

@[poly high] theorem pi : PLog Γ fun _ => π := by
  refine of_pow (.const 2) fun _ => .inr ?_
  rw [abs_of_pos pi_pos]
  constructor <;> linarith [pi_le_four, two_le_pi]

@[poly high] theorem log (h : PLog Γ f) (h2 : ∀ i, 2 ≤ f i) : PLog Γ fun i => Real.log (f i) :=
  (h.add .one).of_le fun i => abs_log_log_le (h2 i)

/-- A number with a bounded logarithm lies between `2^(-n)` and `2^n`. -/
theorem exists_pow (h : PLog Γ f) :
    Γ.Bdd fun i n => f i ≠ 0 → 2⁻¹ ^ n ≤ |f i| ∧ |f i| ≤ 2 ^ n :=
  h.map (fun _ _ le h0 => mem_of_abs_log_le h0 le) (·.mul (.const 2))

@[poly high] theorem of_bd (h : PBd Γ n) : PLog Γ fun i => n i :=
  (PBdR.natCast h).of_mem_Icc fun _ => ⟨log_natCast_nonneg _, log_le_self (Nat.cast_nonneg _)⟩

@[poly high] theorem one_add (h : PBd Γ n) : PLog Γ fun i => 1 + n i := by
  simpa using of_bd ((PBd.const 1).add h)

theorem mono (h : PLog Γ g) (e : ∀ i, 1 ≤ f i ∧ f i ≤ g i) : PLog Γ f :=
  h.of_mem_Icc fun i => ⟨log_nonneg (e i).1, log_le_log (one_pos.trans_le (e i).1) (e i).2⟩

@[poly] theorem logb_two (h : PLog Γ f) : PBdR Γ fun i => Real.logb 2 (f i) := by
  refine ((PBdR.ofNat 2).mul h).of_le fun i => ?_
  rw [logb, abs_div, abs_mul, abs_of_pos (log_pos one_lt_two), div_le_iff₀ (log_pos one_lt_two), abs_two,
    mul_right_comm]
  exact le_mul_of_one_le_left (abs_nonneg _) (by num)

end PLog

end QL
