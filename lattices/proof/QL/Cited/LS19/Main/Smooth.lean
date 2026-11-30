/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.Lattice.LS19
import QL.Algebra.Ring.Integers
import QL.Algebra.Ring.Index
import QL.Data.Real.Fun
public import Mathlib.NumberTheory.SmoothNumbers
import QL.Data.Sizes.Rules
import Mathlib.NumberTheory.Chebyshev
import QL.NumberField.Order.Embeddings
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import QL.Poly.Basic
public import QL.Num.App.Functions
import QL.Num.Logs.Basic

/-! # Small primes whose powers are not one modulo a large prime (LS19, Section 15)

The count of smooth numbers (Corollary 15.3) is proved directly: the text that LS19 cites for it is not used. -/

public section

namespace QL.LS

open Real Finset

/-- An integer within less than `1` of `b(n)` (LS19, Algorithm 16.3 (ii)). -/
@[expose] noncomputable def logBoundNear (n : ℕ) : ℕ := if n < 3 then n + 1 else ⌊app (4 * log n ^ 2) 2 + 1 / 2⌋₊

/-- An integer within less than `1` of the largest `b(d)`, for `d` in the list (LS19, Algorithm 16.3 (ii)). -/
@[expose] noncomputable def logBoundsNear (l : List ℕ) : ℕ := (l.map logBoundNear).foldr max 0

variable {m n l : ℕ}

private theorem logBound_eq (hn : 1 ≤ n) : logBound n = if n < 3 then ((n + 1 : ℕ) : ℝ) else 4 * log n ^ 2 := by
  unfold logBound
  split_ifs <;> first | omega | rfl | norm_num [*]

theorem smallBound_mono (hm : 1 ≤ m) (le : m ≤ n) : smallBound m ≤ smallBound n := by
  have := Nat.pow_le_pow_left le 2
  unfold smallBound
  split_ifs with h h'
  · rfl
  · exact le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ n by omega) 2)
  · omega
  · exact this

theorem smallBound_le_sq (n : ℕ) : smallBound n ≤ n ^ 2 + 2 := by
  unfold smallBound
  split_ifs <;> omega

private theorem four_le_logBound (hn : 3 ≤ n) : 4 ≤ 4 * log n ^ 2 := by interval

theorem logBound_nonneg (n : ℕ) : 0 ≤ logBound n := by
  unfold logBound
  split_ifs <;> positivity

theorem logBound_mono (hm : 1 ≤ m) (le : m ≤ n) : logBound m ≤ logBound n := by
  rw [logBound_eq hm, logBound_eq (hm.trans le)]
  split_ifs with h h'
  · gcongr
  · exact le_trans (mod_cast by omega) (four_le_logBound (by omega))
  · omega
  · gcongr

theorem logBound_le (hn : 1 ≤ n) : logBound n ≤ smallBound n := by
  rw [logBound_eq hn, smallBound]
  split_ifs with h h'
  · simp [h']
  · obtain rfl : n = 2 := by omega
    norm_num
  · omega
  · logs [2 * log n ≤ n]

theorem abs_logBoundNear_sub_lt (hn : 1 ≤ n) : |logBoundNear n - logBound n| < 1 := by
  rw [logBound_eq hn, logBoundNear]
  split_ifs with h
  · simp
  logs [app_spec (4 * log n ^ 2) 2, four_le_logBound (not_lt.1 h)]

theorem logBoundNear_le (hn : 1 ≤ n) : logBoundNear n ≤ smallBound n := by
  have lt : (logBoundNear n : ℝ) < smallBound n + 1 := by
    linarith [(abs_lt.1 (abs_logBoundNear_sub_lt hn)).2, logBound_le hn]
  exact Nat.lt_succ_iff.1 (mod_cast lt)

theorem abs_logBoundsNear_sub_lt {l : List ℕ} (pos : ∀ d ∈ l, 0 < d) :
    |logBoundsNear l - (l.map logBound).foldr max 0| < 1 := by
  induction l with
  | nil => simp [logBoundsNear]
  | cons d l ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.1 pos
    change |((max (logBoundNear d) (logBoundsNear l) : ℕ) : ℝ) - max _ _| < 1
    rw [Nat.cast_max]
    exact (abs_max_sub_max_le_max ..).trans_lt (max_lt (abs_logBoundNear_sub_lt head) (ih tail))

section Time
variable {Γ : Ctx} {n : Γ.ι → ℕ}

@[poly] theorem polyU_smallBound (hn : PolyU Γ n) : PolyU Γ fun i => smallBound (n i) :=
  .of_bd (by poly [smallBound]) <| .of_le (n := fun i => n i ^ 2 + 2) (by poly) fun _ => smallBound_le_sq _

@[poly] theorem polyU_logBoundNear (hn : PolyU Γ n) : PolyU Γ fun i => logBoundNear (n i) := by
  have value : Poly Γ fun i => logBoundNear (n i) := by poly [logBoundNear]
  refine .of_bd value (.of_le (n := fun i => smallBound (n i) + 1) (by poly) fun i => ?_)
  rcases (n i).eq_zero_or_pos with h | h
  · simp [logBoundNear, h]
  · exact (logBoundNear_le h).trans (Nat.le_succ _)

@[poly] theorem polyU_logBoundsNear {l : Γ.ι → List ℕ} (hl : Poly Γ l) (hn : PolyU Γ n) (le : ∀ i, ∀ d ∈ l i, d ≤ n i) :
    PolyU Γ fun i => logBoundsNear (l i) := by
  have near_le (i) (d) (h : d ≤ n i) : logBoundNear d ≤ n i ^ 2 + 2 := by
    rcases d.eq_zero_or_pos with rfl | pos
    · simp [logBoundNear]
    · exact (logBoundNear_le pos).trans ((smallBound_le_sq d).trans (by gcongr))
  have max_le (i) (v : List ℕ) (h : ∀ x ∈ v, x ≤ n i ^ 2 + 2) : v.foldr max 0 ≤ n i ^ 2 + 2 :=
    List.max_le_of_forall_le v _ h
  have values : Poly Γ fun i => (l i).map logBoundNear :=
    hl.list_map (polyU_logBoundNear (.of_le .var hn.weaken fun p => le _ _ p.2.2)).toPoly
  have small : Small Γ (fun _ => ℕ) fun i s => s ≤ n i ^ 2 + 2 := by size
  have each (i) : ∀ x ∈ (l i).map logBoundNear, x ≤ n i ^ 2 + 2 :=
    List.forall_mem_map.2 fun d h => near_le i d (le i d h)
  refine .of_bd (values.foldr (.const 0) (by poly) (small.mono ?_)) (.of_le (by poly) fun i => max_le i _ (each i))
  rintro i _ ⟨u, v, split, rfl⟩
  exact max_le i v fun x hx => each i x (split ▸ List.mem_append_right u hx)

end Time

/-! ## Smooth numbers -/

section Smooth
open ArithmeticFunction hiding log
open Chebyshev

/-- In the triangle of the numbers `1 / ((n + 1) C(n, k))` each entry is the difference of two entries of the
column before. -/
private theorem succ_mul_choose_dvd {k M : ℕ} (hk : k ≤ n) (h : ∀ j ≤ n, j + 1 ∣ M) : (n + 1) * n.choose k ∣ M := by
  induction k generalizing n with
  | zero => simpa using h n le_rfl
  | succ k ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨u, hu⟩ := ih (n := n) (by omega) fun j hj => h j (by omega)
    obtain ⟨v, hv⟩ := ih (n := n + 1) (by omega) h
    have diagonal := Nat.add_one_mul_choose_eq n k
    have column := Nat.choose_mul_succ_eq n k
    zify [show k ≤ n + 1 by omega] at hu hv diagonal column ⊢
    refine ⟨u - v, mul_left_cancel₀ (by positivity : (k + 1 : ℤ) ≠ 0) ?_⟩
    linear_combination (n + 2) * hu - (n + 1 - k) * hv + (n + 2) * (u - v) * diagonal + (n + 2) * v * column

private theorem two_pow_le_lcmUpto (n : ℕ) : 2 ^ n ≤ Nat.lcmUpto (n + 1) :=
  calc 2 ^ n = ∑ k ∈ range (n + 1), n.choose k := (Nat.sum_range_choose n).symm
    _ ≤ (n + 1) * n.choose (n / 2) := by
      simpa using sum_le_card_nsmul (range (n + 1)) _ _ fun k _ => Nat.choose_le_middle k n
    _ ≤ Nat.lcmUpto (n + 1) := Nat.le_of_dvd (Nat.lcmUpto_pos _)
      (succ_mul_choose_dvd (n.div_le_self 2) fun j hj => Finset.dvd_lcm (f := id) (mem_Icc.2 (by omega)))

private theorem le_psi (t : ℕ) : (t - 1) * log 2 ≤ ψ t := by
  obtain _ | t := t
  · simp [log_nonneg]
  rw [psi_eq_log_lcmUpto]
  logs [two_pow_le_lcmUpto t]

variable {Y t : ℕ}

/-- A lower bound for `√(Y / q)` by a step function with the steps at `q = 4 Y / j²`. -/
private theorem steps_le {q : ℕ} (hq : q ∈ Ioc 0 Y) :
    1 + ∑ j ∈ Icc 3 9, (if q ≤ 4 * Y / j ^ 2 then (1 / 2 : ℝ) else 0) ≤ √Y / √q := by
  obtain ⟨pos, le⟩ := mem_Ioc.1 hq
  have sub : {j ∈ Icc 3 9 | q ≤ 4 * Y / j ^ 2} ⊆ Icc 3 ⌊2 * (√Y / √q)⌋₊ := by
    intro j hj
    obtain ⟨range, step⟩ := mem_filter.1 hj
    have three_le := (mem_Icc.1 range).1
    exact mem_Icc.2 ⟨three_le, Nat.le_floor (by logs [(Nat.le_div_iff_mul_le (by positivity)).1 step])⟩
  have card_le : #{j ∈ Icc 3 9 | q ≤ 4 * Y / j ^ 2} + 2 ≤ ⌊2 * (√Y / √q)⌋₊ := by
    have := card_le_card sub
    have : 2 ≤ ⌊2 * (√Y / √q)⌋₊ := Nat.le_floor (by logs)
    rw [Nat.card_Icc] at *
    omega
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  logs

/-- The step at `q = 4 Y / j²` contributes half of Chebyshev's `ψ(4 Y / j²)`. -/
private theorem le_sum_step {j : ℕ} (hj : j ∈ Icc 3 9) :
    (2 * Y / j ^ 2 - 1) * log 2 ≤ ∑ q ∈ Ioc 0 Y, Λ q * if q ≤ 4 * Y / j ^ 2 then (1 / 2 : ℝ) else 0 := by
  have three_le := (mem_Icc.1 hj).1
  have le : 4 * Y / j ^ 2 ≤ Y := Nat.div_le_of_le_mul (Nat.mul_le_mul_right Y (by nlinarith))
  have cut : {q ∈ Ioc 0 Y | q ≤ 4 * Y / j ^ 2} = Ioc 0 (4 * Y / j ^ 2) := by
    ext q
    simp only [mem_filter, mem_Ioc]
    omega
  have floor : (4 * Y / j ^ 2 : ℝ) < (4 * Y / j ^ 2 : ℕ) + 1 := by logs
  calc (2 * Y / j ^ 2 - 1) * log 2 = (4 * Y / j ^ 2 - 1 - 1) * log 2 * (1 / 2) := by ring
    _ ≤ (((4 * Y / j ^ 2 : ℕ) : ℝ) - 1) * log 2 * (1 / 2) := by gcongr; linarith
    _ ≤ ψ (4 * Y / j ^ 2 : ℕ) * (1 / 2) := by gcongr; exact le_psi _
    _ = _ := by simp only [mul_ite, mul_zero, ← sum_filter, cut, psi, Nat.floor_natCast, sum_mul]

private theorem sqrt_le_sum (hY : 64 ≤ Y) : √(Y + 1) ≤ ∑ q ∈ Ioc 0 Y, Λ q / √q := by
  have root_pos : 0 < √(Y : ℝ) := by positivity
  have large : (64 : ℝ) ≤ Y := mod_cast hY
  refine le_of_mul_le_mul_left ?_ root_pos
  calc √Y * √(Y + 1) ≤ Y + 1 / 2 := by logs [(Y * (Y + 1) : ℝ) ≤ (Y + 1 / 2) ^ 2]
    _ ≤ (Y - 1) * log 2 + ∑ j ∈ Icc 3 9, (2 * Y / (j : ℕ) ^ 2 - 1) * log 2 := by
        rw [← sum_mul, ← add_mul]
        have sum_eq : ∑ j ∈ Icc 3 9, (2 * Y / (j : ℕ) ^ 2 - 1 : ℝ) = 3680282 / 6350400 * Y - 7 := by
          simp only [show Icc 3 9 = {3, 4, 5, 6, 7, 8, 9} from rfl]
          simp
          ring
        rw [sum_eq]
        nlinarith [log_two_gt_d9]
    _ ≤ ψ Y + ∑ j ∈ Icc 3 9, ∑ q ∈ Ioc 0 Y, Λ q * if q ≤ 4 * Y / j ^ 2 then (1 / 2 : ℝ) else 0 :=
        add_le_add (le_psi Y) (sum_le_sum fun j => le_sum_step)
    _ = ∑ q ∈ Ioc 0 Y, Λ q * (1 + ∑ j ∈ Icc 3 9, if q ≤ 4 * Y / j ^ 2 then (1 / 2 : ℝ) else 0) := by
        simp only [mul_add, mul_one, sum_add_distrib, mul_sum, psi, Nat.floor_natCast]
        rw [sum_comm]
    _ ≤ ∑ q ∈ Ioc 0 Y, Λ q * (√Y / √q) := sum_le_sum fun q hq => by gcongr; exact steps_le hq
    _ = √Y * ∑ q ∈ Ioc 0 Y, Λ q / √q := by
        rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring

/-- The number `ψ(t, Y)` of LS19, Definition 15.1: positive integers up to `t` without prime factors above `Y`. -/
@[expose] def smoothCount (t Y : ℕ) : ℕ := #(t.smoothNumbersUpTo (Y + 1))

private theorem min_le_smoothCount (t Y : ℕ) : min t Y ≤ smoothCount t Y := by
  rw [← Nat.sub_zero (min t Y), ← Nat.card_Ioc]
  refine card_le_card fun m hm => ?_
  obtain ⟨pos, le⟩ := mem_Ioc.1 hm
  exact Nat.mem_smoothNumbersUpTo.2 ⟨by omega, Nat.mem_smoothNumbers_of_lt pos (by omega)⟩

private theorem smoothCount_div_le {q : ℕ} (hq : q ∈ Ioc 0 Y) :
    smoothCount (t / q) Y ≤ #{m ∈ t.smoothNumbersUpTo (Y + 1) | q ∣ m} := by
  obtain ⟨pos, le⟩ := mem_Ioc.1 hq
  refine card_le_card_of_injOn (q * ·) (fun m hm => ?_) fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left pos
  obtain ⟨m_le, smooth⟩ := Nat.mem_smoothNumbersUpTo.1 hm
  refine mem_filter.2 ⟨Nat.mem_smoothNumbersUpTo.2 ⟨?_, ?_⟩, dvd_mul_right ..⟩
  · exact (Nat.mul_le_mul_left q m_le).trans (Nat.mul_div_le t q)
  · exact Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt pos (by omega)) smooth

/-- The logarithms of the smooth numbers are summed by prime powers. -/
private theorem sum_le_smoothCount_mul_log :
    ∑ q ∈ Ioc 0 Y, Λ q * smoothCount (t / q) Y ≤ smoothCount t Y * log t :=
  calc ∑ q ∈ Ioc 0 Y, Λ q * smoothCount (t / q) Y
      ≤ ∑ q ∈ Ioc 0 Y, Λ q * #{m ∈ t.smoothNumbersUpTo (Y + 1) | q ∣ m} :=
        sum_le_sum fun q hq => by gcongr; exact smoothCount_div_le hq
    _ = ∑ m ∈ t.smoothNumbersUpTo (Y + 1), ∑ q ∈ Ioc 0 Y with q ∣ m, Λ q := by
        simp only [card_filter, Nat.cast_sum, mul_sum, sum_filter]
        rw [sum_comm]
        simp
    _ ≤ ∑ m ∈ t.smoothNumbersUpTo (Y + 1), log t := by
        refine sum_le_sum fun m hm => ?_
        obtain ⟨le, smooth⟩ := Nat.mem_smoothNumbersUpTo.1 hm
        have pos := Nat.pos_of_ne_zero smooth.1
        have sub : {q ∈ Ioc 0 Y | q ∣ m} ⊆ m.divisors := fun q hq =>
          Nat.mem_divisors.2 ⟨(mem_filter.1 hq).2, smooth.1⟩
        calc _ ≤ ∑ q ∈ m.divisors, Λ q := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => vonMangoldt_nonneg
          _ = log m := vonMangoldt_sum
          _ ≤ log t := by gcongr
    _ = smoothCount t Y * log t := by simp [smoothCount]

/-- Induction on `t`: for `t ≥ Y²` the counts up to `t / q` are weighted by `Λ(q)`. -/
private theorem sqrt_le_smoothCount (hY : 64 ≤ Y) (two_le : 2 ≤ t) (log_le : log t ≤ √(Y + 1)) :
    √(t + 1) ≤ smoothCount t Y := by
  induction t using Nat.strong_induction_on with | _ t ih =>
  rcases lt_or_ge t (Y * Y) with small | large
  · have sq : t + 1 ≤ min t Y ^ 2 := by rcases min_cases t Y with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> nlinarith
    exact sqrt_le_iff.2 ⟨by positivity, mod_cast sq.trans (Nat.pow_le_pow_left (min_le_smoothCount t Y) 2)⟩
  have each (q) (hq : q ∈ Ioc 0 Y) : √(t + 1) * (Λ q / √q) ≤ Λ q * smoothCount (t / q) Y := by
    obtain ⟨pos, le⟩ := mem_Ioc.1 hq
    obtain rfl | ne := eq_or_ne q 1
    · simp
    have le_div : Y ≤ t / q := (Nat.le_div_iff_mul_le pos).2 ((Nat.mul_le_mul_left Y le).trans large)
    have div_lt : t / q < t := Nat.div_lt_self (by omega) (by omega)
    have floor : (t + 1 : ℝ) / q ≤ (t / q : ℕ) + 1 := by logs [Nat.lt_mul_of_div_lt (Nat.lt_succ_self (t / q)) pos]
    have div_pos : 0 < t / q := by omega
    calc √(t + 1) * (Λ q / √q) = Λ q * √((t + 1) / q) := by rw [sqrt_div (by positivity)]; ring
      _ ≤ Λ q * √((t / q : ℕ) + 1) := by gcongr
      _ ≤ Λ q * smoothCount (t / q) Y := by
        gcongr
        exact ih _ div_lt (by omega) (le_trans (by gcongr) log_le)
  refine le_of_mul_le_mul_right ?_ (log_pos (x := t) (mod_cast two_le))
  calc √(t + 1) * log t ≤ √(t + 1) * ∑ q ∈ Ioc 0 Y, Λ q / √q := by gcongr; exact log_le.trans (sqrt_le_sum hY)
    _ ≤ ∑ q ∈ Ioc 0 Y, Λ q * smoothCount (t / q) Y := by
      rw [mul_sum]
      exact sum_le_sum each
    _ ≤ smoothCount t Y * log t := sum_le_smoothCount_mul_log

private theorem lt_logBound_of_small (hn : 3 ≤ n) (small : n < 55) : n + 1 ≤ 4 * log n ^ 2 := by
  have table : 25 * (n + 1) ≤ 12 * Nat.log 2 (n ^ 2) ^ 2 := by interval_cases n <;> norm_num
  logs [0.693 * Nat.log 2 (n ^ 2) ≤ 2 * log n]

private theorem le_logBound_of_large (large : 55 ≤ n) : 64 ≤ 4 * log n ^ 2 := by interval

/-- LS19, Corollary 15.3. -/
theorem lt_smoothCount (hn : 0 < n) : n < smoothCount (smallBound n) ⌊logBound n⌋₊ := by
  have of_lt (lt : n + 1 ≤ logBound n) : n < smoothCount (smallBound n) ⌊logBound n⌋₊ := by
    have floor : n + 1 ≤ ⌊logBound n⌋₊ := Nat.le_floor (mod_cast lt)
    have : n + 1 ≤ smallBound n := mod_cast lt.trans (logBound_le hn)
    exact (le_min this floor).trans (min_le_smoothCount ..)
  rcases lt_or_ge n 3 with tiny | three_le
  · exact of_lt (by simp [logBound_eq hn, tiny])
  have b_eq : logBound n = 4 * log n ^ 2 := (logBound_eq hn).trans (ite_eq_right three_le.not_gt)
  rcases lt_or_ge n 55 with small | large
  · exact of_lt (b_eq ▸ lt_logBound_of_small three_le small)
  have log_le : log (n ^ 2 : ℕ) ≤ √(⌊logBound n⌋₊ + 1) :=
    le_sqrt_of_sq_le (le_trans (by logs) (Nat.lt_floor_add_one _).le)
  have root_le := sqrt_le_smoothCount (Nat.le_floor (b_eq ▸ mod_cast le_logBound_of_large large)) (by nlinarith) log_le
  rw [smallBound, ite_eq_right (by omega)]
  logs [(n : ℝ) < √((n ^ 2 : ℕ) + 1)]

end Smooth

/-! ## Primes and prime ideals -/

private theorem pow_modEq_one {a : ℕ} (ne : a ≠ 0) (h : ∀ p, p.Prime → p ∣ a → p ^ n ≡ 1 [MOD l]) :
    a ^ n ≡ 1 [MOD l] := by
  induction a using Nat.recOnMul with
  | zero => exact (ne rfl).elim
  | one => rw [one_pow]
  | prime p hp => exact h p hp dvd_rfl
  | mul a b iha ihb =>
    rw [mul_pow]
    exact (iha (left_ne_zero_of_mul ne) fun p hp dvd => h p hp (dvd.mul_right b)).mul
      (ihb (right_ne_zero_of_mul ne) fun p hp dvd => h p hp (dvd.mul_left a))

/-- LS19, Proposition 15.4: a prime that divides `h ^ n - 1` for all `0 < h ≤ b(n)` is less than `c(n)`. -/
theorem lt_smallBound (hn : 0 < n) (hl : l.Prime) (h : ∀ h : ℕ, 0 < h → h ≤ logBound n → h ^ n ≡ 1 [MOD l]) :
    l < smallBound n := by
  have := Fact.mk hl
  set S := (smallBound n).smoothNumbersUpTo (⌊logBound n⌋₊ + 1)
  have root (a) (ha : a ∈ S) : (a : ZMod l) ∈ (Polynomial.nthRoots n (1 : ZMod l)).toFinset := by
    obtain ⟨ne, smooth⟩ := (Nat.mem_smoothNumbersUpTo.1 ha).2
    have pow : a ^ n ≡ 1 [MOD l] := pow_modEq_one ne fun p hp dvd => h p hp.pos <|
      (Nat.le_floor_iff (logBound_nonneg n)).1 (Nat.lt_succ_iff.1 (Nat.mem_smoothNumbers'.1 ⟨ne, smooth⟩ p hp dvd))
    simpa [hn] using (ZMod.natCast_eq_natCast_iff ..).2 pow
  have fewer : #(Polynomial.nthRoots n (1 : ZMod l)).toFinset < #S :=
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n 1)).trans_lt (lt_smoothCount hn)
  obtain ⟨s, hs, t, ht, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to fewer root
  have bounds (a) (ha : a ∈ S) : 0 < a ∧ a ≤ smallBound n :=
    have ⟨le, smooth⟩ := Nat.mem_smoothNumbersUpTo.1 ha
    ⟨Nat.pos_of_ne_zero smooth.1, le⟩
  have dvd : (l : ℤ) ∣ t - s := Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff ..).1 same)
  have := Int.le_abs_of_dvd (by omega) dvd
  have := bounds s hs
  have := bounds t ht
  rcases abs_cases (t - s : ℤ) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega

/-- LS19, Corollary 15.5. -/
theorem exists_prime_pow_not_modEq (hn : 0 < n) (hl : l.Prime) (lt : smallBound n < l) :
    ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ logBound n ∧ ¬p ^ n ≡ 1 [MOD l] := by
  by_contra! all
  refine lt.not_gt (lt_smallBound hn hl fun h pos le => ?_)
  refine pow_modEq_one pos.ne' fun p hp dvd => all p hp (le_trans ?_ le)
  exact_mod_cast Nat.le_of_dvd pos dvd

/-- A finite module has a composition series; the orders of the factors `A / 𝔭` multiply to the order of the module. -/
private theorem exists_prime_not_modEq {A : Type} [CommRing A] [IsNoetherianRing A] {p : A} (M : Type)
    [AddCommGroup M] [Module A M] [fin : Module.Finite A M] (killed : ∀ x : M, p • x = 0)
    (h : ¬Nat.card M ≡ 1 [MOD l]) : ∃ 𝔭 : Ideal A, 𝔭.IsPrime ∧ p ∈ 𝔭 ∧ ¬Submodule.cardQuot 𝔭 ≡ 1 [MOD l] := by
  induction fin using IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
  | subsingleton N => exact (h (by rw [Nat.card_unique])).elim
  | quotient N 𝔭 e =>
    refine ⟨𝔭.1, 𝔭.2, ?_, by rwa [Submodule.cardQuot_apply, ← Nat.card_congr e.toEquiv]⟩
    have := congrArg e (killed (e.symm 1))
    rwa [map_smul, e.apply_symm_apply, map_zero, ← Algebra.algebraMap_eq_smul_one, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem] at this
  | exact N₁ N₂ N₃ f g inj surj exact ih₁ ih₃ =>
    have card : Nat.card N₂ = Nat.card N₁ * Nat.card N₃ := by
      rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.ker g), exact.linearMap_ker_eq,
        Nat.card_congr (LinearEquiv.ofInjective f inj).toEquiv, ← exact.linearMap_ker_eq,
        Nat.card_congr (g.quotKerEquivOfSurjective surj).toEquiv]
    by_cases first : Nat.card N₁ ≡ 1 [MOD l]
    · refine ih₃ (fun x => ?_) fun last => h (card ▸ first.mul last)
      obtain ⟨y, rfl⟩ := surj x
      rw [← map_smul, killed, map_zero]
    · exact ih₁ (fun x => inj (by rw [map_smul, killed, map_zero])) first

/-- LS19, Proposition 15.6. -/
theorem exists_maximal_not_modEq {A : Type} [CommRing A] [Module.Free ℤ A] [Module.Finite ℤ A]
    (hn : 0 < Module.finrank ℤ A) (hl : l.Prime) (lt : smallBound (Module.finrank ℤ A) < l) :
    ∃ (𝔭 : Ideal A) (p : ℕ), 𝔭.IsMaximal ∧ p.Prime ∧ (p : A) ∈ 𝔭 ∧ (p : ℝ) ≤ logBound (Module.finrank ℤ A) ∧
      ¬Submodule.cardQuot 𝔭 ≡ 1 [MOD l] := by
  obtain ⟨p, hp, le, ne⟩ := exists_prime_pow_not_modEq hn hl lt
  have : IsNoetherianRing A := .of_finite ℤ A
  obtain ⟨𝔭, prime, mem, h⟩ := exists_prime_not_modEq (l := l) (p := (p : A)) (A ⧸ Ideal.span {(p : A)})
    (fun x => by
      rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul])
    (by rwa [← Submodule.cardQuot_apply, cardQuot_span_natCast])
  exact ⟨𝔭, p, isMaximal_of_natCast_mem hp.pos mem, hp, mem, le, h⟩

end QL.LS
