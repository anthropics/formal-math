/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Followed
public import QL.Cited.Reg09.Classical.Verify
import QL.Cited.Reg09.Eff.LWE
import QL.Close.Party.Code
import QL.Algo.Lattice.LweDigits
import QL.Prob.Test.Solvers
import QL.Prob.Test.Planted
import QL.Num.Logs.Basic
import QL.Lattice.Lwe.Test

/-! # The hypotheses of the uniform forms of [Reg09, Theorem 3.1] and [PRS17, Theorem 5.1] can hold

No algorithm for `LWE` in this range is known whose time is polynomial in the rank. But the time may be polynomial in
the number of digits of the samples too: if they have more than `q^n` digits, all secrets can be tried. -/

public section

namespace QL.Reg09

open Common Cryptography Real

attribute [local instance] enumZMod in
/-- The first candidate that passes the test of [Reg09, Lemma 3.6]. -/
@[expose] noncomputable def search {n m q p : ℕ} [NeZero q] (z : Samples (ZMod q) (ZMod (2 ^ p)) m n) : Secret n q :=
  ((Enumeration.list : List (Secret n q)).find? (passes · (rows z))).getD 0

/-- With enough samples, the secret is the only candidate that passes the test. -/
theorem le_pr_search {n m q p b : ℕ} [NeZero q] {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) (hp : 10 ≤ p) (hq : q ≤ 2 ^ b)
    (hm : 20000 * (b * n + 2) ≤ m) (s : Secret n q) :
    2 / 3 ≤ ((lweTorusAt m q p α s).bind fun z => .pure (some (search z))).prob {o | o = some s} := by
  have some_test_errs (z : Samples (ZMod q) (ZMod (2 ^ p)) m n) (missed : search z ≠ s) :
      ∃ s', passes s' (rows z) ≠ decide (s = s') := by
    by_contra! correct
    let _ := enumZMod q
    obtain ⟨s', found⟩ := Option.isSome_iff_exists.1
      ((List.find?_isSome (p := (passes · (rows z)))).2 ⟨s, Enumeration.complete s, by simp [correct]⟩)
    have passing : passes s' (rows z) := List.find?_some (p := (passes · (rows z))) found
    have same : s = s' := of_decide_eq_true (correct s' ▸ passing)
    exact missed (by rw [search, found, same]; rfl)
  have missed : (lweTorusAt m q p α s).prob {z | search z = s}ᶜ ≤ 1 / 3 :=
    calc _ ≤ ∑ s', (lweTorusAt m q p α s).prob {z | passes s' (rows z) ≠ decide (s = s')} :=
          PMF.pr_le_sum_of_subset _ some_test_errs
      _ ≤ ∑ _ : Secret n q, exp (-m / 20000) := Finset.sum_le_sum fun s' _ => pr_passes_rows_ne h0 h1.le hp s s'
      _ = q ^ n * exp (-m / 20000) := by simp
      _ ≤ 1 / 3 := by logs
  rw [PMF.pr_compl] at missed
  calc 2 / 3 ≤ (lweTorusAt m q p α s).prob {z | search z = s} := by linarith
    _ = ((lweTorusAt m q p α s).map fun z => some (search z)).prob {o | o = some s} := by
      rw [PMF.pr_map]
      exact congrArg _ (Set.ext fun z => by simp)

open Classical in
/-- The test whether some secret explains the rounded samples. -/
private noncomputable def tester (n m q p : ℕ) : PRS17.Test n m q p := fun x =>
  .pure (some (decide (x ∈ mapSnd (roundDigits q) ⁻¹' Explained n m q (q / 8))))

section
variable {m q p : ℕ → ℕ} [∀ n, NeZero (q n)] {a : ℕ → ℚ} (hm : ∀ n, 0 < m n) (long : ∀ n, q n ^ n + q n ≤ p n)
include hm long

attribute [local instance] enumZMod in
/-- The samples are so long that the numbers can be written in unary and all secrets can be listed. -/
private theorem polys_long : let Γ := Ctx.given (handed m q p a)
    Poly Γ (·.2) ∧ PolyU Γ (fun y => q y.1) ∧ PolyU Γ (fun y => p y.1) ∧ PolyEnum Γ fun y => Secret y.1 (q y.1) := by
  intro Γ
  have input : Poly Γ (handed m q p a) := .given
  have digits : PBd Γ fun y => p y.1 := input.snd.leafCount.of_le fun y =>
    calc p y.1 ≤ (2 ^ p y.1).size := by rw [Nat.size_pow]; omega
      _ ≤ leafCount (y.2.2 ⟨0, hm _⟩) := (size_lt_leafCount _).le.trans (Nat.le_add_right ..)
      _ ≤ leafCount y.2 := (leafCount_apply_le ..).trans (Nat.le_add_left ..)
  have modulus : PolyU Γ fun y => q y.1 :=
    .of_bd input.fst.snd.snd.fst (digits.of_le fun y => (Nat.le_add_left ..).trans (long _))
  refine ⟨input.snd, modulus, .of_bd input.fst.snd.snd.snd.fst digits,
    .pi (.fin (.of_unary input.fst.fst)) (polyEnum_zmod modulus.weaken) (digits.of_le fun y => ?_)⟩
  simpa using (Nat.le_add_right ..).trans (long y.1)

private theorem exists_searching :
    ∃ t : Code, t.Samples (handed m q p a) fun y => PMF.pure (some (search y.2)) := by
  obtain ⟨samples, modulus, digits, secrets⟩ := polys_long (a := a) hm long
  have found : Poly (.given (handed m q p a)) fun y => search y.2 := by poly [search, passes, cosine, rows]
  obtain ⟨t, runs⟩ := (Eff.pure found.some).exists_code
  exact ⟨t.code, runs⟩

attribute [local instance] enumZMod in
open Classical in
private theorem exists_testing :
    ∃ t : Code, t.Samples (handed m q p a) fun y => tester y.1 (m y.1) (q y.1) (p y.1) y.2 := by
  obtain ⟨samples, modulus, digits, secrets⟩ := polys_long (a := a) hm long
  have small : Poly (.given (handed m q p a)) fun y => Finset.Icc (-(q y.1 / 8 : ℕ) : ℤ) (q y.1 / 8 : ℕ) :=
    .finset_Icc_int (by poly) (.of_le (by poly) ((Poly.un_const 2).un_mul modulus).un_succ fun _ => by omega)
  have rounded : Poly (.given (handed m q p a)) fun y => roundDigits (q y.1) ∘ y.2.2 := by
    poly [roundDigits, Lwe.roundMod]
  have product : Poly ((Ctx.given (handed m q p a)).all fun y => Secret y.1 (q y.1)) fun s => s.1.2.1.mulVec s.2.1 := by
    poly
  have explained : Poly (.given (handed m q p a)) fun y =>
      mapSnd (roundDigits (q y.1)) y.2 ∈ Explained y.1 (m y.1) (q y.1) (q y.1 / 8) := by
    refine .exists_enum secrets (.forall_enum rounded.enum_of_fun.weaken (.finset_exists small.weaken⁺ ?_))
    exact (rounded.weaken.weaken.weaken.app Poly.var.weaken).eq
      ((product.weaken.weaken.app Poly.var.weaken).zmod_add (.zmod_intCast modulus.toPoly.weaken⁺ .var))
  obtain ⟨t, runs⟩ := (Eff.pure explained.decide.some).exists_code
  exact ⟨t.code, runs⟩

end

/-- The advantage of the test drops by at most `1/4` through the rounding of the samples. -/
private theorem setting_tester {n m q p : ℕ} [NeZero q] {α : ℚ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hq : 8 ≤ q)
    (many : 4 * q ^ n ≤ 2 ^ m) (pos : (0 : ℝ) < α) (lt : (α : ℝ) < 1) (large : 2 * √n ≤ α * q)
    (small : 100 * (α : ℝ) ^ 2 * log (8 * m) ≤ 1) (fine : 8 * m * (2 + 1 / (α : ℝ)) * q ≤ 2 ^ p) :
    PRS17.Setting (100 * n ^ 2 * m) α α (tester n m q p) := by
  have rounded := explained_gap_lweRounded hq many pos small
  have real := (PMF.abs_pr_sub_le_tv _ _ (Explained n m q (q / 8))).trans (tv_lweTorus_round_le (p := p) pos)
  have random := (PMF.abs_pr_sub_le_tv _ _ (Explained n m q (q / 8))).trans (tv_uniformLaw_round_le (p := p))
  have loss : m * (1 + 1 / (α : ℝ)) * (2 * q / 2 ^ p) + m * (2 * q / 2 ^ p) ≤ 1 / 4 := by
    rw [← add_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have conf : 1 / ((100 * n ^ 2 * m : ℕ) : ℝ) ≤ 1 / 4 := by
    have four_le : 4 ≤ 100 * n ^ 2 * m := by nlinarith [Nat.mul_le_mul hn hn]
    gcongr
    exact_mod_cast four_le
  refine ⟨hn, hm, le_rfl, pos, le_rfl, mod_cast lt, large, le_trans ?_ (le_abs_self _)⟩
  rw [PMF.pr_map] at real random
  rw [div_self pos.ne', sub_self, mul_zero, add_zero]
  unfold tester
  rw [RandomFunction.adv_decide_mem]
  linarith [abs_le.1 real, abs_le.1 random]

/-! ## Numbers: `q = 200 (n + 1)²`, `α = 1/(100 (n + 1))` -/

@[irreducible] private def modulus (n : ℕ) : ℕ := 200 * (n + 1) ^ 2
@[irreducible] private def count (n : ℕ) : ℕ := 20000 * ((2 * n + 8) * n + 2)
@[irreducible] private def rate (n : ℕ) : ℚ := 1 / (100 * (n + 1))
@[irreducible] private def places (n : ℕ) : ℕ :=
  modulus n ^ n + modulus n + 8 * count n * (100 * n + 102) * modulus n + 10

private instance (n : ℕ) : NeZero (modulus n) := ⟨by unfold modulus; positivity⟩

private theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

private theorem polyBounded_count : PolyBounded count := by
  unfold count
  negl

private theorem long (n : ℕ) : modulus n ^ n + modulus n ≤ places n := by unfold places; omega

private theorem le_places (n : ℕ) : 8 * count n * (100 * n + 102) * modulus n ≤ places n :=
  places.eq_1 n ▸ (Nat.le_add_left ..).trans (Nat.le_add_right ..)

private theorem modulus_le (n : ℕ) : modulus n ≤ 2 ^ (2 * n + 8) :=
  calc modulus n ≤ 2 ^ 8 * (2 ^ n) ^ 2 := by
        rw [modulus]
        gcongr
        exacts [by norm_num, n.lt_two_pow_self]
    _ = _ := by ring

private theorem cast_rate (n : ℕ) : (rate n : ℝ) = 1 / (100 * (n + 1)) := by simp [rate]

private theorem rate_lt_one (n : ℕ) : (rate n : ℝ) < 1 := by
  rw [cast_rate]
  logs

private theorem lt_rate_mul (n : ℕ) : 2 * √n < rate n * modulus n :=
  calc 2 * √n < 2 * (n + 1) := by linarith [sqrt_natCast_le n]
    _ = _ := by
      rw [cast_rate, modulus]
      push_cast
      field

/-- The hypotheses of `Reg09.AsymptoticAsPrinted` hold in all ranks for some classical program. -/
theorem exists_uniform_solver : ∃ (m q p : ℕ → ℕ) (_ : ∀ n, NeZero (q n)) (a : ℕ → ℚ)
    (W : ∀ n, Solver n (m n) (q n) (p n)) (t : Code), PolyBounded m ∧
      t.Samples (handed m q p a) (fun y => W y.1 y.2) ∧ ∀ n ≥ 1, Setting (a n) (a n) (W n) := by
  obtain ⟨t, runs⟩ := exists_searching (a := rate) count_pos long
  refine ⟨count, modulus, places, inferInstance, rate, fun n z => .pure (some (search z)), t, polyBounded_count,
    runs, fun n hn => ?_⟩
  have pos : (0 : ℝ) < rate n := by rw [cast_rate]; positivity
  have finds := le_pr_search (n := n) (m := count n) (p := places n) pos.le (rate_lt_one n) (by unfold places; omega)
    (modulus_le n) (by rw [count])
  exact ⟨hn, pos, rate_lt_one n, le_rfl, mod_cast (rate_lt_one n).le, lt_rate_mul n,
    fun s => by simpa [pos.ne'] using finds s⟩

private theorem four_mul_pow_le {q b n m : ℕ} (hq : q ≤ 2 ^ b) (hm : b * n + 2 ≤ m) : 4 * q ^ n ≤ 2 ^ m :=
  calc 4 * q ^ n ≤ 2 ^ 2 * (2 ^ b) ^ n := by gcongr; norm_num
    _ = 2 ^ (b * n + 2) := by ring
    _ ≤ 2 ^ m := Nat.pow_le_pow_right two_pos hm

private theorem rate_small (n : ℕ) : 100 * (rate n : ℝ) ^ 2 * log (8 * count n) ≤ 1 := by
  have samples : (8 * count n : ℝ) ≤ (800 * (n + 2)) ^ 2 := by
    rw [count]
    push_cast
    nlinarith [n.cast_nonneg (α := ℝ)]
  have log_le : log (8 * count n) ≤ 100 * (n + 1) ^ 2 := by logs [count_pos n]
  calc _ ≤ 100 * (rate n : ℝ) ^ 2 * (100 * (n + 1) ^ 2) := by gcongr
    _ = 1 := by rw [cast_rate]; field

private theorem places_fine (n : ℕ) : 8 * count n * (2 + 1 / (rate n : ℝ)) * modulus n ≤ 2 ^ places n :=
  have le_pow (p : ℕ) : (p : ℝ) ≤ 2 ^ p := mod_cast p.lt_two_pow_self.le
  calc _ = ((8 * count n * (100 * n + 102) * modulus n : ℕ) : ℝ) := by
        rw [cast_rate, one_div_one_div]
        push_cast
        ring
    _ ≤ places n := Nat.cast_le.2 (le_places n)
    _ ≤ _ := le_pow _

/-- The hypotheses of `PRS17.AsymptoticAsPrinted` hold in all ranks for some classical program. -/
theorem _root_.QL.PRS17.exists_uniform_test : ∃ (m q p κ : ℕ → ℕ) (_ : ∀ n, NeZero (q n)) (a : ℕ → ℚ)
    (W : ∀ n, PRS17.Test n (m n) (q n) (p n)) (t : Code), PolyBounded κ ∧
      t.Samples (handed m q p a) (fun y => W y.1 y.2) ∧ ∀ n ≥ 1, PRS17.Setting (κ n) (a n) (a n) (W n) := by
  obtain ⟨t, runs⟩ := exists_testing (a := rate) count_pos long
  refine ⟨count, modulus, places, fun n => 100 * n ^ 2 * count n, inferInstance, rate, fun n => tester n _ _ _, t,
    by have := polyBounded_count; negl, runs, fun n hn => ?_⟩
  have pos : (0 : ℝ) < rate n := by rw [cast_rate]; positivity
  have eight : 8 ≤ modulus n := by
    rw [modulus]
    exact le_trans (by norm_num) (Nat.le_mul_of_pos_right 200 (by positivity))
  have many := four_mul_pow_le (n := n) (m := count n) (modulus_le n) (by unfold count; omega)
  exact setting_tester hn (count_pos n) eight many pos (rate_lt_one n) (lt_rate_mul n).le (rate_small n) (places_fine n)

end QL.Reg09
