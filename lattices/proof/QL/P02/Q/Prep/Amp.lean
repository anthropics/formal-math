/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Chain
import QL.Quantum.Built.Prepare.KleinAmp
public import QL.Quantum.Built.Prepare.Grover
import QL.Num.Logs.Basic
public import QL.LinAlg.Gram.Schmidt
import QL.Gauss.Int.Mass
import QL.Gauss.Int.Tail
import QL.Gauss.Schmidt.Mass
import QL.LinAlg.Form.Rational
public import QL.Gauss.Subgauss.Basic
public import QL.Gauss.Schmidt.Law
public import QL.Gauss.Form.Basic

/-! # Paper 2, Lemma B.1: the amplitudes, and how the values of `θ` and the rotation angles are computed

`θ(σ, a)` is `intMass σ a`, and `q = σ²`. The interval of length `2^l` centered at `a = -c` begins at `start l c`; an
integer of it stands for its residue modulo `2^l`. -/

public section

namespace QL.P02.Prep

open Real

section
variable {s : ℝ} {q c : ℚ} {n b r l m : ℕ}

/-- `θ(σ / 2^b, (a - r) / 2^b)` for `σ² = q`: `θ(σ, a)` times the probability that `j ≡ r` modulo `2^b`
(`pr_emod_eq`). -/
@[expose] noncomputable def cls (q a : ℚ) (b r : ℕ) : ℝ := intMass √(q / 4 ^ b : ℚ) ((a - r) / 2 ^ b : ℚ)

/-- The exact angle `arccos √x`, for a ratio `x` of two values of `θ`. -/
@[expose] noncomputable def angle (q a : ℚ) (b r : ℕ) : ℝ := arccos √(cls q a (b + 1) r / cls q a b r)

theorem sqrt_div_pow (q : ℚ) (b : ℕ) : √(q / 4 ^ b : ℚ) = √q / 2 ^ b := by
  push_cast
  rw [sqrt_div' _ (by positivity), four_pow_eq, sqrt_sq (by positivity)]

theorem cls_pos (hq : 0 < q) (a : ℚ) (b r : ℕ) : 0 < cls q a b r := intMass_pos (sqrt_pos.2 (by positivity)) _

theorem cls_zero (q a : ℚ) : cls q a 0 0 = intMass √q a := by simp [cls]

theorem cls_succ (hq : 0 < q) (a : ℚ) (b r : ℕ) : cls q a b r = cls q a (b + 1) r + cls q a (b + 1) (r + 2 ^ b) := by
  rw [cls, intMass_half (sqrt_pos.2 (by positivity)), cls, cls, sqrt_div_pow, sqrt_div_pow, div_div, ← pow_succ]
  push_cast
  congr 2 <;> field_simp <;> ring

private theorem hasSum_cls (hq : 0 < q) (a : ℚ) (b r : ℕ) :
    HasSum (fun t : ℤ => exp (-π * ((r + 2 ^ b * t - a) ^ 2 / √q ^ 2))) (cls q a b r) := by
  refine (gaussSummable_int (sqrt_pos.2 (by positivity)) _).hasSum.congr_fun fun t => ?_
  rw [sqrt_div_pow]
  push_cast
  congr 2
  field

theorem le_cls (hq : 0 < q) (a : ℚ) (b r : ℕ) (t : ℤ) :
    exp (-π * ((r + 2 ^ b * t - a) ^ 2 / √q ^ 2)) ≤ cls q a b r :=
  le_hasSum (hasSum_cls hq a b r) t fun _ _ => (exp_pos _).le

/-- PAPER. P02 Lemma B.1, proof: the probabilities of the residues of `j` modulo `2^b`, for `σ² = q`; for `b = 1`, the
least significant bit is `i` with probability `θ(σ/2, (a - i)/2) / θ(σ, a)`. -/
theorem pr_emod_eq {q : ℚ} {b r : ℕ} (hq : 0 < q) (a : ℚ) (hr : r < 2 ^ b) :
    (integerGaussianAt √q a).prob {j | j % 2 ^ b = r} =
    intMass √(q / 4 ^ b : ℚ) ((a - r) / 2 ^ b : ℚ) / intMass √q a := by
  change _ = cls q a b r / _
  have spread : Function.Injective fun t : ℤ => r + 2 ^ b * t := fun _ _ e => by simpa using e
  have residue (t : ℤ) : (r + 2 ^ b * t) % 2 ^ b = r := by
    rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt r.cast_nonneg (mod_cast hr)]
  have onto : {j : ℤ | j % 2 ^ b = r} ⊆ Set.range fun t : ℤ => r + 2 ^ b * t := fun j (hj : j % 2 ^ b = r) =>
    ⟨j / 2 ^ b, hj ▸ Int.emod_add_mul_ediv j _⟩
  rw [PMF.pr_eq_tsum, ← spread.tsum_eq (Set.support_indicator_subset.trans onto),
    ← (hasSum_cls hq a b r).tsum_eq, ← tsum_div_const]
  refine tsum_congr fun t => ?_
  rw [Set.indicator_of_mem (s := {j : ℤ | j % 2 ^ b = r}) (residue t),
    integerGaussianAt_real (sqrt_pos.2 (by positivity))]
  push_cast
  rfl

/-- `l` is the least integer with `2^l ≥ 4 σ √n + 2`. -/
theorem isLeast_depth (hn : 1 ≤ n) (hq : 0 < q) : IsLeast {l : ℕ | 4 * √q * √n + 2 ≤ 2 ^ l} (depth n q) := by
  have pos : 0 < 16 * q * n := by positivity
  have root := sqrtUp_eq (16 * q * n)
  have key (l : ℕ) : 4 * √q * √n + 2 ≤ 2 ^ l ↔ (⌈16 * q * n⌉₊ - 1).sqrt + 3 ≤ 2 ^ l := by
    rcases l with _ | l
    · refine iff_of_false (not_le.2 (by rw [pow_zero]; linarith [(by positivity : 0 ≤ 4 * √(q : ℝ) * √n)])) (by omega)
    obtain ⟨k, hk⟩ : ∃ k, 2 ^ (l + 1) = k + 2 := Nat.exists_eq_add_of_le' (Nat.le_self_pow (by omega) 2)
    have e : 4 * √(q : ℝ) * √n = √(16 * q * n : ℚ) := by logs
    rw [hk, ← Nat.cast_two (R := ℝ), ← Nat.cast_pow, hk, Nat.cast_add, add_le_add_iff_right, e,
      sqrt_le_left k.cast_nonneg, ← Rat.cast_natCast k, ← Rat.cast_pow, Rat.cast_le, ← ceilSqrt_le_iff,
      ← sqrtUp_of_pos pos]
    omega
  exact ⟨(key _).2 (Nat.le_pow_clog one_lt_two _), fun l hl => (Nat.clog_le_iff_le_pow one_lt_two).2 ((key l).1 hl)⟩

theorem depth_pos (n : ℕ) (q : ℚ) : 0 < depth n q := Nat.clog_pos one_lt_two (by omega)

theorem cls_div_mem (hq : 0 < q) (a : ℚ) (b r : ℕ) : cls q a (b + 1) r / cls q a b r ∈ Set.Icc 0 1 :=
  ⟨(div_pos (cls_pos hq ..) (cls_pos hq ..)).le, (div_le_one (cls_pos hq ..)).2
    ((le_add_of_nonneg_right (cls_pos hq ..).le).trans_eq (cls_succ hq a b r).symm)⟩

/-- With the exact angles, the squared entries are the probabilities of `j` modulo `2^b` (`pr_emod_eq`). -/
theorem amps_angle (hq : 0 < q) (a : ℚ) (hr : r < 2 ^ b) : amps (angle q a) b r = √(cls q a b r / intMass √q a) := by
  have pos := intMass_pos (sqrt_pos.2 (by positivity : (0 : ℝ) < q)) a
  have := amps_mul_sqrt (θ := angle q a) (f := cls q a) (fun b _ r _ => by
    have k {x : ℝ} (hx : 0 < x) : √(x / cls q a b r) * √(cls q a b r) = √x := by
      rw [← sqrt_mul (div_pos hx (cls_pos hq ..)).le, div_mul_cancel₀ _ (cls_pos hq ..).ne']
    rw [angle, cos_arccos (neg_one_lt_zero.le.trans (sqrt_nonneg _)) (sqrt_le_one.2 (cls_div_mem hq ..).2), sin_arccos,
      sq_sqrt (cls_div_mem hq ..).1, one_sub_div (cls_pos hq ..).ne', k (cls_pos hq ..),
      sub_eq_of_eq_add' (cls_succ hq a b r), k (cls_pos hq ..)]
    exact ⟨rfl, rfl⟩) hr
  rw [sqrt_div' _ pos.le, ← this, cls_zero, mul_div_cancel_right₀ _ (sqrt_pos.2 pos).ne']

/-- The one-dimensional state for the angles `Θ a`, on the integers of the interval. -/
@[expose] noncomputable def line (Θ : ℚ → ℕ → ℕ → ℝ) (l : ℕ) (c : ℚ) (z : ℤ) : ℝ :=
  if 0 ≤ z - start l c ∧ z - start l c < 2 ^ l then amps (Θ (-c)) l (z % 2 ^ l).toNat else 0

theorem abs_add_le {z : ℤ} {K : ℕ} (hk : l ≤ K) (h₁ : 0 ≤ z - start l c) (h₂ : z - start l c < 2 ^ l) :
    |z + c| ≤ 2 ^ (K + 1) := by
  have : (2 : ℚ) ^ (l - 1) ≤ 2 ^ l := pow_le_pow_right₀ one_le_two (by omega)
  have : (2 : ℚ) ^ l ≤ 2 ^ K := pow_le_pow_right₀ one_le_two hk
  have : (1 : ℚ) ≤ 2 ^ (l - 1) := one_le_pow₀ one_le_two
  rw [start] at h₁ h₂
  qify at h₁ h₂
  rw [pow_succ, abs_le]
  constructor <;> linarith [Int.le_ceil (-c), Int.ceil_lt_add_one (-c)]

private theorem hasSum_interval (s : ℤ) (f : ℕ → ℝ) :
    HasSum (fun z => if 0 ≤ z - s ∧ z - s < 2 ^ l then f (z % 2 ^ l).toNat else 0)
      (∑ r ∈ Finset.range (2 ^ l), f r) := by
  have pos : (0 : ℤ) < 2 ^ l := by positivity
  have mem (z) : z ∈ Finset.Ico s (s + 2 ^ l) ↔ 0 ≤ z - s ∧ z - s < 2 ^ l := by rw [Finset.mem_Ico]; omega
  have small (r : ℕ) (hr : r ∈ Finset.range (2 ^ l)) : (r : ℤ) % 2 ^ l = r :=
    Int.emod_eq_of_lt r.cast_nonneg (mod_cast Finset.mem_range.1 hr)
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := Finset.Ico s (s + 2 ^ l)) fun z hz =>
    ite_eq_right (mt (mem z).2 hz) using 1
  refine Finset.sum_nbij' (fun r => s + (r - s) % 2 ^ l) (fun z => (z % 2 ^ l).toNat) (fun r _ => ?_) (fun z _ => ?_)
    (fun r hr => ?_) (fun z hz => ?_) fun r hr => ?_
  · simpa [mem] using ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩
  · exact Finset.mem_range.2 ((Int.toNat_lt (Int.emod_nonneg _ pos.ne')).2 (mod_cast Int.emod_lt_of_pos _ pos))
  · simp [small r hr]
  · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ pos.ne'), Int.emod_sub_emod,
      Int.emod_eq_of_lt ((mem z).1 hz).1 ((mem z).1 hz).2, add_sub_cancel]
  · rw [ite_eq_left (by simpa using ⟨Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos⟩)]
    simp [small r hr]

private theorem unitVec_line (Θ : ℚ → ℕ → ℕ → ℝ) (l : ℕ) (c : ℚ) : UnitVec (line Θ l c) := by
  have := hasSum_interval (l := l) (start l c) fun r => amps (Θ (-c)) l r ^ 2
  rw [sum_amps_sq] at this
  simpa only [UnitVec, Real.norm_eq_abs, sq_abs, line, ite_pow, zero_pow two_ne_zero] using this

private theorem l2Le_angles {Θ Θ' : ℚ → ℕ → ℕ → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a, ∀ b < l, ∀ r < 2 ^ b, |Θ a b r - Θ' a b r| ≤ ε) (c : ℚ) :
    L2Le (fun z => line Θ l c z - line Θ' l c z) (l * ε) := by
  refine .of_le (by positivity) (fun z => ?_) (hasSum_interval (l := l) (start l c) _)
    ((sum_amps_sub_sq_le (h (-c))).trans ?_)
  · simp only [line]; split <;> simp
  · rw [mul_pow]
    logs

private theorem exp_le (hn : 2 ≤ n) : exp (-π * √n ^ 2) ≤ 1 / 25 := by logs

/-- `E e^(± 4π √n (j - a) / σ) ≤ 1.2 e^(4π n)`, and so for every factor in place of `2 √n` (proof of Lemma B.1). -/
private theorem subgauss_line (hn : 2 ≤ n) (hs : √n ≤ s) (a : ℝ) :
    PSubgaussUpTo 1.2 (integerGaussianAt s a) (fun z => (z : ℝ) - a) s := by
  have n1 : 1 ≤ √n := by logs
  have s0 : 0 < s := by linarith
  have mass := intMass_mem n1 hs
  refine subgaussUpTo_integerGaussianAt s0 fun a' => ?_
  linarith [(mass a').2, (mass a).1, mul_le_mul_of_nonneg_right (exp_le hn) s0.le]

private theorem pr_outside (hn : 2 ≤ n) (hq : n ≤ q) (c : ℚ) : (integerGaussianAt √q (-c)).prob
    {z | ¬(0 ≤ z - start (depth n q) c ∧ z - start (depth n q) c < 2 ^ depth n q)} ≤ 2.4 * exp (-(4 * π * n)) := by
  have q0 : 0 < q := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hq
  have hs : √n ≤ √q := sqrt_le_sqrt (by exact_mod_cast hq)
  have s0 : 0 < √(q : ℝ) := sqrt_pos.2 (by positivity)
  have tail := (subgauss_line hn hs (-c)).abs_tail s0 (t := 2 * √n) (by positivity)
  rw [mul_pow, sq_sqrt n.cast_nonneg] at tail
  refine (PMF.pr_mono _ fun z hz => ?_).trans (tail.trans_eq (by ring_nf))
  have h₁ : _ ≤ _ := (isLeast_depth (n := n) (by omega) q0).1
  have e : depth n q = depth n q - 1 + 1 := (Nat.sub_add_cancel (depth_pos n q)).symm
  have h₂ : (2 : ℚ) ^ (depth n q - 1) ≤ |z + c| := by
    rw [Set.mem_ofPred, not_and_or, not_le, not_lt, start, show (2 : ℤ) ^ depth n q = 2 ^ (depth n q - 1) * 2 by
      rw [← pow_succ, ← e]] at hz
    refine le_abs.2 (hz.symm.imp (fun h => ?_) fun h => ?_)
    · qify at h; linarith [Int.le_ceil (-c)]
    · have h := Int.add_one_le_of_lt h
      qify at h; linarith [Int.ceil_lt_add_one (-c)]
  have h₃ : (2 : ℝ) ^ (depth n q - 1) ≤ |(z : ℝ) + c| := by exact_mod_cast h₂
  rw [e, pow_succ] at h₁
  rw [Set.mem_ofPred_eq, sub_neg_eq_add]
  linarith

/-- The entry at an integer `j₀` of the interval is at least `(ρ_σ(j₀ - a) / θ(σ, a))^(1/2)`. -/
private theorem intAmp_le_line (hq : 0 < q) {z : ℤ} (inside : 0 ≤ z - start l c ∧ z - start l c < 2 ^ l) :
    intAmp q c z ≤ line (angle q) l c z := by
  have pos : (0 : ℤ) < 2 ^ l := by positivity
  have nonneg := Int.emod_nonneg z pos.ne'
  have split : ((z % 2 ^ l : ℤ) : ℝ) + 2 ^ l * (z / 2 ^ l : ℤ) = z := mod_cast Int.emod_add_mul_ediv z _
  rw [line, ite_eq_left inside, amps_angle hq _ ((Int.toNat_lt nonneg).2 (mod_cast Int.emod_lt_of_pos z pos)),
    ← sqrt_sq (x := intAmp q c z) (sqrt_nonneg _), intAmp_sq hq, Rat.cast_neg]
  gcongr
  refine le_of_eq_of_le ?_ (le_cls hq _ _ _ (z / 2 ^ l))
  rw [sq_sqrt (by positivity), ← Int.cast_natCast, Int.toNat_of_nonneg nonneg, split]
  push_cast
  ring_nf

/-- The inner product of the two unit vectors is at least `1 - ε`, where `ε` is the probability that `j` lies outside
the interval. -/
private theorem exists_inner_ge (hq : 0 < q) (l : ℕ) (c : ℚ) :
    ∃ x, HasSum (fun z => line (angle q) l c z * intAmp q c z) x ∧
      1 - (integerGaussianAt √q (-c)).prob {z | ¬(0 ≤ z - start l c ∧ z - start l c < 2 ^ l)} ≤ x := by
  set T := {z : ℤ | ¬(0 ≤ z - start l c ∧ z - start l c < 2 ^ l)}
  have summable : Summable fun z => line (angle q) l c z * intAmp q c z :=
    ((unitVec_line (angle q) l c).add (unitVec_intAmp q c)).summable.of_norm_bounded fun z => by
      rw [norm_mul]
      nlinarith [sq_nonneg (‖line (angle q) l c z‖ - ‖intAmp q c z‖), norm_nonneg (line (angle q) l c z),
        norm_nonneg (intAmp q c z)]
  have entry (z) : ‖intAmp q c z‖ ^ 2 - T.indicator (integerGaussianAt √q (-c)).real z ≤
      line (angle q) l c z * intAmp q c z := by
    rw [norm_eq_abs, sq_abs]
    by_cases outside : z ∈ T
    · rw [Set.indicator_of_mem outside, line, ite_eq_right outside, ← sq_sqrt (PMF.real_nonneg ..), ← intAmp, sub_self,
        zero_mul]
    · rw [Set.indicator_of_notMem outside, sub_zero, sq]
      exact mul_le_mul_of_nonneg_right (intAmp_le_line hq (not_not.1 outside)) (sqrt_nonneg _)
  exact ⟨_, summable.hasSum, PMF.pr_eq_tsum _ T ▸ hasSum_le entry ((unitVec_intAmp q c).sub
    ((integerGaussianAt √q (-c)).summable_real.indicator T).hasSum) summable.hasSum⟩

/-- One dimension: the restriction to the interval contributes at most `√(2ε) ≤ 2.2 e^(-2π n)`. -/
private theorem l2Le_line (hn : 2 ≤ n) (hq : n ≤ q) (c : ℚ) :
    L2Le (fun z => line (angle q) (depth n q) c z - intAmp q c z) (2.2 * exp (-(2 * π * n))) := by
  obtain ⟨x, inner, inner_ge⟩ :=
    exists_inner_ge (lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < n)) hq) (depth n q) c
  have square : 2 * (2.4 * exp (-(4 * π * n))) ≤ (2.2 * exp (-(2 * π * n))) ^ 2 := by logs
  exact .of_le (by positivity) (fun z => le_of_eq (by simp only [norm_eq_abs, sq_abs]; ring))
    (((unitVec_line (angle q) (depth n q) c).add (unitVec_intAmp q c)).sub
    (inner.mul_left 2)) (by linarith [pr_outside hn hq c])

variable {G : Matrix (Fin m) (Fin m) ℚ} {sq : ℚ} {Θ : ℚ → ℚ → ℕ → ℕ → ℝ}

/-- The factor of the coordinate `i`. -/
@[expose]
noncomputable def factor (Θ : ℚ → ℚ → ℕ → ℕ → ℝ) (n : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sq : ℚ) (z : Fin m → ℤ)
    (i : Fin m) : ℝ :=
  line (Θ (sq / gsSq G i)) (depth n (sq / gsSq G i)) (kleinCenter G z i) (z i)

/-- The state that the circuit with the angles `Θ σ² a b r` prepares. -/
@[expose]
noncomputable def amp (Θ : ℚ → ℚ → ℕ → ℕ → ℝ) (n : ℕ) (G : Matrix (Fin m) (Fin m) ℚ) (sq : ℚ) (z : Fin m → ℤ) : ℝ :=
  ∏ i, factor Θ n G sq z i

theorem factor_congr {z z' : Fin m → ℤ} {i : Fin m} (h : ∀ j, i ≤ j → z j = z' j) :
    factor Θ n G sq z i = factor Θ n G sq z' i := by
  rw [factor, h i le_rfl, kleinCenter_congr G fun j hj => h j hj.le, factor]

theorem abs_add_le_of_factor_ne_zero {z : Fin m → ℤ} {i : Fin m} {K : ℕ} (hk : depth n (sq / gsSq G i) ≤ K)
    (h : factor Θ n G sq z i ≠ 0) : |z i + kleinCenter G z i| ≤ 2 ^ (K + 1) :=
  abs_add_le hk (ite_ne_right_iff.1 h).1.1 (ite_ne_right_iff.1 h).1.2

/-- If `μ / D ≥ κ²`, then `‖√μ - √D‖² ≤ 2 - 2κ`. -/
private theorem l2Le_sqrt_sub {α : Type} {p D : PMF α} {κ δ : ℝ} (hκ : 0 ≤ κ) (h : ∀ z, κ ^ 2 * D.real z ≤ p.real z)
    (hδ : 0 ≤ δ) (le : 2 - 2 * κ ≤ δ ^ 2) : L2Le (fun z => √(p.real z) - √(D.real z)) δ := by
  refine .of_le hδ (fun z => (sq_abs _).trans_le ?_)
    ((p.hasSum_real.add D.hasSum_real).sub (D.hasSum_real.mul_left (2 * κ))) (by linarith)
  have := sqrt_le_sqrt (h z)
  rw [sqrt_mul (sq_nonneg _), sqrt_sq hκ] at this
  nlinarith [sq_sqrt (p.real_nonneg z), sq_sqrt (D.real_nonneg z),
    mul_le_mul_of_nonneg_right this (sqrt_nonneg (D.real z))]

/-- With exact one-dimensional amplitudes: `μ / D ≥ ((1 - ε)/(1 + ε))^n` if each `θ(σ_i, a)` lies in
`σ_i [1 - ε, 1 + ε]`. -/
private theorem ratio_mul_formLaw_le (hG : G.PosDef) (hm : m ≤ n) (hs : 0 < sq) {ε : ℝ} (ε_pos : 0 < ε) (ε_lt : ε < 1)
    (θ : ∀ i a, (1 - ε) * √(sq / gsSq G i : ℚ) ≤ intMass √(sq / gsSq G i : ℚ) a ∧
      intMass √(sq / gsSq G i : ℚ) a ≤ (1 + ε) * √(sq / gsSq G i : ℚ))
    {μ : PMF (Fin m → ℤ)} (hμ : ∀ z, μ.real z = ∏ i, intAmp (sq / gsSq G i) (kleinCenter G z i) (z i) ^ 2) (z) :
    ((1 - ε) / (1 + ε)) ^ n * (formLaw ((sq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0).real z ≤ μ.real z := by
  have width_pos (i) : 0 < sq / gsSq G i := div_pos hs (gsSq_pos hG i)
  have root_pos (i) : 0 < √(sq / gsSq G i : ℚ) := sqrt_pos.2 (mod_cast width_pos i)
  have hS : ((sq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)).PosDef :=
    (Matrix.posDef_map_ratCast_iff.2 hG).smul (inv_pos.2 (Rat.cast_pos.2 hs : (0 : ℝ) < sq))
  have rank : ((1 - ε) / (1 + ε)) ^ n ≤ ((1 - ε) / (1 + ε)) ^ m :=
    pow_le_pow_of_le_one (div_nonneg (by linarith) (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith)) hm
  nth_rw 2 [← coe_nearRatio ε_pos.le ε_lt.le] at rank
  rw [← NNReal.coe_pow] at rank
  refine (mul_le_mul_of_nonneg_right rank (PMF.real_nonneg ..)).trans (((klein_ratio (gaussSummable_form hS 0) ε_lt
    (fun i => ⟨_, root_pos i, fun z => θ i (-kleinCenter G z i)⟩) fun z => ?_).symm
      (pow_ne_zero _ (nearRatio_ne_zero ε_pos.le ε_lt))).mul_pmf_real_le z)
  simp only [Pi.zero_apply, sub_zero]
  rw [hμ, exp_quad_eq_prod hS, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [intAmp_sq (width_pos i), gsSq_mul_sq_eq hG hs, div_mul_cancel₀ _ (intMass_pos (root_pos i) _).ne']
  push_cast
  rfl

/-- `(2.1 n ε₂)^(1/2) + 2.2 n e^(-2π n) ≤ e^(-n)` for `ε₂ = 2.01 e^(-π n)`. -/
private theorem errors_le (hn : 8 ≤ n) :
    √(2.1 * n * (2.01 * exp (-π * √n ^ 2))) + n * (2.2 * exp (-(2 * π * n))) ≤ exp (-n) := by
  have root_le : √(2.1 * n * (2.01 * exp (-π * √n ^ 2))) ≤ exp (-n) / 2 := by logs
  have tails_le : n * (2.2 * exp (-(2 * π * n))) ≤ exp (-n) / 2 := by logs
  linarith

/-- Rank `n'`; at most `L` rotations for each coordinate, each angle with additive error at most `ε₁`. -/
theorem amp_close (hG : G.PosDef) (hn : 8 ≤ n) (hm : m ≤ n) (hs : ∀ i, n * gsSq G i ≤ sq) (hs0 : 0 < sq) {L : ℕ}
    {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁) (hL : ∀ i, depth n (sq / gsSq G i) ≤ L)
      (hΘ : ∀ i a, ∀ b < depth n (sq / gsSq G i), ∀ r < 2 ^ b, |Θ (sq / gsSq G i) a b r - angle (sq / gsSq G i) a b r| ≤
        ε₁) : HasSum (fun z => amp Θ n G sq z ^ 2) 1 ∧
      √(∑' z, (amp Θ n G sq z - √((formLaw ((sq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0).real z)) ^ 2) ≤
        exp (-n) + m * L * ε₁ := by
  have n8 : (8 : ℝ) ≤ n := mod_cast hn
  have mn : (m : ℝ) ≤ n := mod_cast hm
  have hq (i) : (n : ℚ) ≤ sq / gsSq G i := (le_div_iff₀ (gsSq_pos hG i)).2 (hs i)
  have unit i := unitVec_line (Θ (sq / gsSq G i)) (depth n (sq / gsSq G i))
  have unit_amp := (l2Le_prod (δ := 0) le_rfl (C := kleinCenter G) (fun _ _ _ => kleinCenter_congr G) unit unit
    fun _ _ => .of_sum_le le_rfl (by simp)).1
  simp only [UnitVec, norm_eq_abs, sq_abs] at unit_amp
  refine ⟨unit_amp, ?_⟩
  have coordinate i c : L2Le (fun z => line (Θ (sq / gsSq G i)) (depth n (sq / gsSq G i)) c z -
      intAmp (sq / gsSq G i) c z) (L * ε₁ + 2.2 * exp (-(2 * π * n))) := by
    have := (l2Le_angles hε₁ (hΘ i) c).add (l2Le_line (by omega) (hq i) c)
    simp only [sub_add_sub_cancel] at this
    exact this.mono (by gcongr; exact hL i)
  set ε := 2.01 * exp (-π * √n ^ 2) with hε
  have ε_pos : 0 < ε := by positivity
  have ε_lt : ε < 1 := by linarith [exp_le (show 2 ≤ n by omega)]
  have θ i c : (1 - ε) * √(sq / gsSq G i : ℚ) ≤ intMass √(sq / gsSq G i : ℚ) c ∧
      intMass √(sq / gsSq G i : ℚ) c ≤ (1 + ε) * √(sq / gsSq G i : ℚ) := intMass_mem
    (one_le_sqrt.2 (by linarith)) (sqrt_le_sqrt (show (n : ℝ) ≤ (sq / gsSq G i : ℚ) from mod_cast hq i)) c
  have ratio : ((1 - ε) ^ n) ^ 2 ≤ ((1 - ε) / (1 + ε)) ^ n := by
    rw [pow_right_comm]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos ε_pos (mul_pos ε_pos (sub_pos.2 ε_lt))]
  have bernoulli : 2 - 2 * (1 - ε) ^ n ≤ √(2.1 * n * ε) ^ 2 := by
    have := one_add_mul_le_pow (a := -ε) (by linarith) n
    rw [← sub_eq_add_neg 1] at this
    rw [sq_sqrt (by positivity)]
    nlinarith
  have close := l2Le_prod_sub_sqrt (G := G) (by positivity) unit (fun i => unitVec_intAmp _)
    (fun _ _ _ => sqrt_nonneg _) coordinate fun hμ => l2Le_sqrt_sub (pow_nonneg (by linarith) _) (fun z =>
      (mul_le_mul_of_nonneg_right ratio (PMF.real_nonneg ..)).trans
        (ratio_mul_formLaw_le hG hm hs0 ε_pos ε_lt θ hμ z)) (sqrt_nonneg _) bernoulli
  have intervals : (m : ℝ) * (2.2 * exp (-(2 * π * n))) ≤ n * (2.2 * exp (-(2 * π * n))) := by gcongr
  have total : √(2.1 * n * ε) + n * (2.2 * exp (-(2 * π * n))) ≤ exp (-n) := errors_le hn
  have bound := close.sqrt_tsum_le
  simp only [norm_eq_abs, sq_abs] at bound
  exact bound.trans (by linarith)

end

/-! ## The values of `θ` and the rotation angles are computed -/

open Draw

variable {q a : ℚ} {M D n k b : ℕ}

noncomputable instance (j : ℕ) : HasApp (dualTerm q a M j) := by unfold dualTerm; infer_instance

noncomputable instance (j : ℕ) : HasApp (nearTerm q a M j) := by unfold nearTerm; infer_instance

/-- PAPER. P02 Lemma B.1, proof: for `σ ≤ 1` and `|a| ≤ 1/2` the term with index `j` of the defining series is at most
`e^(-π j²/4)`. -/
theorem exp_sub_le {σ a : ℝ} (pos : 0 < σ) (le : σ ≤ 1) (ha : |a| ≤ 1 / 2) (j : ℤ) :
    exp (-π * ((j - a) ^ 2 / σ ^ 2)) ≤ exp (-π * (j ^ 2 / 4)) := by
  have apart : |(j : ℝ)| / 2 ≤ |j - a| := by
    obtain rfl | ne := eq_or_ne j 0
    · simp
    · linarith [abs_sub_abs_le_abs_sub (j : ℝ) a, show (1 : ℝ) ≤ |(j : ℝ)| from mod_cast Int.one_le_abs ne]
  have square : (j : ℝ) ^ 2 / 4 ≤ (j - a) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) apart 2
    rw [div_pow, sq_abs, sq_abs] at this
    linarith
  exact exp_le_exp.2 (mul_le_mul_of_nonpos_left
    (square.trans (le_div_self (sq_nonneg _) (by positivity) (pow_le_one₀ pos.le le))) (neg_nonpos.2 pi_pos.le))

/-- For `σ ≥ 1` the term with index `j + 1` of the second series is at most `e^(-π (j + 1)²/4)` in absolute value. -/
theorem abs_dualTerm_le_exp (h : 1 ≤ q) (j : ℕ) : |dualTerm q a M j| ≤ exp (-π * ((j + 1) ^ 2 / 4)) := by
  rw [dualTerm]
  split
  · rw [abs_mul, abs_exp]
    exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans (by logs)
  · exact abs_zero.trans_le (exp_pos _).le

theorem abs_dualTerm_le (h : 1 ≤ q) (j : ℕ) : |dualTerm q a M j| ≤ 2⁻¹ ^ j := by
  have exponent : (j : ℝ) ≤ (j + 1) ^ 2 / 4 := by nlinarith [sq_nonneg ((j : ℝ) - 1)]
  exact (abs_dualTerm_le_exp h j).trans (by logs)

theorem hasSum_dualTerm (h : 1 ≤ q) : HasSum (dualTerm q a M) (∑' j, dualTerm q a M j) :=
  ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_norm_bounded (abs_dualTerm_le h)).hasSum

private theorem abs_dual_sub_le (h : 1 ≤ q) : |√q * (1 + 2 * ∑' j, dualTerm q a M j) - intMass √q a| ≤ 2 * 2⁻¹ ^ M := by
  have q0 : (0 : ℝ) < q := mod_cast one_pos.trans_le h
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast h
  have S := ((hasSum_dualTerm (a := a) (M := M) h).sub (summable_intThetaTerm q0 a).hasSum).mul_left √q
  have le := S.norm_le_of_bounded ((hasSum_geometric_two' (2⁻¹ ^ M))) fun j => by
    rw [dualTerm]
    split_ifs with c
    · simp only [intThetaTerm]
      push_cast
      simp
      positivity
    · have c : (M : ℝ) < q * (j + 1) ^ 2 := by exact_mod_cast not_le.1 c
      rw [zero_sub, norm_mul, norm_neg, norm_of_nonneg (sqrt_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (abs_intThetaTerm_le_zero ..) (sqrt_nonneg _)).trans ?_
      rw [intThetaTerm, mul_zero, mul_zero, cos_zero, mul_one]
      logs [√q ≤ exp (q * (j + 1) ^ 2)]
  rw [intMass_eq_intTheta q0, intTheta, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub, mul_left_comm, abs_mul,
    abs_two]
  gcongr
  exact le

section
variable (pos : 0 < q) (lt : ¬1 ≤ q)
include pos lt

private theorem pair_le (ha : |a| ≤ 1 / 2) (j : ℕ) :
    exp (-π * ((j - a) ^ 2 / q : ℚ)) + exp (-π * ((j + 1 + a) ^ 2 / q : ℚ)) ≤ 2 * exp (-π * (j ^ 2 / 4)) := by
  have term := exp_sub_le (sqrt_pos.2 (mod_cast pos : (0 : ℝ) < q)) (sqrt_le_one.2 (mod_cast (not_le.1 lt).le))
    (a := a) (by simpa using (Rat.cast_le (K := ℝ)).2 ha)
  have right := term j
  have left := (term (-(j + 1))).trans (show _ ≤ exp (-π * (j ^ 2 / 4)) by push_cast; rw [neg_sq]; logs)
  rw [sq_sqrt (by positivity)] at right left
  push_cast at right left ⊢
  rw [← neg_add', neg_sq] at left
  linarith

theorem abs_nearTerm_le (j : ℕ) : |nearTerm q (a - round a) M j| ≤ 4 * 2⁻¹ ^ j ∧
    (2 ≤ j → |nearTerm q (a - round a) M j| ≤ 2⁻¹ ^ j) := by
  have le : |nearTerm q (a - round a) M j| ≤ 2 * exp (-π * (j ^ 2 / 4)) := by
    rw [nearTerm]
    split
    · exact (abs_of_pos (by positivity)).trans_le (pair_le pos lt (abs_sub_round a) j)
    · exact abs_zero.trans_le (by positivity)
  have exponent : (j : ℝ) - 1 ≤ j ^ 2 / 4 := by nlinarith [sq_nonneg ((j : ℝ) - 2)]
  exact ⟨le.trans (by logs), fun large => le.trans (by logs [2 * j ≤ j ^ 2])⟩

theorem hasSum_nearTerm : HasSum (nearTerm q (a - round a) M) (∑' j, nearTerm q (a - round a) M j) :=
  (((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4).of_norm_bounded fun j =>
    (abs_nearTerm_le pos lt j).1).hasSum

private theorem abs_near_sub_le (hM : 1 ≤ M) :
    |∑' j, nearTerm q (a - round a) M j - intMass √q (a - round a : ℚ)| ≤ 2 * 2⁻¹ ^ M := by
  have all := (gaussSummable_int (sqrt_pos.2 (mod_cast pos : (0 : ℝ) < q)) (a - round a : ℚ)).hasSum.nat_add_neg_add_one
  refine ((hasSum_nearTerm pos lt).sub all).norm_le_of_bounded (hasSum_geometric_two' _) fun j => ?_
  have pair := pair_le pos lt (abs_sub_round a) j
  rw [nearTerm, sq_sqrt (by positivity)]
  push_cast at pair ⊢
  rw [← neg_add', neg_sq]
  split_ifs with early
  · rw [sub_self, norm_zero]
    positivity
  · have late : (M : ℝ) + 1 ≤ j := mod_cast not_le.1 early
    rw [zero_sub, norm_neg, norm_of_nonneg (by positivity)]
    exact pair.trans (by logs [2 * j ≤ j ^ 2])

end

theorem abs_mass_sub_le (h : 0 < q) (hM : 1 ≤ M) : |mass q a M - intMass √q a| ≤ 2 * 2⁻¹ ^ M := by
  have periodic : intMass √q a = intMass √q (a - round a : ℚ) := by
    rw [← intMass_add_int _ (a - round a : ℚ) (round a)]
    simp
  rw [mass, ite_eq_left h, periodic]
  split_ifs with wide
  exacts [abs_dual_sub_le wide, abs_near_sub_le h wide hM]

@[expose, implicit_reducible] noncomputable def appDual (h : 1 ≤ q) : HasApp (∑' j, dualTerm q a M j) :=
  .series _ 0 (hasSum_dualTerm h) fun j _ => abs_dualTerm_le h j

@[expose, implicit_reducible] noncomputable def appNear (pos : 0 < q) (lt : ¬1 ≤ q) :
    HasApp (∑' j, nearTerm q (a - round a) M j) :=
  .series _ 2 (hasSum_nearTerm pos lt) fun j => (abs_nearTerm_le pos lt j).2

noncomputable instance appMass (q a : ℚ) (M : ℕ) : HasApp (mass q a M) :=
  @HasApp.dite (1 ≤ q) _ (fun _ => √q * (1 + 2 * ∑' j, dualTerm q (a - round a) M j))
    (fun _ => if 0 < q then ∑' j, nearTerm q (a - round a) M j else 0)
    (fun h => haveI := appDual (a := a - round a) (M := M) h; inferInstance) fun lt =>
      @HasApp.dite (0 < q) _ (fun _ => ∑' j, nearTerm q (a - round a) M j) (fun _ => 0) (appNear · lt) fun _ =>
        inferInstance

noncomputable instance series : Series := ⟨appMass⟩

theorem abs_value_sub_le (h : 0 < q) : |value q a D - intMass √q a| ≤ 2⁻¹ ^ D := by
  have := abs_sub_le (value q a D : ℝ) (mass q a (D + 2)) (intMass √q a)
  have h₁ : |value q a D - mass q a (D + 2)| ≤ _ := app_spec (mass q a (D + 2)) (D + 1)
  linarith [abs_mass_sub_le (a := a) (M := D + 2) h (by omega), pow_succ (2⁻¹ : ℝ) D, pow_add (2⁻¹ : ℝ) D 2]

/-- For widths of at least `1 / (12 √n)` the values are at least `e^(-36 π n)`. -/
theorem le_intMass (h : 1 / (144 * n : ℕ) ≤ q) (hn : 1 ≤ n) (a : ℚ) : exp (-(36 * π * n)) ≤ intMass √q a := by
  have q0 : 0 < q := lt_of_lt_of_le (by positivity) h
  have q0' : (0 : ℝ) < q := by positivity
  refine le_trans ?_ ((gaussSummable_int (sqrt_pos.2 q0') _).le_tsum (round a) fun _ _ => (exp_pos _).le)
  have h₁ : (round a - a) ^ 2 / q ≤ 36 * n := by
    rw [div_le_iff₀ (by positivity)] at h
    rw [div_le_iff₀ q0]
    push_cast at h
    nlinarith [abs_le.1 (abs_sub_round a)]
  logs

/-- All widths that occur are at least `1 / (12 √n)`. -/
theorem le_width (hn : 1 ≤ n) (hq : n ≤ q) (hb : b ≤ depth n q) : 1 / (144 * n : ℕ) ≤ q / 4 ^ b := by
  have least : 2 ^ (depth n q - 1) < 4 * √q * √n + 2 := not_le.1 fun h =>
    ((isLeast_depth hn (lt_of_lt_of_le (by positivity) hq)).2 h).not_gt (Nat.sub_one_lt (depth_pos n q).ne')
  have le_depth : (2 : ℝ) ^ b ≤ 2 ^ (depth n q - 1 + 1) := pow_le_pow_right₀ one_le_two (by omega)
  have one_le : 1 ≤ √q * √n := by logs
  have pow_le : (2 : ℝ) ^ b ≤ 12 * (√q * √n) := by rw [pow_succ] at le_depth; linarith
  logs

/-- `|arccos √x - arccos √x'| ≤ (π/2) |x - x'|^(1/2)` -/
theorem abs_arccos_sqrt_sub_le {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |arccos √x - arccos √y| ≤ π / 2 * √|x - y| := by
  wlog le : arccos √x ≤ arccos √y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (not_le.1 le).le
  have c {z : ℝ} (h : z ∈ Set.Icc (0 : ℝ) 1) : cos (arccos √z) ^ 2 = z := by
    rw [cos_arccos (by linarith [sqrt_nonneg z]) (sqrt_le_one.2 h.2), sq_sqrt h.1]
  have cx := c hx
  have cy := c hy
  have b₁ := arccos_nonneg √x
  have b₂ := arccos_le_pi_div_two.2 (sqrt_nonneg y)
  generalize arccos √x = u, arccos √y = v at *
  have e : x - y = sin (v - u) * sin (v + u) := by
    rw [sin_sub, sin_add]; nlinarith [sin_sq_add_cos_sq u, sin_sq_add_cos_sq v]
  have s₁ := mul_le_sin (x := v - u) (by linarith) (by linarith)
  have s₀ : 0 ≤ 2 / π * (v - u) := by have := sub_nonneg.2 le; positivity
  have s₂ : sin (v - u) ≤ sin (v + u) := by
    rw [sin_sub, sin_add]
    linarith [mul_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith, b₂⟩) (sin_nonneg_of_mem_Icc ⟨b₁, by linarith⟩)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 le), ← div_le_iff₀' (by positivity), div_div_eq_mul_div, mul_div_assoc,
    mul_comm]
  exact le_sqrt_of_sq_le (le_trans (by rw [e]; nlinarith) (le_abs_self _))

theorem ratio_mem (q a : ℚ) (b r D : ℕ) : (ratio q a b r D : ℝ) ∈ Set.Icc 0 1 :=
  ⟨Rat.cast_nonneg.2 (le_max_left ..), (Rat.cast_le.2 (max_le zero_le_one (min_le_left ..))).trans_eq Rat.cast_one⟩

theorem abs_ratio_sub_le (hn : 1 ≤ n) (hq : n ≤ q) (hb : b < depth n q) (a : ℚ) (r : ℕ) :
    |ratio q a b r (164 * n + (k + 2)) - cls q a (b + 1) r / cls q a b r| ≤ 2⁻¹ ^ k := by
  have q0 : 0 < q := lt_of_lt_of_le (by exact_mod_cast hn) hq
  have lo : 2⁻¹ ^ (164 * n) ≤ cls q a b r := le_trans (by logs) (le_intMass (le_width hn hq hb.le) hn _)
  have h₁ : |_ - cls q a (b + 1) r| ≤ _ := abs_value_sub_le (D := 164 * n + (k + 2)) (by positivity)
  have h₂ : |_ - cls q a b r| ≤ _ := abs_value_sub_le (D := 164 * n + (k + 2)) (by positivity)
  obtain ⟨x₀, x₁⟩ := cls_div_mem q0 a b r
  have e := div_mul_cancel₀ (cls q a (b + 1) r) (cls_pos q0 a b r).ne'
  rw [ratio]
  push_cast
  rw [pow_add (2⁻¹ : ℝ), pow_add (2⁻¹ : ℝ)] at h₁ h₂
  have k₀ : (0 : ℝ) < 2⁻¹ ^ k := by positivity
  have k₁ : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have μ₀ : (0 : ℝ) < 2⁻¹ ^ (164 * n) := by positivity
  generalize (value (q / 4 ^ (b + 1)) _ _ : ℝ) = u, (value (q / 4 ^ b) _ _ : ℝ) = v,
    cls q a (b + 1) r / cls q a b r = x, (2⁻¹ : ℝ) ^ k = η, (2⁻¹ : ℝ) ^ (164 * n) = μ at *
  rw [← e, abs_le] at h₁
  rw [abs_le] at h₂
  have v0 : μ / 2 ≤ v := by nlinarith
  have : |u / v - x| ≤ η := by
    rw [div_sub' (by linarith), abs_div, abs_of_pos (show 0 < v by linarith), div_le_iff₀ (by linarith), abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left v0 k₀.le, mul_le_mul_of_nonneg_left h₂.1 x₀,
      mul_le_mul_of_nonneg_left h₂.2 x₀, mul_le_mul_of_nonneg_right x₁ (mul_pos μ₀ k₀).le]
  rw [abs_le] at this ⊢
  constructor
  · linarith [le_max_right 0 (min 1 (u / v)), le_min (show x - η ≤ 1 by linarith) (show x - η ≤ u / v by linarith)]
  · linarith [max_le (show 0 ≤ x + η by linarith) ((min_le_right 1 (u / v)).trans (show u / v ≤ x + η by linarith))]

/-- The computed angle. -/
@[expose] noncomputable def computed (n k : ℕ) (q a : ℚ) (b r : ℕ) : ℝ := ByBits.computed (k + 5) (sineSq n k q a b r)

theorem rotBy_angleBits (n k : ℕ) (q a : ℚ) (b r : ℕ) :
    ByBits.rotBy (2 * π * ((angleBits n k q a b r).val / 2 ^ (k + 5))) = ByBits.rotBy (computed n k q a b r) :=
  ByBits.rotBy_digits ..

/-- An angle is computed with additive error at most `2^(-k)`. -/
theorem abs_computed_sub_le (hn : 1 ≤ n) (hq : n ≤ q) (hb : b < depth n q) (a : ℚ) (r : ℕ) :
    |computed n k q a b r - angle q a b r| ≤ 2⁻¹ ^ k := by
  have h₁ := ByBits.abs_computed_sub_le (k + 4) (sineSq n k q a b r)
  have h₂ := (abs_arccos_sqrt_sub_le (ratio_mem ..)
    (cls_div_mem (lt_of_lt_of_le (by exact_mod_cast hn) hq) a b r)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (abs_ratio_sub_le (k := 2 * (k + 3)) hn hq hb a r)) (by positivity))
  rw [pow_mul', sqrt_sq (by positivity), pow_add, arccos_eq_arcsin (sqrt_nonneg _), sq_sqrt (ratio_mem ..).1] at h₂
  rw [ByBits.angleOf, sineSq, Rat.cast_sub, Rat.cast_one, ← sineSq, pow_add, div_eq_mul_inv, mul_inv, ← inv_pow] at h₁
  rw [computed, angle]
  refine (abs_sub_le ..).trans ((add_le_add h₁ h₂).trans ?_)
  nlinarith [pi_le_four, (by positivity : (0 : ℝ) < 2⁻¹ ^ k)]

variable {Γ : Ctx} {q a : Γ.ι → ℚ}

private theorem polyA_gauss {x : Γ.ι → ℚ} (hx : Poly Γ x) (h : ∀ i, 0 ≤ x i) :
    PolyA Γ fun i => QL.app (exp (-π * x i)) :=
  Poly.gaussQ (Γ := Γ.prec) .var hx.weaken fun p => h p.1

theorem polyA_mass {M : Γ.ι → ℕ} (hq : Poly Γ q) (ha : Poly Γ a) (hM : Poly Γ M) :
    PolyA Γ fun i => QL.app (mass (q i) (a i) (M i)) := by
  have idx {Δ : Ctx} : Poly Δ.prec fun p => p.2.1.n := PolyU.toPoly .var
  have reduced : Poly Γ fun i => a i - round (a i) := ha.rat_sub ha.rat_round.rat_intCast
  refine @PolyA.dite _ _ _ _ _ (fun _ _ => _) (fun _ _ => _) ((Poly.const 1).rat_le hq) ?wide
    (@PolyA.dite _ _ _ _ _ (fun _ _ => _) (fun _ _ => _) ((Poly.const 0).rat_lt hq.weakenSub) ?narrow .zero)
  case wide =>
    refine @PolyA.mul _ _ _ _ (fun _ => _) (.sqrtRat hq.weakenSub) (@PolyA.add _ _ _ _ (fun _ => _) .one
      (@PolyA.mul _ _ _ _ (fun _ => _) (.ofNat 2) (.series ?_ (.const _) (.of_abs_le 1 fun p => ?_))))
    · refine .ite (by have := @idx; poly) ((polyA_gauss (by have := @idx; poly) fun p => ?_).mul
        (Poly.cosQ (Γ := Ctx.prec _) .var (by have := @idx; poly))) .zero
      positivity [one_pos.trans_le p.1.1.2]
    · exact (tsum_of_norm_bounded (f := dualTerm (q p.1) _ (M p.1))
        (hasSum_geometric_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)) (abs_dualTerm_le p.2)).trans_eq
        (by norm_num)
  case narrow =>
    refine .series (.ite (by have := @idx; poly) (.add (polyA_gauss (by have := @idx; poly) fun p => ?_)
      (polyA_gauss (by have := @idx; poly) fun p => ?_)) .zero) (.const _) (.of_abs_le 3 fun p => ?_)
    iterate 2 positivity [p.1.1.2]
    exact (tsum_of_norm_bounded (f := nearTerm (q p.1.1) _ (M p.1.1))
      ((hasSum_geometric_of_lt_one (r := 2⁻¹) (by norm_num) (by norm_num)).mul_left 4)
      fun j => (abs_nearTerm_le p.2 p.1.2 j).1).trans_eq (by norm_num)

theorem polyU_depth {n : Γ.ι → ℕ} (hq : Poly Γ q) (hn : PolyU Γ n) : PolyU Γ fun i => depth (n i) (q i) :=
  (Poly.const 2).un_clog
    (((((Poly.const 16).rat_mul hq).rat_mul hn.toPoly.rat_natCast).rat_natCeil.nat_sub (.const 1)).nat_sqrt.nat_add
    (.const 3))

/-- The approximations of the angles are computed in polynomial time. -/
theorem poly_angleBits {n k b r : Γ.ι → ℕ} (hq : Poly Γ q) (ha : Poly Γ a) (hn : PolyU Γ n) (hk : PolyU Γ k)
    (hb : PolyU Γ b) (hr : Poly Γ r) : Poly Γ fun i => angleBits (n i) (k i) (q i) (a i) (b i) (r i) := by
  have hD : PolyU Γ fun i => 164 * n i + (2 * (k i + 3) + 2) := by poly
  have val {q a : Γ.ι → ℚ} (hq : Poly Γ q) (ha : Poly Γ a) :
      Poly Γ fun i => value (q i) (a i) (164 * n i + (2 * (k i + 3) + 2)) :=
    (polyA_mass hq ha (hD.toPoly.nat_add (.const 2))).at hD.un_succ
  have hx : Poly Γ fun i => ratio (q i) (a i) (b i) (r i) (164 * n i + (2 * (k i + 3) + 2)) :=
    (Poly.const 0).rat_max ((Poly.const 1).rat_min ((val (by poly) (by poly)).rat_div (val (by poly) (by poly))))
  exact ByBits.poly_digits (hk.un_add (.const (UnaryNumber.mk 5))) ((Poly.const 1).rat_sub hx)

end QL.P02.Prep
