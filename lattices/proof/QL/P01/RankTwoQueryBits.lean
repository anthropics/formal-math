/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Data.RankTwoEnc
public import QL.P01.Descent.Rule
import QL.P01.Data.Checked
import QL.Num.Logs.Basic

/-! # The bit length of the inputs of the rank-two oracle (Lemma 22.1, Theorem 22.4)

The bit length is that of Definition C.2: the Gram matrix, the two ideals `𝓞`, and `e^{2ϰ}`. -/

public section

namespace QL.Descent

open Matrix RankTwo Module

variable {k m n : ℕ}

private theorem bits_dyadic_le {x : ℚ} {d e : ℕ} {z : ℤ} (hz : (2 ^ d : ℕ) * x = z) (h : |x| ≤ 2 ^ e) :
    bits x ≤ 2 * d + e + 2 := bits_rat_le (Rat.den_le_of_mul_eq (Nat.two_pow_pos d) hz) h

private theorem two_pow_mul_mesh (z : ℤ) : (2 ^ (4 + k + m) : ℕ) * (z * mesh k (2 ^ m)) = z := by
  push_cast [mesh]
  field

/-- Proof of Lemma 22.1, last sentence: the bits of `(r, t̃)`, for `N = 2ᵏ` and `r = 2ᵐ`. -/
private theorem bits_roundParam_le {t : EN k} (ht : ∀ j, |coord t j| ≤ 1 / 2) :
    bits ((2 ^ m : ℚ), roundParam (2 ^ m) t) ≤ 12 * 2 ^ k * (k + m + 1) := by
  have bits_r : bits (2 ^ m : ℚ) ≤ 2 * 0 + m + 2 :=
    bits_dyadic_le (z := 2 ^ m) (by simp) (abs_of_pos (by positivity)).le
  have bits_t : bits (roundParam (2 ^ m) t) ≤ 2 ^ k * (2 * (4 + k + m) + 0 + 2) := by
    refine (bits_fun_le (c := 2 * (4 + k + m) + 0 + 2) fun j => ?_).trans_eq (by simp)
    obtain ⟨h, z, hz⟩ := coord_roundParam (r := 2 ^ m) (one_le_pow₀ one_le_two) ht j
    exact bits_dyadic_le (hz ▸ two_pow_mul_mesh z) (h.trans_eq (pow_zero 2).symm)
  rw [bits_mk]
  nlinarith [Nat.one_le_two_pow (n := k), Nat.zero_le (2 ^ k * k), Nat.mul_le_mul_right m (Nat.one_le_two_pow (n := k))]

/-- PAPER. Lemma 22.1, for `N = 2ᵏ`: `2/3 𝔤 ≤ 𝔤̃ ≤ 3/2 𝔤`, and `(r, t̃)` has `O(N log (2 N r))` bits. Section 22 reads
the inequalities as `gram_roundParam`, without the hypothesis on `t`. -/
theorem roundParam_spec {r : ℚ} (pow : IsPow2 r) (hr : 1 ≤ r) {t : EN k} (ht : ∀ j, |coord t j| ≤ 1 / 2) :
    TotLe (((2 / 3 : ℚ) : EN k) • gram r t) (gram r (roundParam r t)) ∧
      TotLe (gram r (roundParam r t)) (((3 / 2 : ℚ) : EN k) • gram r t) ∧
      (bits (r, roundParam r t) : ℝ) ≤ 18 * (2 ^ k * Real.log (2 * 2 ^ k * r)) := by
  obtain ⟨lower, upper⟩ := gram_roundParam (one_pos.trans_le hr) t
  obtain ⟨m, hm⟩ := pow.exists_nat (mod_cast hr)
  obtain rfl : r = 2 ^ m := mod_cast hm
  have log_eq : Real.log (2 * 2 ^ k * (2 ^ m : ℚ)) = (k + m + 1) * Real.log 2 := by logs
  refine ⟨lower, upper, ?_⟩
  calc (bits ((2 ^ m : ℚ), roundParam (2 ^ m) t) : ℝ) ≤ 12 * 2 ^ k * (k + m + 1) :=
        mod_cast bits_roundParam_le (m := m) ht
    _ = 18 * (2 ^ k * ((k + m + 1) * (2 / 3))) := by ring
    _ ≤ _ := by rw [log_eq]; gcongr; linarith [Real.log_two_gt_d9]

/-- Proof of Theorem 22.4, last paragraph: if the coordinates of `t` lie in `[-1, 1]` and are multiples of `2⁻⁴/(N r)`,
then `2⁴ N r t ∈ 𝓞`, and the entries `r`, `-r t` and `r t² + 1/r` of the Gram matrix lie in `(2⁴ N r)⁻² 𝓞` and have
`O(N log (2 N r))` bits; here `N = 2ᵏ` and `r = 2ᵐ`. -/
private theorem bits_gram_le {t : EN k} (h : ∀ j, |coord t j| ≤ 1 ∧ ∃ z : ℤ, coord t j = z * mesh k (2 ^ m)) (a b) :
    bits (gram (2 ^ m) t a b) ≤ 22 * 2 ^ k * (k + m + 1) := by
  have integral : IsIntegral ℤ ((2 ^ (4 + k + m) : ℕ) * t) :=
    isIntegral_iff_coord.2 fun j => (h j).2.imp fun z hz => by rw [coord_natCast_mul, hz, two_pow_mul_mesh]
  have two (a : ℕ) : IsIntegral ℤ ((2 : EN k) ^ a) := (isIntegral_natCast 2).pow a
  have ht (v : Place (EN k)) : |v t| ≤ 2 ^ (k + 1) :=
    (abs_le_of_coord (c := 1) (fun j => by exact_mod_cast (h j).1) v).trans (by rw [pow_succ]; linarith)
  have key {x : EN k} (hd : IsIntegral ℤ ((2 ^ (2 * (4 + k + m)) : ℕ) * x))
      (he : ∀ v : Place (EN k), |v x| ≤ 2 ^ (2 * k + m + 3)) : bits x ≤ 22 * 2 ^ k * (k + m + 1) :=
    (bits_en_le (Nat.two_pow_pos _) le_rfl hd he).trans (by rw [mul_comm 22, mul_assoc]; gcongr; omega)
  have first : bits (((2 ^ m : ℚ) : EN k)) ≤ _ := key (by exact_mod_cast (two _).mul (two m)) fun v => by
    simpa [map_ofNat] using pow_le_pow_right₀ (one_le_two (α := ℝ)) (by omega : m ≤ 2 * k + m + 3)
  have mixed : bits (-(((2 ^ m : ℚ) : EN k) * t)) ≤ _ := key
    (by convert (((two (4 + k + m)).mul (two m)).mul integral).neg using 1; push_cast; ring) fun v => by
      have : (2 : ℝ) ^ m * 2 ^ (k + 1) ≤ 2 ^ (2 * k + m + 3) := by logs
      simpa [abs_mul, map_ofNat] using (mul_le_mul_of_nonneg_left (ht v) (by positivity)).trans this
  have last : HasBits.bits (((2 ^ m : ℚ) : EN k) * t ^ 2 + ((2 ^ m : ℚ) : EN k)⁻¹) ≤ _ := key
    (by convert ((two m).mul (integral.pow 2)).add (two (8 + 2 * k + m)) using 1; push_cast; field_simp; ring)
    fun v => by
      have e : v (((2 ^ m : ℚ) : EN k) * t ^ 2 + ((2 ^ m : ℚ) : EN k)⁻¹) = 2 ^ m * |v t| ^ 2 + (2 ^ m)⁻¹ := by
        simp [map_ofNat]
      rw [e, abs_of_nonneg (by positivity)]
      calc _ ≤ 2 ^ m * (2 ^ (k + 1)) ^ 2 + (2 : ℝ) ^ (2 * k + m + 2) := by
            gcongr
            exacts [ht v, by logs]
        _ = _ := by ring
  fin_cases a <;> fin_cases b
  exacts [first, mixed, mixed, last]

private theorem bits_of_rowSpan_eq_top {r ν : ℕ} {T : Matrix (Fin r) (Fin ν) ℤ} (h : IsHNF T) (e : rowSpan T = ⊤) :
    bits T = 2 * ν ^ 2 := by
  obtain rfl : r = ν := by rw [← h.finrank_rowSpan, e, finrank_top, finrank_fin_fun]
  have all : rowSpan (1 : Matrix (Fin r) (Fin r) ℤ) = ⊤ :=
    top_unique fun x _ => Matrix.mem_span_row.2 ⟨x, vecMul_one x⟩
  rw [h.eq_of_rowSpan_eq isHNF_one (e.trans all.symm)]
  have (i j : Fin r) : bits ((1 : Matrix (Fin r) (Fin r) ℤ) i j) = 2 := by
    rw [one_apply, bits_int]; split_ifs <;> rfl
  simp [bits_matrix, this, sq, mul_comm, mul_assoc]

/-- Proof of Theorem 22.4, last sentence: the fractional ideal `𝓞` has `O(N²)` bits; it is given by `d = 1` and the unit
matrix. -/
private theorem bits_one : bits (1 : FractionalIdealOf (EN k)) = 2 + 2 * (2 ^ k) ^ 2 := by
  have mem (x : EN k) : x ∈ (1 : FractionalIdealOf (EN k)) ↔ IsIntegral ℤ x := isIntegral_iff_mem_one.symm
  have hd : idealDen (1 : FractionalIdealOf (EN k)) = 1 :=
    le_antisymm ((isLeast_idealDen 1).2 ⟨le_rfl, fun x hx => by simpa using (mem x).1 hx⟩) (isLeast_idealDen 1).1.1
  have h := idealHNF_spec (1 : FractionalIdealOf (EN k))
  rw [bits_ideal, bits_of_rowSpan_eq_top h.1 (top_unique fun z _ => (h.2.1 z).2 ⟨ofCoord fun j => z j,
    (mem _).2 (isIntegral_iff_coord.2 fun j => ⟨z j, by simp⟩), by simp [hd]⟩), hd]
  rfl

/-- Proof of Theorem 22.4, last assertion, for `N = 2ᵏ` and `Θ = 2ⁿ`, where `r = 2¹¹ⁿ`, `e^{2ϰ} = 2⁴ⁿ` and
`n ≤ c_Q = 22 log Θ`. -/
theorem Par.IsQuery.bits_le_of_eq {P : Par} {q : Query (EN k)} (h : P.IsQuery q) (hn : P.Θ = 2 ^ n) :
    q.bits ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + n) := by
  have hr : q.r = 2 ^ (n * 11) := by rw [h.r_eq, hn, pow_mul]
  have hx : q.x = 2 ^ (n * 4) := by rw [h.x_eq, hn, pow_mul]
  have bits_gram : bits q.gram ≤ 4 * (22 * 2 ^ k * (k + n * 11 + 1)) := by
    have := bits_gram_le (hr ▸ h.coord)
    rw [Query.gram, hr, bits_matrix]
    simp only [Fin.sum_univ_two]
    linarith [this 0 0, this 0 1, this 1 0, this 1 1]
  have bits_x : bits q.x ≤ 2 * 0 + n * 4 + 2 :=
    bits_dyadic_le (z := 2 ^ (n * 4)) (by simp [hx]) (by rw [hx, abs_of_pos (by positivity)])
  have e : q.bits = 2 * bits (1 : FractionalIdealOf (EN k)) + bits q.gram + bits q.x := by
    rw [two_mul]; exact congrArg (· + bits q.gram + bits q.x) (Fin.sum_univ_two _)
  have hk : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  rw [e, bits_one]
  generalize 2 ^ k = N at *
  nlinarith [Nat.mul_le_mul_left N hk, Nat.zero_le (k * n), Nat.mul_le_mul_right n hk]

/-- The inputs `(𝓞², 𝔤_{r,t})` and `ϰ` of the rank-two oracle have `O(N (N + c_Q))` bits, `c_Q = 22 log Θ`. -/
theorem Par.IsQuery.bits_le {P : Par} {q : Query (EN k)} (h : P.IsQuery q) (hΘ : IsPow2 P.Θ) :
    (q.bits : ℝ) ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + 22 * Real.log P.Θ) := by
  obtain ⟨n, hn⟩ := hΘ.exists_nat (by exact_mod_cast P.one_le)
  have log_r : Real.log q.r = 22 * Real.log P.Θ / 2 := by
    rw [h.r_eq, Rat.cast_pow, Real.log_pow]
    ring
  have n_le : n ≤ 2 * Real.log q.r := by logs [h.r_eq]
  calc (q.bits : ℝ) ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + n) := mod_cast h.bits_le_of_eq (mod_cast hn)
    _ ≤ _ := by gcongr; linarith

/-- Proof of Theorem 22.4, last assertion, in closed form: in every execution of the improvement procedure the rank-two
oracle is called on lattices `(𝓞², 𝔤_{r,t})` of `O(N (N + c_Q))` bits (the bits of `e^{2ϰ}` included), with `r = Θ¹¹`
and `e^{2ϰ} = Θ⁴`. -/
theorem Input.descentOn_asks_bits [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {δ g j D : ℕ}
    {U : LatData (EN k) (Fin δ)} {P : Par} {c cs x} (h : Input U D g j c cs x) (hP : P.For k δ D) :
    Alg.Asks ⊤ (descentOn U P g j c cs x) (Sum.elim (fun _ => True) fun q => q.r = P.Θ ^ 11 ∧ q.x = P.Θ ^ 4 ∧
      (q.bits : ℝ) ≤ 2 ^ 10 * 2 ^ k * (2 ^ k + 22 * Real.log P.Θ)) := by
  refine (h.descentOn_asks hP).mono ?_
  rintro (q | q) hq
  exacts [trivial, ⟨hq.r_eq, hq.x_eq, hq.bits_le hP.theta.pow⟩]

end QL.Descent
