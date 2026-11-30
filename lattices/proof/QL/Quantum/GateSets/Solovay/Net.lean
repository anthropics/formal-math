/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Gates
public import QL.Quantum.GateSets.Solovay.Euler
public import QL.Quantum.GateSets.Solovay.Numeric
import QL.Quantum.GateSets.Solovay.Kernel
import QL.Data.Sizes.Rules
import QL.Quantum.Ops.Gate

/-! # An explicit net of words in H and T

The hardcoded information of [vMW12] Theorem 4.3 for the one-qubit gates of the machine: the three Euler angles of an
element of `SU(2)` are replaced by multiples of one angle, which is near `3760 π / 9109`. -/

public section

namespace QL.OneQubit

open Matrix Real Complex VMW12
open scoped Matrix.Norms.L2Operator

/-- If `θ` is near `p / q` in lowest terms, its first `q` multiples come near every number modulo one. -/
theorem exists_multiple_near {θ δ : ℝ} {p q : ℕ} (hq : 0 < q) (coprime : p.Coprime q) (h : |θ - p / q| ≤ δ) (t : ℝ) :
    ∃ k < q, ∃ n : ℤ, |t - (k * θ + n)| ≤ 1 / (2 * q) + q * δ := by
  obtain ⟨u, v, bezout⟩ : IsCoprime (p : ℤ) q := Nat.isCoprime_iff_coprime.2 coprime
  set r := round (t * q)
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (r * u) (mod_cast hq.ne' : (q : ℤ) ≠ 0))
  have lt : k < q := by exact_mod_cast hk ▸ Int.emod_lt_of_pos (r * u) (mod_cast hq : (0 : ℤ) < q)
  have residue : k * p + (r * u / q * p + r * v) * q = r := by
    linear_combination p * Int.emod_add_mul_ediv (r * u) q - p * hk + r * bezout
  refine ⟨k, lt, r * u / q * p + r * v, ?_⟩
  generalize r * u / q * p + r * v = n at residue
  have split : t - (k * θ + n) = (t * q - r) / q - k * (θ - p / q) := by
    rw [← residue]
    push_cast
    field
  calc |t - (k * θ + n)| ≤ |t * q - r| / q + k * |θ - p / q| := by
        rw [split]
        simpa [abs_div, abs_mul] using abs_sub ((t * q - r) / q) (k * (θ - p / q))
    _ ≤ 1 / 2 / q + q * δ := by
        gcongr
        exact abs_sub_round _
    _ = 1 / (2 * q) + q * δ := by rw [div_div]

/-- The Taylor polynomial of the cosine. -/
private theorem abs_cos_sub_le {y : ℝ} (h0 : 0 ≤ y) (h : y ≤ 1) :
    |Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800)| ≤ y ^ 12 / 10 ^ 8 := by
  have norm : ‖(y * I : ℂ)‖ = y := by simp [abs_of_nonneg h0]
  have bound := (abs_re_le_norm _).trans (Complex.exp_bound (x := y * I) (n := 12) (norm.trans_le h) (by norm_num))
  have term (m : ℕ) : ((y * I : ℂ) ^ m / m.factorial).re = y ^ m / m.factorial * (I ^ m).re := by
    rw [mul_pow, mul_div_right_comm]
    norm_cast
    exact re_ofReal_mul ..
  rw [sub_re, exp_ofReal_mul_I_re, re_sum, norm] at bound
  simp only [term, Finset.sum_range_succ, Finset.sum_range_zero] at bound
  norm_num [Nat.factorial, pow_succ I] at bound
  refine le_trans (le_of_eq (congrArg _ (by ring))) (bound.trans ?_)
  rw [div_eq_mul_one_div (y ^ 12)]
  gcongr _ * ?_
  norm_num

/-- The angle to nine decimal places, by interval arithmetic: `π - 2 angle` has the cosine `(2 + √2) / 4`. -/
theorem abs_angle_div_pi_sub_le : |angle / π - (3760 : ℕ) / (9109 : ℕ)| ≤ 1 / 10 ^ 9 := by
  have root_lo : (1.4142135623730 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have root_hi : √2 ≤ (1.4142135623731 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have cosine : Real.cos (π - 2 * angle) = (2 + √2) / 4 := by
    rw [Real.cos_pi_sub, cos_two_mul_angle]
    ring
  have range : π - 2 * angle ∈ Set.Icc 0 π := by
    have acute : angle ≤ π / 2 := arccos_le_pi_div_two.2 (by rw [Real.sin_pi_div_eight]; positivity)
    have nonneg : 0 ≤ angle := arccos_nonneg _
    constructor <;> linarith
  have small (y : ℝ) (h0 : 0 ≤ y) (h : y ≤ 1) : y ∈ Set.Icc 0 π := ⟨h0, by linarith [pi_gt_three]⟩
  have lo : (0.5480284075 : ℝ) ≤ π - 2 * angle := by
    refine (strictAntiOn_cos.le_iff_ge range (small _ (by norm_num) (by norm_num))).1 ?_
    have taylor := (abs_le.1 (abs_cos_sub_le (y := 0.5480284075) (by norm_num) (by norm_num))).1
    rw [cosine]
    linarith
  have hi : π - 2 * angle ≤ (0.5480284077 : ℝ) := by
    refine (strictAntiOn_cos.le_iff_ge (small _ (by norm_num) (by norm_num)) range).1 ?_
    have taylor := (abs_le.1 (abs_cos_sub_le (y := 0.5480284077) (by norm_num) (by norm_num))).2
    rw [cosine]
    linarith
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ pi_pos, div_le_iff₀ pi_pos]
  push_cast
  constructor <;> linarith [pi_gt_d20, pi_lt_d20]

/-- The rotation `T H T³ H T`. -/
@[expose] noncomputable def spin : Op := tee * had * tee ^ 3 * had * tee

/-- A power of the word is, up to a phase, a rotation by an angle near `t`. -/
private theorem exists_pow_eq_turn {q : ℕ} {r : ℝ} (h : ∀ t : ℝ, ∃ k < q, ∃ n : ℤ, |t - (k * (angle / π) + n)| ≤ r)
    {N : Op} (hN : N * N = -1) (t : ℝ) :
    ∃ k < q, ∃ (c : ℂ) (s : ℝ), ‖c‖ = 1 ∧ c • (exp (5 * π / 8 * I) • turn N angle) ^ k = turn N s ∧
      |t - s| ≤ π * r := by
  obtain ⟨k, lt, n, near⟩ := h (t / π)
  have phase : ‖exp (5 * π / 8 * I)‖ = 1 := by simpa using norm_exp_ofReal_mul_I (5 * π / 8)
  refine ⟨k, lt, (-1) ^ n * (exp (5 * π / 8 * I) ^ k)⁻¹, k * angle + n * π, by simp [phase], ?_, ?_⟩
  · rw [_root_.smul_pow, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ (Complex.exp_ne_zero _)), turn_pow hN,
      turn_add_int_mul_pi]
  · calc _ = π * |t / π - (k * (angle / π) + n)| := by
          rw [← abs_of_pos pi_pos, ← abs_mul, abs_of_pos pi_pos]
          congr 1
          field_simp
      _ ≤ π * r := by gcongr

/-- The three Euler angles are replaced by multiples of `angle`. -/
theorem exists_powers_near {q : ℕ} {r : ℝ} (h : ∀ t : ℝ, ∃ k < q, ∃ n : ℤ, |t - (k * (angle / π) + n)| ≤ r)
    {U : Op} (hU : U ∈ specialUnitaryGroup (Fin 2) ℂ) : ∃ a < q, ∃ b < q, ∃ c < q, ∃ z : ℂ, ‖z‖ = 1 ∧
      ‖U - z • (spin ^ a * (had * tee ^ 4 * spin ^ b * (tee ^ 4 * had)) * spin ^ c)‖ ≤ 3 * (π * r) := by
  have hN := axis_mul_self axisX_sq_add_axisZ_sq
  have hM : axis axisZ (-axisX) * axis axisZ (-axisX) = -1 :=
    axis_mul_self (by rw [neg_sq, add_comm, axisX_sq_add_axisZ_sq])
  obtain ⟨α, β, γ, rfl⟩ := exists_euler axisX_sq_add_axisZ_sq hU
  obtain ⟨a, ha, u, α', hu, first, near_α⟩ := exists_pow_eq_turn h hN α
  obtain ⟨b, hb, v, β', hv, second, near_β⟩ := exists_pow_eq_turn h hN β
  obtain ⟨c, hc, w, γ', hw, third, near_γ⟩ := exists_pow_eq_turn h hN γ
  have product : (u * v * w) • (spin ^ a * (had * tee ^ 4 * spin ^ b * (tee ^ 4 * had)) * spin ^ c) =
      turn (axis axisX axisZ) α' * turn (axis axisZ (-axisX)) β' * turn (axis axisX axisZ) γ' := by
    rw [← conj_axis, ← conj_turn conj_mul_inv, ← first, ← second, ← third, ← word_eq_turn, ← spin]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    congr 1
    ring
  have uN := turn_mem_unitary hN (conjTranspose_axis ..)
  have uM := turn_mem_unitary hM (conjTranspose_axis ..)
  refine ⟨a, ha, b, hb, c, hc, u * v * w, by simp [hu, hv, hw], ?_⟩
  grw [product, VMW12.norm_mul_sub_mul_le (mul_mem (uN _) (uM _)) (uN _), VMW12.norm_mul_sub_mul_le (uN _) (uM _),
    norm_turn_sub_le hN (conjTranspose_axis ..), norm_turn_sub_le hM (conjTranspose_axis ..),
    norm_turn_sub_le hN (conjTranspose_axis ..), near_α, near_β, near_γ]
  exact le_of_eq (by ring)

/-! ## The list of words -/

deriving instance Enc for Letter

theorem had_mem_unitary : had ∈ unitaryGroup (Fin 2) ℂ := by
  have hermitian : star had = had := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [had]
  rw [mem_unitaryGroup_iff, hermitian, had_mul_had]

theorem tee_mem_unitary : tee ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tee, mul_apply, Fin.sum_univ_two, mul_conj', Ket.norm_ω₈]

namespace Letter

/-- The matrix of a gate. -/
@[expose] noncomputable def mat : Letter → unitaryGroup (Fin 2) ℂ
  | h => ⟨had, had_mem_unitary⟩
  | t => ⟨tee, tee_mem_unitary⟩
  | tInv => ⟨tee, tee_mem_unitary⟩⁻¹

/-- The inverse of a gate. -/
@[expose] def inv : Letter → Letter
  | h => h
  | t => tInv
  | tInv => t

theorem mat_inv (g : Letter) : g.inv.mat = g.mat⁻¹ := by
  cases g
  · exact eq_inv_of_mul_eq_one_left (Subtype.ext had_mul_had)
  · rfl
  · exact (inv_inv _).symm

end Letter

open Letter

/-- The word `T H T³ H T`, `k` times. -/
@[expose] def spins (k : ℕ) : List Letter := (List.replicate k [t, h, t, t, t, h, t]).flatten

/-- The word for `spin ^ a * (H T⁴ * spin ^ b * T⁴ H) * spin ^ c`. -/
@[expose] def candidate (a b c : ℕ) : List Letter := spins c ++ [h, t, t, t, t] ++ spins b ++ [t, t, t, t, h] ++ spins a

/-- A bound for the exponents; irreducible, so that the list is never unfolded. -/
irreducible_def steps : ℕ := 96 * 96

/-- A bound for the lengths of the words. -/
@[expose] def longest : ℕ := 21 * steps + 10

/-- The words with exponents below `s`. -/
@[expose] def candidates (s : ℕ) : List (List Letter) :=
  (List.range s).flatMap fun a => (List.range s).flatMap fun b => (List.range s).map (candidate a b)

/-- The words with exponents below `steps`. -/
@[expose] def net : List (List Letter) := candidates steps

theorem word_spins (k : ℕ) : (wordProd mat (spins k)).1 = spin ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spins, List.replicate_succ, List.flatten_cons, wordProd_append, ← spins, Submonoid.coe_mul, ih, pow_succ]
    simp [wordProd, mat, spin, pow_succ, mul_assoc]

theorem word_candidate (a b c : ℕ) :
    (wordProd mat (candidate a b c)).1 = spin ^ a * (had * tee ^ 4 * spin ^ b * (tee ^ 4 * had)) * spin ^ c := by
  simp only [candidate, wordProd_append, Submonoid.coe_mul, word_spins]
  simp [wordProd, mat, pow_succ, mul_assoc]

theorem mem_net {w : List Letter} : w ∈ net ↔ ∃ a < steps, ∃ b < steps, ∃ c < steps, candidate a b c = w := by
  simp [net, candidates]

theorem ne_nil_of_mem_net : ∀ w ∈ net, w ≠ [] := fun w hw => by
  obtain ⟨a, -, b, -, c, -, rfl⟩ := mem_net.1 hw
  simp [candidate]

private theorem length_candidate (a b c : ℕ) : (candidate a b c).length = 7 * (a + b + c) + 10 := by
  simp [candidate, spins]
  omega

private theorem length_le_of_mem_candidates {s : ℕ} : ∀ w ∈ candidates s, w.length ≤ 21 * s + 10 := by
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range]
  rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩
  rw [length_candidate]
  omega

theorem length_le_of_mem_net : ∀ w ∈ net, w.length ≤ longest := length_le_of_mem_candidates

/-- Every element of `SU(2)` is near a word of the list, up to a phase. -/
theorem netUpToPhase_net : NetUpToPhase mat (61 / 32768 / 3) net := fun U => by
  obtain ⟨a, ha, b, hb, c, hc, z, hz, near⟩ := exists_powers_near
    (exists_multiple_near (by norm_num) (by norm_num) abs_angle_div_pi_sub_le) U.2
  have lt {k : ℕ} (h : k < 9109) : k < steps := h.trans (by norm_num [steps_def])
  refine ⟨_, mem_net.2 ⟨a, lt ha, b, lt hb, c, lt hc, rfl⟩, z, hz, ?_⟩
  rw [word_candidate]
  refine near.trans ?_
  push_cast
  linarith [pi_lt_d2]

/-! ## The list is computed -/

derive_poly Letter.inv

private derive_poly spins given unary k

private theorem poly_candidate {Γ : Ctx} {a b c : Γ.ι → ℕ} (ha : PolyU Γ a) (hb : PolyU Γ b) (hc : PolyU Γ c) :
    Poly Γ fun i => candidate (a i) (b i) (c i) := by
  have short (i) : (candidate (a i) (b i) (c i)).length ≤ 7 * (a i + b i + c i) + 10 := (length_candidate ..).le
  exact .resize (by poly [candidate]) (by size)

private theorem poly_candidates {Γ : Ctx} {s : Γ.ι → ℕ} (hs : PolyU Γ s) : Poly Γ fun i => candidates (s i) := by
  have few (i) : (candidates (s i)).length ≤ s i ^ 3 := by simp [candidates, List.length_flatMap, pow_succ, mul_assoc]
  have short (i) : ∀ w ∈ candidates (s i), w.length ≤ 21 * s i + 10 := length_le_of_mem_candidates
  exact .resize (by poly [candidates, poly_candidate]) (by size)

theorem poly_longest {Γ : Ctx} : Poly Γ fun _ => longest :=
  (Poly.const (21 * (96 * 96) + 10)).congr fun _ => by rw [longest, steps_def]

/-- The list is not quoted: it is computed from the number `96`. -/
theorem poly_net {Γ : Ctx} : Poly Γ fun _ => net :=
  (poly_candidates ((Poly.un_const 96).un_mul (.un_const 96))).congr fun _ => by rw [net, steps_def]

end QL.OneQubit
