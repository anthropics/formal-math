/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Oracle.GivenSolver
public import QL.P01.Decode.Time
import QL.P01.Decode.Paced
public import QL.Data.Number.Root
import QL.P01.Decode.Lattice.VJ
import QL.Num.Logs.Basic

/-! # Corollary 11.17 and Theorem B(a): list decoding at radius `nd_min / γ`, with a filtration oracle -/

public section

namespace QL

/-! ## The computation of `J`, and a bound for it in time polynomial in the bits of `γ` -/

section

open Real Alg
open scoped ENNReal

theorem vJLt_iff {γ : ℚ} (h : 1 < γ) {j : ℕ} : VJLt γ j ↔ 1 ≤ j ∧ decodingRatio j < γ :=
  and_congr_right fun hj => by rw [vJ_lt_iff hj (by exact_mod_cast one_pos.trans h)]; norm_cast

theorem vJLt_leastJ {γ : ℚ} (h : 1 < γ) : VJLt γ (leastListIndex γ) :=
  (vJLt_iff h).2 ⟨one_le_leastJ (mod_cast h), vJ_leastJ_lt (mod_cast h)⟩

/-- The least `J ≥ 1` with `v_J < γ`, computed. -/
@[expose] def findJ (γ : ℚ) : ℕ := if h : 1 < γ then Nat.find ⟨_, vJLt_leastJ h⟩ else 0

/-- A number between `J` and `11 J`. -/
@[expose] def boundJ (γ : ℚ) : ℕ := 2 * ⌈1 / (γ - 1)⌉₊ * (⌈1 / (γ - 1)⌉₊.log2 + 2)

/-- A number between `k_*` and `11 k_*`. -/
@[expose] def boundK (k : ℕ) (γ : ℚ) : ℕ := max (k + 1) (2 * boundJ γ)

section

variable {γ : ℚ} (h : 1 < γ)
include h

theorem findJ_eq : findJ γ = leastListIndex γ := by
  rw [findJ, dite_eq_left h, Nat.find_eq_iff]
  exact ⟨vJLt_leastJ h, fun j hj e => hj.not_ge (leastJ_le e.1 ((vJLt_iff h).1 e).2)⟩

theorem leastJ_le_boundJ : leastListIndex γ ≤ boundJ γ := by
  have hu : (0 : ℝ) < γ - 1 := by exact_mod_cast sub_pos.2 h
  have hM : 1 / ((γ : ℝ) - 1) ≤ ⌈1 / (γ - 1)⌉₊ := by exact_mod_cast Nat.le_ceil (1 / (γ - 1))
  have one_le : 1 ≤ ⌈1 / (γ - 1)⌉₊ := Nat.one_le_ceil_iff.2 (one_div_pos.2 (sub_pos.2 h))
  unfold boundJ
  generalize ⌈1 / (γ - 1)⌉₊ = M at *
  rcases lt_or_ge (2 : ℝ) γ with large | small
  · rw [leastJ_eq_one large]; exact Nat.mul_pos (by omega) (by omega)
  have log_le : log (exp 1 / (γ - 1)) ≤ M.log2 + 2 := by logs
  have factor_le : 3 / (2 * ((γ : ℝ) - 1)) ≤ 3 / 2 * M := by logs
  have log_pos : 0 ≤ log (exp 1 / (γ - 1)) := log_nonneg ((one_le_div hu).2 (by linarith [exp_one_gt_d9]))
  refine Nat.cast_le (α := ℝ).1 (le_of_lt ?_)
  calc (leastListIndex γ : ℝ) < 1 + 3 / (2 * (γ - 1)) * log (exp 1 / (γ - 1)) := leastJ_lt (by linarith) small
    _ ≤ 1 + 3 / 2 * M * (M.log2 + 2) := by gcongr
    _ ≤ _ := by logs

private theorem mul_pow_lt : (leastListIndex γ + 1 : ℝ) * (1 + 1 / leastListIndex γ) ^ leastListIndex γ <
    γ ^ (2 * leastListIndex γ) := by
  have hγ : (1 : ℝ) < γ := mod_cast h
  have hJ := one_le_leastJ hγ
  have power := pow_lt_pow_left₀ (vJ_leastJ_lt hγ) (vJ_pos hJ).le (n := 2 * leastListIndex γ) (by omega)
  rwa [vJ_pow_two_mul hJ, pow_succ', mul_div_assoc, ← div_pow, add_div, div_self (by positivity)] at power

private theorem ceil_sub_one_mul_lt : ((⌈1 / (γ - 1)⌉₊ : ℝ) - 1) * (γ - 1) < 1 := by
  have hγ : (0 : ℝ) < γ - 1 := mod_cast sub_pos.2 h
  rw [← lt_div_iff₀ hγ, sub_lt_iff_lt_add]
  exact_mod_cast Nat.ceil_lt_add_one (one_div_pos.2 (sub_pos.2 h)).le

/-- Otherwise `γ ≤ 1 + 1/J`, but `(1 + 1/J)^J ≤ J + 1` says `1 + 1/J ≤ v_J`. -/
private theorem ceil_le_leastJ : ⌈1 / (γ - 1)⌉₊ ≤ leastListIndex γ := by
  have hγ : (1 : ℝ) < γ := mod_cast h
  have hJ := one_le_leastJ hγ
  have power := mul_pow_lt h
  have ceil := ceil_sub_one_mul_lt h
  generalize ⌈1 / (γ - 1)⌉₊ = M, leastListIndex γ = J at *
  by_contra! lt
  have γ_le : (γ : ℝ) ≤ 1 + 1 / J := by logs [(J : ℝ) ≤ M - 1, J * (γ - 1 : ℝ) ≤ 1]
  have euler : (1 + 1 / J : ℝ) ^ J ≤ J + 1 := by
    obtain rfl | two_le := hJ.eq_or_lt
    · norm_num
    · have : (2 : ℝ) ≤ J := mod_cast two_le
      rw [one_div]
      linarith [one_add_inv_pow_le_exp (n := J), exp_one_lt_d9]
  refine power.not_ge ?_
  logs

/-- Let `M = ⌈1/(γ - 1)⌉ ≤ J`. For `M < 16` the bound holds with `M` in place of `J`. Otherwise `M (γ - 1) ≤ 16/15`,
so that `M log(J + 1) ≤ 32 J / 15`, and `lg M + 2 ≤ (3/2) lg(J + 1) ≤ (13/6) log(J + 1)`. -/
theorem boundJ_le : 2 * boundJ γ + 11 ≤ 22 * leastListIndex γ := by
  have hγ : (1 : ℝ) < γ := mod_cast h
  have one_le : 1 ≤ ⌈1 / (γ - 1)⌉₊ := Nat.one_le_ceil_iff.2 (one_div_pos.2 (sub_pos.2 h))
  have M_le := ceil_le_leastJ h
  have power := mul_pow_lt h
  have ceil := ceil_sub_one_mul_lt h
  unfold boundJ
  generalize ⌈1 / (γ - 1)⌉₊ = M, leastListIndex γ = J at *
  obtain small | large := lt_or_ge M 16
  · have few : ∀ M < 16, 1 ≤ M → 2 * (2 * M * (M.log2 + 2)) + 11 ≤ 22 * M := by decide
    exact (few M small one_le).trans (Nat.mul_le_mul_left _ M_le)
  have log_le : log (J + 1) ≤ 2 * J * (γ - 1) :=
    calc log (J + 1) ≤ 2 * J * log γ := by logs
      _ ≤ _ := by gcongr; logs
  have gap : M * ((γ : ℝ) - 1) ≤ 16 / 15 := by logs
  have product : M * log (J + 1) ≤ 32 / 15 * J := by logs
  have lg_le : (M.log2 + 2 : ℝ) ≤ 13 / 6 * log (J + 1) := by logs
  logs [mul_le_mul_of_nonneg_left lg_le M.cast_nonneg]

theorem kStar_le_boundK (k : ℕ) : decodingRank k γ ≤ boundK k γ := by
  have := leastJ_le_boundJ h
  unfold decodingRank boundK; omega

theorem boundK_le (k : ℕ) : boundK k γ ≤ 11 * decodingRank k γ := by
  have := boundJ_le h
  have := one_le_leastJ (γ := γ) (by exact_mod_cast h)
  unfold decodingRank boundK; omega

end

/-- Let `M = ⌈1/(γ - 1)⌉`, `M'` the same for `γ'`, and `J = j + 1` the common value. By the convexity of `x log x`,
`γ^(2j) ≤ v_j^(2j) ≤ v_J^(2J) < γ'^(2J)`. If `M + 3 ≤ M'`, this gives `j/(M + 1) < (j + 1)/(M + 2)`; but `M' ≤ J`. -/
private theorem ceil_le_add_two {γ γ' : ℚ} (h : 1 < γ) (h' : 1 < γ') (same : leastListIndex γ = leastListIndex γ') :
    ⌈1 / (γ' - 1)⌉₊ ≤ ⌈1 / (γ - 1)⌉₊ + 2 := by
  have hγ : (1 : ℝ) < γ := mod_cast h
  have hγ' : (1 : ℝ) < γ' := mod_cast h'
  have one_le : 1 ≤ ⌈1 / (γ - 1)⌉₊ := Nat.one_le_ceil_iff.2 (one_div_pos.2 (sub_pos.2 h))
  have le_ceil : 1 / ((γ : ℝ) - 1) ≤ ⌈1 / (γ - 1)⌉₊ := mod_cast Nat.le_ceil (1 / (γ - 1))
  have ceil := ceil_sub_one_mul_lt h'
  have M'_le := ceil_le_leastJ h'
  have below := vJ_leastJ_lt hγ'
  have least {j} (hj : 1 ≤ j) (lt : decodingRatio j < γ) : leastListIndex γ' ≤ j := same ▸ leastJ_le hj lt
  generalize ⌈1 / (γ - 1)⌉₊ = M, ⌈1 / (γ' - 1)⌉₊ = M', leastListIndex γ' = J at *
  by_contra! far
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  have j_pos : 1 ≤ j := by omega
  have j_pos' : (0 : ℝ) < j := mod_cast j_pos
  have above : ¬decodingRatio j < γ := fun lt => (least j_pos lt).not_gt j.lt_succ_self
  rw [vJ_lt_iff j_pos (by positivity), not_lt] at above
  rw [vJ_lt_iff (by omega) (by positivity)] at below
  have convex := convexOn_mul_log.2 j_pos'.le (show (0 : ℝ) ≤ j + 1 + 1 by positivity) one_half_pos.le one_half_pos.le
    (add_halves 1)
  simp only [smul_eq_mul, show (1 / 2 * j + 1 / 2 * (j + 1 + 1) : ℝ) = j + 1 by ring] at convex
  have logs : j * log γ < (j + 1) * log γ' := by logs
  have le_log : 1 / (M + 1) ≤ log γ := by
    rw [div_le_iff₀ (by linarith)] at le_ceil
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by positivity))
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ (by positivity), one_sub_div (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    linarith
  have log_le : log γ' ≤ 1 / (M + 2) := by logs [(M + 2) * (γ' - 1) ≤ (1 : ℝ), γ' - 1 ≤ 1 / (M + 2 : ℝ)]
  have ratio : j * (1 / (M + 1) : ℝ) < (j + 1) * (1 / (M + 2)) :=
    calc _ ≤ j * log γ := by gcongr
      _ < (j + 1) * log γ' := logs
      _ ≤ _ := by gcongr
  rw [mul_one_div, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)] at ratio
  have j_lt : j < M + 1 := by exact_mod_cast (show (j : ℝ) < M + 1 by linarith)
  omega

/-- CONSISTENCY of `DecodingText`, `ListText` and `SecretText`: the number under which the plans are looked up takes at
most three values for each `J`. -/
theorem encard_ceil_le (J : ℕ) : ((fun γ : ℚ => ⌈1 / (γ - 1)⌉₊) '' {γ | 1 < γ ∧ leastListIndex γ = J}).encard ≤ 3 := by
  set ceilings := (fun γ : ℚ => ⌈1 / (γ - 1)⌉₊) '' {γ | 1 < γ ∧ leastListIndex γ = J}
  have window : ceilings ⊆ Finset.Icc (sInf ceilings) (sInf ceilings + 2) := by
    intro M mem
    obtain ⟨γ, ⟨h, e⟩, least⟩ := Nat.sInf_mem ⟨M, mem⟩
    refine Finset.mem_Icc.2 ⟨Nat.sInf_le mem, ?_⟩
    obtain ⟨γ', ⟨h', e'⟩, rfl⟩ := mem
    exact least ▸ ceil_le_add_two h h' (e.trans e'.symm)
  refine (Set.encard_le_encard window).trans_eq ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  exact_mod_cast (by omega)

section
variable {S : Interface} {ans : AllowedAnswers S} {γ : ℚ}

theorem asks_searchJ {ok} : (searchJ γ).Asks ans ok :=
  .loop (fun _ => True) trivial (fun _ _ _ _ => trivial) fun _ _ => by walk

/-- The tests cost nothing, if a round costs nothing. -/
theorem wp_searchJ_free {E : Fn S} {f : ℕ → ℝ≥0∞} {x : ℝ≥0∞} (hf : ∀ j, f j ≤ x) : (searchJ γ).wp E 0 f ≤ x :=
  wp_loop_le (fun _ => x) (fun j => by by_cases c : VJLt γ j <;> simp [c, hf]) 1

variable (h : 1 < γ)
include h

private theorem round_searchJ {j : ℕ} (hj : 1 ≤ j ∧ j ≤ leastListIndex γ) : VJLt γ j ↔ j = leastListIndex γ :=
  ⟨fun c => hj.2.antisymm (leastJ_le c.1 ((vJLt_iff h).1 c).2), (· ▸ vJLt_leastJ h)⟩

private theorem reach_searchJ {j : ℕ}
    (r : Reach ans (fun j => (Alg.step [11, 17, 1] (j, decide (VJLt γ j))).bind fun below =>
    .pure (if below.2 then .inr j else .inl (j + 1))) 1 j) : 1 ≤ j ∧ j ≤ leastListIndex γ := by
  refine r.inv (I := fun j => 1 ≤ j ∧ j ≤ leastListIndex γ) ⟨le_rfl, (vJLt_leastJ h).1⟩ fun j j' hj o => ?_
  have := round_searchJ h hj
  by_cases c : VJLt γ j <;> simp [c] at o this
  omega

theorem sure_searchJ : (searchJ γ).Sure ans (· = leastListIndex γ) := by
  rintro J ⟨j, r, o⟩
  have := round_searchJ h (reach_searchJ h r)
  by_cases c : VJLt γ j <;> simp [c] at o this
  omega

theorem wp_searchJ {L : Laws S} {p} {c : ℝ≥0∞} {f : ℕ → ℝ≥0∞} :
    (searchJ γ).wp (L.fn p) c f ≤ leastListIndex γ * c + f (leastListIndex γ) := by
  refine (wp_loop_le_of_inv (L.good p) (fun j => 1 ≤ j ∧ j ≤ leastListIndex γ)
    (fun j => (leastListIndex γ + 1 - j : ℕ) * c + f (leastListIndex γ)) ⟨le_rfl, (vJLt_leastJ h).1⟩
      (fun j j' hj o => ?_)
    fun j hj => ?_).trans_eq (by simp)
  all_goals have := round_searchJ h hj
  · by_cases c : VJLt γ j <;> simp [c] at o this
    omega
  · rw [show leastListIndex γ + 1 - j = leastListIndex γ - j + 1 by omega, Nat.cast_succ, add_one_mul, add_comm _ c,
      add_assoc]
    by_cases c : VJLt γ j <;> simp [c, -ENNReal.natCast_sub] at this ⊢
    simp [this]

end

variable {Γ : Ctx} {k : Γ.ι → ℕ} {γ : Γ.ι → ℚ}

@[poly] theorem Poly.vJLt (hγ : Poly Γ γ) (hk : PolyU Γ k) : Poly Γ fun i => VJLt (γ i) (k i) := by poly [VJLt]

@[poly] theorem Poly.un_leastJ (hγ : Poly Γ γ) (h1 : ∀ i, 1 < γ i) (hJ : PBd Γ fun i => leastListIndex (γ i)) :
    PolyU Γ fun i => leastListIndex (γ i) :=
  have e i : Nat.find ⟨_, vJLt_leastJ (h1 i)⟩ = leastListIndex (γ i) :=
    (dite_eq_left (h1 i)).symm.trans (findJ_eq (h1 i))
  (un_natFind (hJ.of_le fun i => (e i).le) (hγ.weaken.vJLt var.un_n)).congr fun i => congrArg _ (e i)

/-- The same if `2^((J+1)²)` is polynomially bounded. -/
theorem Poly.un_leastJ_of_two_pow (hγ : Poly Γ γ) (h1 : ∀ i, 1 < γ i)
    (h2 : PBd Γ fun i => 2 ^ (leastListIndex (γ i) + 1) ^ 2) :
    PolyU Γ fun i => leastListIndex (γ i) :=
  hγ.un_leastJ h1
    (h2.of_le fun _ => ((Nat.le_succ _).trans (Nat.le_self_pow two_ne_zero _)).trans Nat.lt_two_pow_self.le)

theorem Feas.searchJ {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
    (hγ : Poly Γ γ) (h1 : ∀ i, 1 < γ i) (hJ : PolyU Γ fun i => leastListIndex (γ i)) :
    Feas Γ ans fun i => searchJ (γ i) := by
  refine brisk ?_ ⟨_, hJ.bd, fun i => (wp_searchJ (h1 i)).trans_eq (by simp)⟩
  refine loop (.const 1) ?_ ((Small.nat_le hJ.toPoly).mono fun i _ r => (reach_searchJ (h1 i) r).2)
  refine bind (step _ (.mk .var (.decide (hγ.weaken.vJLt ?_)))) (by poly)
  exact .of_le .var hJ.weaken fun p => (reach_searchJ (h1 p.1) p.2.2).2

theorem Poly.boundK (hk : Poly Γ k) (hγ : Poly Γ γ) : Poly Γ fun i => boundK (k i) (γ i) := by
  poly [QL.boundK, boundJ]

end

/-! ## The radius and the algorithm -/

open Euclid Alg

/-- A rational `ϱ²` with `α / γ ≤ ϱ < α / v_J`, from `D = α^(2g)`: it is `(α / γ)²` up to the factor `1 + 1/p`, where
`1/p = 2^(-C (J β + J lg 2J))`, `C = 4`, is the lower bound for `log (γ / v_J)` in the proof of Corollary 11.17. -/
@[expose] def gapRadiusSq (D : ℚ) (g : ℕ) (γ : ℚ) (J : ℕ) : ℚ :=
  rootAbove (D / γ ^ (2 * g)) g (2 ^ (4 * (J * (γ.num.natAbs * γ.den).size + J * (2 * J).size)))

/-- Proof of Corollary 11.17: `α / γ ≤ ϱ < α / v_J`. -/
theorem gapRadiusSq_spec {D γ : ℚ} {g J : ℕ} {α : ℝ} (hα : 0 < α) (hg : 1 ≤ g) (hD : α ^ (2 * g) = D) (hJ : 1 ≤ J)
    (h : decodingRatio J < γ) : α / γ ≤ √(gapRadiusSq D g γ J) ∧ √(gapRadiusSq D g γ J) < α / decodingRatio J := by
  have hv := vJ_pos hJ
  have hγ : (0 : ℝ) < γ := hv.trans h
  have num_pos : 0 < γ.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 (Rat.cast_pos.1 hγ).ne')
  have size_le : γ.num.natAbs * γ.den ≤ 2 ^ (γ.num.natAbs * γ.den).size := (Nat.lt_size_self _).le
  have lg_le : Real.logb 2 (2 * J) ≤ (2 * J).size := by logs
  unfold gapRadiusSq
  generalize (γ.num.natAbs * γ.den).size = β, (2 * J).size = s at *
  have num_le : γ.num ≤ 2 ^ β := by logs
  have den_le : γ.den ≤ 2 ^ β := (Nat.le_mul_of_pos_left _ num_pos).trans size_le
  have log_bound : (2 : ℝ) ^ (-(4 * (J * β + J * Real.logb 2 (2 * J)))) ≤ Real.log (γ / decodingRatio J) :=
    rpow_le_log_div_vJ hJ h num_le den_le
  have gap : 1 / ((2 ^ (4 * (J * β + J * s)) : ℕ) : ℝ) ≤ γ / decodingRatio J - 1 := by
    refine le_trans ?_ (log_bound.trans (Real.log_le_sub_one_of_pos (by positivity)))
    logs
  obtain ⟨lower, upper⟩ := rootAbove_spec (y := (α / γ) ^ 2) (L := D / γ ^ (2 * g)) (by positivity) hg
    (Nat.two_pow_pos (4 * (J * β + J * s))) (by rw [← pow_mul, div_pow, hD]; norm_cast)
  refine ⟨Real.le_sqrt_of_sq_le lower.le, (Real.sqrt_lt' (by positivity)).2 (upper.trans_lt ?_)⟩
  rw [show (α / decodingRatio J) ^ 2 = (γ / decodingRatio J) ^ 2 * (α / γ) ^ 2 by field_simp]
  gcongr
  nlinarith [(one_lt_div hv).2 h]

instance : gapTask.Method where
  out x := gapRadiusSq x.1 x.2.1 x.2.2.1 x.2.2.2
  spec := fun _ ⟨_, hg, hJ, h⟩ _ hα hD => gapRadiusSq_spec hα hg hD hJ h

theorem gapTask_pos (x) : 0 < gapTask.run x := rootAbove_pos _ _ (Nat.two_pow_pos _)

variable {r n k : ℕ}

theorem sure_radiusBelow {q : Given r} {γ : ℚ} {ans} (hγ : 1 < γ) :
    (radiusBelow n q γ).Sure ans fun x => 0 < x.1 ∧ x.2 = leastListIndex γ := by
  rintro _ ⟨_, -, _, -, J, hJ, R, hR, rfl⟩
  exact ⟨out_step.1 hR ▸ gapTask_pos _, sure_searchJ hγ J hJ⟩

private theorem asks_radiusBelow [gapTask.Method] {q : Given r} {γ : ℚ} {ans} :
    (radiusBelow n q γ).Asks ans (· = ⟨n, r, q⟩) :=
  .bind (.ask rfl) fun _ _ => .step_bind (.bind asks_searchJ fun _ _ => .step_bind .pure)

/-- After Theorem B: at most two queries of ring degree `n`, and at most one of each other ring degree. -/
theorem decodeBelow_calls_at {a : ℕ} (hn : n = 2 ^ a) (q : Given r) (τ : Fin r → ℚ) (γ : ℚ) (L : Laws filtSig) (l : ℕ) :
    (decodeBelow n q τ γ).wp (L.fn fun x => if x.n = l then 1 else 0) 0 0 ≤ if n = l then 2 else 1 := by
  refine (Laws.fn_le_const (S := filtSig) (L := L) (p := fun x => if x.n = l then 1 else 0) (x := 1)
    fun Y _ => wp_searchJ_free fun _ => decode_calls_le_one hn q τ _ _ L l).trans_eq ?_
  dsimp only
  split_ifs
  exacts [one_add_one_eq_two, zero_add _]

/-- Proof of Theorem B (a): the algorithm of Corollary 11.17 asks at most `2 + lg n` queries. -/
theorem decodeBelow_calls (q : Given r) (τ : Fin r → ℚ) (γ : ℚ) (L : Laws filtSig) :
    (decodeBelow n q τ γ).wp (L.fn 1) 0 0 ≤ (2 + n.log2 : ℕ) :=
  (Laws.fn_le_const (S := filtSig) (q := ⟨n, r, q⟩) fun _ _ =>
    wp_searchJ_free fun _ => decode_cost q τ _ _ L 1).trans_eq (by push_cast; simp; ring)

section

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {q : Given r} {b : Fin r → F}
  {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {τ : Fin r → ℚ} {γ : ℚ} (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ)
include hq hΛ

/-- After Theorem B: for `γ > 2` the queries are `Λ` and a module lattice of ring degree `n` and rank `k + 1`. -/
theorem decodeBelow_asks_of_two_lt (hγ : 2 < γ) :
    (decodeBelow n q τ γ).Asks filtAns fun x => x = ⟨n, r, q⟩ ∨ x.Valid ∧ x.n = n ∧ x.k = k + 1 := by
  refine .bind (asks_radiusBelow.mono fun _ => .inl) fun x out => ?_
  obtain ⟨pos, index⟩ := sure_radiusBelow (one_lt_two.trans hγ) x out
  rw [index, leastJ_eq_one (mod_cast hγ)]
  exact ((bdd_asks (hq.decodeData_sqrt hΛ le_rfl pos)).mono fun _ => .inr).bind fun _ _ => .pure

/-- After Theorem B: for `γ > 2` there are at most two queries. -/
theorem decodeBelow_calls_of_two_lt (hγ : 2 < γ) : (decodeBelow n q τ γ).wp ((Laws.on filtAns).fn 1) 0 0 ≤ 2 := by
  refine (Laws.fn_le_const (S := filtSig) (x := 0 + 1) fun Y _ => ?_).trans_eq (by norm_num)
  refine (wp_searchJ (one_lt_two.trans hγ)).trans ?_
  rw [mul_zero, zero_add, leastJ_eq_one (γ := γ) (mod_cast hγ)]
  exact bdd_wp_le (hq.decodeData_sqrt hΛ le_rfl (gapTask_pos _)) 1 0

variable (hγ : 1 < γ)
include hγ

/-- Corollary 11.17, the queries: `Λ` and those of Theorem 11.14(b). -/
theorem decodeBelow_asks :
    (decodeBelow n q τ γ).Asks filtAns fun x => x = ⟨n, r, q⟩ ∨ IsDecodingQuery n k (leastListIndex γ) x := by
  refine .bind (asks_radiusBelow.mono fun _ => .inl) fun x out => ?_
  obtain ⟨pos, index⟩ := sure_radiusBelow hγ x out
  rw [index]
  exact ((decode_asks (hq.decodeData_sqrt hΛ (vJLt_leastJ hγ).1 pos)).mono fun _ => .inr).bind fun _ _ => .pure

variable (hk : 1 ≤ k)
include hk

/-- The radius lies between `nd_min Λ / γ` and `nd_min Λ / v_J`, for every way of finding it. -/
private theorem radiusBelow_between [gapTask.Method] : (radiusBelow n q γ).Sure filtAns fun x =>
    x.2 = leastListIndex γ ∧ stepNd hΛ.isLat (0 + 1) / γ ≤ √x.1 ∧
      √x.1 < stepNd hΛ.isLat (0 + 1) / decodingRatio x.2 := by
  rintro _ ⟨_, rfl, _, ⟨_, -, rfl⟩, J, hJ, R, hR, rfl⟩
  obtain rfl := sure_searchJ hγ J hJ
  have hγ' : (1 : ℝ) < γ := mod_cast hγ
  have hY := hq.map_filtration hΛ.isLat
  obtain ⟨-, -, -, rank_pos, det_eq⟩ :=
    hq.termPairs_spec hY (p := (termPairs (filtrationOf q.G)).getD 0 (⊥, ⊥)) (i := 0)
    (by simp [length_termPairs hY, hΛ.isLat.len_pos (hΛ.ne_bot hk)])
  have det_pos := (pow_pos (stepNd_pos ..) _).trans_eq det_eq
  obtain rfl := out_step.1 hR
  exact ⟨rfl, Common.Search.Method.spec (A := gapTask) (_, _, γ, _)
    ⟨mod_cast det_pos, rank_pos, one_le_leastJ hγ', vJ_leastJ_lt hγ'⟩ _ (stepNd_pos ..) det_eq⟩

theorem decodeBelow_within [gapTask.Method] :
    (decodeBelow n q τ γ).Asks filtAns (FiltQuery.Within n (decodingRank k γ)) := by
  refine .bind (asks_radiusBelow.mono ?_) fun x out => ?_
  · rintro _ rfl
    exact (hq.valid hΛ).within hk (k.le_succ.trans (le_max_left ..))
  obtain ⟨index, le, -⟩ := radiusBelow_between hq hΛ hγ hk x out
  have pos : (0 : ℝ) < x.1 := Real.sqrt_pos.1 ((div_pos (stepNd_pos ..) (mod_cast one_pos.trans hγ)).trans_le le)
  rw [index]
  exact ((decode_asks (hq.decodeData_sqrt hΛ (vJLt_leastJ hγ).1 (mod_cast pos))).mono
    fun _ h => ⟨h.1, h.2.1, h.le⟩).bind fun _ _ => .pure

/-- Corollary 11.17 and Theorem B (a), the output; the rank `k` is at least `1`, so that `nd_min Λ` is finite. -/
theorem decodeBelow_sure : (decodeBelow n q τ γ).Sure filtAns fun y =>
    ∃ ϱ : ℝ, 0 < ϱ ∧ ϱ ^ 2 = y.1 ∧ extendedMinNormalizedDet Λ / .ofReal γ ≤ .ofReal ϱ ∧ IsNearList b
      (rationalPoint b τ) ϱ y.2 ∧
      (y.2.length : ℝ) ≤ (1 + 2 / decodingRatio (leastListIndex γ)) ^ (leastListIndex γ - 1) ∧
        (2 < γ → y.2.length ≤ 1) := by
  rintro _ ⟨⟨R, J⟩, out, y, hy, rfl⟩
  obtain ⟨rfl, le_radius, radius_lt⟩ := radiusBelow_between hq hΛ hγ hk _ out
  have hγ' : (1 : ℝ) < γ := mod_cast hγ
  have H := hq.decodeData_sqrt hΛ (one_le_leastJ hγ') (sure_radiusBelow hγ _ out).1
  have len_pos := hΛ.isLat.len_pos (hΛ.ne_bot hk)
  have ndMin_eq : extendedMinNormalizedDet Λ = _ := along_bot Λ ▸ ndMin_along_term hΛ.isLat len_pos
  have sparse := (ENNReal.ofReal_lt_ofReal_iff (stepNd_pos ..)).2 ((lt_div_iff₀' (vJ_pos H.one_le)).1 radius_lt)
  obtain ⟨l, rfl, near, short⟩ := decode_list H (ndMin_eq ▸ sparse) y hy
  refine ⟨_, H.pos, H.sq, ?_, near, short, fun two_lt => ?_⟩
  · rw [ndMin_eq, ← ENNReal.ofReal_div_of_pos (one_pos.trans hγ')]
    exact ENNReal.ofReal_le_ofReal le_radius
  · simpa [leastJ_eq_one (γ := γ) (mod_cast two_lt)] using short

end

variable {Γ : Ctx} {r n k J : Γ.ι → ℕ} {q : ∀ i, Given (r i)} {τ : ∀ i, Fin (r i) → ℚ}
  {R : Γ.ι → ℚ} (hn : PolyU Γ n) (hq : Poly Γ q) (hτ : Poly Γ τ) (hR : Poly Γ R)
include hn hq hτ hR

/-- Theorem 11.14(b) where `2^((J+1)²)` is polynomially bounded. -/
theorem Feas.decode (hJ : Poly Γ J) (hv : ∀ i, (q i).Valid (n i) (k i)) (h0 : ∀ i, 0 < R i) (h1 : ∀ i, 1 ≤ J i)
    (h2 : PBd Γ fun i => 2 ^ (J i + 1) ^ 2) :
    Feas Γ (fun _ => filtAns) fun i => decode (n i) (q i) (τ i) (R i) (J i) :=
  have flat : Feas Γ (fun _ => filtAns) fun i => QL.decode (n i) (q i) (τ i) (R i) (J i) :=
    (Paced.decode hn hq hτ hR hJ hv h0 h1).toFeas (h2.of_le fun _ => decodeSteps_le) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩)
      (.filtrationOf (Given.poly_G (FiltQuery.poly_q .var)) fun p =>
        (decode_asks ((hv _).decodeData (h0 _) (h1 _)) _ p.2.2).1.posDef)
  resize { flat with queries := decode_asks_small hn hq hτ hR hJ hv h0 h1 } (.decode hq hτ hR hv h0 h1 h2)

/-- Corollary 11.15(a): `poly(β)` bits and steps. -/
theorem Feas.bdd (hv : ∀ i, (q i).Valid (n i) (k i)) (h0 : ∀ i, 0 < R i) :
    Feas Γ (fun _ => filtAns) fun i => QL.decode (n i) (q i) (τ i) (R i) 1 :=
  .decode hn hq hτ hR (.const 1) hv h0 (fun _ => le_rfl) (.const 16)

end QL
