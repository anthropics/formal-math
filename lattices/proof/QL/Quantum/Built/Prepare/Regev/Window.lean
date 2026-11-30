/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Basic
import QL.Gauss.Form.Tail
import QL.LinAlg.Det.Entries
import QL.Num.Logs.Basic
import QL.LinAlg.Gram.Hadamard
public import QL.Ket.Distance.Gap
public import QLStatement.Base.Routines.Regev
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Bitwise

/-! # The number `M`, the comparison with the Gaussian state (P01 Proposition B.2, Step 4), and the estimates after
Construction B.1 -/

public section

namespace QL.Regev

open Real Matrix Crypto Crypto.Quantum QL.Ket

variable {ι : Type} [Fintype ι] {M : ℕ} {G : Matrix ι ι ℝ} {β : ℕ} {ε : ℝ}

/-- What Construction B.1 uses of the bit length `β` of the data and of the number `M`. -/
structure Sizes (M : ℕ) (G : Matrix ι ι ℝ) (β : ℕ) (ε : ℝ) : Prop where
  rank_le : Fintype.card ι ≤ β
  diag_le : ∀ i, G i i ≤ 2 ^ β
  le_eps : (2 ^ β)⁻¹ ≤ ε
  eps_le : ε ≤ 1 / 2
  le_sq : 49 * β ^ 2 * 2 ^ β ≤ M ^ 2

theorem Sizes.one_le (h : Sizes M G β ε) : 1 ≤ β := Nat.pos_of_ne_zero fun e => by
  have := h.le_eps.trans h.eps_le
  norm_num [e] at this

private theorem inv_coarse [DecidableEq ι] (hG : G.PosDef) : (coarse G)⁻¹ = (2 : ℝ) • G :=
  inv_eq_right_inv <| by
    rw [smul_mul_smul_comm, nonsing_inv_mul _ hG.isUnit_det]; norm_num

theorem logMod_le_iff {β l : ℕ} : logMod β ≤ l ↔ 49 * β ^ 2 * 2 ^ β ≤ (2 ^ l) ^ 2 := by
  rw [logMod, Nat.clog_le_iff_le_pow (by norm_num), ← pow_mul, mul_comm l, pow_mul]; rfl

/-- PAPER. P01 Construction B.1: `M = 2 ^ logMod β` is the least power of two with `M² ≥ 49 β² 2^β`. -/
theorem isLeast_logMod (β : ℕ) : IsLeast {M | (∃ l, M = 2 ^ l) ∧ 49 * β ^ 2 * 2 ^ β ≤ M ^ 2} (2 ^ logMod β) :=
  ⟨⟨⟨_, rfl⟩, logMod_le_iff.1 le_rfl⟩, by
    rintro _ ⟨⟨l, rfl⟩, h⟩
    exact Nat.pow_le_pow_right two_pos (logMod_le_iff.2 h)⟩

theorem logMod_le (β : ℕ) : logMod β ≤ 2 * β + 3 := logMod_le_iff.2 (by logs [β ≤ 2 ^ β])

/-- Step 4: `M²/4 ≥ (2/π) (1 + 2x) ‖e_i‖²` with `x = 9 β²`. -/
private theorem Sizes.room (h : Sizes M G β ε) (hG : G.PosDef) (i : ι) :
    2 / π * (1 + 2 * (9 * β ^ 2)) * G i i ≤ M ^ 2 / 4 := by
  have one_le : (1 : ℝ) ≤ β ^ 2 := one_le_pow₀ (mod_cast h.one_le)
  calc 2 / π * (1 + 2 * (9 * β ^ 2)) * G i i ≤ 2 / π * (19 * β ^ 2) * 2 ^ β :=
        mul_le_mul (by gcongr; linarith) (h.diag_le i) hG.diag_pos.le (by positivity)
    _ ≤ 2 / 3.14 * (19 * β ^ 2) * 2 ^ β := by gcongr; exact pi_gt_d2.le
    _ ≤ 49 * β ^ 2 * 2 ^ β / 4 := by nlinarith [show (0 : ℝ) ≤ β ^ 2 * 2 ^ β by positivity]
    _ ≤ M ^ 2 / 4 := by gcongr; exact_mod_cast h.le_sq

/-- Step 4: `δ' ≤ m e^(-x) ρ_{√2}(Λ*)` with `x = 9 β²`. -/
theorem Sizes.tsum_amp_le [DecidableEq ι] (h : Sizes M G β ε) (hG : G.PosDef) (c : ι → ℝ) :
    ∑' y : ((window M c)ᶜ : Set (ι → ℤ)), amp (coarse G) c y ≤
      Fintype.card ι * exp (-(9 * β ^ 2)) * formMass (coarse G) 0 := by
  have hS := posDef_coarse hG
  have mass_pos := formMass_pos hS c
  have tail (i : ι) := formLaw_linear_tail_weak hS (w := Pi.single i 1) (q := 2 * G i i) (x := 9 * β ^ 2)
    (mul_pos two_pos hG.diag_pos) (by rw [inv_coarse hG]; simp [quad_apply]) (by positivity) c
  have outside (y) (hy : y ∉ window M c) : ∃ i, (M : ℝ) ^ 2 / 4 ≤ (y i - c i) ^ 2 := by
    obtain ⟨i, hi⟩ := not_forall.1 hy
    refine ⟨i, le_of_eq_of_le (b := (M / 2 : ℝ) ^ 2) (by ring) (sq_le_sq.2 ?_)⟩
    grind
  have union := ((formLaw (coarse G) c).pr_le_sum_of_subset (A := (window M c)ᶜ) fun y hy =>
    (outside y hy).imp fun i far => by
      rw [Set.mem_ofPred, single_one_dotProduct]
      exact le_of_eq_of_le (by ring) ((h.room hG i).trans far)).trans (Finset.sum_le_sum fun i _ => tail i)
  rw [formLaw, pr_gaussianLaw (gaussSummable_form hS c), Finset.sum_const, nsmul_eq_mul] at union
  exact ((div_le_iff₀ mass_pos).1 union).trans_eq (by rw [Finset.card_univ]; field_simp)

/-- Normalizing two vectors costs a factor `2`: if `t` is the cosine of their angle, the squared distances are `2 - 2t`
and `‖ψ‖² + N² - 2tN‖ψ‖`. -/
theorem gap_normalize_le {Y Z : Type} [Fintype Y] [DecidableEq Y] {enc : Y → Z} {ψ : Y → ℂ} {Φ : Z → ℂ} {N : ℝ}
    (henc : enc.Injective) (hψ : 0 < knorm ψ) (hN : 0 < N) (hΦ : HasSum (fun z => ‖Φ z‖ ^ 2) (N ^ 2)) :
    gap id enc (normed ψ) ((N⁻¹ : ℝ) • Φ) ≤ 2 * gap id enc ψ Φ / N := by
  obtain ⟨t, inner⟩ : ∃ t, (star (Φ ∘ enc) ⬝ᵥ ψ).re = t * (N * knorm ψ) := ⟨_, (div_mul_cancel₀ _ (by positivity)).symm⟩
  have unit : HasSum (fun z => ‖((N⁻¹ : ℝ) • Φ) z‖ ^ 2) 1 := by
    convert hΦ.mul_left (N⁻¹ ^ 2) using 1
    · ext z
      simp [mul_pow]
    · field_simp
  have scaled : star (((N⁻¹ : ℝ) • Φ) ∘ enc) ⬝ᵥ normed ψ ∘ id = (N⁻¹ * (knorm ψ)⁻¹ : ℝ) • (star (Φ ∘ enc) ⬝ᵥ ψ) := by
    simp only [dotProduct, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp [normed]; ring
  have normalized : gap id enc (normed ψ) ((N⁻¹ : ℝ) • Φ) ^ 2 = 2 - 2 * t := by
    rw [gap_sq Function.injective_id henc unit, scaled, nsq_normed hψ, Complex.smul_re, smul_eq_mul, inner]
    field
  have original : gap id enc ψ Φ ^ 2 = knorm ψ ^ 2 + N ^ 2 - 2 * (t * (N * knorm ψ)) := by
    rw [gap_sq Function.injective_id henc hΦ, Function.comp_id, nsq_eq_sq_knorm, inner]
  have cosine : 0 ≤ 1 + t := by
    have represented : knorm (Φ ∘ enc) ≤ N :=
      sqrt_le_iff.2 ⟨hN.le, by linarith [nsq_comp_add_tail henc hΦ, tail_nonneg enc Φ]⟩
    have schwarz := (abs_le.1 ((re_dot_le (Φ ∘ enc) ψ).trans (mul_le_mul_of_nonneg_right represented hψ.le))).1
    rw [inner] at schwarz
    nlinarith [mul_pos hN hψ]
  rw [le_div_iff₀ hN]
  calc _ ≤ gap id enc (normed ψ) ((N⁻¹ : ℝ) • Φ) * (N + knorm ψ) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hψ.le) gap_nonneg
    _ ≤ 2 * gap id enc ψ Φ := by
        refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two gap_nonneg)
        rw [mul_pow, mul_pow, original, normalized]
        nlinarith [mul_nonneg (sq_nonneg (N - knorm ψ)) cosine]

omit [Fintype ι] in
theorem range_rep [NeZero M] (c : ι → ℝ) : Set.range (rep M c) = window M c :=
  Set.ext fun _ => ⟨fun ⟨j, e⟩ => e ▸ rep_mem_window M c j, fun hy => ⟨_, (rep_red_eq_iff M c).2 hy⟩⟩

/-- Step 4: the absolute values of the coefficients of `Φ' - Φ` add up to `δ'` on `𝒬` and to `δ'` outside; so `Φ'` is
within `2δ'` of `Φ`. -/
theorem gap_per_le [DecidableEq ι] [NeZero M] {g : (ι → ℤ) → ℝ} (hg : Summable g) (h0 : ∀ y, 0 ≤ g y) (c : ι → ℝ) :
    gap id (rep M c) (fun j => (per M g j : ℝ)) (fun y => g y) ≤ 2 * ∑' y : ((window M c)ᶜ : Set (ι → ℤ)), g y := by
  rw [← range_rep]
  set δ := ∑' y : ((Set.range (rep M c))ᶜ : Set (ι → ℤ)), g y
  have hδ : 0 ≤ δ := tsum_nonneg fun _ => h0 _
  have le_class (j) : g (rep M c j) ≤ per M g j := (le_per M hg h0 _).trans_eq (by rw [red_rep])
  have sum_inside : ∑ j, (per M g j - g (rep M c j)) = δ := by
    have split := hg.tsum_subtype_add_tsum_subtype_compl (Set.range (rep M c))
    rw [tsum_range g (rep_injective M c), tsum_fintype, ← sum_per M hg] at split
    rw [Finset.sum_sub_distrib, ← split, add_sub_cancel_left]
  have inside : nsq ((fun j => ((per M g j : ℝ) : ℂ)) - funMatrix id *ᵥ ((fun y => (g y : ℂ)) ∘ rep M c)) ≤ δ ^ 2 :=
    calc _ = ∑ j, (per M g j - g (rep M c j)) ^ 2 := by
          simp [nsq, show funMatrix (id : (ι → ZMod M) → _) = 1 from funMatrix_id, ← Complex.ofReal_sub]
      _ ≤ _ := sum_inside ▸ Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => sub_nonneg.2 (le_class j)
  have outside : tail (rep M c) (fun y => g y) ≤ δ * δ := by
    have bound := (hg.subtype (Set.range (rep M c))ᶜ).mul_left δ
    have term (y : ((Set.range (rep M c))ᶜ : Set (ι → ℤ))) : ‖(g y : ℂ)‖ ^ 2 ≤ δ * g y := by
      rw [Complex.norm_real, norm_of_nonneg (h0 _), sq]
      exact mul_le_mul_of_nonneg_right ((hg.subtype _).le_tsum y fun _ _ => h0 _) (h0 _)
    exact ((bound.of_nonneg_of_le (fun _ => sq_nonneg _) term).tsum_le_tsum term bound).trans_eq tsum_mul_left
  exact sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-- Step 4: `ρ_{√2}(Λ*) ≤ 2^(m/2) det(Λ) (1 + δ_Λ)`. -/
private theorem formMass_coarse_le [DecidableEq ι] (hG : G.PosDef) :
    formMass (coarse G) 0 ≤ √(2 ^ Fintype.card ι) * √G.det * (1 + (formMass G 0 - 1)) := by
  refine ((poissonSum_form (posDef_coarse hG)).mem_Icc (ε := formMass G 0 - 1) ?_ 0).2.trans_eq ?_
  · rw [← formMass, inv_coarse hG]
    gcongr
    exact formMass_anti hG (fun x => by simpa [two_mul] using hG.quad_nonneg x) 0
  · rw [det_smul, det_nonsing_inv, Ring.inverse_eq_inv']
    simp [mul_comm]

/-- Step 4: `‖Φ‖² = ρ_1(Λ* - c) ≥ det(Λ) (1 - δ_Λ)`. -/
private theorem le_formMass_inv [DecidableEq ι] (hG : G.PosDef) (c : ι → ℝ) :
    √G.det * (1 - (formMass G 0 - 1)) ≤ formMass G⁻¹ c := by
  have poisson := ((poissonSum_form hG.inv).mem_Icc (ε := formMass G 0 - 1)
    (by rw [← formMass, nonsing_inv_nonsing_inv G hG.isUnit_det]) c).1
  rwa [det_nonsing_inv, Ring.inverse_eq_inv', sqrt_inv, inv_inv, mul_comm] at poisson

/-- Step 4: `det(Λ) ≤ ∏ ‖e_i‖ ≤ 2^(mβ/2)`, squared. -/
theorem Sizes.det_le [DecidableEq ι] (h : Sizes M G β ε) (hG : G.PosDef) : G.det ≤ 2 ^ (Fintype.card ι * β) := by
  refine hG.posSemidef.det_le_prod_diag.trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ => hG.diag_pos.le) fun i _ => h.diag_le i).trans_eq ?_
  simp [pow_mul']

/-- Step 4: `8 m e^(-x) 2^(m/2 + mβ/4) ≤ ε/2³`, as `m ≤ β` and `ε ≥ 2^(-β)`. -/
private theorem Sizes.numeric (h : Sizes M G β ε) :
    8 * Fintype.card ι * exp (-(9 * β ^ 2)) * (√(2 ^ Fintype.card ι) * √√(2 ^ (Fintype.card ι * β))) ≤ ε / 2 ^ 3 :=
  calc _ ≤ 8 * β * exp (-(9 * β ^ 2)) * (√(2 ^ β) * √√(2 ^ (β * β))) := by
        have := h.rank_le
        gcongr <;> exact one_le_two
    _ ≤ (2 ^ β)⁻¹ / 2 ^ 3 := by logs [h.one_le]
    _ ≤ ε / 2 ^ 3 := by gcongr; exact h.le_eps

/-- Step 4: `Φ'/‖Φ'‖` is within `4δ'/‖Φ‖ ≤ ε/2³` of `Φ/‖Φ‖ = ∑ D_{Λ*,1,c}(y)^(1/2) |y⟩`. -/
theorem Sizes.gap_per_amp_le [DecidableEq ι] [NeZero M] (h : Sizes M G β ε) (hG : G.PosDef) (c : ι → ℝ)
    (hΛ : formMass G 0 - 1 ≤ 1 / 3) :
    gap id (rep M c) (normed fun j => ((per M (amp (coarse G) c) j : ℝ) : ℂ)) (squareRootState (dualLaw G c)) ≤
      ε / 2 ^ 3 := by
  have hS := posDef_coarse hG
  have mass_pos := formMass_pos hG.inv c
  have det_pos := hG.det_pos
  have summable := summable_amp c hS
  have norm_sq : HasSum (fun y => ‖((amp (coarse G) c y : ℝ) : ℂ)‖ ^ 2) (√(formMass G⁻¹ c) ^ 2) := by
    simp only [Complex.norm_real, norm_eq_abs, sq_abs, amp_sq, two_smul_coarse, sq_sqrt mass_pos.le]
    exact (summable_amp c hG.inv).hasSum
  have low_le : formMass (coarse G) 0 ≤ √(2 ^ Fintype.card ι) * √G.det * (1 + 1 / 3) :=
    (formMass_coarse_le hG).trans (by gcongr)
  have le_norm : √(√G.det * (1 - 1 / 3)) ≤ √(formMass G⁻¹ c) :=
    sqrt_le_sqrt (le_trans (by gcongr) (le_formMass_inv hG c))
  rw [dualLaw, ← two_smul_coarse, root_formLaw_two c hS, two_smul_coarse]
  calc _ ≤ _ :=
    gap_normalize_le (rep_injective M c) (knorm_per_pos M summable (amp_pos c _)) (sqrt_pos.2 mass_pos) norm_sq
    _ ≤ 2 * (2 * ∑' y : ((window M c)ᶜ : Set (ι → ℤ)), amp (coarse G) c y) / √(formMass G⁻¹ c) := by
        gcongr
        exact gap_per_le summable (fun _ => (amp_pos ..).le) c
    _ ≤ 2 * (2 * (Fintype.card ι * exp (-(9 * β ^ 2)) * (√(2 ^ Fintype.card ι) * √G.det * (1 + 1 / 3)))) /
        √(√G.det * (1 - 1 / 3)) := by
        gcongr
        exact (h.tsum_amp_le hG c).trans (by gcongr)
    _ ≤ 8 * Fintype.card ι * exp (-(9 * β ^ 2)) * (√(2 ^ Fintype.card ι) * √√G.det) := by logs
    _ ≤ 8 * Fintype.card ι * exp (-(9 * β ^ 2)) * (√(2 ^ Fintype.card ι) * √√(2 ^ (Fintype.card ι * β))) := by
        gcongr
        exact h.det_le hG
    _ ≤ ε / 2 ^ 3 := h.numeric

/-- After Construction B.1: `5 m e^(-π (β + 1)) ≤ 2^(-β)/2⁵`, as `m ≤ β`. -/
theorem Sizes.error_le (h : Sizes M G β ε) : 5 * Fintype.card ι * exp (-π * (β + 1)) ≤ (2 ^ β)⁻¹ / 2 ^ 5 :=
  calc _ ≤ 5 * β * exp (-π * (β + 1)) := by gcongr; exact h.rank_le
    _ ≤ _ := by logs [h.one_le]

/-- After Construction B.1: as `m ≤ β` and `‖e_i‖² ≤ 2^β`, Lemma A.11 applies to `L`, the basis `(e_i/M)`, the width
`1/2` and `a² = β + 1`. -/
theorem Sizes.superposition (h : Sizes M G β ε) :
    exp (-π * (β + 1)) * (24 * Fintype.card ι) ≤ 1 ∧ ∀ i, (β + 1) * (G i i / M ^ 2) ≤ (1 / 2) ^ 2 := by
  refine ⟨by linarith [h.error_le, h.le_eps, h.eps_le], fun i => ?_⟩
  have one_le : (1 : ℝ) ≤ β := mod_cast h.one_le
  calc (β + 1) * (G i i / M ^ 2) ≤ (β + 1) * (2 ^ β / M ^ 2 : ℝ) := by gcongr; exact h.diag_le i
    _ ≤ (2 * β ^ 2) * (2 ^ β / (49 * β ^ 2 * 2 ^ β)) := by
        gcongr
        exacts [by nlinarith, mod_cast h.le_sq]
    _ ≤ (1 / 2) ^ 2 := by logs

end QL.Regev
