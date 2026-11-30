/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Cited.Reg09.Classical.Basic
import QL.Lattice.Lwe.Torus
public import QLStatement.Cited.Reg09
public import QL.Crypto.Lwe.Norm
public import QL.Prob.Uniform.Matrix
public import QLStatement.Cited.Text.LWE.Reg09
import QL.Prob.Test.Planted
import QL.Prob.Hash.SubsetSums

/-! # Reg09, Section 5: the public key cryptosystem -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real
open Lwe (absoluteResidue absMod_sub_le absMod_intCast_le)

variable {n m q : ℕ} {χ : PMF (ZMod q)} {δ : ℝ}

theorem keyGen_map_fst [NeZero q] : (keyGen n m χ).map Prod.fst = lweSamples (uniformLaw _) (iid χ m) := by
  simp only [keyGen, lweSamples, PMF.map_bind, PMF.map_comp]
  exact congrArg _ (funext fun _ => PMF.map_id _)

/-! ## Correctness -/

/-- Small errors are decrypted correctly. -/
theorem decrypt_eq {s : Secret n q} {a : Fin n → ZMod q} {e : ZMod q} (h : 2 * absoluteResidue e < q / 2) (c : Bool) :
    decrypt s (a, (if c then half q else 0) + (a ⬝ᵥ s + e)) = c := by
  have half_far : absoluteResidue (half q) = q / 2 := by
    rw [absoluteResidue, half, ZMod.valMinAbs_natCast_of_le_half le_rfl, Int.natAbs_natCast]
  simp only [decrypt]
  cases c
  · have triangle := absMod_sub_le e (e - half q)
    rw [sub_sub_cancel] at triangle
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_sub_cancel_left, decide_eq_false_iff_not, not_not]
    omega
  · have triangle := absMod_sub_le (half q + e) e
    rw [add_sub_cancel_right] at triangle
    have phase : half q + (a ⬝ᵥ s + e) - a ⬝ᵥ s = half q + e := by ring
    simp only [↓reduceIte, phase, add_sub_cancel_left, decide_eq_true_eq]
    omega

/-- The sum of the errors in `T` has the distribution `χ^(⋆|T|)`. -/
private theorem map_sum (T : Finset (Fin m)) : (iid χ m).map (fun e => ∑ i ∈ T, e i) = sumLaw χ T.card := by
  have restricted := PMF.map_pi_injective (fun _ : Fin m => χ) (T.orderEmbOfFin rfl).injective
  refine .trans ?_ (congrArg (PMF.map fun e => ∑ i, e i) restricted)
  same_draws with e
  conv_lhs => rw [← T.map_orderEmbOfFin_univ rfl, Finset.sum_map]
  rfl

/-- `b - ⟨a, s⟩ = c ⌊q/2⌋ + ∑_(i ∈ S) e_i`; the bit is found if the sum is small. -/
private theorem decrypt_encryptWith {s : Secret n q} {a : Matrix (Fin m) (Fin n) (ZMod q)} {e : Fin m → ZMod q}
    {S : Fin m → Bool} (small : 2 * absoluteResidue (∑ i with S i, e i) < q / 2) (c : Bool) :
    decrypt s (encryptWith (a, a *ᵥ s + e) c S) = c := by
  have inner_sum : (∑ i with S i, a i) ⬝ᵥ s = ∑ i with S i, (a *ᵥ s) i := sum_dotProduct ..
  refine Eq.trans ?_ (decrypt_eq (s := s) (a := ∑ i with S i, a i) small c)
  rw [inner_sum, ← Finset.sum_add_distrib]
  rfl

/-- PAPER. [Reg09] Lemma 5.1 (paper 4, Section 8.1). -/
theorem correct [NeZero q] (h : ∀ k ≤ m, 1 - δ < (sumLaw χ k).prob {e | (absoluteResidue e : ℝ) < (q / 2 : ℕ) / 2})
    (c : Bool) :
    1 - δ ≤ (roundTrip n m χ c).prob {c} := by
  have subset_first (f : (Fin m → ZMod q) → (Fin m → Bool) → Bool) :
      ((iid χ m).bind fun e => (uniformLaw _).map (f e)) = (uniformLaw _).bind fun S => (iid χ m).map (f · S) :=
        PMF.bind_comm ..
  simp only [roundTrip, keyGen, lweSamplesAt, encrypt, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine PMF.le_pr_bind_of_forall fun s _ => PMF.le_pr_bind_of_forall fun a _ => ?_
  rw [subset_first]
  refine PMF.le_pr_bind_of_forall fun S _ => ?_
  have card_le : (Finset.univ.filter (S ·)).card ≤ m := (Finset.card_filter_le ..).trans_eq (by simp)
  refine (h _ card_le).le.trans ?_
  rw [← map_sum, PMF.pr_map, PMF.pr_map]
  refine PMF.pr_mono _ fun e (small : _ < _) => decrypt_encryptWith ?_ c
  rw [lt_div_iff₀' two_pos] at small
  exact_mod_cast small

/-- Rounding moves a sum of `k` numbers by at most `k/2` (proof of Claim 5.2). -/
private theorem absMod_sum_round_le {k : ℕ} (x : Fin k → ℝ) :
    (absoluteResidue (∑ i, (round (x i) : ZMod q)) : ℝ) ≤ |∑ i, x i| + k / 2 :=
  calc (absoluteResidue (∑ i, (round (x i) : ZMod q)) : ℝ) ≤ |((∑ i, round (x i) : ℤ) : ℝ)| := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_le, ← Int.cast_sum]
        exact absMod_intCast_le _
    _ = |∑ i, x i + ∑ i, (round (x i) - x i)| := by simp
    _ ≤ |∑ i, x i| + ∑ i, |round (x i) - x i| :=
        (abs_add_le ..).trans (add_le_add_right (Finset.abs_sum_le_sum_abs ..) _)
    _ ≤ |∑ i, x i| + ∑ _ : Fin k, (1 / 2 : ℝ) := by
        gcongr with i
        exact (abs_sub_comm ..).trans_le (abs_sub_round _)
    _ = |∑ i, x i| + k / 2 := by simp [div_eq_mul_inv]

/-- The sum of `k` Gaussians of width `r` is a Gaussian of width `√k r`; its tail. -/
private theorem real_abs_sum_le {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) {k : ℕ} (hk : 0 < k) :
    (MeasureTheory.Measure.pi fun _ : Fin k => realGaussian r).real {x | l * (√k * r) ≤ |∑ i, x i|} ≤
      2 * exp (-π * l ^ 2) := by
  have sum_law := realGaussian_pi_map_sum (fun _ : Fin k => r) fun _ => 1
  simp only [one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at sum_law
  rw [sqrt_mul k.cast_nonneg, sqrt_sq hr.le] at sum_law
  have tail := realGaussian_abs_tail (s := √k * r) (t := l) (by positivity) hl
  rwa [← sum_law, MeasureTheory.map_measureReal_apply (by fun_prop) (measurableSet_le (by fun_prop) (by fun_prop))]
    at tail

/-- The sum of `k` rounded errors: the argument of Reg09 Claim 5.2, with numbers. -/
theorem le_pr_sumLaw_of_le {α l : ℝ} (hα : 0 < α) (hl : 0 ≤ l) (hq : 2 ≤ q) {k : ℕ}
    (h : l * (√k * (α * q)) + k / 2 ≤ (q - 1) / 4) :
    1 - 2 * exp (-π * l ^ 2) ≤ (sumLaw (psiBar q α) k).prob {e | (absoluteResidue e : ℝ) < (q / 2 : ℕ) / 2} := by
  obtain rfl | k_pos := k.eq_zero_or_pos
  · refine le_trans (by linarith [exp_pos (-π * l ^ 2)]) ((iid (psiBar q α) 0).pr_univ.ge.trans ?_)
    rw [sumLaw, PMF.pr_map]
    refine PMF.pr_mono _ fun e _ => ?_
    simp
    omega
  have tail := real_abs_sum_le (r := α * q) (by positivity) hl k_pos
  have round_measurable : Measurable (round : ℝ → ℤ) := funext (round_eq (α := ℝ)) ▸ by fun_prop
  have le_half : (q : ℝ) ≤ 2 * (q / 2 : ℕ) + 1 := mod_cast (by omega : q ≤ 2 * (q / 2) + 1)
  simp only [sumLaw, iid, psiBar]
  rw [← PMF.map_pi (fun _ => floorLaw (α * q) (1 / 2)) fun _ => Int.cast (R := ZMod q), PMF.pr_map, PMF.pr_map,
    sub_le_comm, ← PMF.pr_compl, ← PMF.real_toMeasure _ .of_discrete, PMF.toMeasure_pi]
  simp only [toMeasure_floorLaw_half]
  rw [← MeasureTheory.Measure.pi_map_pi (by fun_prop), MeasureTheory.map_measureReal_apply (by fun_prop) .of_discrete]
  refine le_trans ?_ tail
  refine MeasureTheory.measureReal_mono (fun x large => ?_) (by finiteness)
  refine le_of_not_gt (a := l * (√k * (α * q))) fun sum_lt => large ?_
  exact (absMod_sum_round_le x).trans_lt (by linarith)

/-! ## Security from the average-case decision problem -/

/-- An adversary. -/
abbrev advSig (n m q : ℕ) : Interface := functionInterface (View n m q) Bool

/-- `√(|G|/2^m)` for `G = ℤ_q^n × ℤ_q`. -/
@[expose] noncomputable def slack (n m q : ℕ) : ℝ := √(q ^ (n + 1) / 2 ^ m)

/-- Reg09 Claim 5.3 (`PMF.ex_tv_subsetSum_le`) for the group `ℤ_q^n × ℤ_q`. -/
theorem ex_tv_encrypt_le [NeZero q] (c : Bool) :
    ((uniformLaw (PublicKey n m q)).expectation fun pk => (encrypt pk c).totalVariation (uniformLaw _)) ≤
      slack n m q / 2 := by
  let rows : PublicKey n m q ≃ (Fin m → Secret n q × ZMod q) :=
    ⟨fun pk i => (pk.1 i, pk.2 i), fun g => (fun i => (g i).1, fun i => (g i).2), fun _ => rfl, fun _ => rfl⟩
  have subset_sum pk S : encryptWith pk c S = ∑ i, (S i).toNat • rows pk i + (0, if c then half q else 0) := by
    have filter : ∑ i, (S i).toNat • rows pk i = ∑ i with S i, rows pk i := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by cases S i <;> simp
    exact filter ▸ Prod.ext (by simp [encryptWith, rows, Prod.fst_sum])
      (by simp [encryptWith, rows, Prod.snd_sum, add_comm])
  simp only [encrypt, funext (subset_sum _)]
  exact (PMF.ex_tv_subsetSum_add_le rows.bijective _).trans_eq (by simp [slack, pow_succ, div_eq_inv_mul])

variable [NeZero q] {W : View n m q → PMF Bool}

/-- The samples serve as the public key; the test accepts if the adversary finds the bit. -/
@[expose] noncomputable def guesser (pk : PublicKey n m q) : Process (advSig n m q) Bool :=
  (lift fair).bind fun c =>
    (lift (encrypt pk c)).bind fun x => (query (S := advSig n m q) (pk, x)).bind fun c' => ret (c' == c)

/-- An adversary gives a test for average-case LWE (paper 4, Lemma 8.2 (b); cf. Reg09 5.4). -/
theorem le_adv_guesser :
    cpaAdv χ W / 2 - slack n m q ≤ testAdvantage (fun pk => (guesser pk).call W) (lweSamples (uniformLaw _) (iid χ m))
    (uniformLaw _) := by
  have test : (fun pk => (guesser pk).call W) = guessing (fun c pk => (encrypt pk c).map (pk, ·)) W :=
    funext fun pk => by
    same_draws [guesser, guessing, call_bind, call_lift, call_query (S := advSig n m q), call_ret]
  have guessed := adv_le_adv_guessing (fun c pk => (encrypt pk c).map (pk, ·)) W (lweSamples (uniformLaw _) (iid χ m))
    fun c => (PMF.tv_bind_prod ..).trans_le (ex_tv_encrypt_le c)
  rw [test, cpaAdv, keyGen_map_fst, view, view]
  have slack_nonneg : 0 ≤ slack n m q := sqrt_nonneg _
  linarith

end QL.Reg09
