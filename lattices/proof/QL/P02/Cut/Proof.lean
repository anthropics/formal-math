/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Cut.Alg
import QL.Num.Logs.Basic
import QL.Num.Special.Exp
import QL.Text.Alg.Semantics.Notes
import QL.Lattice.Smoothing.Closure
public import QL.P02.Cut.Dilation
import QL.Text.Alg.Cost.Union
import QL.Run.Short.Lists
import QL.Lattice.Smoothing.Bounds
import QL.LinAlg.Saturated.Image

/-! # Paper 2: the proofs of Theorem 4.5, Corollary 4.6 and Proposition 10.7 -/

public section

open scoped ENNReal

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule Matrix Alg

variable {n : ℕ} {ε : ℝ} {B : List (QVec n)} {d : ℚ} {N : ℕ} {X : QMat n}

/-! ## The proof of Theorem 4.5, for both variants -/

theorem img_act_mul (A A' : QMat n) (X : Submodule ℤ (Vec (Fin n))) :
    linearImage (lin (matR (A * A'))) X = linearImage (lin (matR A)) (linearImage (lin (matR A')) X) := by
  rw [← linearImage_comp, matR, Matrix.map_mul]
  exact congrArg (linearImage · X) (LinearMap.ext (lin_mul _ _))

theorem img_act_one (X : Submodule ℤ (Vec (Fin n))) : linearImage (lin (matR 1)) X = X := by
  rw [linearImage, matR, Matrix.map_one _ (map_zero _) (map_one _)]
  exact (congrArg X.map (LinearMap.ext lin_one)).trans X.map_id

theorem isUnit_det_of_le {A : QMat n} (h : ∀ y, ‖y‖ ≤ ‖lin (matR A) y‖) : IsUnit A.det := by
  rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  exact fun x y e => toSpace_injective (injective_of_le h (by rw [← vecR_mulVec, ← vecR_mulVec,
    e]))

theorem act_act_inv {A : QMat n} (h : IsUnit A.det) (y) : lin (matR A) (lin (matR A⁻¹) y) = y := by
  rw [← lin_mul, ← Matrix.map_mul, mul_nonsing_inv _ h, Matrix.map_one _ (map_zero _) (map_one _), lin_one]

/-- What holds of the basis `C` that step 1 forms from the reduced basis `B`. -/
structure AfterStep (ok : List (QVec n) → ℚ → Prop) (cls : Submodule ℤ (Vec (Fin n)) → Prop) (B : List (QVec n)) (t : ℚ)
    (C : List (QVec n)) : Prop where
  indep : Indep C
  sat : IsSaturated (latL C) (latL B)
  strip_le : latL (strip t B) ≤ latL C
  gsMax_le : maxGramSchmidtNorm (fam C) ≤ maxGramSchmidtNorm (fam (strip t B))
  red : IsSiegelReduced (fam C)
  cls : cls (latL C)
  ok : C ≠ [] → ok C t

/-- What the proof of Theorem 4.5 uses of the dilations `D` and of step 1, on the lattices in `cls`. -/
structure Steps [Ties] (D : QVec n → QMat n) (fix : Change n)
    (ok : List (QVec n) → ℚ → Prop) (cls : Submodule ℤ (Vec (Fin n)) → Prop) : Prop where
  two_le : 2 ≤ n
  norm : ∀ a ≠ 0, ∀ y, ‖y‖ ≤ ‖lin (matR (D a)) y‖ ∧ ‖lin (matR (D a)) y‖ ≤ 2 * ‖y‖
  cls_img : ∀ a ≠ 0, ∀ M, cls M → cls (linearImage (lin (matR (D a))) M)
  good : ∀ ε s, 0 < ε → ε < 1 → 0 < s → ∀ a ≠ 0, ∀ M, IsDiscreteLattice M → cls M → toSpace a ∈ linearSpan M →
    NearOrth (toSpace a) (linearSpan (smoothTerm ε M s)) →
      1.97 * covolume M ≤ covolume (linearImage (lin (matR (D (rounded a)))) M) ∧
      ∀ y ∈ linearSpan (smoothTerm ε M s), ‖lin (matR (D (rounded a))) y‖ ^ 2 ≤ (1 + 0.07 / n ^ 2) * ‖y‖ ^ 2
  step : ∀ B (t : ℚ), 0 < t → Indep B → IsSiegelReduced (fam B) → cls (latL B) →
    AfterStep ok cls B t (fix.app B (strip t B)) ∧ (fix B (strip t B)).Out ⊤ (fix.app B (strip t B))
  bounded : ∀ B t, ok B t → Bounded B t ∧ cls (latL B)

/-- A variant of the algorithm: with correct answers, at most `2 n²` dilations precede a call. -/
structure Variant [Ties] (D : QVec n → QMat n) (fix : Change n)
    (ok : List (QVec n) → ℚ → Prop) (cls : Submodule ℤ (Vec (Fin n)) → Prop) : Prop extends Steps D fix ok cls where
  few : ∀ ε γ B d, 0 < ε → ε < 1 → Indep B → cls (latL B) → 0 < d →
    ∀ s, Reach (correctAns ε γ) (cutRound D fix d) (1, B, 0) s → s.2.2 ≤ 2 * n ^ 2

section
variable {D : QVec n → QMat n} {fix : Change n} {ok : List (QVec n) → ℚ → Prop}
  {cls : Submodule ℤ (Vec (Fin n)) → Prop} {ans : AllowedAnswers (subSig n)} {A : QMat n} {B₀ : List (QVec n)} {J : ℕ}

section
variable [Ties]

/-- A round: step 1 ends; then `{0}` is returned, or the answer to the call is processed. -/
theorem out_cutRound {r} : (cutRound D fix d (A, B, J)).Out ans r ↔ (stepOne fix d B).Out ⊤ (reduce fix d B) ∧
    (reduce fix d B = [] ∧ r = .inr (some (A, [], [])) ∨
      reduce fix d B ≠ [] ∧ ∃ o, ans (reduce fix d B, 2 * d) o ∧ r = cutNext D A (reduce fix d B) J o) := by
  have step (P : _ → Prop) : (∃ C, (stepOne fix d B).Out ⊤ C ∧ P C) ↔
      (stepOne fix d B).Out ⊤ (reduce fix d B) ∧ P (reduce fix d B) :=
    ⟨fun ⟨C, o, h⟩ => sure_stepOne C o ▸ ⟨o, h⟩, fun h => ⟨_, h⟩⟩
  by_cases h : reduce fix d B = [] <;> simp [cutRound, step, h, cutAct_roundedDir]
  exact fun _ => .rfl

theorem out_cutRound_inl {s'} (h : (cutRound D fix d (A, B, J)).Out ans (.inl s')) :
    reduce fix d B ≠ [] ∧ J < 3 * n ^ 2 ∧ ∃ a ≠ 0, ans (reduce fix d B, 2 * d) (some (.inr a)) ∧
      s' = (D (rounded a) * A, (reduce fix d B).map (D (rounded a) *ᵥ ·), J + 1) := by
  obtain ⟨-, ⟨⟩⟩ | ⟨ne, _ | S | a, o, e⟩ := (out_cutRound.1 h).2
  · cases e
  · cases e
  · simp only [cutNext] at e
    split_ifs at e with c
    cases e
    exact ⟨ne, c.2, a, c.1, o, rfl⟩

theorem asked_cutRound {q} (h : (cutRound D fix d (A, B, J)).Asked ans q) :
    reduce fix d B ≠ [] ∧ q = (reduce fix d B, 2 * d) := by
  obtain h | ⟨_, state, h | ⟨C, o, h⟩⟩ := h
  · exact (not_asked_step h).elim
  · exact (Asks.none (ok := ⊥) _ h).elim
  obtain rfl := out_step.1 state
  obtain rfl := sure_stepOne C (out_compute.1 o)
  by_cases e : reduce fix d B = [] <;> simp_all [Asked, not_asked_step]

/-- A round in which Sub is called, and the call is answered by the text `h`. -/
theorem prob_subst_cutRound {S : Interface} {L : Laws S} (o : (stepOne fix d B).Out ⊤ (reduce fix d B))
    (ne : reduce fix d B ≠ []) (h : ∀ _q : (subSig n).Query, Alg S (Answer n)) (R) :
    ((cutRound D fix d (A, B, J)).subst (S := subSig n) h).prob L R =
      (h (reduce fix d B, 2 * d)).prob L fun a => R (cutNext D A (reduce fix d B) J a) := by
  simp only [cutRound, bind_eq, subst, subst_compute]
  exact o.computed.wp_laws.trans (by simp only [ne, ite_false, ← cutAct_roundedDir]; rfl)

/-- The number of dilations grows in each round that is not the last. -/
theorem lt_of_out_cutRound {s s'} (o : (cutRound D fix d s).Out ans (.inl s')) :
    3 * n ^ 2 - s'.2.2 < 3 * n ^ 2 - s.2.2 := by
  obtain ⟨-, lt, a, -, -, rfl⟩ := out_cutRound_inl (A := s.1) (B := s.2.1) (J := s.2.2) o
  exact Nat.sub_succ_lt_self _ _ lt

/-- P02 Theorem 4.5 (a): at most `3 n² + 1` calls, one in each round. -/
theorem wp_cutWith : (cutWith D fix B d).wp ((Laws.on ans).fn 1) 0 0 ≤ (3 * n ^ 2 + 1 : ℕ) := by
  refine (wp_loop_measure (r := 0 + 1) (good_on ans 1) (fun _ => True) (3 * n ^ 2 - ·.2.2) trivial
    (fun _ _ _ o => ⟨trivial, lt_of_out_cutRound o⟩) fun s _ => ?_).trans_eq (by simp)
  refine wp_bind_le (t := compute (stepOne fix d s.2.1)) (good_on ans 1) wp_compute_zero.le fun C _ => ?_
  split_ifs
  exacts [zero_le, wp_ask_le (S := subSig n) ..]

end

/-- What holds at every point of a run. -/
structure CutInv (B₀ : List (QVec n)) (A : QMat n) (B : List (QVec n)) : Prop where
  indep : Indep B
  le : ∀ y, ‖y‖ ≤ ‖lin (matR A) y‖
  sat : IsSaturated (latL B) (linearImage (lin (matR A)) (latL B₀))

namespace CutInv

variable (h : CutInv B₀ A B)
include h

theorem isUnit : IsUnit A.det := isUnit_det_of_le h.le

theorem norm_inv_le (y) : ‖lin (matR A⁻¹) y‖ ≤ ‖y‖ := (h.le _).trans_eq (by rw [act_act_inv h.isUnit])

theorem map_inv : Indep (B.map (A⁻¹ *ᵥ ·)) ∧ latL (B.map (A⁻¹ *ᵥ ·)) = linearImage (lin (matR A⁻¹)) (latL B) :=
  h.indep.map (isUnit_nonsing_inv_det A h.isUnit)

private theorem img_inv_img (Λ : Submodule ℤ _) : linearImage (lin (matR A⁻¹)) (linearImage (lin (matR A)) Λ) = Λ := by
  rw [← img_act_mul, nonsing_inv_mul _ h.isUnit, img_act_one]

theorem isSat_map_inv : IsSaturated (latL (B.map (A⁻¹ *ᵥ ·))) (latL B₀) := by
  rw [h.map_inv.2, ← h.img_inv_img (latL B₀)]
  exact h.sat.linearImage (Function.LeftInverse.injective (act_act_inv h.isUnit))

theorem le_map_inv {Λ} (le : linearImage (lin (matR A)) Λ ≤ latL B) : Λ ≤ latL (B.map (A⁻¹ *ᵥ ·)) := by
  rw [h.map_inv.2, ← h.img_inv_img Λ]
  exact map_mono le

end CutInv

/-- What holds at the beginning of every round. -/
structure RoundInv (cls : Submodule ℤ (Vec (Fin n)) → Prop) (B₀ : List (QVec n)) (s : CutState n) : Prop
    extends CutInv B₀ s.1 s.2.1 where
  cls : cls (latL s.2.1)
  count : s.2.2 ≤ 3 * n ^ 2

/-- The bound `h d`, `h = 2^((n+1)/2)`, for `‖B̃‖` after step 1. -/
noncomputable abbrev stepBd (n : ℕ) (d : ℚ) : ℝ := √2 ^ (n - 1) * (2 * d)

/-- The term `L_(s)`, `s = η d`, that the algorithm keeps. -/
noncomputable abbrev keptTerm (ε : ℝ) (B : List (QVec n)) (d : ℚ) : Submodule ℤ (Vec (Fin n)) :=
  smoothTerm ε (latL B) (integerSmoothing ε * d)

/-- Proof of Theorem 4.5 (b): as `J ≤ 3 n²`, the factor `(1 + 0.07 / n²)^J` is at most `e^0.21 ≤ 1.2²`. -/
theorem norm_le_of_sq (hn : 2 ≤ n) (hJ : J ≤ 3 * n ^ 2) {x y : ℝ} (hy : 0 ≤ y)
    (h : x ^ 2 ≤ (1 + 0.07 / n ^ 2) ^ J * y ^ 2) : x ≤ 1.2 * y := by
  have exponent : J * (0.07 / n ^ 2 : ℝ) ≤ 0.21 := by logs
  have growth : (1 + 0.07 / n ^ 2 : ℝ) ^ J ≤ 1.2 ^ 2 :=
    calc _ ≤ exp (J * (0.07 / n ^ 2)) := Real.one_add_pow_le_exp (neg_one_lt_zero.le.trans (by positivity)) _
      _ ≤ exp 0.21 := exp_le_exp.2 exponent
      _ ≤ 1.2 ^ 2 := by logs
  refine le_of_sq_le_sq (h := ?_) (by positivity)
  grw [h, growth, mul_pow]

private theorem stepBd_eq (hn : 2 ≤ n) : stepBd n d = √2 ^ (n + 1) * d := by
  rw [show n + 1 = n - 1 + 2 by omega, pow_add, sq_sqrt two_pos.le, mul_assoc]

/-- The last inequality in the count of the dilations, `n lg (2 h √n) ≤ 2 n² lg κ` for `h = 2^((n+1)/2)`; the numbers
`κ = 1.98` and `κ = 1.97` satisfy `κ⁴ ≥ 15`. -/
private theorem ratio_le_pow (hn : 2 ≤ n) {κ : ℝ} (hκ : 15 ≤ κ ^ 4) :
    (2 * √2 ^ (n + 1) * √n) ^ 2 ≤ (κ ^ (2 * n)) ^ 2 := by
  have growth : 8 * 2 ^ n * n ≤ 15 ^ n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ, pow_succ]; nlinarith [Nat.two_pow_pos m]
  calc _ = (8 * 2 ^ n * n : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul, sq_sqrt two_pos.le, sq_sqrt n.cast_nonneg]
        ring
    _ ≤ 15 ^ n := mod_cast growth
    _ ≤ (κ ^ 4) ^ n := by gcongr
    _ = _ := by ring

section
variable (hε : 0 < ε) (hε' : ε < 1) (h₀ : Indep B₀) (hd : 0 < d)
include hε hε' h₀ hd

/-- Item (ii) in the proof of part (c): by Lemma 3.7 (b), because `𝔰_i(L₁) > s` for `i > r₀`. -/
theorem le_covol_of_kept (h : Indep B) (le : latL B ≤ latL B₀) (kept : keptTerm ε B₀ d ≤ latL B) :
    covolume (keptTerm ε B₀ d) * (d / √n) ^ (B.length - latticeRank (keptTerm ε B₀ d)) ≤ covolume (latL B) := by
  have η : 0 < integerSmoothing ε := etaZ_pos hε
  have hs : 0 < integerSmoothing ε * d := mul_pos η (mod_cast hd)
  have isLat := h.isLat
  rw [keptTerm, ← smoothTerm_eq_of_le hε hε' h₀.isLat hs le kept hs le_rfl, ← h.rk_latL,
    (isSat_smoothTerm hε isLat hs).covol_eq_mul isLat]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (prod_smMin_le_covol hε hε' isLat hs))
    (isLat.mono (smoothTerm_le ..)).covol_pos.le
  rw [← Nat.card_Ioc, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
  obtain ⟨lower, upper⟩ := Finset.mem_Ioc.1 hj
  have large : integerSmoothing ε * d < smMin ε (latL B) j :=
    not_le.1 ((smMin_le_iff hε hε' isLat (by omega) upper hs).not.2 lower.not_ge)
  have rk_pos : (0 : ℝ) < latticeRank (latL B) := mod_cast (by omega)
  rw [← mul_div_mul_left _ _ η.ne']
  gcongr
  exacts [hs.le.trans large.le, h.rk_latL ▸ h.length_le]

variable (h : CutInv B₀ A B) (kept : linearImage (lin (matR A)) (keptTerm ε B₀ d) ≤ latL B)
  (norm : ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR A) y‖ ≤ 1.2 * ‖y‖)
  (short : maxGramSchmidtNorm (fam B) ≤ stepBd n d)
include h kept norm short

omit hε' in
/-- Item (i) in the proof of part (c): `Λ₀` is primitive in `M`, `det Λ₀ ≤ 1.2^r₀ det L_(s)` by (b), and Lemma 2.2. -/
private theorem CutInv.covol_le : latticeRank (keptTerm ε B₀ d) ≤ B.length ∧ covolume (latL B) ≤
    1.2 ^ latticeRank (keptTerm ε B₀ d) * covolume (keptTerm ε B₀ d) *
      stepBd n d ^ (B.length - latticeRank (keptTerm ε B₀ d)) := by
  have sat₀ : IsSaturated (keptTerm ε B₀ d) (latL B₀) :=
    isSat_smoothTerm hε h₀.isLat (mul_pos (etaZ_pos hε) (mod_cast hd))
  have isLat : IsDiscreteLattice (keptTerm ε B₀ d) := h₀.isLat.mono sat₀.le
  have inj := disjoint_ker_of_le h.le (linearSpan (keptTerm ε B₀ d))
  have sat : IsSaturated (linearImage (lin (matR A)) (keptTerm ε B₀ d)) (latL B) :=
    (sat₀.linearImage (injective_of_le h.le)).of_le kept h.sat.le
  obtain ⟨quotient, -⟩ := h.indep.isBasis.quotient sat
  have rank := h.indep.isLat.rk_mono sat.le
  rw [isLat.rk_linearImage inj, h.indep.rk_latL] at quotient rank
  have quot_pos := (sat.isLat_along h.indep.isLat).covol_pos
  have image : covolume (linearImage (lin (matR A)) (keptTerm ε B₀ d)) ≤ 1.2 ^ latticeRank (keptTerm ε B₀ d) *
      covolume (keptTerm ε B₀ d) :=
    isLat.covol_linearImage_le_pow inj norm
  refine ⟨rank, ?_⟩
  grw [sat.covol_eq_mul h.indep.isLat, image, quotient, short]

end

/-- At most `2 n²` dilations precede a call: from (i), and (ii) and (4.1) with (iii) for the constant `κ` (`count`), we
get `κ^J ≤ 1.2^r₀ (2 h √n)^(n₁ - r₀) ≤ (2 h √n)^n ≤ κ^(2 n²)`. -/
theorem CutInv.few (h : CutInv B₀ A B) (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1) (h₀ : Indep B₀) (hd : 0 < d)
    (kept : linearImage (lin (matR A)) (keptTerm ε B₀ d) ≤ latL B)
    (norm : ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR A) y‖ ≤ 1.2 * ‖y‖)
    (short : maxGramSchmidtNorm (fam B) ≤ stepBd n d) {κ : ℝ} (κ1 : 1 < κ) (hκ : 15 ≤ κ ^ 4) {n₁ : ℕ}
    (len : B.length ≤ n₁) (dim : n₁ ≤ n)
    (count : κ ^ J * (covolume (keptTerm ε B₀ d) * (d / √n) ^ (n₁ - latticeRank (keptTerm ε B₀ d))) ≤
      covolume (latL B) * (2 * stepBd n d) ^ (n₁ - B.length)) : J ≤ 2 * n ^ 2 := by
  obtain ⟨rank, upper⟩ := h.covol_le hε h₀ hd kept norm short
  have covol_pos : 0 < covolume (keptTerm ε B₀ d) := (h₀.isLat.mono (smoothTerm_le ..)).covol_pos
  clear kept norm short
  generalize latticeRank (keptTerm ε B₀ d) = r₀ at *
  generalize covolume (keptTerm ε B₀ d) = c at *
  generalize B.length = m at *
  have le_ρ : 1.2 ≤ 2 * √2 ^ (n + 1) * √n := by
    clear upper count
    logs
  have last : 2 * √2 ^ (n + 1) * √n ≤ κ ^ (2 * n) := le_of_sq_le_sq (h := ratio_le_pow hn hκ) (by positivity)
  set ρ := 2 * √2 ^ (n + 1) * √n with hρ
  have ratio : 2 * stepBd n d = ρ * (d / √n) := by
    rw [hρ, stepBd_eq hn]
    field_simp
  have chain : c * (d / √n) ^ (n₁ - r₀) * κ ^ J ≤ c * (d / √n) ^ (n₁ - r₀) * (1.2 ^ r₀ * ρ ^ (n₁ - r₀)) :=
    calc _ ≤ _ := (mul_comm ..).trans_le count
      _ ≤ 1.2 ^ r₀ * c * (2 * stepBd n d) ^ (m - r₀) * (2 * stepBd n d) ^ (n₁ - m) := by
        grw [upper, le_mul_of_one_le_left (b := stepBd n d) (by positivity) one_le_two]
      _ = _ := by rw [show n₁ - r₀ = m - r₀ + (n₁ - m) by omega, ratio]; ring
  refine (pow_le_pow_iff_right₀ κ1).1 ?_
  calc κ ^ J ≤ 1.2 ^ r₀ * ρ ^ (n₁ - r₀) := le_of_mul_le_mul_left chain (by positivity)
    _ ≤ ρ ^ r₀ * ρ ^ (n₁ - r₀) := by gcongr
    _ ≤ ρ ^ n := by rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ (κ ^ (2 * n)) ^ n := by gcongr
    _ = _ := by rw [← pow_mul, mul_assoc, ← sq]

namespace Steps

variable [Ties] (V : Steps D fix ok cls) (hd : 0 < d)
include V

/-- The basis after a dilation. -/
theorem map_dil (h : Indep B) {a : QVec n} (ha : a ≠ 0) : Indep (B.map (D (rounded a) *ᵥ ·)) ∧
    latL (B.map (D (rounded a) *ᵥ ·)) = linearImage (lin (matR (D (rounded a)))) (latL B) :=
  h.map (isUnit_det_of_le fun y => (V.norm _ (rounded_ne_zero ha) y).1)

include hd

theorem reduce (h : Indep B) (c : cls (latL B)) : AfterStep ok cls (lll B) (2 * d) (reduce fix d B) :=
  (V.step _ _ (by positivity) h.indep_lll h.isRed_lll (h.latL_lll ▸ c)).1

/-- Step 1 ends. -/
theorem out_stepOne (h : Indep B) (c : cls (latL B)) : (stepOne fix d B).Out ⊤ (P02.reduce fix d B) :=
  ⟨_, h.out_lllList, _, out_removals .., (V.step _ _ (by positivity) h.indep_lll h.isRed_lll (h.latL_lll ▸ c)).2⟩

theorem isSat_reduce (h : Indep B) (c : cls (latL B)) : IsSaturated (latL (P02.reduce fix d B)) (latL B) :=
  h.latL_lll ▸ (V.reduce hd h c).sat

theorem gsMax_reduce_le (h : Indep B) (c : cls (latL B)) : maxGramSchmidtNorm (fam (P02.reduce fix d B)) ≤ stepBd n d :=
  calc _ ≤ maxGramSchmidtNorm (fam (strip (2 * d) (lll B))) := (V.reduce hd h c).gsMax_le
    _ ≤ √2 ^ (n - 1) * (2 * d : ℚ) := gsMax_strip_le (by positivity) h.indep_lll h.isRed_lll
    _ = _ := by push_cast; rfl

/-- A dilation after a call at most doubles `‖B̃‖ ≤ h d`. -/
theorem gsMax_dil (h : Indep B) (c : cls (latL B)) {a : QVec n} (a0 : a ≠ 0) :
    maxGramSchmidtNorm (fam ((P02.reduce fix d B).map (D (rounded a) *ᵥ ·))) ≤ 2 * stepBd n d := by
  refine maxGramSchmidtNorm_le (by positivity) fun j => ?_
  rw [fam_map_mulVec, gramSchmidtVector_comp_cast]
  grw [norm_gramSchmidtVector_map_le fun y _ => (V.norm _ (rounded_ne_zero a0) y).2,
    norm_gramSchmidtVector_le_maxGramSchmidtNorm, V.gsMax_reduce_le hd h c]

variable (h₀ : Indep B₀) (c₀ : cls (latL B₀))
include h₀ c₀

theorem inv {s} (r : Reach ans (cutRound D fix d) (1, B₀, 0) s) : RoundInv cls B₀ s := by
  induction r with
  | refl =>
    refine ⟨⟨h₀, fun y => by simp, ?_⟩, c₀, Nat.zero_le _⟩
    rw [img_act_one]
    exact ⟨le_rfl, fun _ h _ => h⟩
  | @tail s _ _ o h =>
    obtain ⟨A, B, J⟩ := s
    obtain ⟨-, lt, a, ha, -, rfl⟩ := out_cutRound_inl o
    have step := V.reduce hd h.indep h.cls
    have expands y : ‖y‖ ≤ ‖lin (matR (D (rounded a))) y‖ := (V.norm _ (rounded_ne_zero ha) y).1
    obtain ⟨indep, image⟩ := V.map_dil step.indep ha
    refine ⟨⟨indep, fun y => ?_, ?_⟩, image ▸ V.cls_img _ (rounded_ne_zero ha) _ step.cls, lt⟩
    · rw [matR, Matrix.map_mul, lin_mul]
      exact (h.le y).trans (expands _)
    · rw [image, img_act_mul]
      exact ((V.isSat_reduce hd h.indep h.cls).trans h.sat).linearImage (injective_of_le expands)

/-- The run ends. -/
theorem finitary_cutWith : (cutWith D fix B₀ d).Finitary := by
  refine .loop_measure (Reach ⊤ (cutRound D fix d) (1, B₀, 0)) (3 * n ^ 2 - ·.2.2) .refl
    (fun _ _ r o => ⟨r.tail o, lt_of_out_cutRound o⟩) fun s r => ?_
  have round := V.inv hd h₀ c₀ r
  refine .step_bind (finitary_compute_bind (V.out_stepOne hd round.indep round.cls) ?_)
  split_ifs
  exacts [.step, (Finitary.ask _).bind fun _ _ => .step_bind .step]

theorem point (p : CutPoint D fix ans B₀ d A B) : CutInv B₀ A B := by
  obtain ⟨B', J, r, e⟩ := p
  have round : RoundInv cls B₀ (A, B', J) := V.inv hd h₀ c₀ r
  obtain rfl | ⟨-, pre⟩ | rfl := e
  · exact round.toCutInv
  · obtain ⟨indep, sat, -⟩ := round.indep.indep_lll.prefix pre
    exact ⟨indep, round.le, sat.trans (round.indep.latL_lll ▸ round.sat)⟩
  · exact ⟨(V.reduce hd round.indep round.cls).indep, round.le, (V.isSat_reduce hd round.indep round.cls).trans
      round.sat⟩

/-- P02 proof of 4.5 (a): `‖B̃‖ ≤ max(‖B̃₀‖, 2^((n+3)/2) d)` at every point. -/
theorem gsMax_point (p : CutPoint D fix ⊤ B₀ d A B) :
    maxGramSchmidtNorm (fam B) ≤ max (maxGramSchmidtNorm (fam B₀)) (√2 ^ (n + 3) * d) := by
  obtain ⟨B', J, r, e⟩ := p
  have start : maxGramSchmidtNorm (fam B') ≤ max (maxGramSchmidtNorm (fam B₀)) (√2 ^ (n + 3) * d) := by
    obtain e | ⟨⟨A, C, J⟩, r, o⟩ := r.cases_tail
    · cases e
      exact le_max_left ..
    have round := V.inv hd h₀ c₀ r
    obtain ⟨-, -, a, ha, -, ⟨⟩⟩ := out_cutRound_inl o
    refine le_max_of_le_right ((V.gsMax_dil hd round.indep round.cls ha).trans_eq ?_)
    rw [show n + 3 = n - 1 + 2 * 2 by have := V.two_le; omega, pow_add, pow_mul, sq_sqrt zero_le_two]
    ring
  have round : RoundInv cls B₀ (A, B', J) := V.inv hd h₀ c₀ r
  have of_prefix {C} (pre : C <+: lll B') :
      maxGramSchmidtNorm (fam C) ≤ max (maxGramSchmidtNorm (fam B₀)) (√2 ^ (n + 3) * d) := by
    obtain ⟨-, -, le, -⟩ := round.indep.indep_lll.prefix pre
    exact le.trans (round.indep.gsMax_lll_le.trans start)
  obtain rfl | ⟨-, pre⟩ | rfl := e
  exacts [start, of_prefix pre, (V.reduce hd round.indep round.cls).gsMax_le.trans (of_prefix (strip_prefix ..))]

variable (hε : 0 < ε) (hε' : ε < 1)
include hε hε'

omit hε' [Ties] V c₀ in
/-- The image of the term is `2 s`-smooth; so it lies in the term of every lattice that contains it. -/
theorem img_le_smoothTerm (le : ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR A) y‖ ≤ 1.2 * ‖y‖)
    (expands : ∀ y, ‖y‖ ≤ ‖lin (matR A) y‖) {M} (hM : linearImage (lin (matR A)) (keptTerm ε B₀ d) ≤ M) :
    linearImage (lin (matR A)) (keptTerm ε B₀ d) ≤ smoothTerm ε M (integerSmoothing ε * (2 * d : ℚ)) := by
  have hs : 0 < integerSmoothing ε * d := mul_pos (etaZ_pos hε) (mod_cast hd)
  have isLat : IsDiscreteLattice (keptTerm ε B₀ d) := h₀.isLat.mono (smoothTerm_le ..)
  have smooth : IsSmooth ε (integerSmoothing ε * d) (keptTerm ε B₀ d) := (isGreatest_smoothTerm hε h₀.isLat hs).1.2
  refine le_smoothTerm_of_isSmooth hM ?_
  convert smooth.of_img hε hs two_pos isLat (fun y hy => (le y hy).trans (by gcongr; norm_num))
    (isLat.isLat_linearImage (disjoint_ker_of_le expands _)) le_rfl fun _ hy => subset_span hy using 1
  push_cast; ring

omit [Ties] h₀ c₀ V in
/-- The claim of the induction for part (b). -/
private def Kept (s : CutState n) : Prop := linearImage (lin (matR s.1)) (keptTerm ε B₀ d) ≤ latL s.2.1 ∧
  ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR s.1) y‖ ^ 2 ≤ (1 + 0.07 / n ^ 2) ^ s.2.2 * ‖y‖ ^ 2

omit c₀ in
/-- The removals keep the term. -/
private theorem keep_strip {s} (round : RoundInv cls B₀ s) (h : Kept (ε := ε) (d := d) (B₀ := B₀) s) :
    linearImage (lin (matR s.1)) (keptTerm ε B₀ d) ≤ latL (strip (2 * d) (lll s.2.1)) ∧
      ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR s.1) y‖ ≤ 1.2 * ‖y‖ :=
  have norm y hy := norm_le_of_sq V.two_le round.count (norm_nonneg _) (h.2 y hy)
  ⟨(img_le_smoothTerm hd h₀ hε norm round.le (round.indep.latL_lll ▸ h.1)).trans
    (smoothTerm_le_strip hε hε' (by positivity) round.indep.indep_lll), norm⟩

/-- P02 Theorem 4.5 (b), after the removals in a round. -/
theorem keep (ha : ∀ q a, ans q a → ∃ γ, correctAns ε γ q a) {s} (r : Reach ans (cutRound D fix d) (1, B₀, 0) s) :
    linearImage (lin (matR s.1)) (keptTerm ε B₀ d) ≤ latL (strip (2 * d) (lll s.2.1)) ∧
      ∀ y ∈ linearSpan (keptTerm ε B₀ d), ‖lin (matR s.1) y‖ ≤ 1.2 * ‖y‖ := by
  refine V.keep_strip hd h₀ hε hε' (V.inv hd h₀ c₀ r) ?_
  induction r with
  | refl => exact ⟨by rw [img_act_one]; exact smoothTerm_le .., fun y _ => by simp⟩
  | @tail s s' r o ih =>
    obtain ⟨A, B, J⟩ := s
    have round := V.inv hd h₀ c₀ r
    obtain ⟨-, -, a, a0, answer, rfl⟩ := out_cutRound_inl o
    obtain ⟨γ, -, mem, near⟩ := ha _ _ answer
    have step := V.reduce hd round.indep round.cls
    obtain ⟨kept, norm⟩ := V.keep_strip hd h₀ hε hε' round ih
    replace kept := kept.trans step.strip_le
    obtain ⟨-, grow⟩ := V.good ε _ hε hε' (mul_pos (etaZ_pos hε) (by positivity)) a a0 _ step.indep.isLat step.cls
      (sp_latL _ ▸ mem) near
    refine ⟨?_, fun y hy => ?_⟩
    · rw [(V.map_dil step.indep a0).2, img_act_mul]
      exact map_mono kept
    · rw [matR, Matrix.map_mul, lin_mul, pow_succ' _ J, mul_assoc]
      refine (grow _ (span_mono (img_le_smoothTerm hd h₀ hε norm round.le kept)
        ((linearSpan_linearImage ..).ge ⟨y, hy, rfl⟩))).trans ?_
      gcongr
      exact ih.2 y hy

/-- (4.1) in the form of the proof of Proposition 10.7: a dilation multiplies the determinant by at least `1.97`, the
passage from `M⁻` to `M` divides it by at most `‖B̃⁻‖^(rk M⁻ - rk M)`, and `‖B̃⁻‖ ≤ 2 h d`. -/
theorem count {γ} {s} (r : Reach (correctAns ε γ) (cutRound D fix d) (1, B₀, 0) s) :
    (P02.reduce fix d s.2.1).length ≤ (P02.reduce fix d B₀).length ∧
      1.97 ^ s.2.2 * covolume (latL (P02.reduce fix d B₀)) ≤ covolume (latL (P02.reduce fix d s.2.1)) *
        (2 * stepBd n d) ^ ((P02.reduce fix d B₀).length - (P02.reduce fix d s.2.1).length) := by
  induction r with
  | refl => simp
  | @tail s s' r o ih =>
    obtain ⟨A, B, J⟩ := s
    have round := V.inv hd h₀ c₀ r
    have next := V.inv hd h₀ c₀ (r.tail o)
    obtain ⟨-, -, a, a0, ⟨-, mem, near⟩, rfl⟩ := out_cutRound_inl o
    have step := V.reduce hd round.indep round.cls
    have step' := V.reduce hd next.indep next.cls
    have sat := V.isSat_reduce hd next.indep next.cls
    obtain ⟨dilation, -⟩ := V.good ε _ hε hε' (mul_pos (etaZ_pos hε) (by positivity)) a a0 _ step.indep.isLat step.cls
      (sp_latL _ ▸ mem) near
    obtain ⟨passage, -⟩ := next.indep.indep_lll.isBasis.quotient step'.sat
    have reduced : maxGramSchmidtNorm (fam (lll ((P02.reduce fix d B).map (D (rounded a) *ᵥ ·)))) ≤ 2 * stepBd n d :=
      next.indep.gsMax_lll_le.trans (V.gsMax_dil hd round.indep round.cls a0)
    have rank := next.indep.isLat.rk_mono sat.le
    rw [← (V.map_dil step.indep a0).2, sat.covol_eq_mul next.indep.isLat] at dilation
    rw [next.indep.latL_lll] at passage
    rw [next.indep.rk_latL, step'.indep.rk_latL] at passage rank
    simp only [List.length_map] at passage rank
    have covol_pos := step'.indep.isLat.covol_pos
    refine ⟨rank.trans ih.1, ?_⟩
    grw [pow_succ', mul_assoc, ih.2, ← mul_assoc, dilation, passage, reduced, mul_assoc, ← pow_add]
    congr! 2
    dsimp only at *
    omega

/-- At most `2 n²` dilations precede a call, by (4.1) with (iii) for the constant `κ`. -/
theorem few_of_count {γ} {s} (r : Reach (correctAns ε γ) (cutRound D fix d) (1, B₀, 0) s) {κ : ℝ} (κ1 : 1 < κ)
    (hκ : 15 ≤ κ ^ 4) (len : (P02.reduce fix d s.2.1).length ≤ (P02.reduce fix d B₀).length)
    (count : κ ^ s.2.2 * covolume (latL (P02.reduce fix d B₀)) ≤ covolume (latL (P02.reduce fix d s.2.1)) *
      (2 * stepBd n d) ^ ((P02.reduce fix d B₀).length - (P02.reduce fix d s.2.1).length)) : s.2.2 ≤ 2 * n ^ 2 := by
  have round := V.inv hd h₀ c₀ r
  have step := V.reduce hd round.indep round.cls
  have first := V.reduce hd h₀ c₀
  obtain ⟨kept, norm⟩ := V.keep hd h₀ c₀ hε hε' (fun _ _ h => ⟨γ, h⟩) r
  have now : CutInv B₀ s.1 (P02.reduce fix d s.2.1) :=
    ⟨step.indep, round.le, (V.isSat_reduce hd round.indep round.cls).trans round.sat⟩
  have lower := le_covol_of_kept hε hε' h₀ hd first.indep (V.isSat_reduce hd h₀ c₀).le
    (img_act_one (keptTerm ε B₀ d) ▸ (V.keep hd h₀ c₀ hε hε' (ans := ⊥) nofun .refl).1.trans first.strip_le)
  exact now.few V.two_le hε hε' h₀ hd (kept.trans step.strip_le) norm (V.gsMax_reduce_le hd round.indep round.cls) κ1 hκ
    len first.indep.length_le ((mul_le_mul_of_nonneg_left lower (by positivity)).trans count)

end Steps

private theorem latL_le_of_prefix {C : List (QVec n)} (h : C <+: B) : latL C ≤ latL B :=
  latL_le.2 fun _ hu => fam_mem_latL (h.subset hu)

theorem spanL_map (A : QMat n) (T : List (QVec n)) : spanL (T.map (A *ᵥ ·)) = (spanL T).map (lin (matR A)) := by
  rw [map_span, spanL, range_fam, range_fam, Set.image_image]
  simp only [← vecR_mulVec]
  congr 1
  ext
  simp

namespace Variant

variable [Ties] (V : Variant D fix ok cls) (hε : 0 < ε) (hε' : ε < 1) (h₀ : Indep B₀) (c₀ : cls (latL B₀))
  (hd : 0 < d)
include V hε hε' h₀ c₀ hd

/-- P02 Theorem 4.5 (c). -/
private theorem sure_out (γ : ℝ) : (cutWith D fix B₀ d).Sure (correctAns ε γ) fun o => ∃ A B' S, o = some (A, B', S) ∧
    Indep B' ∧ IsSaturated (latL B') (latL B₀) ∧ keptTerm ε B₀ d ≤ latL B' ∧
      (∀ u ∈ S, toSpace u ∈ latL B' ∧ ‖toSpace u‖ ≤ 2 * γ * (integerSmoothing ε * d)) ∧ spanL S = spanL B' := by
  rintro o ⟨⟨A, B, J⟩, r, last⟩
  have start := V.inv hd h₀ c₀ r
  have h : CutInv B₀ A (reduce fix d B) := V.point hd h₀ c₀ ⟨B, J, r, .inr (.inr rfl)⟩
  obtain ⟨kept, -⟩ := V.keep hd h₀ c₀ hε hε' (fun _ _ h => ⟨γ, h⟩) r
  replace kept := h.le_map_inv (kept.trans (V.reduce hd start.indep start.cls).strip_le)
  obtain ⟨empty, ⟨⟩⟩ | ⟨-, _ | S | a, correct, e⟩ := (out_cutRound.1 last).2
  · rw [empty] at h kept
    exact ⟨A, [], [], rfl, indep_nil, h.isSat_map_inv, kept, nofun, rfl⟩
  · exact correct.elim
  · cases e
    obtain ⟨short, spans⟩ := correct
    refine ⟨A, _, _, rfl, h.map_inv.1, h.isSat_map_inv, kept, List.forall_mem_map.2 fun v hv => ?_,
      by rw [spanL_map, spanL_map, spans]⟩
    rw [vecR_mulVec, h.map_inv.2]
    exact ⟨⟨_, (short v hv).1, rfl⟩, (h.norm_inv_le _).trans ((short v hv).2.trans_eq (by push_cast; ring))⟩
  · have few : J ≤ 2 * n ^ 2 := V.few _ _ _ _ hε hε' h₀ c₀ hd _ r
    have pos : 0 < n ^ 2 := by have := V.two_le; positivity
    have allowed : 2 * n ^ 2 + 1 ≤ 3 * n ^ 2 := by omega
    rw [cutNext, ite_eq_left ⟨correct.1, (Nat.lt_succ_of_le few).trans_le allowed⟩] at e
    cases e

/-- P02 Theorem 4.5, Proposition 10.7, for `variant_dil` and `variant_dilO`. -/
theorem cut_spec : CutSpec ε D fix ok B₀ d where
  calls := wp_cutWith
  ends := V.finitary_cutWith hd h₀ c₀
  asks := by
    rintro q ⟨⟨A, B, J⟩, r, o⟩
    have round := V.inv hd h₀ c₀ r
    obtain ⟨ne, rfl⟩ := asked_cutRound o
    exact ⟨(V.reduce hd round.indep round.cls).ok ne, rfl⟩
  any A B p :=
    have h := V.point hd h₀ c₀ p
    ⟨h.indep, h.isUnit, h.isSat_map_inv, h.norm_inv_le⟩
  keep A B p := by
    have h := V.point hd h₀ c₀ p
    obtain ⟨B', J, r, e⟩ := p
    have start : RoundInv cls B₀ (A, B', J) := V.inv hd h₀ c₀ r
    obtain ⟨kept, norm⟩ := V.keep hd h₀ c₀ hε hε' (fun _ _ => id) r
    refine ⟨h.le_map_inv (kept.trans ?_), norm⟩
    obtain rfl | ⟨pre, -⟩ | rfl := e
    · exact (latL_le_of_prefix (strip_prefix ..)).trans start.indep.latL_lll.le
    · exact latL_le_of_prefix pre
    · exact (V.reduce hd start.indep start.cls).strip_le
  out := V.sure_out hε hε' h₀ c₀ hd

end Variant

end

/-! ## Algorithm 4.4 -/

theorem steps_dil [Ties] (hn : 2 ≤ n) : Steps (n := n) dil unchanged Admissible ⊤ where
  two_le := hn
  norm a ha y := matR_dil a ▸ (norm_dil (vecR_ne_zero ha) y).2
  cls_img _ _ _ _ := trivial
  good ε s _ _ _ a ha M h _ mem near := by
    obtain ⟨det, norm⟩ := dil_rounded hn (vecR_ne_zero ha) (isRounded_rounded _) h mem near
    refine ⟨le_trans ?_ det, norm⟩
    gcongr
    norm_num
  step B t ht h red _ := by
    obtain ⟨i, sat, -, red'⟩ := h.prefix (strip_prefix t B)
    rw [app_unchanged]
    exact ⟨⟨i, sat, le_rfl, le_rfl, red' red, trivial, fun ne => ⟨ne, i, red' red,
      strip_last ht.le h _ (Nat.sub_add_cancel (List.length_pos_iff.2 ne))⟩⟩, rfl⟩
  bounded _ _ h := ⟨h.bounded, trivial⟩

private theorem logb_list_prod {l : List ℝ} (h : ∀ x ∈ l, 0 < x) : logb 2 l.prod = (l.map (logb 2)).sum := by
  rw [logb, log_list_prod fun x hx => (h x hx).ne', div_eq_mul_inv, ← List.sum_map_mul_right]
  rfl

/-- The removal of `b_r` divides the determinant by `‖b̃_r‖`. -/
theorem covol_strip (t : ℚ) (h : Indep B) : covolume (latL (strip t B)) * (removed t B).prod = covolume (latL B) := by
  obtain ⟨j, hj, e, -⟩ := exists_strip_eq t B
  rw [removed, h.isBasis.covol_eq, (h.prefix (strip_prefix t B)).1.isBasis.covol_eq, ← List.prod_ofFn, ← List.prod_ofFn,
    ← List.prod_take_mul_prod_drop (List.ofFn fun i => ‖gramSchmidt ℝ (fam B) i‖) (strip t B).length]
  congr 2
  rw [e]
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  exact congrArg _ ((congrArg (gramSchmidt ℝ · _) (fam_take ..)).trans (gramSchmidtVector_castLE ..))

section
variable [Ties] {ans : AllowedAnswers (subSig n)} {s : CutState n} {g : List ℝ}

theorem CutHist.reach (h : CutHist ans B d s g) : Reach ans (cutRound dil unchanged d) (1, B, 0) s := by
  induction h with
  | start => exact .refl
  | step _ o ih => exact ih.tail o

theorem exists_cutHist (r : Reach ans (cutRound dil unchanged d) (1, B, 0) s) : ∃ g, CutHist ans B d s g := by
  induction r with
  | refl => exact ⟨_, .start⟩
  | tail _ o ih => exact ih.elim fun _ h => ⟨_, h.step o⟩

variable (hn : 2 ≤ n) (h₀ : Indep B) (hd : 0 < d)
include hn h₀ hd

/-- Proof of Theorem 4.5 (c): `rk M = n₁ - l`, and item (iii). -/
theorem CutHist.removed_le (h : CutHist ans B d s g) :
    (reduce unchanged d s.2.1).length + g.length = (reduce unchanged d B).length ∧
      ∀ x ∈ g, 0 < x ∧ x ≤ 2 * (√2 ^ (n + 1) * d) := by
  induction h with
  | start => simp
  | @step s s' g h o ih =>
    obtain ⟨A, B', J⟩ := s
    have before := ((steps_dil hn).inv hd h₀ trivial h.reach).indep
    have after := ((steps_dil hn).inv hd h₀ trivial (h.reach.tail o)).indep
    obtain ⟨-, -, a, a0, -, rfl⟩ := out_cutRound_inl o
    refine ⟨?_, List.forall_mem_append.2 ⟨ih.2, fun x hx => ?_⟩⟩
    · obtain ⟨-, -, len, -⟩ := after.lll
      have shorter := (strip_prefix (2 * d) (lll ((reduce unchanged d B').map (dil (rounded a) *ᵥ ·)))).length_le
      simp only [removed, reduce_unchanged, List.length_append, List.length_drop, List.length_ofFn, List.length_map]
        at *
      omega
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hx)
      refine ⟨norm_pos_iff.2 (gramSchmidt_ne_zero j after.indep_lll), ?_⟩
      grw [norm_gramSchmidtVector_le_maxGramSchmidtNorm, after.gsMax_lll_le,
        (steps_dil hn).gsMax_dil hd before trivial a0, stepBd_eq hn]

omit hn h₀ hd in
/-- PAPER. P02 (4.1): `J = s.2.2`, `M` has the basis after step 1, `L₁` is `M` at the first call. -/
theorem CutHist.count {γ : ℝ} (hn : 2 ≤ n) (h₀ : Indep B) (hd : 0 < d) (h : CutHist (correctAns ε γ) B d s g) :
    s.2.2 * logb 2 1.98 ≤ logb 2 (covolume (latL (reduce unchanged d s.2.1))) -
      logb 2 (covolume (latL (reduce unchanged d B))) + (g.map (logb 2)).sum := by
  induction h with
  | start => simp
  | @step s s' g h o ih =>
    obtain ⟨A, B', J⟩ := s
    have V := steps_dil hn
    have before := (V.reduce hd (V.inv hd h₀ trivial h.reach).indep trivial).indep
    have after := (V.inv hd h₀ trivial (h.reach.tail o)).indep
    have pos x (hx : x ∈ removed (2 * d) (lll s'.2.1)) : 0 < x :=
      (((h.step o).removed_le hn h₀ hd).2 x (List.mem_append_right _ hx)).1
    obtain ⟨-, -, a, a0, ⟨-, mem, near⟩, rfl⟩ := out_cutRound_inl o
    obtain ⟨dilation, -⟩ :=
      dil_rounded hn (vecR_ne_zero a0) (isRounded_rounded _) before.isLat (sp_latL _ ▸ mem) near
    rw [← (V.map_dil before a0).2, ← after.latL_lll, ← covol_strip (2 * d) after.indep_lll] at dilation
    have old_pos := before.isLat.covol_pos
    have new_pos := (after.indep_lll.prefix (strip_prefix (2 * d) _)).1.isLat.covol_pos
    have logs := logb_le_logb_of_le one_lt_two (by positivity) dilation
    rw [logb_mul (by norm_num) old_pos.ne', logb_mul new_pos.ne' (List.prod_pos pos).ne', logb_list_prod pos] at logs
    simp only [List.map_append, List.sum_append, reduce_unchanged] at *
    push_cast
    linarith

/-- (4.1) and (iii). -/
private theorem CutHist.count_le {γ : ℝ} (h : CutHist (correctAns ε γ) B d s g) :
    1.98 ^ s.2.2 * covolume (latL (reduce unchanged d B)) ≤ covolume (latL (reduce unchanged d s.2.1)) *
      (2 * stepBd n d) ^ ((reduce unchanged d B).length - (reduce unchanged d s.2.1).length) := by
  have V := steps_dil hn
  obtain ⟨len, bounds⟩ := h.removed_le hn h₀ hd
  have old_pos := (V.reduce hd h₀ trivial).indep.isLat.covol_pos
  have new_pos := (V.reduce hd (V.inv hd h₀ trivial h.reach).indep trivial).indep.isLat.covol_pos
  have sum : (g.map (logb 2)).sum ≤ g.length * logb 2 (2 * (√2 ^ (n + 1) * d)) := by
    simpa using List.sum_le_length_nsmul (g.map (logb 2)) _ (List.forall_mem_map.2 fun x hx =>
      logb_le_logb_of_le one_lt_two (bounds x hx).1 (bounds x hx).2)
  rw [stepBd_eq hn, ← len, Nat.add_sub_cancel_left, ← logb_le_logb one_lt_two (by positivity) (by positivity),
    logb_mul (by positivity) old_pos.ne', logb_mul new_pos.ne' (by positivity), logb_pow, logb_pow]
  linarith [h.count hn h₀ hd]

end

theorem variant_dil [Ties] (hn : 2 ≤ n) : Variant (n := n) dil unchanged Admissible ⊤ where
  toSteps := steps_dil hn
  few _ _ _ _ hε hε' h _ hd _ r := (exists_cutHist r).elim fun _ hg =>
    (steps_dil hn).few_of_count hd h trivial hε hε' r (by norm_num) (by norm_num)
      (Nat.le.intro (hg.removed_le hn h hd).1) (hg.count_le hn h hd)

/-- P02 Theorem 4.5, for every rule for ties; (a), (b), (c) are the fields of `CutSpec`. -/
theorem cut_spec [Ties] (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1) (h : Indep B) (hd : 0 < d) :
    CutSpec ε dil unchanged Admissible B d := (variant_dil hn).cut_spec hε hε' h trivial hd

/-! ## Algorithm 10.6 -/

theorem mem_orbit {u : QVec n} : u ∈ orbit N X B ↔ ∃ b ∈ B, ∃ j < N, (X ^ j) *ᵥ b = u := by simp [orbit]

private theorem orbit_eq_append {P Q : List (QVec n)} {g} (e : orbit N X B = P ++ g :: Q) :
    ∃ B' b B'' j, j < N ∧ P.length = B'.length * N + j ∧ B = B' ++ b :: B'' ∧ g = (X ^ j) *ᵥ b ∧ orbit N X B' ⊆ P := by
  induction B generalizing P with
  | nil => simp [orbit] at e
  | cons b B ih =>
    have more {P'} (e : orbit N X B = P' ++ g :: Q) (e' : P = (List.range N).map (fun j => (X ^ j) *ᵥ b) ++ P') :
        ∃ B' b' B'' j, j < N ∧ P.length = B'.length * N + j ∧ b :: B = B' ++ b' :: B'' ∧ g = (X ^ j) *ᵥ b' ∧
          orbit N X B' ⊆ P :=
      have ⟨B', b', B'', j, lt, len, e₁, e₂, sub⟩ := ih e
      ⟨b :: B', b', B'', j, lt, by simp [e', len]; ring, e₁ ▸ rfl, e₂,
        e' ▸ List.append_subset.2 ⟨List.subset_append_left .., List.subset_append_of_subset_right _ sub⟩⟩
    obtain ⟨P', e₁, e₂⟩ | ⟨_ | ⟨c, C⟩, e₁, e₂⟩ := List.append_eq_append_iff.1 e
    · exact more e₂ e₁
    · exact more (P' := []) e₂.symm (by simpa using e₁.symm)
    · have block : (List.range N).map (fun j => (X ^ j) *ᵥ b) = P ++ c :: C := e₁
      have lengths : N = P.length + (C.length + 1) := by simpa using congrArg List.length block
      have lt : P.length < N := by omega
      have entry : (X ^ P.length) *ᵥ b = c := by simpa using List.getElem_of_append block rfl
      exact ⟨[], b, B, _, lt, by simp, rfl, (List.cons.inj e₂).1.trans entry.symm, nofun⟩

private theorem image_Iio (G : List (QVec n)) (k : Fin G.length) : fam G '' Set.Iio k = Set.range (fam (G.take k)) := by
  ext v
  exact ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, by simpa using hi⟩, by simp [fam, ← e]⟩, fun ⟨i, e⟩ =>
    ⟨⟨i, by have := i.2; grind⟩, by have := i.2; grind [Fin.lt_def], by simp [fam, ← e]⟩⟩

/-- P02, proof of Proposition 10.7: the member of the sequence at the place `i N + j` is `x^j b_i`, and its Gram-Schmidt
norm in the sequence is at most `‖b̃_i‖`. -/
theorem norm_gs_orbit_le (hX : IsRoot N X) (k : Fin (orbit N X B).length) : ∃ (i : Fin B.length) (j : ℕ), j < N ∧
    k.1 = i.1 * N + j ∧ (orbit N X B)[k] = (X ^ j) *ᵥ B[i] ∧ ‖gramSchmidt ℝ (fam (orbit N X B)) k‖ ≤
      ‖gramSchmidt ℝ (fam B) i‖ := by
  obtain ⟨B', b, B'', j, lt, len, rfl, e, sub⟩ := orbit_eq_append ((List.take_append_drop k _).symm.trans
    (by rw [List.drop_eq_getElem_cons k.2]))
  let i : Fin (B' ++ b :: B'').length := ⟨B'.length, by simp⟩
  have hi : fam (B' ++ b :: B'') i = toSpace b := by simp [fam, i]
  have mem := (isGramSchmidt_innerₗ (fam (B' ++ b :: B'')) i).sub_mem
  refine ⟨i, j, lt, (List.length_take_of_le k.2.le).symm.trans len, by simpa [i] using e,
    (norm_gramSchmidtVector_le_sub
    (y := lin (matR X ^ j) (toSpace b - gramSchmidt ℝ (fam (B' ++ b :: B'')) i)) ?_).trans_eq ?_⟩
  · rw [image_Iio, hi, List.take_left' rfl] at mem
    rw [image_Iio]
    refine (map_span_le _ _ _).2 ?_ ⟨_, mem, rfl⟩
    rw [range_fam, range_fam]
    rintro _ ⟨u, hu, rfl⟩
    exact subset_span ⟨_, sub (mem_orbit.2 ⟨u, hu, j, lt, rfl⟩), by rw [vecR_mulVec, matR, Matrix.map_pow]⟩
  · rw [fam, Fin.getElem_fin, e, vecR_mulVec, matR, Matrix.map_pow, ← map_sub, sub_sub_cancel, hX.norm_act_pow]

private theorem gsMax_orbit_le (hX : IsRoot N X) :
    maxGramSchmidtNorm (fam (orbit N X B)) ≤ maxGramSchmidtNorm (fam B) := by
  refine maxGramSchmidtNorm_le (maxGramSchmidtNorm_nonneg _) fun k => ?_
  obtain ⟨i, -, -, -, -, le⟩ := norm_gs_orbit_le hX k
  exact le.trans (norm_gramSchmidtVector_le_maxGramSchmidtNorm ..)

private theorem map_spanL_orbit_le (hX : IsRoot N X) :
    (spanL (orbit N X B)).map (lin (matR X)) ≤ spanL (orbit N X B) := by
  rw [map_span_le, range_fam]
  rintro _ ⟨_, hu, rfl⟩
  obtain ⟨b, hb, j, lt, rfl⟩ := mem_orbit.1 hu
  rw [← vecR_mulVec, mulVec_mulVec, ← pow_succ', ← mem_spanQ]
  rcases (Nat.succ_le_of_lt lt).eq_or_lt with e | lt
  · rw [show j + 1 = N from e, hX.pow, neg_mulVec, ← pow_zero X]
    exact neg_mem (subset_span (mem_orbit.2 ⟨b, hb, 0, hX.pos, rfl⟩))
  · exact subset_span (mem_orbit.2 ⟨b, hb, _, lt, rfl⟩)

/-- The data from which the new basis of `M⁻ ∩ S` is constructed. -/
theorem pickBasis_orbit_spec (h : Indep B) (hm : IsMod X (latL B)) {C : List (QVec n)} (sub : C ⊆ B) :
    let G := pickBasis (orbit N X C)
    Indep (meetBasis B G) ∧ latL (meetBasis B G) = latL B ⊓ (spanL (orbit N X C)).restrictScalars ℤ ∧
      G.length = (meetBasis B G).length ∧ ∀ u ∈ G, u ∈ listSpan ℤ (meetBasis B G) := by
  intro G
  obtain ⟨iU, sU, eU⟩ := pickBasis_spec (orbit N X C)
  have mem : ∀ u ∈ G, toSpace u ∈ latL B ⊓ (spanL G).restrictScalars ℤ := fun u hu => by
    refine ⟨?_, spanL_le.1 le_rfl u hu⟩
    obtain ⟨b, hb, j, -, rfl⟩ := mem_orbit.1 (sU.subset hu)
    rw [vecR_mulVec, matR, Matrix.map_pow]
    exact hm.pow_mem j (fam_mem_latL (sub hb))
  have span : linearSpan (latL B ⊓ (spanL G).restrictScalars ℤ) = spanL G :=
    le_antisymm (span_le.2 fun _ h => h.2) (spanL_le.2 fun u hu => subset_span (mem u hu))
  have rank : G.length = latticeRank (latL B ⊓ (spanL G).restrictScalars ℤ) := by
    rw [(h.isLat.mono inf_le_left).rk_eq_finrank_linearSpan, span, finrank_span_eq_card iU, Fintype.card_fin]
  obtain ⟨indep, -, take⟩ := adapted_spec h G
  have indep' : Indep (meetBasis B G) := (indep.take _).1
  have meet : latL (meetBasis B G) = latL B ⊓ (spanL G).restrictScalars ℤ := by rw [meetBasis, rank, take]
  exact ⟨indep', eU ▸ meet, by rw [rank, ← meet, indep'.rk_latL], fun u hu => mem_spanZ.2 (meet.ge (mem u hu))⟩

/-- The new basis: a reduced basis of `M⁻ ∩ S`, where `S` is the invariant space that `C` generates. -/
private theorem newBasis_spec (hX : IsRoot N X) (h : Indep B) (c : IsMod X (latL B)) {C : List (QVec n)} (sub : C ⊆ B)
    (shorter : C.length < B.length ∧ C ≠ []) : ∃ C', (fixO N X B C).Out ⊤ C' ∧ Indep C' ∧ IsSiegelReduced (fam C') ∧
      latL C' = latL B ⊓ (spanL (orbit N X C)).restrictScalars ℤ ∧ maxGramSchmidtNorm (fam C') ≤
        maxGramSchmidtNorm (fam C) := by
  obtain ⟨indep, meet, len, mem⟩ := pickBasis_orbit_spec (N := N) h c sub
  obtain ⟨indep', same, -, -, gs_le, -⟩ := indep.basisFrom (pickBasis_spec _).1 len mem
  refine ⟨_, by simpa [fixO, shorter] using indep'.out_lllList, indep'.indep_lll, indep'.isRed_lll,
    by rw [indep'.latL_lll, same, meet], ?_⟩
  grw [indep'.gsMax_lll_le, gs_le, gsMax_pickBasis, gsMax_orbit_le hX]

/-- Step 1 of Algorithm 10.6. -/
private theorem afterStep_fixO (hX : IsRoot N X) {t : ℚ} (ht : 0 < t) (h : Indep B) (red : IsSiegelReduced (fam B))
    (c : IsMod X (latL B)) : ∃ C, (fixO N X B (strip t B)).Out ⊤ C ∧ AfterStep (AdmissibleO X) (IsMod X) B t C := by
  obtain ⟨indep, sat, -, red'⟩ := h.prefix (strip_prefix t B)
  have bound : maxGramSchmidtNorm (fam (strip t B)) ≤ √2 ^ (n - 1) * t := gsMax_strip_le ht.le h red
  by_cases hc : (strip t B).length < B.length ∧ strip t B ≠ []
  · obtain ⟨C, out, indep', red', meet, gs_le⟩ := newBasis_spec hX h c (strip_prefix t B).subset hc
    have isMod : IsMod X (latL C) := by
      refine hX.isMod_of_le indep'.isLat ?_
      rw [meet]
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨c.le ⟨y, hy.1, rfl⟩, map_spanL_orbit_le hX ⟨y, hy.2, rfl⟩⟩
    have contains : latL (strip t B) ≤ latL C := by
      rw [meet]
      refine le_inf sat.le (latL_le.2 fun u hu => ?_)
      exact mem_spanQ.1 (subset_span (mem_orbit.2 ⟨u, hu, 0, hX.pos, by simp⟩))
    exact ⟨C, out, indep', meet ▸ isSaturated_inf .., contains, gs_le, red', isMod,
      fun ne => ⟨⟨ne, indep', red', gs_le.trans bound⟩, isMod⟩⟩
  · have isMod : IsMod X (latL (strip t B)) := by
      by_cases e : strip t B = []
      · rw [e, IsMod]; simp [linearImage, latL, spannedLattice]
      · rwa [(strip_prefix t B).eq_of_length_le (not_lt.1 fun lt => hc ⟨lt, e⟩)]
    exact ⟨_, by simp [fixO, hc], indep, sat, le_rfl, le_rfl, red' red, isMod,
      fun ne => ⟨⟨ne, indep, red' red, bound⟩, isMod⟩⟩

variable [Ties]

theorem steps_dilO (hn : 2 ≤ n) (hX : IsRoot N X) : Steps (dilO N X) (fixO N X) (AdmissibleO X) (IsMod X) where
  two_le := hn
  norm a ha := matR_dilO a ▸ (dilO_spec hX (vecR_ne_zero ha)).2.1
  cls_img a ha M h := by
    obtain ⟨commute, -⟩ := dilO_spec hX (vecR_ne_zero ha)
    have swap : matR (X * dilO N X a) = matR (dilO N X a * X) := by
      simpa only [Matrix.map_mul, matR_dilO] using commute.eq.symm
    exact (img_act_mul ..).symm.trans (swap ▸ (img_act_mul ..).trans (congrArg _ h))
  good ε s hε hε' hs a ha M h c mem near := by
    obtain ⟨ne, proj, inner⟩ := rounded_spec hn (vecR_ne_zero ha) (isRounded_rounded _) mem near
    have pos : 0 < ‖toSpace (rounded a)‖ := norm_pos_iff.2 (vecR_ne_zero ne)
    obtain ⟨-, -, det, norm⟩ := dilO_spec hX (vecR_ne_zero ne)
    rw [matR_dilO]
    refine ⟨le_trans ?_ (det M h c), fun y hy => (norm _ _ (c.smoothTerm hX h hε hε' hs).isInv inner y hy).trans ?_⟩
    · gcongr
      calc (1.97 : ℝ) ≤ 1 + (79 / 80) ^ 2 := by norm_num
        _ ≤ 1 + (‖(linearSpan M).starProjection (toSpace (rounded a))‖ / ‖toSpace (rounded a)‖) ^ 2 := by
            grw [(le_div_iff₀ pos).2 proj]
        _ = _ := by rw [div_pow]
    · have constant : 3 * 0.15 ^ 2 ≤ (0.07 : ℝ) := by norm_num
      rw [div_pow, ← mul_div_assoc]
      gcongr
  step _ _ ht h red c :=
    have ⟨_, out, after⟩ := afterStep_fixO hX ht h red c
    (show _ = (fixO N X).app .. from out.val_eq.symm) ▸ ⟨after, out⟩
  bounded _ _ h := ⟨h.toBounded, h.isMod⟩

theorem variant_dilO (hn : 2 ≤ n) (hX : IsRoot N X) : Variant (dilO N X) (fixO N X) (AdmissibleO X) (IsMod X) where
  toSteps := steps_dilO hn hX
  few _ _ _ _ hε hε' h c hd _ r :=
    have ⟨len, count⟩ := (steps_dilO hn hX).count hd h c hε hε' r
    (steps_dilO hn hX).few_of_count hd h c hε hε' r (by norm_num) (by norm_num) len count

/-- P02 Proposition 10.7, Theorem 4.5 for module lattices. -/
theorem cutO_spec (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1) (hX : IsRoot N X) (h : Indep B) (hm : IsMod X (latL B))
    (hd : 0 < d) : CutSpec ε (dilO N X) (fixO N X) (AdmissibleO X) B d := (variant_dilO hn hX).cut_spec hε hε' h hm hd

/-! ## Corollary 4.6 -/

section
variable {D : QVec n → QMat n} {fix : Change n} {ok : List (QVec n) → ℚ → Prop}
  (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1) (h : Indep B)
include h

include hn in
private theorem calls_cutAll (cuts : ∀ d > 0, CutSpec ε D fix ok B d) :
    SubCalls ok (9 * n ^ 4) (mapA (scaleList B) (cutWith D fix B)) := by
  have cost := wp_mapA (l := scaleList B) fun d hd => (cuts d (pos_of_mem_scaleList h hd)).calls
  refine ⟨cost.trans ?_, .mapA fun d hd => (cuts d (pos_of_mem_scaleList h hd)).ends, .mapA fun d hd => ?_⟩
  · have scales := length_scaleList_le B
    have dim : B.length ≤ n := h.length_le
    simp only [add_zero, ← Nat.cast_mul, Nat.cast_le]
    calc _ ≤ n * (2 * n + 1) * (3 * n ^ 2 + 1) := by gcongr; exact scales.trans (by gcongr)
      _ ≤ 9 * n ^ 4 := by logs [2 * n + 1 ≤ 2.5 * (n : ℝ), 3 * n ^ 2 + 1 ≤ 3.25 * (n : ℝ) ^ 2]
  · have pos := pos_of_mem_scaleList h hd
    exact (cuts d pos).asks.mono fun q h => ⟨h.1, h.2 ▸ by positivity⟩

include hε hε' in
/-- With correct answers, the lists span each term `L_(s)` by vectors of norm at most `4 γ₀ s`. -/
private theorem sure_cutAll (cuts : ∀ d > 0, CutSpec ε D fix ok B d) (red : IsSiegelReduced (fam B)) (γ₀ : ℝ) :
    (mapA (scaleList B) (cutWith D fix B)).Sure (correctAns ε γ₀) fun o =>
    ∀ s > 0, ∀ x ∈ smoothTerm ε (latL B) s,
      x ∈ span ℝ (toSpace '' {u | u ∈ o.flatMap CutOut.list ∧ toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤
        4 * γ₀ * s}) := by
  refine (Sure.mapA fun d hd => (cuts d (pos_of_mem_scaleList h hd)).out γ₀).mono ?_
  intro o ho s hs x hx
  obtain rfl | x0 := eq_or_ne x 0
  · exact zero_mem _
  obtain ⟨j, hj, mem, le⟩ := exists_scale_mem hε hε' h.isLat h.isBasis red hs hx x0
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((mem_scaleList h).2 ⟨j, rfl, hj⟩)
  obtain ⟨A, B', T, eo, -, sat, kept, short, span⟩ := ho.get hi (ho.length_eq ▸ hi)
  simp only [List.get_eq_getElem, e, Rat.cast_zpow, Rat.cast_ofNat] at eo kept short
  refine spanL_le.2 (fun u hu => ?_) (span.ge ((sp_latL B').le (subset_span (kept mem))))
  refine subset_span ⟨u, ⟨List.mem_flatMap.2 ⟨some (A, B', T), eo ▸ List.getElem_mem _, hu⟩, sat.le (short u hu).1,
    (short u hu).2.trans ?_⟩, rfl⟩
  have pos : 0 < integerSmoothing ε * 2 ^ j := by have := etaZ_pos hε; positivity
  have γ0 : 0 ≤ 2 * γ₀ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (short u hu).2) pos
  exact (mul_le_mul_of_nonneg_left le γ0).trans_eq (by ring)

include hn hε hε' in
/-- Proof of Corollary 4.6, from Theorem 4.5 for the reduced basis. -/
theorem scales_of_cuts (cuts : ∀ d > 0, CutSpec ε D fix ok (lll B) d) :
    ScalesSpec ε ok B (scalesWith (cutWith D fix) B) := by
  classical
  have same : latL (lll B) = latL B := h.latL_lll
  have runs := calls_cutAll hn h.indep_lll cuts
  have calls : SubCalls ok (9 * n ^ 4) (scalesWith (cutWith D fix) B) := .compute_bind h.out_lllList
    (.step_bind (runs.bind fun _ => .step_bind (.compute (out_greedyText.2 rfl))))
  have select {ans : AllowedAnswers (subSig n)} {S : List (QVec n)} {P} (h : P (greedy S)) :
      (compute (greedyText S)).Sure ans P := .compute fun _ o => out_greedyText.1 o ▸ h
  have mem_filter {S : List (QVec n)} {u} : u ∈ S.filter (· ∈ listSpan ℤ (lll B)) ↔ u ∈ S ∧ toSpace u ∈ latL B := by
    simp [mem_spanZ, same]
  have mem (S : List (QVec n)) : ∀ u ∈ lll B ++ S.filter (· ∈ listSpan ℤ (lll B)), toSpace u ∈ latL B :=
    List.forall_mem_append.2 ⟨fun _ hu => same.le (fam_mem_latL hu), fun u hu => (mem_filter.1 hu).2⟩
  have spans (S : List (QVec n)) : spanL (lll B ++ S.filter (· ∈ listSpan ℤ (lll B))) = linearSpan (latL B) := by
    refine le_antisymm (spanL_le.2 fun u hu => subset_span (mem S u hu)) ?_
    rw [← same, sp_latL]
    exact spanL_le.2 fun u hu => spanL_le.1 le_rfl u (List.mem_append_left _ hu)
  have right γ₀ : (scalesWith (cutWith D fix) B).Sure (correctAns ε γ₀) fun v =>
      ApproxSmooth ε (latL B) (4 * γ₀) (fam v) := by
    refine .compute_bind sure_lllList (.step_bind
      ((sure_cutAll hε hε' h.indep_lll cuts h.isRed_lll γ₀).bind fun o ho => .step_bind (select ?_)))
    rw [greedy_eq]
    refine approxSmooth_greedyOn h.isLat (mem _) (spans _) fun s hs x hx => ?_
    rw [spanLe_get]
    refine span_mono (Set.image_mono ?_) (ho s hs x (same ▸ hx))
    rintro u ⟨listed, inL, short⟩
    exact ⟨List.mem_append_right _ (mem_filter.2 ⟨listed, same.le inL⟩), short⟩
  refine ⟨calls, .compute_bind sure_lllList (.step_bind (.bind (P := ⊤) (fun _ _ => trivial) fun o _ =>
    .step_bind (select (isFull_greedy h.isLat (mem _) (spans _))))), right, fun γ₀ e L hL => ?_⟩
  grw [prob_le_of_sure (right γ₀) (fun q o => hL q (calls.asks q o).1 (calls.asks q o).2) calls.calls]
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
  simp

include hε hε' in
/-- P02 Corollary 4.6, Proposition 10.7, for a variant of the algorithm. -/
theorem Variant.scales_spec {cls : Submodule ℤ (Vec (Fin n)) → Prop} (V : Variant D fix ok cls) (c : cls (latL B)) :
    ScalesSpec ε ok B (scalesWith (cutWith D fix) B) :=
  scales_of_cuts V.two_le hε hε' h fun _ => V.cut_spec hε hε' h.indep_lll (h.latL_lll ▸ c)

end

/-- P02 Corollary 4.6 (a), (b) (fields of `ScalesSpec`); P03 Corollary 4.15 (a), (b). -/
theorem scales_spec (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1) (h : Indep B) : ScalesSpec ε Admissible B (scales B) :=
  (variant_dil hn).scales_spec hε hε' h trivial

/-- P02 Proposition 10.7, Corollary 4.6 for module lattices. -/
theorem scalesO_spec (hn : 2 ≤ n) (hε : 0 < ε) (hε' : ε < 1) (hX : IsRoot N X) (h : Indep B) (hm : IsMod X (latL B)) :
    ScalesSpec ε (AdmissibleO X) B (scalesO N X B) :=
  (variant_dilO hn hX).scales_spec hε hε' h hm

end QL.P02
