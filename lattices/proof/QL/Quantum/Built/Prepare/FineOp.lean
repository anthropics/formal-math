/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Fine
public import QL.Quantum.Built.Prepare.KleinOp
import QL.Quantum.Stages.Rules.Forms
import QL.Data.Ring.Sum
import QL.Num.Logs.Basic
import QL.Num.ZMod.Basic

/-! # P01 Lemma 34.2: what the circuit prepares, and that it is constructed in polynomial time -/

public section

namespace QL

open Crypto Quantum Matrix Ket Real Fine ByBits
open Klein (width prepare Ready)
open scoped Kronecker

section
variable {m K w : ℕ} {aSq ε sSq : ℚ} {G : Matrix (Fin m) (Fin m) ℚ}

/-- The amplitude of the value `b` of the flag qubit. -/
private noncomputable def Fine.flagAmp (aSq ε : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ)
    (i : Fin m) (c' : ℚ) (b : ZMod 2) : ℝ :=
  if b = 0 then √(ratio aSq ε G sSq i c') else √(1 - ratio aSq ε G sSq i c')

/-- The amplitude of `zᵢ` and of the value `b` of its flag qubit. -/
private noncomputable def Fine.factor (aSq ε : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ)
    (z : Fin m → ℤ) (i : Fin m) (b : ZMod 2) : ℝ :=
  kleinFactor (Fine.weight m aSq ε) (half m aSq ε) G sSq aSq z i * flagAmp aSq ε G sSq i (offset aSq G sSq z i) b

private theorem Fine.factor_congr {z z' : Fin m → ℤ} {i : Fin m} (h : ∀ j, i ≤ j → z j = z' j) :
    factor aSq ε G sSq z i = factor aSq ε G sSq z' i := funext fun _ => by
  rw [factor, kleinFactor_congr h, offset, h i le_rfl, kleinCenter_congr G fun j hj => h j hj.le, factor, offset]

/-- `𝖠` has `m (⌈log (2 n₀)⌉ + 1)` rotations; their errors add up. -/
theorem Fine.good_base {η : ℝ} (le : 16 / 2 ^ acc m aSq ε ≤ η) :
    (base (K := K) (w := w) aSq ε G sSq).Good ((m * (depth m aSq ε + 1) : ℕ) * η) := by
  have flag (i) : (flag (K := K) (w := w) aSq ε G sSq i).Good (16 / 2 ^ acc m aSq ε) :=
    .ctl (by positivity) fun _ => (good_rotTo ..).conj _
  have round (i) : (round (K := K) (w := w) aSq ε G sSq i).Good ((depth m aSq ε + 1) * (16 / 2 ^ acc m aSq ε)) :=
    ((Apx.Good.exact ((Klein.isUnitary_place _).kronecker .one)).mul
      ((flag i).mul (Klein.good_prepare _).left)).mono (le_of_eq (by ring))
  refine (Apx.Good.prod fun l => round l.rev).mono ?_
  push_cast
  rw [mul_assoc]
  gcongr

/-- `g`, the unit vector in the direction of `Π 𝖠 |0⟩`. -/
private noncomputable def Fine.direction (aSq ε : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ) (z : Fin m → ℤ) : ℂ :=
  (√(mass aSq ε G sSq z / ∑' z, (mass aSq ε G sSq z : ℝ)) : ℝ)

/-- Appendix E, Step 4: `2^(-3/2) + 2^(-2) + 2^(-3) < 1`. -/
theorem Fine.sum_lt_one : (2 : ℝ) ^ (-3 / 2 : ℝ) + 2 ^ (-2 : ℝ) + 2 ^ (-3 : ℝ) < 1 := by interval

variable (h : KleinData aSq ε G sSq)
include h

private theorem Fine.flag_mulVec (i : Fin m) {ψ : Regs m aSq ε K w → ℂ} (hψ : ∀ x, ψ x ≠ 0 → x.2 i = 0) :
    (flag aSq ε G sSq i).ideal *ᵥ ψ = fun x => ψ (x.1, Function.update x.2 i 0) *
      flagAmp aSq ε G sSq i (Klein.center aSq G sSq i x.1.1 (Bits.val x.1.2.1)) (x.2 i) := by
  funext ⟨x, f⟩
  simp only [flag, Apx.ctl, Apx.conj, rotTo, Apx.aim, ctl_mulVec]
  rw [ctl_split_mulVec _ fun f hf => hψ (x, f) hf]
  obtain ⟨h₀, h₁⟩ := ratio_mem h i (Klein.center aSq G sSq i x.1 (Bits.val x.2.1))
  generalize Klein.center aSq G sSq i x.1 _ = c at *
  have compl : (0 : ℝ) ≤ 1 - ratio aSq ε G sSq i c := sub_nonneg.2 (mod_cast h₁)
  have sin : sin (angleOf (1 - ratio aSq ε G sSq i c)) = √(1 - ratio aSq ε G sSq i c) := by
    rw [angleOf, sin_arcsin (neg_one_lt_zero.le.trans (sqrt_nonneg _)) (sqrt_le_one.2 (mod_cast sub_le_self _ h₀.le))]
    simp
  have cos : cos (angleOf (1 - ratio aSq ε G sSq i c)) = √(ratio aSq ε G sSq i c) := by
    simp [angleOf, cos_arcsin, sq_sqrt compl]
  obtain e | e := ZMod.two_cases (f i) <;> simp [rotBy, sin, cos, rot, flagAmp, e]

private theorem Fine.ready (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) :
    Ready K w (depth m aSq ε) (half m aSq ε) (Fine.weight m aSq ε) aSq G sSq :=
  ⟨hK, hw, Nat.le_pow_clog one_lt_two _, Nat.succ_pos _, fun i c _ => weights_pos h i c⟩

/-- Appendix E, Step 4: each rotation and each phase shift has an error of at most `ε / (8 n₁)`, which includes the
error in the angle and the error caused by the replacement of `1/6` (`good_rotTo`, `good_shiftSixth`). -/
theorem Fine.error_le : (16 : ℝ) / 2 ^ acc m aSq ε ≤ ε / (8 * gates m aSq ε) := by
  have : 128 * 3 ^ levels ε * (m * (depth m aSq ε + 1) + 1) / ε ≤ 2 ^ acc m aSq ε := le_two_pow_ceilLog _
  replace this : (128 * 3 ^ levels ε * (m * (depth m aSq ε + 1) + 1) : ℝ) ≤ 2 ^ acc m aSq ε * ε := by
    rw [div_le_iff₀ h.ε_pos] at this; exact_mod_cast this
  rw [div_le_div_iff₀ (by positivity) (by rw [gates]; positivity), gates, Nat.cast_add, Nat.cast_pred (by positivity)]
  push_cast
  linarith

/-- Appendix E, Step 4: the `n₁` errors add up to `2^(-3) ε`. -/
theorem Fine.good_amplified : (amplified (K := K) (w := w) aSq ε G sSq).Good (ε / 8) := by
  have le := error_le h
  refine (good_fixedPoint le (good_base le) _).mono ?_
  rw [← gates, ← div_div]
  exact mul_div_le _ _ (by positivity)

/-- The factors `v̄ᵢ` cancel. -/
private theorem Fine.sqrt_mass (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) (z : Fin m → ℤ) :
    √(mass aSq ε G sSq z) = ∏ i, factor aSq ε G sSq z i 0 := by
  have R := ready h hK hw
  have bound_pos (i) : 0 < bound m ε (width aSq G sSq i) :=
    (div_pos_iff_of_pos_left (R.sum_pos i 0)).1 (ratio_mem h i 0).1
  have cancel {v s V : ℚ} (k : ℕ) (hv : 0 ≤ v) (hs : 0 < s) :
      √(v / (2 ^ k * V) : ℚ) = √(v / s : ℚ) / √2 ^ k * √(s / V : ℚ) := by
    rw [div_mul_eq_mul_div, ← sqrt_mul (mod_cast div_nonneg hv hs.le), ← Rat.cast_mul, div_mul_div_cancel₀ hs.ne',
      ← div_div, div_right_comm, Rat.cast_div _ (2 ^ k), sqrt_div' _ (by positivity)]
    simp [(sqrt_eq_iff_mul_self_eq (x := 2 ^ k) (y := √2 ^ k) (by positivity) (by positivity)).2 (by simp [← mul_pow])]
  rw [mass, Rat.cast_prod, sqrt_prod _ fun i _ => ?_]
  · refine Finset.prod_congr rfl fun i _ => ?_
    by_cases inside : 0 ≤ position aSq ε G sSq z i
    · rw [ite_eq_left inside]
      exact (cancel _ (R.nonneg ..) (R.sum_pos ..)).trans
        (congrArg₂ (· * ·) (ite_eq_left inside).symm (ite_eq_left rfl).symm)
    · rw [ite_eq_right inside, Rat.cast_zero, sqrt_zero]
      exact (mul_eq_zero_of_left (ite_eq_right inside) _).symm
  · split
    · exact Rat.cast_nonneg.2 (div_nonneg (R.nonneg ..) (mul_pos (by positivity) (bound_pos i)).le)
    · simp

/-- The basis state with the coordinates and the flags `x`. -/
private def Fine.pairs (x : Fin m → ZMod (2 ^ w) × ZMod 2) : Regs m aSq ε K w :=
  ((fun j => (x j).1, 0), fun j => (x j).2)

omit h in
private theorem Fine.pairs_mulVec (φ : (Fin m → ZMod (2 ^ w) × ZMod 2) → ℂ) (x : Regs m aSq ε K w) :
    (funMatrix pairs *ᵥ φ) x = tensorOfTwo (fun z => φ fun j => (z j, x.2 j)) (ket 0) x.1 := by
  obtain ⟨⟨z, y⟩, f⟩ := x
  obtain rfl | ne := eq_or_ne y 0
  · have inj : (pairs (m := m) (K := K) (w := w) (aSq := aSq) (ε := ε)).Injective := fun x x' e =>
      funext fun j => Prod.ext (congrFun (congrArg (·.1.1) e) j) (congrFun (congrArg (·.2) e) j)
    exact (funMatrix_mulVec_apply inj φ fun j => (z j, f j)).trans (by simp [tensorOfTwo_apply])
  · rw [funMatrix_mulVec_of_ne fun _ e => ne (congrArg (·.1.2) e), tensorOfTwo_apply, ket, Pi.single_eq_of_ne ne,
      mul_zero]

private theorem Fine.round_mulVec (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) (i : Fin m)
    {φ : (Fin m → ZMod (2 ^ w) × ZMod 2) → ℂ} (hφ : ∀ x, φ x ≠ 0 → x i = 0 ∧
      ∀ j, i < j → factor aSq ε G sSq (fun j => (x j).1.valMinAbs) j (x j).2 ≠ 0) :
    (Fine.round (K := K) aSq ε G sSq i).ideal *ᵥ funMatrix pairs *ᵥ φ = funMatrix pairs *ᵥ fun x =>
      φ (Function.update x i 0) * factor aSq ε G sSq (fun j => (x j).1.valMinAbs) i (x i).2 := by
  have fresh (f : Bits m) (hf : f i ≠ 0) :
      (fun y => (funMatrix (pairs (K := K) (aSq := aSq) (ε := ε)) *ᵥ φ) (y, f)) = 0 :=
    funext fun y => by
      rw [pairs_mulVec, tensorOfTwo_apply, by_contra fun ne => hf (congrArg (·.2) (hφ _ ne).1), zero_mul, Pi.zero_apply]
  funext ⟨x, f⟩
  simp only [Fine.round, Apx.mul, Apx.exact, Apx.ideal_left, ← mulVec_mulVec]
  rw [kronecker_one_mulVec_apply,
    flag_mulVec h i fun y hy =>
      by_contra fun e => hy (by rw [kronecker_one_mulVec_apply, fresh _ e, mulVec_zero, Pi.zero_apply])]
  simp only [kronecker_one_mulVec_apply, pairs_mulVec]
  refine (congrFun ((ready h hK hw).place_mulVec i (φ := fun z => φ fun j => (z j, Function.update f i 0 j))
    (fun z hz => ⟨congrArg (·.1) (hφ _ hz).1, fun j hj => left_ne_zero_of_mul ((hφ _ hz).2 j hj)⟩)
    fun c => flagAmp aSq ε G sSq i c (f i)) x).trans ?_
  simp only [tensorOfTwo_apply, factor, Complex.ofReal_mul]
  congr 3
  funext j
  by_cases e : j = i <;> simp [e, Prod.ext_iff]

/-- Step 2: `Π 𝖠 |0⟩ = ∑ W(z)^(1/2) |z⟩ |0⟩`. -/
theorem Fine.base_mulVec (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) (z : Fin m → ZMod (2 ^ w))
    (x : Bits K × Bits (depth m aSq ε)) : ((base aSq ε G sSq).ideal *ᵥ ket 0) ((z, x), 0) =
      if x = 0 then (√(mass aSq ε G sSq fun j => (z j).valMinAbs) : ℝ) else 0 := by
  have := prodRev_mulVec_ket Fin.revPerm pairs (V := fun i => (Fine.round (K := K) (w := w) aSq ε G sSq i).ideal)
    (a := fun x i => factor aSq ε G sSq (fun j => (x j).1.valMinAbs) i (x i).2)
    (fun x i j hj => by
      have lt := Fin.rev_lt_rev.1 hj
      rw [Function.update_of_ne lt.ne', factor_congr fun l hl => by rw [Function.update_of_ne (lt.trans_le hl).ne']])
    fun i φ hφ => round_mulVec h hK hw i fun x hx => ⟨(hφ x hx).1, fun j hj =>
      Complex.ofReal_ne_zero.1 ((hφ x hx).2 j (Fin.rev_lt_rev.2 hj))⟩
  refine (congrFun this _).trans ?_
  by_cases e : x = 0 <;> simp [pairs_mulVec, tensorOfTwo_apply, sqrt_mass h hK hw, e]

theorem KleinData.isUnitary_fineOp : IsUnitary (fineOp aSq ε K w G sSq) :=
  IsUnitary.submatrix (B := (Fin m → ZMod (2 ^ w)) × FineAnc m aSq ε K) (good_amplified h).op
    ((Equiv.prodAssoc ..).symm.trans ((Equiv.prodAssoc ..).symm.prodCongr (.refl _)))

/-- Appendix E, Step 3: as `3^t ≥ log (2^4/ε²)`, the distance is at most `(2 ε² / 2^4)^(1/2) = 2^(-3/2) ε`. -/
private theorem Fine.sqrt_levels_le : √(2 * 2⁻¹ ^ 3 ^ levels ε) ≤ 2 ^ (-3 / 2 : ℝ) * ε := by
  have ε_pos : (0 : ℝ) < ε := mod_cast h.ε_pos
  have miss_le : (2⁻¹ : ℝ) ^ 3 ^ levels ε ≤ ε ^ 2 / 2 ^ 4 := by
    logs [show logb 2 (2 ^ 4 / ε ^ 2) ≤ 3 ^ levels ε from (levels_isLeast h).1]
  calc √(2 * 2⁻¹ ^ 3 ^ levels ε) ≤ √(2 * (ε ^ 2 / 2 ^ 4)) := by gcongr
    _ ≤ _ := by logs

private theorem Fine.mass_eq_zero (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) {z : Fin m → ℤ}
    (hz : z ∉ Set.range (Regev.Words.val (w := w))) : mass aSq ε G sSq z = 0 := by_contra fun ne =>
  hz ⟨fun j => z j, funext (valMinAbs_of_mem h hK hw ((mass_ne_zero_iff h).1 ne))⟩

/-- Step 2: `p = ‖Π 𝖠 |0⟩‖²` is the sum of the `W(z)`. -/
private theorem Fine.weight_base (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) :
    Ket.weight ((base (K := K) (w := w) aSq ε G sSq).ideal *ᵥ ket 0) {a | a.2 = 0} =
      ∑' z, (mass aSq ε G sSq z : ℝ) := by
  have nonneg (z) : (0 : ℝ) ≤ mass aSq ε G sSq z := Rat.cast_nonneg.2 (mass_nonneg h z)
  have amplitude := base_mulVec h hK hw
  generalize (base (K := K) (w := w) aSq ε G sSq).ideal *ᵥ ket 0 = ψ at amplitude ⊢
  rw [← (Regev.Words.val_injective (w := w)).tsum_eq fun z hz =>
    by_contra fun e => hz (by simp [mass_eq_zero h hK hw e]), tsum_fintype, weight_snd]
  unfold Regev.Words.val
  simp [nsq, Fintype.sum_prod_type (α₁ := Fin m → _), amplitude, nonneg]

/-- Step 3: with exact gates, `𝖠_t |0⟩` is within `2^(-3/2) ε` of `c g`, for some `c` with `|c| = 1`. -/
private theorem Fine.exists_ideal_near (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) : ∃ c : ℂ, ‖c‖ = 1 ∧
    knorm (((amplified (K := K) aSq ε G sSq).conj (Equiv.prodAssoc ..).symm).ideal *ᵥ ket 0 -
      funMatrix (·, 0) *ᵥ ((c • direction aSq ε G sSq) ∘ Regev.Words.val (w := w))) ≤ 2 ^ (-3 / 2 : ℝ) * ε := by
  have nonneg (z) : (0 : ℝ) ≤ mass aSq ε G sSq z := Rat.cast_nonneg.2 (mass_nonneg h z)
  have amplitude := base_mulVec h hK hw
  have weight := weight_base h hK hw
  have amplification := exists_knorm_fixedOp_sub_le (P := (·.2 = 0))
    (good_base (K := K) (w := w) (aSq := aSq) (ε := ε) (G := G) (sSq := sSq) le_rfl).ideal (t := levels ε)
  change _ → ∃ c, _ ∧ knorm ((amplified aSq ε G sSq).ideal *ᵥ _ - _) ≤ _ at amplification
  generalize (base (K := K) (w := w) aSq ε G sSq).ideal *ᵥ ket 0 = ψ at amplitude weight amplification
  obtain ⟨c, hc, near⟩ := amplification ((half_le_tsum_mass h).trans_eq weight.symm)
  refine ⟨c, hc, le_of_eq_of_le ?_ (near.trans (sqrt_levels_le h))⟩
  rw [← knorm_comp_equiv (Equiv.prodAssoc ..).symm (_ - _), ← tensorOfTwo_ket]
  refine congrArg knorm (funext fun ⟨z, x, f⟩ => ?_)
  rw [Function.comp_apply, Pi.sub_apply, Pi.sub_apply, mulVec_single_one, mulVec_single_one]
  congr 1
  unfold Regev.Words.val
  by_cases f = 0 <;> by_cases x = 0 <;> simp [tensorOfTwo_apply, direction, Pi.single_apply, Prod.mk_eq_zero, *]

/-- Step 2: `‖g - g^*‖ ≤ ε / 4`. -/
private theorem Fine.sqrt_tsum_direction_sub_le {c : ℂ} (hc : ‖c‖ = 1) : √(∑' z, ‖(c • direction aSq ε G sSq) z -
    (c • squareRootState (formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0)) z‖ ^ 2) ≤ ε / 4 := by
  have ε_pos : (0 : ℝ) < ε := mod_cast h.ε_pos
  simp only [direction, squareRootState, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, hc, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs, sq_abs]
  exact sqrt_le_iff.2 ⟨by positivity, (tsum_sq_sub_le h).trans_eq (by ring)⟩

/-- Appendix E, Step 4: the sum of the errors is at most `(2^(-3/2) + 2^(-2) + 2^(-3)) ε`. -/
theorem Fine.gap_le_sum (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) : ∃ c : ℂ, ‖c‖ = 1 ∧
    gap (·, 0) (fun z j => (z j).valMinAbs) (fineOp aSq ε K w G sSq *ᵥ ket 0)
      (c • squareRootState (formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0)) ≤
        (2 ^ (-3 / 2 : ℝ) + 2 ^ (-2 : ℝ) + 2 ^ (-3 : ℝ)) * ε := by
  obtain ⟨c, hc, amplified_near⟩ := exists_ideal_near h hK hw
  have gates_near := ((good_amplified (K := K) (w := w) h).conj (Equiv.prodAssoc ..).symm).knorm_inside_sub_le 1
    ((c • direction aSq ε G sSq) ∘ Regev.Words.val (w := w))
  have through_direction := gap_le_of_support (ψ := fineOp aSq ε K w G sSq *ᵥ ket 0) (Φ' := c • direction aSq ε G sSq)
    (Φ := c • squareRootState (formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0)) (Prod.mk_left_injective 0)
      (Regev.Words.val_injective (w := w))
    (by simpa [hc] using (hasSum_norm_root_sq _).summable) fun z hz => by simp [direction, mass_eq_zero h hK hw hz]
  refine ⟨c, hc, through_direction.trans ?_⟩
  calc _ ≤ (ε / 8 + 2 ^ (-3 / 2 : ℝ) * ε + ε / 4 : ℝ) :=
        add_le_add (gates_near.trans (add_le_add le_rfl amplified_near)) (sqrt_tsum_direction_sub_le h hc)
    _ = _ := by norm_num; ring

/-- Lemma 34.2: the distance, up to a global phase. -/
private theorem KleinData.gap_fineOp_le (hK : KleinFits aSq G sSq K) (hw : fineReg m aSq ε K ≤ w) : ∃ c : ℂ, ‖c‖ = 1 ∧
    gap (·, 0) (fun z j => (z j).valMinAbs) (fineOp aSq ε K w G sSq *ᵥ ket 0)
      (c • squareRootState (formLaw ((sSq : ℝ)⁻¹ • G.map (Rat.cast : ℚ → ℝ)) 0)) ≤ ε :=
  (gap_le_sum h hK hw).imp fun _ => .imp_right fun le =>
    le.trans (mul_le_of_le_one_left (mod_cast h.ε_pos.le) sum_lt_one.le)

end

/-! ## The staged circuit applies this operator -/

section
open Staged

variable {m K w : ℕ} (aSq ε : ℚ) (G : Matrix (Fin m) (Fin m) ℚ) (sSq : ℚ)

private theorem Fine.getD_table (i : Fin m) (c : ℚ) :
    ((table m aSq ε (width aSq G sSq i) c).1.getD · 0) = weights m aSq ε (width aSq G sSq i) c := getD_kleinWeight ..

private theorem Fine.table_div (i : Fin m) (c : ℚ) :
    (table m aSq ε (width aSq G sSq i) c).2 / bound m ε (width aSq G sSq i) = ratio aSq ε G sSq i c := by
  rw [ratio, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

private theorem Fine.steered_fill (i : Fin m) :
    (Klein.steered aSq G sSq i fun c' => (fill aSq ε i (width aSq G sSq i) c').mat).submatrix
      (fun x : Regs m aSq ε K w × Spare => (x.1.1, x.1.2, x.2)) (fun x => (x.1.1, x.1.2, x.2)) =
    (flag aSq ε G sSq i).op * ((Klein.window (half m aSq ε) (acc m aSq ε) (weight m aSq ε) aSq G sSq i).left _).op := by
  let e : Regs m aSq ε K w × Spare ≃ (_ × _) × _ × _ × _ :=
    ⟨fun x => ((x.1.1.1, x.1.1.2.1), x.1.1.2.2, x.1.2, x.2), fun y => (((y.1.1, y.1.2, y.2.1), y.2.2.1), y.2.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have controlled : (Klein.steered aSq G sSq i fun c' => (fill aSq ε i (width aSq G sSq i) c').mat).submatrix
      (fun x : Regs m aSq ε K w × Spare => (x.1.1, x.1.2, x.2)) (fun x => (x.1.1, x.1.2, x.2)) = (Ket.ctl fun x =>
        (fill aSq ε i (width aSq G sSq i) (Klein.center aSq G sSq i x.1 (Bits.val x.2))).mat).submatrix e e := rfl
  rw [controlled]
  simp only [fill, mat_through, mat_onSnd, mat_given, mat_seq, getD_table, table_div]
  rw [← Ket.ctl_mul]
  refine (submatrix_mul_equiv _ _ e e e).symm.trans (congrArg₂ _ ?_ ?_)
  · simp only [raise, mat_through, mat_onSnd, flag, Apx.ctl, Apx.conj, ← mat_rotation]
    ext
    simp [e, Ket.ctl, split, Subtype.ext_iff, Prod.ext_iff, ← ite_and, and_assoc]
  · simp only [mat_onFst, mat_qubitByQubit]
    ext
    simp [e, Klein.window, grover, halving, Apx.left, Apx.ctl, Apx.conj, Ket.ctl, weights, ← ite_and, and_comm]

private theorem Fine.mat_coordinate (i : Fin m) :
    (coordinate (K := K) (w := w) aSq ε G sSq i).mat = (Fine.round aSq ε G sSq i).op := by
  have idle (U : Matrix (Klein.Regs m K w (depth m aSq ε)) (Klein.Regs m K w (depth m aSq ε)) ℂ) :
      (U ⊗ₖ (1 : Matrix (Bits m × Spare) (Bits m × Spare) ℂ)).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) =
        U ⊗ₖ 1 ⊗ₖ 1 := by
    ext
    simp [one_apply, Prod.ext_iff, ← ite_and, and_comm]
  rw [coordinate, mat_through, Klein.mat_coordinate]
  refine (submatrix_mul_equiv _ _ _ (Equiv.prodAssoc ..) _).symm.trans ?_
  rw [← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc ..)]
  refine (congrArg₂ _ (idle _) (congrArg₂ _ (steered_fill aSq ε G sSq i) (idle _))).trans ?_
  simp only [Fine.round, prepare, Apx.mul, Apx.exact, Matrix.mul_assoc]
  congr 2
  generalize Klein.window .. = W, Klein.uniform aSq G sSq i = U
  let e := (Equiv.prodAssoc _ (Bits m) Spare).trans (((Equiv.refl (Klein.Regs m K w (depth m aSq ε))).prodCongr
    (.prodComm ..)).trans (Equiv.prodAssoc ..).symm)
  have left (X : Apx _ _ Spare) : (X.left (Bits m)).op = (X.op ⊗ₖ 1).submatrix e e := by
    ext
    simp [e, Apx.left, Apx.ctl, Apx.conj, Ket.ctl, one_apply]
  have moved : U ⊗ₖ 1 ⊗ₖ 1 = (U ⊗ₖ 1 ⊗ₖ 1).submatrix e e := by
    ext
    exact mul_right_comm ..
  rw [left, left, moved, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

private theorem Fine.mat_flagged : (flagged (K := K) (w := w) aSq ε G sSq).mat = (base aSq ε G sSq).op := by
  simp only [flagged, mat_rounds, mat_coordinate, base, Apx.prod]

theorem mat_fineSuperposition : (fineSuperposition aSq ε K w G sSq).mat = fineOp aSq ε K w G sSq := by
  rw [fineSuperposition, mat_through, mat_amplify, mat_flagged, mat_selective, mat_selective]
  rfl

end

/-! ## The circuit is uniform -/

section
variable {Γ : Ctx} {m K : Γ.ι → ℕ} {aSq ε : Γ.ι → ℚ} (hm : PolyU Γ m) (ha : Poly Γ aSq)
  (ha' : PBd Γ fun i => ⌈aSq i⌉₊) (hε : Poly Γ ε)
include hε

private theorem PolyU.fineLog : PolyU Γ fun i => ceilLog (2 ^ 4 / ε i ^ 2) :=
  .resize_un (by poly) (Brief.ceilLog (by poly))

private theorem PolyU.fineLevels : PolyU Γ fun i => levels (ε i) := by
  poly [levels, fineLog hε]

private theorem PBd.fineCalls : PBd Γ fun i => 3 ^ levels (ε i) :=
  have log := (PolyU.fineLog hε).bd
  have bound : PBd Γ fun i => 3 * ceilLog (2 ^ 4 / ε i ^ 2) + 1 := by poly
  bound.of_le fun i => ceilLog_levels (ε i) ▸ pow_levels_le (ε i)

include hm

private theorem Brief.fineDelta : Brief Γ fun i => delta1 (m i) (ε i) := by poly [delta1, hm.bd]

private theorem Poly.fineDelta : Poly Γ fun i => delta1 (m i) (ε i) := (Brief.fineDelta hm hε).resize (by poly [delta1])

private theorem PolyU.fineB : PolyU Γ fun i => bSq (m i) (ε i) :=
  .resize_un (by poly [bSq, Poly.fineDelta hm hε]) (Brief.fineDelta hm hε).inv.ceilLog

private theorem Poly.fineBound {σ : Γ.ι → ℚ} (hσ : Poly Γ σ) : Poly Γ fun i => bound (m i) (ε i) (σ i) := by
  have places := (PolyU.fineB hm hε).un_succ
  have root := sqrtQ places hσ
  unfold bound delta0
  change Poly Γ fun i => _ * (QL.sqrtQ _ _ + _)
  exact Brief.resize (by poly [Brief.fineDelta hm hε, hm.bd, places.bd]) (by poly [fineDelta hm hε])

include ha ha'

private theorem PolyU.fineHalf : PolyU Γ fun i => half (m i) (aSq i) (ε i) :=
  kleinHalf ha ha' (Poly.fineDelta hm hε).rat_inv (Brief.fineDelta hm hε).inv

private theorem PolyU.fineDepth : PolyU Γ fun i => Fine.depth (m i) (aSq i) (ε i) :=
  have half := fineHalf hm ha ha' hε
  .resize_un (by poly [Fine.depth]) (PBd.clog_two (by poly [half.bd]))

private theorem PolyU.fineAcc : PolyU Γ fun i => acc (m i) (aSq i) (ε i) := by
  have depth := fineDepth hm ha ha' hε
  have calls : Brief Γ fun i => 3 ^ levels (ε i) := by simpa using Brief.natCast (PBd.fineCalls hε)
  exact .resize_un (by poly [acc, fineLevels hε]) (Brief.ceilLog (by poly [hm.bd, depth.bd]))

theorem PolyU.fineReg (hK : PolyU Γ K) : PolyU Γ fun i => fineReg (m i) (aSq i) (ε i) (K i) :=
  kleinWidth hm hK (fineHalf hm ha ha' hε)

theorem Poly.fineAnc_zero (hK : PolyU Γ K) : Poly Γ fun i => (0 : FineAnc (m i) (aSq i) (ε i) (K i)) :=
  have z {n} (hn : PolyU Γ n) : Poly Γ fun i => (0 : Bits (n i)) := pi_zero (.fin hn) (const _)
  (((z hK).mk (z (.fineDepth hm ha ha' hε))).mk (z hm)).mk poly_anc_zero

private theorem Poly.fineWeight :
    Poly (Γ.ext (fun _ => ℚ) fun _ x => 0 ≤ x) fun p => Fine.weight (m p.1) (aSq p.1) (ε p.1) p.2.1 := by
  have bits := PolyU.fineB hm hε
  have window := PolyU.fineHalf hm ha ha' hε
  have digits : PolyU Γ fun i => bSq (m i) (ε i) + 1 + 5 * (half (m i) (aSq i) (ε i) + 1) ^ 2 :=
    .resize_un (by poly) (by poly [bits.bd, window.bd])
  have value := gaussQ digits.weaken var fun p : (Γ.ext (fun _ => ℚ) fun _ x => 0 ≤ x).ι => p.2.2
  have margin : Brief Γ fun i => 2⁻¹ ^ (bSq (m i) (ε i) + 1 + 5 * (half (m i) (aSq i) (ε i) + 1) ^ 2) := by
    poly [digits.bd]
  exact ((Brief.of_poly value).add margin.weaken).resize (value.rat_add ((const _).rat_pow digits.weaken))

private theorem Poly.fineTable {σ' c : Γ.ι → ℚ} (hσ : Poly Γ σ') (nonneg : ∀ j, 0 ≤ σ' j) (hc : Poly Γ c) :
    Poly Γ fun j => table (m j) (aSq j) (ε j) (σ' j) (c j) :=
  have hn := PolyU.fineHalf hm ha ha' hε
  have numbers : Poly Γ fun j =>
      (List.range (2 * half (m j) (aSq j) (ε j))).map (weights (m j) (aSq j) (ε j) (σ' j) (c j)) :=
    (list_range (un_mul (const (UnaryNumber.mk 2)) hn)).list_map (kleinWeight hσ.weaken (nonneg ·.1)
      ((fineWeight hm ha ha' hε).feed (f := fun j => Fine.weight (m j) (aSq j) (ε j)) Ctx.Le.refl.ext⁺ var
        fun p => p.2.2) hn.weaken hc.weaken var)
  numbers.share fun held => held.mk (list_sum (const 1) held)

end

variable {Q : QCtx} (hQ : Q.Ok) {m : Q.par.ι → ℕ} {aSq ε : Q.par.ι → ℚ} (hm : PolyU Q.par m)
  (ha : Poly Q.par aSq) (ha' : PBd Q.par fun i => ⌈aSq i⌉₊) (hε : Poly Q.par ε)
  {G : ∀ j, Matrix (Fin (m (Q.π j))) (Fin (m (Q.π j))) ℚ} {sSq : Q.all.ι → ℚ} (hG : Poly Q.all G)
  (hs : Poly Q.all sSq) (h : ∀ j, KleinData (aSq (Q.π j)) (ε (Q.π j)) (G j) (sSq j))
include hQ hm ha ha' hε hG hs h

variable [Extra]

section
variable {K w : Q.par.ι → ℕ} (hK : PolyU Q.par K) (hw : PolyU Q.par w) (tables : Klein.Tables Q.all G)
include hK hw tables
omit hG

omit tables hs h hK hw in
private theorem Fine.stg_raise {i : ∀ j, Fin (m (Q.π j))} {p : Q.all.ι → ℚ} (hi : Poly Q.all i) (hp : Poly Q.all p) :
    QStg Q True ⊤ ⊤ fun j => raise (aSq (Q.π j)) (ε (Q.π j)) (i j) (p j) := by
  have hq := PolyU.fineAcc hm ha ha' hε
  have rotate := stg_rotation (rev := True) hQ hq (poly_turnsOf (hQ.poly hq.un_succ) ((Poly.const 1).rat_sub hp))
  staged [raise]

omit tables hs h hK hw in
open Staged in
/-- The two preparations, from the numbers in the registers. -/
private theorem Fine.stg_states {i : ∀ j, Fin (m (Q.π j))} {v : Q.all.ι → List ℚ} {p : Q.all.ι → ℚ}
    (hi : Poly Q.all i) (hv : Poly Q.all v) (hp : Poly Q.all p) : QStg Q True ⊤ ⊤ fun j =>
      through (fun y => ((y.1, y.2.2), y.2.1)) (onFst fun _ => qubitByQubit (acc (m (Q.π j)) (aSq (Q.π j)) (ε (Q.π j)))
        (depth (m (Q.π j)) (aSq (Q.π j)) (ε (Q.π j))) (partialSum ((v j).getD · 0))) ⨾
      onSnd fun _ => raise (aSq (Q.π j)) (ε (Q.π j)) (i j) (p j) := by
  have hn := PolyU.fineHalf hm ha ha' hε
  have hd' : PolyU Q.par fun i => 2 ^ depth (m i) (aSq i) (ε i) := .pow_clog (.un_const 2) (by poly)
  have depth := PolyU.fineDepth hm ha ha' hε
  have rotations := QStg.grover (rev := True) hQ (PolyU.fineAcc hm ha ha' hε) hd' (ω := fun j => ((v j).getD · 0))
    (by poly)
  staged [stg_raise]
  exact .bijection fun _ y => (y.1.1, y.2, y.1.2)

omit tables hs h hK hw in
private theorem Fine.stg_fill {i : ∀ j, Fin (m (Q.π j))} (hi : Poly Q.all i) {σ' c' : Q.all.ι → ℚ}
    (hσ : Poly Q.all σ') (nonneg : ∀ j, 0 ≤ σ' j) (hc' : Poly Q.all c') :
    QStg Q True ⊤ ⊤ fun j => fill (aSq (Q.π j)) (ε (Q.π j)) (i j) (σ' j) (c' j) := by
  have depth := PolyU.fineDepth hm ha ha' hε
  have bound := Poly.fineBound (hQ.poly hm) (hQ.poly hε) hσ
  have ok := hQ.ext bound.small
  have numbers := Poly.fineTable (ok.poly hm) (ok.poly ha) (ok.pbd ha') (ok.poly hε) hσ.weaken (fun p => nonneg p.1)
    hc'.weaken
  staged [fill, stg_states]

private theorem Fine.stg_coordinate [Extra.Had] {i : ∀ j, Fin (m (Q.π j))} (hi : Poly Q.all i) :
    QStg Q True ⊤ ⊤ fun j =>
    coordinate (K := K (Q.π j)) (w := w (Q.π j)) (aSq (Q.π j)) (ε (Q.π j)) (G j) (sSq j) (i j) := by
  have hd := (PolyU.fineDepth hm ha ha' hε).bd
  have procedure := Klein.stg_coordinate hQ hm hK hw hd (PolyU.fineHalf hm ha ha' hε) hi (by staged) ha tables hs
    (states := fun j => fill (aSq (Q.π j)) (ε (Q.π j)) (i j)) fun ok scale => stg_fill ok hm ha ha' hε hi.weaken⁺ scale
      (fun p => zero_le_one.trans ((h p.1.1.1).one_le_width _)) .var
  exact .through (.bijection fun _ y => ((y.1, y.2.1), y.2.2)) procedure

private theorem stg_fineSuperposition [Extra.Had] {rev : Prop} : QStg Q rev ⊤ ⊤ fun j =>
    fineSuperposition (aSq (Q.π j)) (ε (Q.π j)) (K (Q.π j)) (w (Q.π j)) (G j) (sSq j) := by
  have hq := PolyU.fineAcc hm ha ha' hε
  have depth := PolyU.fineDepth hm ha ha' hε
  have zeros := (Poly.fineAnc_zero (hQ.poly hm) (hQ.poly ha) (hQ.pbd ha') (hQ.poly hε) (hQ.poly hK)).fst
  have z0 := Poly.pi_zero (.fin (hQ.poly hm)) ((Poly.const 2).nat_pow (hQ.poly hw)).zmod_zero
  have zero : Poly Q.all fun j => (0 : Regs (m (Q.π j)) (aSq (Q.π j)) (ε (Q.π j)) (K (Q.π j)) (w (Q.π j))) :=
    (z0.mk zeros.fst).mk zeros.snd
  have levels := PolyU.fineLevels hε
  have calls := PBd.fineCalls hε
  staged [fineSuperposition, QStg.amplify, flagged, stg_coordinate, stg_selective]
  exact .bijection fun _ y => (y.1.1.1, (y.1.1.2, y.1.2), y.2)

end

/-- Lemma 34.2 as Theorem 34.3 uses it; `Iso.GaussianCircuit` is read off it.
The circuit is constructed from `m`, `β`, `ε`, `a²` and takes the Gram matrix and
`s²` as input; states are compared up to a global phase, and the registers of the coordinates may have any number `w` of
qubits that holds the support (Convention A.9). -/
theorem superposition_fine [Extra.Had] {rev : Prop} {β w : Q.par.ι → ℕ} (hβ : PolyU Q.par β) (hw : PolyU Q.par w)
    (bits : ∀ j, leafCount (G j, sSq j, aSq (Q.π j)) ≤ β (Q.π j))
    (wide : ∀ i, fineReg (m i) (aSq i) (ε i) (kleinBits (β i)) ≤ w i) :
    let C j := fineSuperposition (aSq (Q.π j)) (ε (Q.π j)) (kleinBits (β (Q.π j))) (w (Q.π j)) (G j) (sSq j)
    QStg Q rev ⊤ ⊤ C ∧ ∀ j, IsUnitary (C j).mat ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ gap (·, 0) (fun z k => (z k).valMinAbs)
      ((C j).mat *ᵥ ket 0) (c • squareRootState (formLaw ((sSq j : ℝ)⁻¹ • (G j).map (Rat.cast : ℚ → ℝ)) 0)) ≤
        ε (Q.π j) := by
  have hK : PolyU Q.par fun i => kleinBits (β i) := hβ.un_mul (hβ.un_add (.const (UnaryNumber.mk 4)))
  refine ⟨.onTables hQ hG (h · |>.pos) fun ok tables =>
    stg_fineSuperposition ok hm ha ha' hε hs.weaken (fun p => h p.1) hK hw tables, fun j => ?_⟩
  rw [mat_fineSuperposition]
  exact ⟨(h j).isUnitary_fineOp, (h j).gap_fineOp_le ((h j).fits (bits j)) (wide _)⟩

end QL
