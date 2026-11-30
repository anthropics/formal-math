/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Prepare.Regev.Window
public import QL.Quantum.Built.Prepare.Regev.Circuit
import QL.Cited.Reg09.States.Line
public import QL.Quantum.Built.Prepare.Fourier
import QL.Gauss.Form.Tail
import QL.LinAlg.Positive.Factor
public import QL.Prob.Laws.Given
public import QLStatement.Cited.Text.LWE.Reg09Circuit
import QL.Data.ZModule.Hermite

/-! # Reg09, Claim 3.13 and the steps in the proof of Lemma 3.14, in coordinates

A lattice is given by a quadratic form on `ℤ^ι`. If `G` is the Gram matrix of `r L*` for the width `r` of the samples,
`fine M G` is the form of `L*/M` and `coarse G` that of `L`, scaled such that `d = √m`; `M` is the printed `R`, `m` the
rank. -/

public section

namespace QL.Reg09

open Real Matrix Crypto Crypto.Quantum QL.Ket QL.Regev
open scoped Kronecker

section Forms

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S G : Matrix ι ι ℝ} {M : ℕ}

local notation "m" => Fintype.card ι

/-- The points of norm less than `√m`. -/
@[expose] def cut (S : Matrix ι ι ℝ) : Set (ι → ℤ) := {k | quad S (fun i => k i) < m}

/-- The distribution with probabilities proportional to `ρ(x)²`, `‖x‖ < √m`. -/
@[expose] noncomputable def truncLaw (S : Matrix ι ι ℝ) : PMF (ι → ℤ) := (formLaw ((2 : ℝ) • S) 0).given (cut S)

private theorem pr_cut_pos (hS : S.PosDef) (hm : 1 ≤ m) : 0 < (formLaw ((2 : ℝ) • S) 0).prob (cut S) :=
  PMF.pr_pos _ ⟨0, by simpa [cut, quad_apply] using! hm, fun h => by
    have := real_formLaw_two 0 hS 0
    rw [PMF.real, h] at this
    exact (div_pos (pow_pos (amp_pos 0 S 0) 2) (formMass_pos (hS.smul (two_pos (α := ℝ))) 0)).ne (by simpa using this)⟩

private theorem exists_root_truncLaw (hS : S.PosDef) (hm : 1 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ squareRootState (truncLaw S) = fun k => ((c * (cut S).indicator (amp S 0) k : ℝ) : ℂ) := by
  classical
  have mass := formMass_pos (hS.smul (two_pos (α := ℝ))) 0
  have pos := pr_cut_pos hS hm
  refine ⟨(√(formMass ((2 : ℝ) • S) 0) * √((formLaw ((2 : ℝ) • S) 0).prob (cut S)))⁻¹, by positivity,
    funext fun k => ?_⟩
  rw [squareRootState, truncLaw, eq_div_of_mul_eq pos.ne' ((mul_comm ..).trans PMF.pr_mul_real_given)]
  by_cases hk : k ∈ cut S
  · simp only [hk, ite_true, Set.indicator_of_mem hk, real_formLaw_two 0 hS, sqrt_div' _ mass.le, sqrt_div' _ pos.le,
      sqrt_sq (amp_pos 0 S k).le]
    congr 1; field_simp
  · simp [hk]

/-- Reg09 Lemma 2.5, for a form. -/
theorem pr_le_quad_le (hS : S.PosDef) : (formLaw S 0).prob {k | m ≤ quad S fun i => k i} ≤ 4⁻¹ ^ m :=
  calc _ ≤ exp (-π * (3 / 4 * m)) * 2 ^ m := formLaw_quad_tail_two hS m
    _ = (2 * exp (-π * (3 / 4))) ^ m := by rw [mul_pow, ← exp_nat_mul]; ring_nf
    _ ≤ _ := by
        gcongr
        linarith [exp_neg_pi_mul_le_half_pow (x := 3 / 4) (n := 3) (by norm_num)]

/-- All but a small part of the weight is on the points of norm less than `√m`. -/
theorem pr_cut_compl_le (hS : S.PosDef) : (formLaw ((2 : ℝ) • S) 0).prob (cut S)ᶜ ≤ 4⁻¹ ^ m :=
  (PMF.pr_mono _ fun k hk => by
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Set.mem_ofPred_eq]
    linarith [not_lt.1 (show ¬quad S _ < _ from hk), Nat.cast_nonneg (α := ℝ) m]).trans
    (pr_le_quad_le (hS.smul (two_pos (α := ℝ))))

/-- The form of the lattice of the pairs of congruent points. -/
private noncomputable def pairs (M : ℕ) (S : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  (fromBlocks 1 0 1 ((M : ℝ) • 1))ᵀ * fromBlocks S 0 0 S * fromBlocks 1 0 1 ((M : ℝ) • 1)

private theorem quad_pairs (x : ι ⊕ ι → ℝ) :
    quad (pairs M S) x = quad S (x ∘ .inl) + quad S (x ∘ .inl + (M : ℝ) • x ∘ .inr) := by
  rw [pairs, quad_conj, fromBlocks_mulVec, quad_apply, fromBlocks_mulVec]
  simp [quad_apply, sumElim_dotProduct_sumElim, smul_mulVec]

variable [NeZero M]

private theorem posDef_pairs (hS : S.PosDef) : (pairs M S).PosDef := by
  simpa [pairs] using (hS.fromBlocks hS).conjTranspose_mul_mul_same (B := fromBlocks 1 0 1 ((M : ℝ) • 1))
    (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (by simp [det_fromBlocks_zero₁₂, NeZero.ne M])))

/-- The squared norm of a sum over classes is the mass of a set of pairs. -/
private theorem sum_per_sq (hS : S.PosDef) (A : Set (ι → ℤ)) : ∑ t, per M (A.indicator (amp S 0)) t ^ 2 =
    ∑' z, {z | z ∘ .inl ∈ A ∧ z ∘ .inl + M • z ∘ .inr ∈ A}.indicator (amp (pairs M S) 0) z := by
  have summable := (Equiv.sumArrowEquivProdArrow ι ι ℤ).symm.summable_iff.2
    ((summable_amp 0 (posDef_pairs (M := M) hS)).indicator {z | z ∘ .inl ∈ A ∧ z ∘ .inl + M • z ∘ .inr ∈ A})
  have product (k w : ι → ℤ) :
      amp (pairs M S) 0 ((Equiv.sumArrowEquivProdArrow ι ι ℤ).symm (k, w)) = amp S 0 (k + M • w) * amp S 0 k := by
    rw [amp, quad_pairs, amp, amp, ← exp_add, ← mul_add, add_comm]
    congr 3
    exact congrArg _ (funext fun i => by simp)
  have term (k w : ι → ℤ) : {z | z ∘ .inl ∈ A ∧ z ∘ .inl + M • z ∘ .inr ∈ A}.indicator (amp (pairs M S) 0)
      ((Equiv.sumArrowEquivProdArrow ι ι ℤ).symm (k, w)) =
        A.indicator (amp S 0) (k + M • w) * A.indicator (amp S 0) k := by
    by_cases hk : k ∈ A <;> by_cases hw : k + M • w ∈ A <;>
      simp [-nsmul_eq_mul, Function.comp_def, product, hk, hw]
  simp only [sq, sum_mul_per M ((summable_amp 0 hS).indicator A), per_eq_tsum, ← tsum_mul_right, ← term]
  rw [← (Equiv.sumArrowEquivProdArrow ι ι ℤ).symm.tsum_eq]
  exact summable.tsum_prod.symm

private theorem nsq_per_amp (hS : S.PosDef) :
    nsq (fun t => ((per M (amp S 0) t : ℝ) : ℂ)) = formMass (pairs M S) 0 := by
  simpa [nsq, formMass_zero, gaussianSum, amp] using sum_per_sq (M := M) hS .univ

/-- Proof of Claim 3.13: the distance before the vectors are normalized. -/
private theorem knorm_per_sub_le (hS : S.PosDef) :
    knorm ((fun t => ((per M ((cut S).indicator (amp S 0)) t : ℝ) : ℂ)) - fun t => ((per M (amp S 0) t : ℝ) : ℂ)) ≤
      4⁻¹ ^ m * knorm fun t => ((per M (amp S 0) t : ℝ) : ℂ) := by
  have summable := summable_amp 0 hS
  have hP := posDef_pairs (M := M) hS
  have split (t) : per M (amp S 0) t = per M ((cut S).indicator (amp S 0)) t + per M ((cut S)ᶜ.indicator (amp S 0)) t :=
    (tsum_congr fun k => (congrFun (Set.indicator_self_add_compl _ _) _).symm).trans
      (((summable.indicator _).subtype _).tsum_add ((summable.indicator _).subtype _))
  have tail := pr_le_quad_le hP
  rw [formLaw, pr_gaussianLaw (gaussSummable_form hP 0),
    div_le_iff₀ (gaussianSum_pos (gaussSummable_form hP 0))] at tail
  replace tail := (tsum_subtype _ (amp (pairs M S) 0)).symm.trans_le tail
  refine sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (knorm_nonneg _), ?_⟩
  calc _ = ∑ t, per M ((cut S)ᶜ.indicator (amp S 0)) t ^ 2 := by simp [nsq, split]
    _ ≤ 4⁻¹ ^ Fintype.card (ι ⊕ ι) * formMass (pairs M S) 0 := by
        rw [sum_per_sq hS]
        refine le_trans (((summable_amp 0 hP).indicator _).tsum_le_tsum (fun z => ?_)
          ((summable_amp 0 hP).indicator _)) tail
        refine Set.indicator_le_indicator_of_subset (fun z hz => ?_) (fun _ => (amp_pos ..).le) z
        have first := not_lt.1 (show ¬quad S _ < _ from hz.1)
        have second := not_lt.1 (show ¬quad S _ < _ from hz.2)
        rw [Set.mem_ofPred_eq, quad_pairs, Fintype.card_sum, Nat.cast_add]
        exact add_le_add first (second.trans_eq (congrArg _ (funext fun _ => by simp)))
    _ = _ := by rw [mul_pow, ← nsq_eq_sq_knorm, nsq_per_amp hS, Fintype.card_sum, pow_add, sq]

omit [Fintype ι] [DecidableEq ι] [NeZero M] in
theorem per_red_of_injOn {f : (ι → ℤ) → ℂ} {A : Set (ι → ℤ)} (inj : A.InjOn (residueOf M)) (hf : ∀ k ∉ A, f k = 0) {k}
    (hk : k ∈ A) :
    per M f (residueOf M k) = f k :=
  tsum_eq_single (⟨k, rfl⟩ : residueOf M ⁻¹' {residueOf M k}) fun k' ne =>
    hf _ fun h => ne (Subtype.ext (inj h hk k'.2))

theorem root_truncLaw_eq_zero (hS : S.PosDef) (hm : 1 ≤ m) {k} (hk : k ∉ cut S) :
    squareRootState (truncLaw S) k = 0 := by
  obtain ⟨c, -, e⟩ := exists_root_truncLaw hS hm
  simp [e, hk]

theorem summable_root_truncLaw (hS : S.PosDef) (hm : 1 ≤ m) : Summable (squareRootState (truncLaw S)) := by
  obtain ⟨c, -, e⟩ := exists_root_truncLaw hS hm
  exact e ▸ Complex.summable_ofReal.2 (((summable_amp 0 hS).indicator _).mul_left c)

/-- The second register is a unit vector if the residues of the points are distinct. -/
theorem nsq_per_root (hS : S.PosDef) (hm : 1 ≤ m) (inj : (cut S).InjOn (residueOf M)) :
    nsq (per M (squareRootState (truncLaw S))) = 1 := by
  have := sum_mul_per M (summable_root_truncLaw hS hm) (star (per M (squareRootState (truncLaw S))))
  rw [← Complex.ofReal_inj, ← braket_self, braket, dotProduct, this, ← (hasSum_norm_root_sq (truncLaw S)).tsum_eq,
    Complex.ofReal_tsum]
  refine tsum_congr fun k => ?_
  by_cases hk : k ∈ cut S
  · rw [Pi.star_apply, per_red_of_injOn inj (fun _ => root_truncLaw_eq_zero hS hm) hk]
    simp [Complex.conj_mul']
  · simp [root_truncLaw_eq_zero hS hm hk]

/-- Reg09 Claim 3.13; `λ₁(L) > 2 √m` enters as `inj` (see `injOn_cut`). -/
theorem knorm_per_root_sub_le (hS : S.PosDef) (hm : 1 ≤ m) (inj : (cut S).InjOn (residueOf M)) :
    knorm (per M (squareRootState (truncLaw S)) - normed fun t => ((per M (amp S 0) t : ℝ) : ℂ)) ≤ 2 * 4⁻¹ ^ m := by
  obtain ⟨c, hc, e⟩ := exists_root_truncLaw hS hm
  set u₁ : (ι → ZMod M) → ℂ := fun t => ((per M ((cut S).indicator (amp S 0)) t : ℝ) : ℂ)
  set u₂ : (ι → ZMod M) → ℂ := fun t => ((per M (amp S 0) t : ℝ) : ℂ)
  have one : knorm (per M (squareRootState (truncLaw S))) = 1 := by rw [knorm_eq_sqrt, nsq_per_root hS hm inj, sqrt_one]
  have scaled : per M (squareRootState (truncLaw S)) = c • u₁ := by
    rw [e, per_ofReal]
    funext t
    simp [u₁, per, tsum_mul_left]
  have unit : per M (squareRootState (truncLaw S)) = normed u₁ := by
    rw [← normed_smul u₁ hc, ← scaled, normed, one]
    simp
  have pos₁ : 0 < knorm u₁ := (knorm_nonneg _).lt_of_ne' fun h => by
    rw [unit, normed, h] at one; simp [knorm, nsq] at one
  have pos₂ : 0 < knorm u₂ := knorm_per_pos M (summable_amp 0 hS) (amp_pos 0 S)
  have key := gap_normalize_le (enc := id) (Φ := u₂) Function.injective_id pos₁ pos₂
    (by rw [← nsq_eq_sq_knorm]; exact hasSum_fintype _)
  have g (a b : (ι → ZMod M) → ℂ) : gap id id a b = knorm (a - b) := by
    simp [gap, tail, knorm, show funMatrix (id : (ι → ZMod M) → _) = 1 from funMatrix_id]
  rw [g, g] at key
  rw [unit]
  exact key.trans ((div_le_iff₀ pos₂).2 (by linarith [knorm_per_sub_le (M := M) hS]))

omit [DecidableEq ι] in
/-- If `d ≤ λ₁(L*)/2`, a point of norm less than `d` is determined by its residue. -/
theorem injOn_cut (hG : G.PosDef) (short : ∀ w : ι → ℤ, w ≠ 0 → 2 * m ≤ quad G fun i => w i) :
    (cut (fine M G)).InjOn (residueOf M) := fun k hk k' hk' e => by
  obtain ⟨w, rfl⟩ := (red_eq_iff M).1 e
  by_contra ne
  have far := short w (by rintro rfl; simp at ne)
  have parallelogram := quad_add_add_quad_sub (fine M G) (fun i => ((k' + M • w) i : ℝ)) fun i => k' i
  have nonneg := Matrix.PosSemidef.quad_nonneg (posDef_fine (M := M) hG).posSemidef
    ((fun i => ((k' + M • w) i : ℝ)) + fun i => (k' i : ℝ))
  have difference :
      quad (fine M G) ((fun i => ((k' + M • w) i : ℝ)) - fun i => (k' i : ℝ)) = 2 * quad G fun i => w i := by
    rw [show ((fun i => ((k' + M • w) i : ℝ)) - fun i => (k' i : ℝ)) = (M : ℝ) • fun i => (w i : ℝ) by ext; simp,
      quad_smul_vec, map_smul, Pi.smul_apply, smul_eq_mul]
    field_simp [NeZero.ne M]
  simp only [cut, Set.mem_ofPred_eq] at hk hk'
  linarith

/-- The Fourier transform of the state (16), by the Poisson summation formula. -/
private theorem fourierMatrix_normed_per (hG : G.PosDef) :
    fourierMatrix M ι *ᵥ normed (fun t => ((per M (amp (fine M G) 0) t : ℝ) : ℂ)) =
    normed fun t => ((per M (amp (coarse G) 0) t : ℝ) : ℂ) := by
  have hS := posDef_fine (M := M) hG
  rw [← fourierMatrix_normed_per_start hG, start_zero, fineLaw_eq, root_formLaw_two 0 hS, per_smul, per_ofReal,
    normed_smul _ (inv_pos.2 (sqrt_pos.2 (formMass_pos (hS.smul (two_pos (α := ℝ))) 0)))]

variable (hG : G.PosDef) (hm : 1 ≤ Fintype.card ι) (inj : (cut (fine M G)).InjOn (residueOf M))
  {rd : (ι → ZMod M) → ι → ℤ} (recovers : ∀ y ∈ cut (coarse G), rd (residueOf M y) = y)
include hG hm recovers

omit [NeZero M] hG hm in
private theorem injOn_coarse : (cut (coarse G)).InjOn (residueOf M) := fun y hy y' hy' e => by
  rw [← recovers y hy, e, recovers y' hy']

include inj in
/-- Claim 3.13 is applied to `L*`, and after the Fourier transform to `R L`. -/
private theorem knorm_fourierMatrix_sub_le :
    knorm (fourierMatrix M ι *ᵥ per M (squareRootState (truncLaw (fine M G))) -
      per M (squareRootState (truncLaw (coarse G)))) ≤
      4 * 4⁻¹ ^ m := by
  have before := knorm_per_root_sub_le (posDef_fine (M := M) hG) hm inj
  have after := knorm_per_root_sub_le (posDef_coarse hG) hm (injOn_coarse recovers)
  rw [← knorm_mulVec_of_isometry _ (fourierMatrix_isometry M), mulVec_sub, fourierMatrix_normed_per hG] at before
  rw [← knorm_neg, neg_sub] at after
  linarith [knorm_sub_le (fourierMatrix M ι *ᵥ per M (squareRootState (truncLaw (fine M G))))
    (normed fun t => ((per M (amp (coarse G) 0) t : ℝ) : ℂ)) (per M (squareRootState (truncLaw (coarse G))))]

/-- The residue is measured, and the point is recovered. -/
private theorem tv_map_born_le :
    ((born (per M (squareRootState (truncLaw (coarse G))))).map rd).totalVariation (dualLaw G 0) ≤ 4⁻¹ ^ m := by
  have hT := posDef_coarse hG
  have law : (born (per M (squareRootState (truncLaw (coarse G))))).map rd = truncLaw (coarse G) :=
    PMF.eq_of_le fun y => by
    by_cases hy : y ∈ cut (coarse G)
    · have := (born (per M (squareRootState (truncLaw (coarse G))))).real_le_real_map rd (residueOf M y)
      rw [born_real (nsq_per_root hT hm (injOn_coarse recovers)), recovers y hy,
        per_red_of_injOn (injOn_coarse recovers) (fun _ => root_truncLaw_eq_zero hT hm) hy, norm_root_sq] at this
      exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 this
    · exact (not_not.1 fun h => hy (PMF.mem_of_given (pr_cut_pos hT hm).ne' h) : truncLaw (coarse G) y = 0) ▸ zero_le
  rw [law, show dualLaw G 0 = formLaw ((2 : ℝ) • coarse G) 0 by rw [dualLaw, two_smul_coarse]]
  exact (PMF.tv_given ..).trans (pr_cut_compl_le hT)

end Forms

/-! ## The registers -/

variable {m l w : ℕ} {J N W : Type} {G : Matrix (Fin m) (Fin m) ℝ}

theorem attach_injective [Zero N] : (attach l : Words m w × J → Regs m l w J N).Injective :=
  fun _ _ e => congrArg (·.1.1) e

/-- The inverse of the subtraction. -/
@[expose] def restore (out : Words m l → W → Fin m → ℤ) (r : Regs m l w J N) (u : W) : Regs m l w J N :=
  r.plus (residueOf _ (offset r.second (out r.second u)))

theorem restore_uncompute (out : Words m l → W → Fin m → ℤ) (r : Regs m l w J N) (u : W) :
    restore out (uncompute out r u) u = r := by
  simp [restore, uncompute, Short.minus, Short.plus, Short.first, Short.second]

theorem uncompute_injective (out : Words m l → W → Fin m → ℤ) (u : W) :
    (uncompute (w := w) (J := J) (N := N) out · u).Injective :=
  Function.LeftInverse.injective (g := (restore out · u)) (restore_uncompute out · u)

theorem offset_red (a : Fin m → ℤ) : offset (l := l) (residueOf _ a) (fun i => -(a i / (2 ^ l : ℕ))) = a :=
  funext fun i => by
  rw [offset, residueOf, ZMod.val_intCast]
  simpa using Int.emod_add_mul_ediv (a i) (2 ^ l)

variable [Fintype J] [Fintype N] [Fintype W] [DecidableEq J] [DecidableEq N] [DecidableEq W] [Zero N]

/-- The state `∑ ρ(x) |x, x mod 𝒫(L*)⟩`, over `‖x‖ < √m`. -/
@[expose] noncomputable def paired (l w : ℕ) (G : Matrix (Fin m) (Fin m) ℝ) (χ : J → ℂ) : Regs m l w J N → ℂ :=
  funMatrix (attach l) *ᵥ tensorOfTwo (squareRootState (truncLaw (fine (2 ^ l) G)) ∘ Words.val) χ

/-- The first register is in the state `0`, the second in the state `θ`. -/
@[expose] noncomputable def cleared (w : ℕ) (χ : J → ℂ) (θ : Words m l → ℂ) : Regs m l w J N → ℂ :=
  tensorOfTwo (tensorOfTwo (tensorOfTwo (ket 0) χ) θ) (ket 0)

/-- The Gaussian state is replaced by its part on the points of norm less than `√m`. -/
theorem knorm_attach_sub_le {ψ : Words m w × J → ℂ} {μ : PMF (Fin m → ℤ)} {ν : PMF J} {ε p : ℝ}
    (near : Ket.gap id (Prod.map Words.val id) ψ (tensorOfTwo (squareRootState μ) (squareRootState ν)) ≤ ε)
    (hp : μ.totalVariation (truncLaw (fine (2 ^ l) G)) ≤ p) :
    knorm (funMatrix (attach (N := N) l) *ᵥ ψ - paired l w G (squareRootState ν)) ≤ ε + √(2 * p) := by
  let joint (μ : PMF (Fin m → ℤ)) := μ.bind fun a => ν.map (a, ·)
  have laws : (joint μ).totalVariation (joint (truncLaw (fine (2 ^ l) G))) ≤ p := (PMF.tv_bind_left ..).trans hp
  have cutoff := gap_le_add_sqrt (ψ := ψ) Function.injective_id (Words.val_injective.prodMap Function.injective_id)
    (hasSum_norm_root_sq (joint (truncLaw (fine (2 ^ l) G)))).summable (hasSum_norm_root_sq (joint μ)).summable
  rw [paired, ← mulVec_sub, knorm_mulVec_of_isometry _ (funMatrix_isometry attach_injective)]
  calc _ = knorm
        (ψ - funMatrix id *ᵥ (squareRootState (joint (truncLaw (fine (2 ^ l) G))) ∘ Prod.map Words.val id)) := by
        rw [← tensorOfTwo_root, show funMatrix (id : Words m w × J → _) = 1 from funMatrix_id, one_mulVec]
        rfl
    _ ≤ _ := knorm_le_gap.trans cutoff
    _ ≤ ε + √(2 * (joint μ).totalVariation (joint (truncLaw (fine (2 ^ l) G)))) :=
        add_le_add (tensorOfTwo_root μ ν ▸ near) (sqrt_tsum_root_sub_le ..)
    _ ≤ _ := by gcongr

variable (hG : G.PosDef) (hm : 1 ≤ m) (inj : (cut (fine (2 ^ l) G)).InjOn (residueOf (2 ^ l)))
  (fits : ∀ a ∈ cut (fine (2 ^ l) G), Words.val (w := w) (residueOf _ a) = a) {χ : J → ℂ} (hχ : nsq χ = 1) {ω : W → ℂ}
include hG hm

omit [Fintype J] [DecidableEq J] in
theorem mem_cut_of_ne_zero {p : Words m w × J}
    (hp : tensorOfTwo (squareRootState (truncLaw (fine (2 ^ l) G)) ∘ Words.val) χ p ≠ 0) :
    p.1.val ∈ cut (fine (2 ^ l) G) :=
  by_contra fun h => hp (by simp [tensorOfTwo_apply, root_truncLaw_eq_zero (posDef_fine hG) (by simpa) h])

include fits

theorem support_truncLaw_subset : (truncLaw (fine (2 ^ l) G)).support ⊆ Set.range (Words.val (w := w)) :=
  fun a ha => ⟨_, fits a (PMF.mem_of_given (pr_cut_pos (posDef_fine hG) (by simpa)).ne' ha)⟩

omit [Fintype N] in
/-- The state `∑ ρ(x) |x mod 𝒫(L*)⟩`, `‖x‖ < √m`, arises when the first register is reset. -/
theorem funMatrix_clear_mulVec :
    funMatrix (fun p : Words m w × J => ((((0, p.2), residueOf _ p.1.val), 0) : Regs m l w J N)) *ᵥ
    tensorOfTwo (squareRootState (truncLaw (fine (2 ^ l) G)) ∘ Words.val) χ =
      cleared w χ (per _ (squareRootState (truncLaw (fine (2 ^ l) G)))) := by
  have folded (t) : per (2 ^ l) (squareRootState (truncLaw (fine (2 ^ l) G))) t =
      ∑ x : Words m w, if t = residueOf _ x.val then squareRootState (truncLaw (fine (2 ^ l) G)) x.val else 0 := by
    rw [per, tsum_subtype (residueOf _ ⁻¹' {t}) (squareRootState _), ← Words.val_injective.tsum_eq fun a ha =>
      support_truncLaw_subset hG hm fits fun e => ha (by simp [squareRootState, PMF.real, e]), tsum_fintype]
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : residueOf (2 ^ l) x.val = t <;> simp [hx, eq_comm (a := t)]
  funext ⟨⟨⟨x, j⟩, t⟩, c⟩
  by_cases hx : x = 0 <;> by_cases hc : c = 0 <;>
    simp [cleared, tensorOfTwo_apply, mulVec, dotProduct, funMatrix_apply, Fintype.sum_prod_type, folded, hx, hc,
      ite_and, Finset.mul_sum, mul_comm]

include hχ

omit [DecidableEq J] in
/-- A mean value with respect to a measurement of the first register. -/
theorem sum_tensorOfTwo_le {f : Words m w × J → ℝ} {g : (Fin m → ℤ) → ℝ}
    (le : ∀ p, p.1.val ∈ cut (fine (2 ^ l) G) → f p ≤ g p.1.val) :
    ∑ p, ‖tensorOfTwo (squareRootState (truncLaw (fine (2 ^ l) G)) ∘ Words.val) χ p‖ ^ 2 * f p ≤
      (truncLaw (fine (2 ^ l) G)).expectation g :=
  calc _ ≤ ∑ p, ‖tensorOfTwo (squareRootState (truncLaw (fine (2 ^ l) G)) ∘ Words.val) χ p‖ ^ 2 * g p.1.val :=
        Finset.sum_le_sum fun p _ => by
          by_cases hp : tensorOfTwo (squareRootState (truncLaw (fine (2 ^ l) G)) ∘ Words.val) χ p = 0
          · simp [hp]
          · exact mul_le_mul_of_nonneg_left (le p (mem_cut_of_ne_zero hG hm hp)) (sq_nonneg _)
    _ = _ := by
        rw [← sum_root_comp_mul Words.val_injective (support_truncLaw_subset hG hm fits), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [tensorOfTwo_apply, norm_mul, mul_pow, mul_right_comm _ (‖χ _‖ ^ 2), ← Finset.mul_sum]
        rw [show ∑ j, ‖χ j‖ ^ 2 = 1 from hχ, mul_one, Function.comp]

include inj

/-- Uncomputing by a circuit `V` whose answer on `t` has the law `D t`. -/
theorem knorm_uncompute_sub_le [Nonempty W] {D : Words m l → PMF (Fin m → ℤ)} {V out} (run : Dilates D V ω out) :
    knorm (erase (fun r : Regs m l w J N => V r.second) (uncompute out) *ᵥ tensorOfTwo (paired l w G χ) ω -
      tensorOfTwo (cleared w χ (per _ (squareRootState (truncLaw (fine (2 ^ l) G))))) ω) ≤
      √(2 * (truncLaw (fine (2 ^ l) G)).expectation fun a => (D (residueOf _ a)).prob {fun i =>
        -(a i / (2 ^ l : ℕ))}ᶜ) := by
  have occurs {r : Regs m l w J N} (hr : paired l w G χ r ≠ 0) :
      ∃ p, p.1.val ∈ cut (fine (2 ^ l) G) ∧ r = attach l p := by
    obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
    refine ⟨p, mem_cut_of_ne_zero hG hm (right_ne_zero_of_mul hp), of_not_not fun ne => ?_⟩
    exact left_ne_zero_of_mul hp (by simp [funMatrix_apply, ne])
  have key := knorm_erase_sub_le_of_inj (paired l w G χ) ω (u := uncompute out) (g := fun r => r.minus r.first)
    (τ := fun r => (r.second, r.1.1.2)) (fun r : Regs m l w J N => run.unitary r.second) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun r r' hr hr' e => by
      obtain ⟨p, hp, rfl⟩ := occurs hr
      obtain ⟨p', hp', rfl⟩ := occurs hr'
      exact congrArg _ (Prod.ext (Words.val_injective (inj hp hp' (congrArg Prod.fst e))) (congrArg Prod.snd e :))
  rw [missed, paired, sum_funMatrix_mul attach_injective, mulVec_mulVec, funMatrix_mul] at key
  rw [← funMatrix_clear_mulVec hG hm fits]
  refine (le_of_eq_of_le (by simp [paired, attach, Short.minus, Short.first, Short.second]) key).trans ?_
  gcongr
  refine sum_tensorOfTwo_le hG hm fits hχ fun p _ => ?_
  rw [run.pr_eq]
  refine weight_mono _ fun u hu (e : out _ u = _) => hu ?_
  rw [uncompute, show (attach (N := N) l p).second = residueOf _ p.1.val from rfl, e, offset_red]
  exact congrArg _ (funext fun i => ZMod.coe_valMinAbs _)

omit [DecidableEq J] fits in
theorem nsq_cleared : nsq (cleared (N := N) w χ (per (2 ^ l) (squareRootState (truncLaw (fine (2 ^ l) G))))) = 1 := by
  simp [cleared, hχ, nsq_per_root (posDef_fine hG) (hm.trans (Fintype.card_fin m).ge) inj]

omit fits in
/-- The second register is transformed by `F` and measured; `rd` recovers the point. -/
theorem tv_fourier_le [Nonempty J] {F : Apx (Words m l) (Words m l) N} {ε : ℝ} (hF : F.Good ε)
    (ideal : F.ideal = fourierMatrix (2 ^ l) (Fin m)) {rd : Words m l → Fin m → ℤ}
    (recovers : ∀ y ∈ cut (coarse G), rd (residueOf _ y) = y) :
    ((born ((onSecond _ _ F).op *ᵥ cleared w χ (per _ (squareRootState (truncLaw (fine (2 ^ l) G)))))).map
      fun r => rd (Short.second r)).totalVariation (dualLaw G 0) ≤ ε + 5 * 4⁻¹ ^ m := by
  have card := Fintype.card_fin m
  have rank : 1 ≤ Fintype.card (Fin m) := hm.trans card.ge
  have good := good_onSecond (X := Words m w) (A := J) hF
  have last := nsq_per_root (posDef_coarse hG) rank (injOn_coarse recovers)
  have rest : nsq (tensorOfTwo (ket (0 : Words m w)) χ) = 1 := by rw [nsq_tensorOfTwo, nsq_ket, hχ, one_mul]
  have gates :=
    good.near (tensorOfTwo (tensorOfTwo (ket 0) χ) (per _ (squareRootState (truncLaw (fine (2 ^ l) G)))))
  rw [knorm_eq_sqrt (tensorOfTwo _ _), nsq_tensorOfTwo, rest, nsq_per_root (posDef_fine hG) rank inj, one_mul,
    sqrt_one, mul_one, show (onSecond (Words m w) J F).ideal = 1 ⊗ₖ fourierMatrix (2 ^ l) (Fin m) by
      ext; simp [onSecond, Apx.ctl, ctl, ideal, one_apply], kronecker_mulVec_tensorOfTwo, one_mulVec] at gates
  have transform :
      knorm (cleared (N := N) w χ (fourierMatrix _ _ *ᵥ per (2 ^ l) (squareRootState (truncLaw (fine (2 ^ l) G)))) -
      cleared w χ (per _ (squareRootState (truncLaw (coarse G))))) ≤ 4 * 4⁻¹ ^ m := by
    rw [cleared, cleared, knorm_tensorOfTwo_sub, knorm_tensorOfTwo_sub_right, knorm_eq_sqrt (ket _),
      knorm_eq_sqrt (tensorOfTwo _ _), rest, nsq_ket, sqrt_one, mul_one, one_mul]
    simpa only [card] using knorm_fourierMatrix_sub_le hG rank inj recovers
  have states := (knorm_sub_le ..).trans (add_le_add gates transform)
  have unit := (nsq_mulVec_of_isometry _ good.op _).trans (nsq_cleared hG hm inj hχ)
  have measured := (PMF.tv_map_le _ _ fun r => rd (Short.second r)).trans
    ((tv_born_le unit (by simp [cleared, hχ, last])).trans states)
  have second :
      (born (cleared (N := N) w χ (per (2 ^ l) (squareRootState (truncLaw (coarse G)))))).map (fun r => rd r.second) =
      (born (per (2 ^ l) (squareRootState (truncLaw (coarse G))))).map rd := by
    rw [show (fun r : Regs m l w J N => rd r.second) = (rd ∘ Prod.snd) ∘ Prod.fst from rfl, ← PMF.map_comp, cleared,
      born_tensorOfTwo_fst (by rw [nsq_tensorOfTwo, rest, last, one_mul]) (nsq_ket _)]
    refine (congrArg _ (born_dep rest fun _ => last)).trans ?_
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  have recovered := tv_map_born_le hG rank recovers
  rw [card, ← second] at recovered
  exact (PMF.tv_triangle ..).trans ((add_le_add measured recovered).trans_eq (by ring))

omit hG hm inj fits hχ

theorem poly_offset {Γ : Ctx} {m l : Γ.ι → ℕ} (hl : PolyU Γ l) {t : ∀ i, Words (m i) (l i)} {o : ∀ i, Fin (m i) → ℤ}
    (ht : Poly Γ t) (ho : Poly Γ o) : Poly Γ fun i => offset (t i) (o i) :=
  ht.fun_map₂ (φ := fun i (t : ZMod _) (o : ℤ) => (t.val : ℤ) - 2 ^ l i * o) ho
    (Poly.var.fst.zmod_val.int_natCast.int_sub (((Poly.const 2).int_pow hl.weaken).int_mul Poly.var.snd))

theorem poly_attach {Γ : Ctx} {m l w : Γ.ι → ℕ} {J : Γ.ι → Type} [∀ i, Enc (J i)] {N : Type} [Enc N] [Zero N]
    (hl : PolyU Γ l) {p : ∀ i, Words (m i) (w i) × J i} (hp : Poly Γ p) :
    Poly Γ fun i => attach (N := N) (l i) (p i) := by
  poly [attach]

/-- The subtraction and its inverse. -/
theorem polys_uncompute {Q : QCtx} {m l w : Q.par.ι → ℕ} {J N W : Q.all.ι → Type} [∀ j, Enc (J j)] [∀ j, Enc (N j)]
    [∀ j, Enc (W j)] (hQ : Q.Ok) (hl : PolyU Q.par l) (hw : PolyU Q.par w)
    {out : ∀ j, Words (m (Q.π j)) (l (Q.π j)) → W j → Fin (m (Q.π j)) → ℤ}
    (hout : Poly ((Q.reg fun j => Words (m (Q.π j)) (l (Q.π j))).on fun p => W p.1) fun p => out p.1.1 p.1.2.1 p.2.1)
    (S) :
    (Poly (Q.all.ext (fun j => Regs (m (Q.π j)) (l (Q.π j)) (w (Q.π j)) (J j) (N j) × W j) S) fun p =>
      (uncompute (out p.1) p.2.1.1 p.2.1.2, p.2.1.2)) ∧
    Poly (Q.all.ext (fun j => Regs (m (Q.π j)) (l (Q.π j)) (w (Q.π j)) (J j) (N j) × W j) S) fun p =>
      (restore (out p.1) p.2.1.1 p.2.1.2, p.2.1.2) := by
  have second : Poly (Q.all.ext (fun j => Regs (m (Q.π j)) (l (Q.π j)) (w (Q.π j)) (J j) (N j) × W j) S)
      fun p => p.2.1.1.second := Poly.var.fst.fst.snd
  have found := ((Poly.const 2).nat_pow (hQ.poly hw)).weaken.red
    (poly_offset (hQ.poly hl).weaken second (Poly.at₂ (f := out) hout second Poly.var.snd))
  exact ⟨(Short.minus.poly Poly.var.fst found).mk Poly.var.snd, (Short.plus.poly Poly.var.fst found).mk Poly.var.snd⟩

end QL.Reg09
