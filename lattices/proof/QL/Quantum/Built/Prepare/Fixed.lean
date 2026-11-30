/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Fine
public import QL.Quantum.Built.Prepare.Angle
import QL.Quantum.Stages.Rules.Forms

/-! # Fixed-point amplitude amplification (P01 Appendix E, Steps 3 and 4) -/

public section

namespace QL

open Crypto Quantum Matrix Ket Real

namespace Ket

variable {A : Type} [Fintype A] {P : A → Prop} [DecidablePred P]

private theorem weight_eq (ψ : A → ℂ) : weight ψ {a | P a} = ∑ a, if P a then ‖ψ a‖ ^ 2 else 0 := by
  simp [weight, Finset.sum_filter]

private theorem weight_mul (ψ : A → ℂ) (α γ : ℂ) :
    weight (fun a => (if P a then α else γ) * ψ a) {a | P a} = ‖α‖ ^ 2 * weight ψ {a | P a} := by
  simp only [weight_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp [mul_pow]

private theorem nsq_eq (ψ : A → ℂ) (α γ : ℂ) : nsq (fun a => (if P a then α else γ) * ψ a) =
    ‖α‖ ^ 2 * weight ψ {a | P a} + ‖γ‖ ^ 2 * (nsq ψ - weight ψ {a | P a}) := by
  simp only [weight_eq, nsq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split <;> simp [mul_pow]

variable [DecidableEq A]

/-- `ω = e^(2πi/6)` -/
@[expose] noncomputable def sixth : ℂ := Complex.exp (2 * π * Complex.I * (1 / 6 : ℚ))

/-- The selective phase shift `1 + (ω - 1) Π`, where `Π` projects onto the basis states in `P`. -/
@[expose]
noncomputable def shift (P : A → Prop) [DecidablePred P] : Matrix A A ℂ := diagonal fun a => if P a then sixth else 1

/-- `𝖠_0 = 𝖠`, `𝖠_(t+1) = 𝖠_t R_0 𝖠_t⁻¹ R_Π 𝖠_t`. -/
@[expose] def fixedOp (U R S : Matrix A A ℂ) : ℕ → Matrix A A ℂ
  | 0 => U
  | t + 1 => fixedOp U R S t * (R * ((fixedOp U R S t)ᴴ * (S * fixedOp U R S t)))

variable {U : Matrix A A ℂ}

local notation "𝖠" => fixedOp U (shift (· = 0)) (shift P)

private theorem sixth_eq : sixth = Complex.exp ((π / 3 : ℝ) * Complex.I) := by
  rw [sixth]
  push_cast
  ring_nf

/-- `ω² - ω + 1 = 0` -/
private theorem sixth_sq : sixth ^ 2 - sixth + 1 = 0 := by
  rw [sixth_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_pi_div_three, sin_pi_div_three]
  have : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, sq_sqrt (by norm_num)]; simp
  push_cast
  linear_combination (√3 : ℝ) ^ 2 / 4 * Complex.I_sq - this / 4

/-- `(1 - ω)² = -ω` -/
private theorem one_sub_sixth_sq : (1 - sixth) ^ 2 = -sixth := by linear_combination sixth_sq

/-- `1 + (ω - 1) (ω + (1 - ω) |γ|²) = 1 + (ω - 1) ω - (1 - ω)² |γ|² = ω |γ|²` -/
private theorem coeff_eq (x : ℂ) : 1 + (sixth - 1) * (sixth + (1 - sixth) * x) = sixth * x :=
  calc _ = 1 + (sixth - 1) * sixth - (1 - sixth) ^ 2 * x := by ring
    _ = _ := by rw [one_sub_sixth_sq]; linear_combination sixth_sq

private theorem shift_mulVec (v : A → ℂ) (a : A) : (shift P *ᵥ v) a = (if P a then sixth else 1) * v a :=
  mulVec_diagonal ..

private theorem isUnitary_shift : IsUnitary (shift P) := isUnitary_diagonal fun _ => by
  split
  exacts [by rw [sixth_eq, Complex.norm_exp_ofReal_mul_I], norm_one]

private theorem isUnitary_fixedOp [Zero A] (h : IsUnitary U) (t : ℕ) : IsUnitary (𝖠 t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.mul (isUnitary_shift.mul (ih.adj.mul (isUnitary_shift.mul ih)))

/-- The coefficient of `g'` is multiplied by `ω |γ|²`: for `Ψ = 𝖠_t |0⟩` we have `𝖠_t R_0 𝖠_t⁻¹ = 1 + (ω - 1) |Ψ⟩⟨Ψ|`
and `⟨Ψ, R_Π Ψ⟩ = ω + (1 - ω) |γ|²`. -/
private theorem succ_mulVec [Zero A] (h : IsUnitary U) (t : ℕ) : ∃ α : ℂ,
    𝖠 (t + 1) *ᵥ ket 0 = fun a => (if P a then α else
      sixth * (1 - weight (𝖠 t *ᵥ ket 0) {a | P a} : ℝ)) * (𝖠 t *ᵥ ket 0) a := by
  have hU := isUnitary_fixedOp (P := P) h t
  simp only [fixedOp, ← mulVec_mulVec]
  generalize 𝖠 t = U at *
  have zero (v : A → ℂ) : shift (· = 0) *ᵥ v = v + ((sixth - 1) * v 0) • ket 0 := by
    funext a
    rw [shift_mulVec]
    by_cases e : a = 0 <;> simp [e, sub_mul]
  have conjugated (v : A → ℂ) :
      U *ᵥ shift (· = 0) *ᵥ Uᴴ *ᵥ v = v + ((sixth - 1) * (Uᴴ *ᵥ v) 0) • U *ᵥ ket 0 := by
    rw [zero, mulVec_add, mulVec_mulVec, mul_eq_one_comm.1 hU, one_mulVec, mulVec_smul]
  have one : nsq (U *ᵥ ket 0) = 1 := by rw [nsq_mulVec_of_isometry _ hU, nsq_ket]
  have dot : (Uᴴ *ᵥ shift P *ᵥ U *ᵥ ket 0) 0 =
      sixth * weight (U *ᵥ ket 0) {a | P a} + (nsq (U *ᵥ ket 0) - weight (U *ᵥ ket 0) {a | P a}) := by
    rw [mulVec]
    simp only [dotProduct, shift_mulVec, weight_eq, nsq, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split <;> simp [← Complex.conj_mul', mul_left_comm]
  have overlap : (Uᴴ *ᵥ shift P *ᵥ U *ᵥ ket 0) 0 =
      sixth + (1 - sixth) * (1 - weight (U *ᵥ ket 0) {a | P a} : ℝ) := by
    rw [dot, one]
    push_cast; ring
  rw [conjugated, overlap]
  generalize (1 - weight (U *ᵥ ket 0) _ : ℝ) = x
  refine ⟨sixth + (sixth - 1) * (sixth + (1 - sixth) * x), funext fun a => ?_⟩
  rw [Pi.add_apply, shift_mulVec, Pi.smul_apply, smul_eq_mul, ← add_mul]
  split
  exacts [rfl, by rw [coeff_eq]]

/-- `1 - ‖Π 𝖠_t |0⟩‖² = (1 - p)^(3^t)` -/
theorem weight_fixedOp [Zero A] (h : IsUnitary U) (t : ℕ) :
    1 - weight (𝖠 t *ᵥ ket 0) {a | P a} = (1 - weight (U *ᵥ ket 0) {a | P a}) ^ 3 ^ t := by
  induction t with
  | zero => simp [fixedOp]
  | succ t ih =>
    obtain ⟨α, e⟩ := succ_mulVec (P := P) h t
    have one (t) : nsq (𝖠 t *ᵥ ket 0) = 1 := by
      rw [nsq_mulVec_of_isometry _ (isUnitary_fixedOp h t), nsq_ket]
    have next := one (t + 1)
    rw [e, nsq_eq, one, ← weight_mul, ← e, norm_mul, sixth_eq, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      one_mul, norm_eq_abs, sq_abs] at next
    rw [pow_succ, pow_mul, ← ih]
    linear_combination -next

/-- `𝖠_t |0⟩` lies in the span of `g` and `g'`. -/
private theorem exists_mulVec_eq [Zero A] (h : IsUnitary U) (t : ℕ) : ∃ α γ : ℂ,
    𝖠 t *ᵥ ket 0 = fun a => (if P a then α else γ) * (U *ᵥ ket 0) a := by
  induction t with
  | zero => exact ⟨1, 1, funext fun a => by rw [ite_self, one_mul, fixedOp]⟩
  | succ t ih =>
    obtain ⟨α, γ, e⟩ := ih
    obtain ⟨α', e'⟩ := succ_mulVec (P := P) h t
    generalize sixth * _ = γ' at e'
    exact ⟨α' * α, γ' * γ, by rw [e', e]; funext a; split <;> simp [*, mul_assoc]⟩

/-- If `p ≥ 1/2`, then `𝖠_t |0⟩` is near a multiple of the unit vector `g` in the direction of `Π 𝖠 |0⟩`. -/
theorem exists_knorm_fixedOp_sub_le [Zero A] (h : IsUnitary U)
    (hp : 1 / 2 ≤ weight (U *ᵥ ket 0) {a | P a}) (t : ℕ) : ∃ c : ℂ, ‖c‖ = 1 ∧
      knorm (𝖠 t *ᵥ ket 0 - c • fun a =>
        if P a then (U *ᵥ ket 0) a / (√(weight (U *ᵥ ket 0) {a | P a}) : ℝ) else 0) ≤ √(2 * 2⁻¹ ^ 3 ^ t) := by
  obtain ⟨α, γ, e⟩ := exists_mulVec_eq (P := P) h t
  obtain ⟨c, hc, hα⟩ := α.exists_norm_mul_eq_self
  have miss := weight_fixedOp (P := P) h t
  have unit := nsq_mulVec_of_isometry _ (isUnitary_fixedOp (P := P) h t) (ket 0)
  have start := nsq_mulVec_of_isometry _ h (ket 0)
  have le := (weight_mono (U *ᵥ ket 0) (Set.subset_univ {a | P a})).trans_eq (weight_univ _)
  rw [e] at miss unit ⊢
  generalize U *ᵥ ket 0 = ψ at *
  refine ⟨c, hc, sqrt_le_sqrt ?_⟩
  have difference :
      ((fun a => (if P a then α else γ) * ψ a) - c • fun a => if P a then ψ a / (√(weight ψ {a | P a}) : ℝ) else 0) =
      fun a => (if P a then c * (‖α‖ - (√(weight ψ {a | P a}))⁻¹ : ℝ) else γ) * ψ a := by
    funext a; by_cases P a <;> simp [*, mul_sub, sub_mul, div_eq_inv_mul, mul_assoc]
  rw [difference, nsq_eq, norm_mul, hc, one_mul, Complex.norm_real, norm_eq_abs, sq_abs]
  rw [nsq_eq] at unit
  rw [weight_mul] at miss
  rw [nsq_ket] at *
  rw [start] at le unit ⊢
  generalize weight ψ _ = p at *
  obtain ⟨r, hr, rfl⟩ : ∃ r, 0 < r ∧ p = r ^ 2 := ⟨√p, by positivity, (sq_sqrt (by positivity)).symm⟩
  have miss_le : (1 - r ^ 2) ^ 3 ^ t ≤ 2⁻¹ ^ 3 ^ t := pow_le_pow_left₀ (by linarith) (by linarith) _
  have miss_nonneg : 0 ≤ (1 - r ^ 2) ^ 3 ^ t := pow_nonneg (by linarith) _
  rw [sqrt_sq hr.le, ← mul_pow, sub_mul, inv_mul_cancel₀ hr.ne']
  rw [← mul_pow] at miss unit
  have nonneg : 0 ≤ ‖α‖ * r := by positivity
  generalize ‖α‖ * r = x at *
  have le_one : x ≤ 1 := (sq_le_one_iff₀ nonneg).1 (by linarith)
  calc (x - 1) ^ 2 + ‖γ‖ ^ 2 * (1 - r ^ 2) = (1 - x) * (1 - x) + (1 - x ^ 2) := by linear_combination unit
    _ ≤ (1 - x) * (1 + x) + (1 - x ^ 2) := by gcongr; linarith
    _ = 2 * (1 - r ^ 2) ^ 3 ^ t := by linear_combination 2 * miss
    _ ≤ _ := by gcongr

end Ket

/-- The factors of `𝖠_(t+1)` from those of `𝖠_t`, in the order of time. The letters `0`, `1`, `2` stand for `𝖠`, `R_0`,
`R_Π`, and `x.rev` for the inverse of `x`. -/
@[expose] def fixedGrow (w : List (Fin 6)) : List (Fin 6) := w ++ 2 :: (w.reverse.map .rev ++ 1 :: w)

/-- The factors of `𝖠_t`. -/
@[expose] def fixedWord (t : ℕ) : List (Fin 6) := fixedGrow^[t] [0]

private theorem fixedWord_succ (t : ℕ) : fixedWord (t + 1) = fixedGrow (fixedWord t) := Function.iterate_succ_apply' ..

/-- Appendix E, Step 3: `3^t` factors of `𝖠_t` are `𝖠` or `𝖠⁻¹` … -/
theorem countP_fixedWord (t : ℕ) : (fixedWord t).countP (fun x => x = 0 ∨ x = 5) = 3 ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : (fun x : Fin 6 => decide (x = 0 ∨ x = 5)) ∘ Fin.rev = fun x => decide (x = 0 ∨ x = 5) := by decide
    rw [fixedWord_succ, fixedGrow, pow_succ]
    simp only [List.countP_append, List.countP_cons, List.countP_map, List.countP_reverse, this, ih]
    simp; omega

/-- … and the other `3^t - 1` factors are phase shifts `R_0^(±1)`, `R_Π^(±1)` (Appendix E, Step 3). -/
theorem countP_fixedWord_shift (t : ℕ) : (fixedWord t).countP (fun x => ¬(x = 0 ∨ x = 5)) = 3 ^ t - 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : (fun x : Fin 6 => decide ¬(x = 0 ∨ x = 5)) ∘ Fin.rev = fun x => decide ¬(x = 0 ∨ x = 5) := by decide
    have pos := Nat.one_le_pow t 3 (by decide)
    rw [fixedWord_succ, fixedGrow, pow_succ]
    simp only [List.countP_append, List.countP_cons, List.countP_map, List.countP_reverse, this, ih]
    simp; omega

private theorem length_fixedWord (t : ℕ) : (fixedWord t).length = 3 ^ t + (3 ^ t - 1) := by
  rw [← countP_fixedWord_shift, ← countP_fixedWord, List.length_eq_countP_add_countP fun x => x = 0 ∨ x = 5]
  simp only [decide_eq_true_eq]

private theorem PolyU.fixedWord {Γ : Ctx} {t : Γ.ι → ℕ} (ht : PolyU Γ t) (ht' : PBd Γ fun i => 3 ^ t i) :
    Poly Γ fun i => fixedWord (t i) :=
  .iterate ht (.const _) (by poly [fixedGrow])
    (((Small.of_le (.const 7) fun _ (x : Fin 6) (_ : True) =>
      leafCount_nat_le_of_lt (k := 3) (x.2.trans (by decide))).list
      ((PBd.const 2).mul ht')).mono fun i _ ⟨s, hs, e⟩ => ⟨by
        have := length_fixedWord s; have := Nat.pow_le_pow_right (n := 3) (by decide) hs
        rw [e, ← QL.fixedWord]; omega, fun _ _ => trivial⟩)

section
variable {A : Type} [Fintype A] [DecidableEq A] (U R S : Matrix A A ℂ)

/-- The operator for which a letter stands. -/
@[expose] def fixedLetter : Fin 6 → Matrix A A ℂ := ![U, R, S, Sᴴ, Rᴴ, Uᴴ]

private theorem prod_fixedGrow (w : List (Fin 6)) : ((fixedGrow w).map (fixedLetter U R S)).reverse.prod =
    (w.map (fixedLetter U R S)).reverse.prod * (R * ((w.map (fixedLetter U R S)).reverse.prodᴴ *
      (S * (w.map (fixedLetter U R S)).reverse.prod))) := by
  have : fixedLetter U R S ∘ Fin.rev = conjTranspose ∘ fixedLetter U R S :=
    funext fun x => by fin_cases x <;> simp [fixedLetter]
  simp [fixedGrow, conjTranspose_list_prod, this]
  rfl

/-- Appendix E, Step 3: `𝖠_t` is the product of the factors in `fixedWord t`. -/
theorem fixedOp_eq (t : ℕ) : fixedOp U R S t = ((fixedWord t).map (fixedLetter U R S)).reverse.prod := by
  induction t with
  | zero => simp [fixedWord, fixedLetter, fixedOp]
  | succ t ih => rw [fixedWord_succ, prod_fixedGrow, ← ih]; rfl

end

/-! ## The same in stages -/

section
open Staged

/-- The circuit for which a letter stands. -/
private noncomputable def stage {A : Type} (U R S : Staged A A) (x : Fin 6) : Staged A A :=
  if x = 0 then U else if x = 1 then R else if x = 2 then S else if x = 3 then S.adj else if x = 4 then R.adj else U.adj

theorem mat_amplify {A : Type} (U R S : Staged A A) [Fintype A] [DecidableEq A] (t : ℕ) :
    (amplify U R S t).mat = fixedOp U.mat R.mat S.mat t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [amplify, fixedOp, Staged.mat_seq, Staged.mat_adj, ih, Matrix.mul_assoc]

section
variable {G ι Θ X : Type} {O : Ops G ι} {rev : Prop} {A : X → Type} {U R S : ∀ x, Staged (A x) (A x)}
  {lay : Layout (Ops.Place Θ ι) A}

variable (O rev U R S lay) in
/-- Segments for the letters of `w` carry out `C`. -/
private def Spells (w : List (Fin 6)) (C : ∀ x, Staged (A x) (A x)) : Prop :=
  ∀ D : ℕ → List G,
    (∀ l a, w[l]? = some a → Compiles (O.hardware Θ rev) (D l) (fun x => stage (U x) (R x) (S x) a) lay lay) →
    Compiles (O.hardware Θ rev) ((List.range w.length).flatMap D) C lay lay

private theorem Spells.letter (a : Fin 6) : Spells O rev U R S lay [a] fun x => stage (U x) (R x) (S x) a :=
  fun D h => by simpa using h 0 a rfl

private theorem Spells.append {w w' C C'} (h : Spells O rev U R S lay w C) (h' : Spells O rev U R S lay w' C') :
    Spells O rev U R S lay (w ++ w') fun x => C x ⨾ C' x := fun D hD => by
  rw [List.length_append, List.range_add, List.flatMap_append, List.flatMap_map]
  refine (h D fun l a hl => hD l a ?_).seq (h' _ fun l a hl => hD _ a ?_)
  · exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1).trans hl
  · simpa [List.getElem?_append_right] using hl

private theorem spells_fixedWord (t : ℕ) :
    Spells O rev U R S lay (fixedWord t) (fun x => amplify (U x) (R x) (S x) t) ∧
      Spells O rev U R S lay ((fixedWord t).reverse.map .rev) fun x => (amplify (U x) (R x) (S x) t).adj := by
  induction t with
  | zero => exact ⟨.letter 0, .letter 5⟩
  | succ t ih =>
    rw [fixedWord_succ, fixedGrow]
    refine ⟨ih.1.append ((Spells.letter 2).append (ih.2.append ((Spells.letter 1).append ih.1))), ?_⟩
    simpa [amplify, Staged.adj, stage, Function.comp_def] using
      (((ih.2.append (.letter 4)).append ih.1).append (.letter 3)).append ih.2

end

/-- Appendix E, Step 3: the circuit `𝖠_t` is uniform. -/
theorem QStg.amplify [Extra] {Q : QCtx} {A : Q.all.ι → Type} [∀ j, Enc (A j)] {P : ∀ j, A j → Prop} {rev : Prop}
    {t : Q.par.ι → ℕ} (ht : PolyU Q.par t) (ht' : PBd Q.par fun i => 3 ^ t i) {U R S : ∀ j, Staged (A j) (A j)}
    (hU : QStg Q True P P U) (hR : QStg Q True P P R) (hS : QStg Q True P P S) :
    QStg Q rev P P fun j => amplify (U j) (R j) (S j) (t (Q.π j)) := by
  have word := ht.fixedWord ht'
  refine .sequence (V := fun j l => stage (U j) (R j) (S j) ((fixedWord (t (Q.π j))).getD l 0)) hU.ok word.un_length
    hU.src (by staged [stage])
    fun i _ _ ψ _ D hi hD => ?_
  simp only [hi] at hD ⊢
  exact (spells_fixedWord (t i)).1 D fun l a hl =>
    (show (fixedWord (t i)).getD l 0 = a by simp [hl]) ▸ hD l (List.getElem?_eq_some_iff.1 hl).1

end

namespace ByBits

variable {A : Type} [Fintype A] [DecidableEq A] (q : ℕ) (P : A → Prop) [DecidablePred P]

/-- The selective phase shift, carried out with a dyadic rational for `1/6`. -/
@[expose] noncomputable def shiftSixth : Apx A A Spare := turnTo q fun a => if P a then 1 / 6 else 0

theorem ideal_shiftSixth : (shiftSixth q P).ideal = shift P :=
  congrArg diagonal (funext fun a => by by_cases h : P a <;> simp [sixth, h])

theorem mat_selective [Enc A] : (selective q P).mat = (shiftSixth q P).op := by
  rw [selective, Staged.mat_tidy, Staged.mat_onSnd, mat_phaseShift, shiftSixth]

/-- The error of the circuit of A.10 (b) and the error caused by the replacement of `1/6`. -/
theorem good_shiftSixth : (shiftSixth q P).Good (16 / 2 ^ q) := good_turnTo ..

/-- The circuit `𝖠_t` for `𝖠 = X`. -/
@[expose] noncomputable def fixedPoint [Zero A] (X : Apx A A Spare) (t : ℕ) : Apx A A Spare :=
  ⟨fixedOp X.op (shiftSixth q (· = 0)).op (shiftSixth q P).op t, fixedOp X.ideal (shift (· = 0)) (shift P) t⟩

variable {q P}

/-- The errors of the factors add up. -/
private theorem good_word {U R S : Apx A A Spare} {δ η : ℝ} (hU : U.Good δ) (hR : R.Good η) (hS : S.Good η)
    (w : List (Fin 6)) : (Apx.mk (w.map (fixedLetter U.op R.op S.op)).reverse.prod
      (w.map (fixedLetter U.ideal R.ideal S.ideal)).reverse.prod).Good
        (w.countP (fun x => x = 0 ∨ x = 5) * δ + w.countP (fun x => ¬(x = 0 ∨ x = 5)) * η) := by
  induction w with
  | nil => simpa [Apx.exact] using Apx.Good.exact (U := (1 : Matrix A A ℂ)) (N := Spare) (by simp)
  | cons a w ih =>
    have letter : (Apx.mk (fixedLetter U.op R.op S.op a) (fixedLetter U.ideal R.ideal S.ideal a)).Good
        (if a = 0 ∨ a = 5 then δ else η) := by
      fin_cases a
      exacts [hU, hR, hS, hS.adj, hR.adj, hU.adj]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    refine (ih.mul letter).mono (le_of_eq ?_)
    by_cases base : a = 0 ∨ a = 5 <;> simp only [List.countP_cons, base] <;> simp <;> ring

/-- If `𝖠` has `r` approximate operations, then `𝖠_t` has `3^t r + 3^t - 1`; their errors add up. -/
theorem good_fixedPoint [Zero A] {X : Apx A A Spare} {η : ℝ} {r : ℕ} (hη : 16 / 2 ^ q ≤ η) (h : X.Good (r * η))
    (t : ℕ) :
    (fixedPoint q P X t).Good ((3 ^ t * r + (3 ^ t - 1) : ℕ) * η) := by
  have shift (P : A → Prop) [DecidablePred P] : (Apx.mk (shiftSixth q P).op (shift P)).Good η :=
    ideal_shiftSixth q P ▸ (good_shiftSixth q P).mono hη
  have sum := good_word h (shift (· = 0)) (shift P) (fixedWord t)
  rw [countP_fixedWord, countP_fixedWord_shift, ← fixedOp_eq, ← fixedOp_eq] at sum
  exact sum.mono (le_of_eq (by rw [Nat.cast_add, Nat.cast_mul]; ring))

theorem stg_selective [Extra] {Q : QCtx} {rev : Prop} {q : Q.par.ι → ℕ} (hQ : Q.Ok) (hq : PolyU Q.par q)
    {A : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)] (hA : Q.Reg A) {P : ∀ j, A j → Prop}
    [∀ j, DecidablePred (P j)] (hP : Poly (Q.on A) fun p => P p.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => selective (q (Q.π j)) (P j) := by
  staged [selective, stg_phaseShift]

end ByBits

end QL
