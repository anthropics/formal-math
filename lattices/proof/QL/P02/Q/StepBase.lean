/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Literal
import QL.P02.Hidden
public import QL.Ket.Operator.Fourier
public import QL.Ket.Measure.Born
import QL.Quantum.Built.Prepare.Regev.Bound
import QL.Ket.Operator.Mirror
import QL.Prob.Coupling.Lifts
import QL.Lattice.Gauss.Law.Basic
public import QLStatement.P02.Smoothing
public import QLStatement.Base.Lattice.Form
import QL.Lattice.Euclid.Flag.Basic
public import QL.LinAlg.Integer.Basis
public import QLStatement.Base.Math.Measure

/-! # Paper 2, Sections 19.2 and 19.3: decoders and the quantum step

`b` is a basis of `X`, `R = 2^l`, and the points of `𝔾 = R⁻¹ X^*` and of `X` are given by their integer coefficients in
the bases `R⁻¹ b_j^*` and `b_j`. -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory Matrix Crypto Crypto.Quantum Ket
open scoped Kronecker ENNReal Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ}

/-- Born's rule gives the law with the squared moduli as weights. -/
theorem measure_eq_map {A B : Type} [Nonempty B] {ψ : A → ℂ} {μ : PMF A} (h : ∀ x, μ x = .ofReal (‖ψ x‖ ^ 2))
    (read : A → B) : measure ψ read = μ.map read := by
  rw [measure, ← PMF.weighted_coe (μ.map read)]
  congr 1
  funext y
  simp only [PMF.map_apply, h]

/-- An algorithm that sees the coset only returns one of its points with total probability at most `1`. -/
theorem tsum_coset_le (κ : Coset k l → PMF (Coefficients k)) (e : Coefficients k) :
    ∑' w : Coefficients k, κ (residueOf (2 ^ l) (e + 2 ^ l • w)) (e + 2 ^ l • w) ≤ 1 := by
  simp only [(Regev.red_eq_iff _).2 ⟨_, rfl⟩]
  exact (ENNReal.tsum_comp_le_tsum_of_injective
    (fun _ _ h => nsmul_right_injective (by positivity) (add_left_cancel h)) _).trans_eq (PMF.tsum_coe _)

/-! ## Decoders and steps 2 and 3 of QSample -/

namespace Decoder

variable {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z)

theorem unit : nsq D.φ = 1 := D.normalized

include D in
theorem nonempty : Nonempty Z := by
  by_contra h
  simpa [nsq, Finset.univ_eq_empty_iff.2 (not_nonempty_iff.1 h)] using D.unit

variable (ψ : Coefficients k → ℂ) (x₀ : Coefficients k)

/-- Step 2 of QSample, after `U` (on the coset shifted by `x₀`) and the subtraction of the output of `U_(x₀)`
from the error register: the part of the state in which it holds `a`. -/
@[expose] def subtracted (a : Coefficients k) : Coset k l × Z → ℂ := fun x =>
  ψ (a + (D.out x.2 - x₀)) *
    (D.U *ᵥ tensorOfTwo (ket (residueOf (2 ^ l) (a + (D.out x.2 - x₀)) + residueOf (2 ^ l) x₀)) D.φ) x

/-- The probability of the outcome `y` after the Fourier transform. -/
@[expose] noncomputable def outcome (y : Coset k l) : ℝ≥0∞ :=
  ∑' a, ∑ z, ENNReal.ofReal (‖D.transformed ψ x₀ (a, y, z)‖ ^ 2)

/-- The state `∑_v |v⟩ |𝔞_(c, v)⟩` of the output and work registers after `U`, on the input `c`. -/
@[expose] def run (c : Coset k l) : Z → ℂ := fun z => (D.U *ᵥ tensorOfTwo (ket c) D.φ) (c, z)

theorem mulVec_tensorProduct_ket (c : Coset k l) :
    D.U *ᵥ tensorOfTwo (ket c) D.φ = tensorOfTwo (ket c) (D.run c) := by
  funext ⟨c', z⟩
  obtain rfl | ne := eq_or_ne c' c
  · simp [tensorOfTwo_apply, run]
  · simp [tensorOfTwo_apply, ne, D.control _ _ _ ne]

theorem mulVec_tensorProduct (θ : Coset k l → ℂ) : D.U *ᵥ tensorOfTwo θ D.φ = fun x => θ x.1 * D.run x.1 x.2 := by
  have sum : tensorOfTwo θ D.φ = ∑ c, θ c • tensorOfTwo (ket c) D.φ :=
    funext fun x => by simp [tensorOfTwo_apply, Finset.sum_apply, Pi.single_apply]
  simp only [sum, mulVec_sum, mulVec_smul, mulVec_tensorProduct_ket]
  exact funext fun x => by simp [tensorOfTwo_apply, Finset.sum_apply, Pi.single_apply]

theorem nsq_run (c : Coset k l) : nsq (D.run c) = 1 := by
  simpa [mulVec_tensorProduct_ket, D.unit] using nsq_mulVec_of_isometry _ D.unitary (tensorOfTwo (ket c) D.φ)

theorem law_eq [Nonempty Z] (c : Coset k l) : D.law c = (born (D.run c)).map D.out := by
  rw [law, mulVec_tensorProduct_ket, measure_eq_map (μ := born (tensorOfTwo (ket c) (D.run c))) fun x => ?_,
    born_tensorOfTwo_ket c (D.nsq_run c), PMF.map_comp]
  · rfl
  · rw [← born_real (by simp [D.nsq_run]), PMF.ofReal_real]

theorem run_of_ctl {V} (h : D.U = ctl V) (c : Coset k l) : D.run c = V c *ᵥ D.φ :=
  funext fun z => by simp [run, h, ctl_mulVec_tensorOfTwo_ket, tensorOfTwo_apply]

/-- The remark after (19.1): `∑_(w ∈ X^*) p(e + w) ≤ 1`. -/
theorem tsum_law_le (D : Decoder k l Z) (e : Coefficients k) :
    ∑' w : Coefficients k, D.law (residueOf (2 ^ l) (e + 2 ^ l • w)) (e + 2 ^ l • w) ≤ 1 :=
  tsum_coset_le D.law e

theorem move_apply {Z : Type} (x : Coset k l × Z) : move x₀ x = (x.1 + residueOf (2 ^ l) x₀, x.2) := rfl

theorem submatrix_move_mulVec {Z : Type} [Fintype Z] (M : Matrix (Coset k l × Z) (Coset k l × Z) ℂ)
    (f : Coset k l × Z → ℂ) :
    M.submatrix (move x₀) (move x₀) *ᵥ (f ∘ move x₀) = (M *ᵥ f) ∘ move x₀ := by
  rw [submatrix_mulVec_equiv, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

theorem tensorProduct_ket_move {Z : Type} (c : Coset k l) (φ : Z → ℂ) :
    tensorOfTwo (ket c) φ = tensorOfTwo (ket (c + residueOf (2 ^ l) x₀)) φ ∘ move x₀ := by
  funext x; simp [tensorOfTwo_apply, move_apply, Pi.single_apply]

/-- `U_(x₀)` is a decoder. -/
@[expose] noncomputable def shift : Decoder k l Z where
  U := D.shiftedOperator x₀
  φ := D.φ
  out z := D.out z - x₀
  unitary := by
    rw [IsUnitary, shiftedOperator, conjTranspose_submatrix, submatrix_mul_equiv, show D.Uᴴ * D.U = 1 from D.unitary,
      submatrix_one_equiv]
  normalized := D.normalized
  control c c' z h := by
    rw [tensorProduct_ket_move x₀, shiftedOperator, submatrix_move_mulVec]
    exact D.control _ _ z fun e => h (add_right_cancel e)

/-- The output of the decoder is subtracted from the error register. -/
@[expose] def subtract : Coefficients k × Coset k l × Z ≃ Coefficients k × Coset k l × Z where
  toFun x := (x.1 - D.out x.2.2, x.2)
  invFun x := (x.1 + D.out x.2.2, x.2)
  left_inv _ := by simp
  right_inv _ := by simp

theorem unitary_inv : D.Uᴴᴴ * D.Uᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 D.unitary

/-- Step 2 of QSample for the decoder `D`, as an isometry on the error register: `|e⟩ ↦ |e⟩ |e + X^*⟩ |0⟩ |𝔞⟩`, then
`U`, the subtraction, and the inverse of `U`. -/
@[expose] noncomputable def uncompute : L2 (Coefficients k) →ₗᵢ[ℂ] L2 (Coefficients k × Coset k l × Z) :=
  (L2.block D.Uᴴ D.unitary_inv).comp <| (L2.perm D.subtract).comp <| (L2.block D.U D.unitary).comp <|
    L2.attach (fun e => tensorOfTwo (ket (residueOf (2 ^ l) e)) D.φ) fun _ => by
      rw [nsq_tensorOfTwo, nsq_ket, D.unit, one_mul]

theorem uncompute_apply (Ψ : L2 (Coefficients k)) (x) : (D.shift x₀).uncompute Ψ x = D.state Ψ x₀ x := rfl

/-- The amplitudes of `Ω_(x₀)`. -/
theorem state_apply (a x) :
    D.state ψ x₀ (a, x) = (D.Uᴴ *ᵥ D.subtracted ψ x₀ a) (x.1 + residueOf (2 ^ l) x₀, x.2) := by
  change ((D.shiftedOperator x₀)ᴴ *ᵥ fun y => (D.shiftedOperator x₀ *ᵥ fun y' => ψ (a + (D.out y.2 - x₀)) *
    tensorOfTwo (ket (residueOf (2 ^ l) (a + (D.out y.2 - x₀)))) D.φ y') y) x =
      (D.Uᴴ *ᵥ D.subtracted ψ x₀ a) (move x₀ x)
  rw [← Function.comp_apply (f := D.Uᴴ *ᵥ _) (g := move x₀), ← submatrix_move_mulVec, shiftedOperator,
    conjTranspose_submatrix]
  congr 2; funext y
  rw [show (fun y' => ψ _ * tensorOfTwo (ket _) D.φ y') = ψ _ • tensorOfTwo (ket _) D.φ from rfl,
    mulVec_smul, tensorProduct_ket_move x₀, submatrix_move_mulVec]
  rfl

/-- The Fourier transform on the input register. -/
@[expose] noncomputable def fourier (k l : ℕ) (Z : Type) [Fintype Z] [DecidableEq Z] :
    L2 (Coefficients k × Coset k l × Z) →ₗᵢ[ℂ] L2 (Coefficients k × Coset k l × Z) :=
  L2.block (fourierMatrix (2 ^ l) (Fin k) ⊗ₖ (1 : Matrix Z Z ℂ)) (IsUnitary.kronecker (fourierMatrix_isometry _) .one)

theorem norm_uncompute {Ψ : L2 (Coefficients k)} (h : ‖Ψ‖ = 1) : ‖fourier k l Z ((D.shift x₀).uncompute Ψ)‖ = 1 := by
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map, h]

/-- Steps 2 and 3 as operators on the state. -/
theorem measured_eq {Ψ : L2 (Coefficients k)} (h : ‖Ψ‖ = 1) :
    D.measured Ψ x₀ = (L2.law _ (D.norm_uncompute x₀ h)).map read :=
  measure_eq_map (ψ := fourier k l Z ((D.shift x₀).uncompute Ψ)) (L2.law_apply _ _) read

/-- The law of the coset that is measured in step 3. -/
theorem exists_outcome (h : HasSum (fun e => ‖ψ e‖ ^ 2) 1) :
    ∃ ν : PMF (Coset k l), ⇑ν = D.outcome ψ x₀ ∧ D.measured ψ x₀ = ν.map QS.centeredCoset := by
  have unit := L2.norm_eq_one (f := .mk ψ h.summable) h
  exact ⟨_, funext (L2.law_map_middle _ (D.norm_uncompute x₀ unit)),
    (D.measured_eq x₀ unit).trans (by rw [PMF.map_comp]; rfl)⟩

/-- (Close states), for steps 2 and 3 of QSample. -/
theorem tv_measured_le {ψ ψ' : Coefficients k → ℂ} (h : HasSum (fun e => ‖ψ e‖ ^ 2) 1)
    (h' : HasSum (fun e => ‖ψ' e‖ ^ 2) 1) :
    (D.measured ψ x₀).totalVariation (D.measured ψ' x₀) ≤ √(∑' e, ‖ψ e - ψ' e‖ ^ 2) := by
  refine (congrArg₂ PMF.totalVariation (D.measured_eq x₀ (Ψ := .mk ψ h.summable) (L2.norm_eq_one h))
    (D.measured_eq x₀ (Ψ := .mk ψ' h'.summable) (L2.norm_eq_one h'))).trans_le
      ((PMF.tv_map_le ..).trans (Measurement.tv_le_norm _ _ _ (le_of_eq ?_)))
  rw [← map_sub, ← map_sub, LinearIsometry.norm_map, LinearIsometry.norm_map]
  exact L2.norm_eq_sqrt (lp.hasSum_norm_sq _).summable.hasSum

private theorem tsum_law (g : Coefficients k → ℝ) : ∑' v, g v * (D.law (residueOf (2 ^ l) v)).real v =
    ∑ z, g (D.out z) * ‖D.run (residueOf (2 ^ l) (D.out z)) z‖ ^ 2 := by
  have := D.nonempty
  simp only [law_eq, ← PMF.pr_singleton, PMF.pr_map, pr_born (D.nsq_run _), weight, Finset.sum_filter, Finset.mul_sum,
    Set.mem_preimage, Set.mem_singleton_iff]
  rw [Summable.tsum_finsetSum fun z _ => summable_of_ne_finset_zero (s := {D.out z}) (by simp +contextual [eq_comm])]
  exact Finset.sum_congr rfl fun z _ => by
    rw [tsum_eq_single (D.out z) (by simp +contextual [eq_comm]), ite_eq_left rfl]

/-- The inner product `⟨ϑ, Ω_(x₀)⟩`, up to the factor `‖T‖⁻¹`. -/
private theorem braket_state (T : Coset k l → ℂ) : braket (tensorOfTwo T D.φ) (fun x => D.state ψ x₀ (0, x)) =
    ∑ z, star (T (residueOf (2 ^ l) (D.out z - x₀))) * ψ (D.out z - x₀) *
      (‖D.run (residueOf (2 ^ l) (D.out z)) z‖ ^ 2 : ℝ) := by
  set r := residueOf (2 ^ l) x₀
  have moved : braket (tensorOfTwo T D.φ) (fun x => D.state ψ x₀ (0, x)) =
      braket (D.U *ᵥ tensorOfTwo (fun c => T (c - r)) D.φ) (D.subtracted ψ x₀ 0) := by
    rw [← conjTranspose_conjTranspose D.U, ← braket_mulVec, braket, braket, dotProduct, dotProduct]
    refine .trans ?_ (((Equiv.addRight r).prodCongr (.refl Z)).sum_comp _)
    simp [tensorOfTwo_apply, state_apply, r, Prod.map]
  have red_sub (v : Coefficients k) : residueOf (2 ^ l) (v - x₀) = residueOf (2 ^ l) v - r := by
    funext i
    simp [residueOf, r]
  rw [moved, mulVec_tensorProduct, braket, dotProduct, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [subtracted, red_sub, r, mulVec_tensorProduct_ket, tensorOfTwo_apply, Pi.single_apply, ← Complex.conj_mul']
  ring

/-- The vector `|0⟩ ⊗ θ ⊗ |0⟩ |𝔞⟩`. -/
@[expose] noncomputable def clean (θ : Coset k l → ℂ) (h : nsq θ = 1) : L2 (Coefficients k × Coset k l × Z) :=
  L2.attach (fun _ => tensorOfTwo θ D.φ)
    (fun _ => by rw [nsq_tensorOfTwo, h, D.unit, one_mul]) (lp.single 2 0 1)

theorem norm_clean (θ : Coset k l → ℂ) (h) : ‖D.clean θ h‖ = 1 := by simp [clean]

theorem clean_apply (θ : Coset k l → ℂ) (h a x) :
    D.clean θ h (a, x) = if a = 0 then tensorOfTwo θ D.φ x else 0 := by
  simp [clean, Pi.single_apply]

/-- `⟨ϑ, Ω_(x₀)⟩ = ∑_e ψ(e) θ(e) p(e + x₀)` -/
theorem inner_clean (θ : Coset k l → ℝ) (h) (ψ : Coefficients k → ℝ) (hψ) :
    ⟪D.clean (fun c => θ c) h, (D.shift x₀).uncompute (.mk (fun e => ψ e) hψ)⟫_ℂ =
      (∑' e, ψ e * θ (residueOf (2 ^ l) e) * (D.law (residueOf (2 ^ l) (e + x₀))).real (e + x₀) : ℝ) := by
  rw [L2.inner_eq, tsum_eq_sum (s := Finset.univ.map ⟨Prod.mk 0, Prod.mk_right_injective 0⟩) fun ⟨a, x⟩ hx => by
    rw [clean_apply, ite_eq_right fun e => hx (by simp [e]), star_zero, zero_mul], Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, clean_apply, ite_true, uncompute_apply]
  refine (D.braket_state _ x₀ _).trans ?_
  rw [← (Equiv.subRight x₀).tsum_eq]
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [D.tsum_law fun v => ψ (v - x₀) * θ (residueOf (2 ^ l) (v - x₀))]
  simp [mul_comm]

/-- On `ϑ` the outcome is that of the Fourier transform of `θ`. -/
theorem law_clean (θ : Coset k l → ℂ) (h) (h') :
    (L2.law (fourier k l Z (D.clean θ h)) h').map (·.2.1) = born (fourierMatrix (2 ^ l) (Fin k) *ᵥ θ) := by
  have n := (nsq_mulVec_of_isometry _ (fourierMatrix_isometry (2 ^ l)) θ).trans h
  have e (a x) :
      fourier k l Z (D.clean θ h) (a, x) = if a = 0 then tensorOfTwo (fourierMatrix (2 ^ l) (Fin k) *ᵥ θ) D.φ x
      else 0 := by
    simp only [fourier, L2.block_apply, clean_apply]
    split
    · rw [kronecker_mulVec_tensorOfTwo, one_mulVec]
    · exact congrFun (mulVec_zero _) x
  ext y
  rw [← PMF.ofReal_real (born _) y, born_real n]
  simp only [L2.law_map_middle, e]
  rw [tsum_eq_single 0 fun a ne => by simp [ne]]
  simp only [ite_true, tensorOfTwo_apply, norm_mul, mul_pow]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.mul_sum, show ∑ z, ‖D.φ z‖ ^ 2 = 1 from D.unit,
    mul_one]

/-- `μ` is as close to the output of QSample as that of the finite-precision version (Appendix B.1). -/
@[expose] def NearQ (b : Fin k → F) (n : ℕ) (s r : ℝ) (μ : PMF (Coefficients k)) : Prop :=
  μ.totalVariation (D.qsample b s r) ≤ exp (-n) + 4 * 2⁻¹ ^ (2 * n)

/-! ### Appendix B.1: step 2 with an output register whose basis is `𝔾` -/

section
variable {O W : Type} {pt : O → Coefficients k} (inj : pt.Injective)

private theorem extend_off {g : Coset k l × O × W → ℂ} {f c v w} (off : v ∉ Set.range pt) :
    Function.extend (place pt) g f (c, v, w) = f (c, v, w) :=
  Function.extend_apply' _ _ _ fun ⟨_, e⟩ => off ⟨_, congrArg (·.2.1) e⟩

include inj

private theorem place_injective : (place (l := l) (W := W) pt).Injective := fun x y e => by
  simpa [place, Prod.ext_iff, inj.eq_iff] using e

private theorem eq_spread {f : Full k l W → ℂ} {g} (on : ∀ a y, f (a, place pt y) = g a y)
    (off : ∀ a c v w, v ∉ Set.range pt → f (a, c, v, w) = 0) : f = spread pt g := by
  funext ⟨a, c, v, w⟩
  by_cases held : v ∈ Set.range pt
  · obtain ⟨o, rfl⟩ := held
    exact (on a (c, o, w)).trans ((place_injective inj).extend_apply _ _ (c, o, w)).symm
  · exact (off a c v w held).trans (extend_off (f := 0) held).symm

private theorem spread_place (g : Coefficients k → Coset k l × O × W → ℂ) (a y) : spread pt g (a, place pt y) = g a y :=
  (place_injective inj).extend_apply ..

variable [Fintype O] [Fintype W]

private theorem onFull_spread (M) (g : Coefficients k → Coset k l × O × W → ℂ) :
    onFull pt M (spread pt g) = spread pt fun a => M *ᵥ g a :=
  eq_spread inj (fun a y => by simp only [onFull, (place_injective inj).extend_apply, spread_place inj])
    fun _ _ _ _ off => (extend_off off).trans (extend_off off)

variable [DecidableEq O] [DecidableEq W]

omit inj in
/-- PAPER. P02 Algorithm 19.5: `shiftedInv` is the inverse of `U_(x₀)`. -/
theorem shiftedInv_shifted (inj : pt.Injective) (D : Decoder k l (O × W)) (f : Full k l W → ℂ) :
    D.shiftedInv x₀ pt (D.shifted x₀ pt f) = f := by
  have cancel (e : Equiv.Perm (Full k l W)) (f) : gate e.symm (gate e f) = f := funext fun x => by simp [gate]
  have undo (f : Full k l W → ℂ) : onFull pt D.Uᴴ (onFull pt D.U f) = f := by
    funext ⟨a, c, v, w⟩
    by_cases held : v ∈ Set.range pt
    · obtain ⟨o, rfl⟩ := held
      refine ((place_injective inj).extend_apply _ _ (c, o, w)).trans ?_
      simp only [onFull, (place_injective inj).extend_apply]
      rw [mulVec_mulVec, show D.Uᴴ * D.U = 1 from D.unitary, one_mulVec, place]
    · exact (extend_off held).trans (extend_off held)
  have restored (f : Full k l W → ℂ) : gate (addInput x₀) (gate (addInput x₀).symm f) = f := cancel (addInput x₀).symm f
  rw [shiftedInv, shifted, restored, cancel, undo, cancel]

omit inj in
/-- PAPER. P02 Appendix B.1: step 2 of Algorithm 19.5, in which `x₀` is subtracted from the output register and added
again, gives the same state as the version that subtracts `v - x₀` from the error register. -/
theorem shifted_state (inj : pt.Injective) (D : Decoder k l (O × W)) (out : ∀ z, D.out z = pt z.1)
    (ψ : Coefficients k → ℂ) :
    D.shiftedInv x₀ pt
      (gate subError (D.shifted x₀ pt (spread pt fun e => ψ e • tensorOfTwo (ket (residueOf (2 ^ l) e)) D.φ))) =
      spread pt fun a y => D.state ψ x₀ (a, y) := by
  have moved (g : Coefficients k → Coset k l × O × W → ℂ) : gate (addInput x₀).symm (spread pt g) =
      spread pt fun a => g a ∘ move x₀ :=
    eq_spread inj (fun a y => spread_place inj g a (move x₀ y)) fun _ _ _ _ off => extend_off off
  have prepared : gate (addInput x₀) (spread pt fun e => ψ e • tensorOfTwo (ket (residueOf (2 ^ l) e)) D.φ) =
      spread pt fun e => ψ e • tensorOfTwo (ket (residueOf (2 ^ l) e + residueOf (2 ^ l) x₀)) D.φ := by
    refine eq_spread inj (fun a y => ?_) fun _ _ _ _ off => extend_off off
    obtain ⟨y, rfl⟩ := (move x₀).surjective y
    rw [show place pt (move x₀ y) = move x₀ (place pt y) from rfl]
    simp [gate, addInput, spread_place inj, tensorProduct_ket_move x₀ (residueOf (2 ^ l) a)]
  have between (f : Full k l W → ℂ) (a c v w) : gate (subOutput x₀).symm (gate (addInput x₀) (gate subError
      (gate (addInput x₀).symm (gate (subOutput x₀) f)))) (a, c, v, w) = f (a + (v - x₀), c, v, w) := by
    simp [gate, subOutput, addInput, subError, move]
  rw [shiftedInv, shifted, prepared, onFull_spread inj, eq_spread inj (g := D.subtracted ψ x₀) (f := gate _ (gate _ _))
    (fun a y => ?_) fun _ _ _ _ off => (between ..).trans (extend_off off), onFull_spread inj, moved]
  · simp only [state_apply]
    rfl
  · rw [place, between, ← place, spread_place inj, mulVec_smul, subtracted, out]
    rfl

end

end Decoder

/-! ## Points of `X` and of `𝔾` in coefficients -/

variable {b : Fin k → F} {X : Submodule ℤ F} {s r : ℝ}

theorem latPoint_smul (c : ℝ) (b : Fin k → F) (y : Coefficients k) :
    latticePoint (fun j => c • b j) y = c • latticePoint b y := by
  simp only [latticePoint_apply, Finset.smul_sum, smul_comm c]

theorem latPoint_nsmul (b : Fin k → F) (c : ℕ) (x : Coefficients k) :
    latticePoint b (c • x) = (c : ℝ) • latticePoint b x := by
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

theorem gpt_eq (b : Fin k → F) (l : ℕ) (e : Coefficients k) :
    gridPoint b l e = (2 ^ l : ℝ)⁻¹ • latticePoint (dualFamily b) e := by
  simp only [gridPoint, latticePoint_eq_sum_cast ℝ, Finset.smul_sum, smul_smul, div_eq_inv_mul]

/-- The representative of the coset of `e` differs from `e` by a point of `X^*`. -/
theorem exists_val_red (b : Fin k → F) (e : Coefficients k) : ∃ w : Coefficients k,
    (fun j => ((residueOf (2 ^ l) e j).val : ℤ)) = e + 2 ^ l • w ∧
      gridPoint b l (e + 2 ^ l • w) = gridPoint b l e + latticePoint (dualFamily b) w := by
  refine ((Regev.red_eq_iff _).1 (funext fun j => by simp [residueOf])).imp fun w hw => ⟨hw, ?_⟩
  rw [gpt_eq, gpt_eq, map_add, latPoint_nsmul, smul_add, Nat.cast_pow, Nat.cast_two,
    inv_smul_smul₀ (by positivity)]

theorem latPoint_grid (b : Fin k → F) (l : ℕ) (e) :
    latticePoint (fun j => (2 ^ l : ℝ)⁻¹ • dualFamily b j) e = gridPoint b l e := by
  rw [latPoint_smul, gpt_eq]

theorem _root_.QL.IsBasis.latPoint_mem_smul_iff (hb : IsBasis b X) (M : ℕ) (y : Coefficients k) :
    latticePoint b y ∈ (M : ℝ) • X ↔ residueOf M y = 0 := by
  rw [show (0 : Fin k → ZMod M) = residueOf M 0 from funext fun _ => Int.cast_zero.symm, Regev.red_eq_iff]
  have multiple (w) : latticePoint b (0 + M • w) = (M : ℝ) • latticePoint b w := by rw [zero_add, latPoint_nsmul]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun ⟨w, e⟩ => ⟨_, hb.latticePoint_mem w, (e ▸ multiple w).symm⟩⟩
  obtain ⟨w, rfl⟩ := hb.mem_iff.1 hx
  exact ⟨w, hb.latticePoint_injective (e.symm.trans (multiple w).symm)⟩

theorem _root_.QL.IsBasis.inv_gram_dual (hb : IsBasis b X) : (gram ℝ (dualFamily b))⁻¹ = gram ℝ b := by
  rw [gram_dualFamily hb.indep,
    nonsing_inv_nonsing_inv _ (posDef_gram_of_linearIndependent hb.indep).isUnit_det]

theorem le_inv_two_pow_smul : X ≤ (2 ^ l : ℝ)⁻¹ • X := fun x hx => (mem_smul_iff (by positivity)).2 (by
  simpa [← Int.cast_smul_eq_zsmul ℝ] using X.smul_mem (2 ^ l) hx)

theorem _root_.QL.IsBasis.gaussianSum_eq (hb : IsBasis b X) (r : ℝ) :
    gaussianSum (fun y => ‖latticePoint b y‖ ^ 2 / r ^ 2) = gaussianMass r (X : Set F) := by
  simpa only [add_zero, rhoCoset_zero] using gaussianSum_listed hb.point.toEquiv hb.coe_point r 0

theorem xLaw_eq (b : Fin k → F) (r : ℝ) : pointGaussian b r = formLaw ((r ^ 2)⁻¹ • gram ℝ b) 0 := by
  simp only [pointGaussian, formLaw, map_smul, Pi.smul_apply, smul_eq_mul, quad_gram, latticePoint_eq_sum_cast ℝ,
    Pi.zero_apply, sub_zero, div_eq_inv_mul]

theorem xLaw_smul {c : ℝ} (hc : 0 < c) (b : Fin k → F) (r : ℝ) :
    pointGaussian (fun j => c⁻¹ • b j) r = pointGaussian b (c * r) := by
  simp only [pointGaussian, latPoint_smul, norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hc.le, inv_pow,
    div_eq_inv_mul, mul_inv, mul_assoc, mul_left_comm]

theorem xLaw_grid (b : Fin k → F) (l : ℕ) (s : ℝ) :
    pointGaussian (fun j => (2 ^ l : ℝ)⁻¹ • dualFamily b j) s = gridGaussian b l s := by
  simp only [pointGaussian, latPoint_grid, gridGaussian]

theorem gLaw_eq_xLaw (b : Fin k → F) (l : ℕ) (s : ℝ) :
    gridGaussian b l s = pointGaussian (dualFamily b) (2 ^ l * s) := by
  rw [← xLaw_grid, xLaw_smul (by positivity)]

theorem succProb_mem (b : Fin k → F) (s : ℝ) (κ : Coset k l → PMF (Coefficients k)) :
    decodingProbability b l s κ ∈ Set.Icc (0 : ℝ) 1 :=
  PMF.ex_mem_Icc _ fun _ => ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩

/-- The Gaussian mass of `s⁻¹ X` at width `r` is that of `X` at width `s r`. -/
theorem gaussianMass_scale (hs : 0 < s) (X : Submodule ℤ F) (r : ℝ) :
    gaussianMass r (↑(s⁻¹ • X) : Set F) = gaussianMass (s * r) (X : Set F) := by
  have ne := inv_ne_zero hs.ne'
  have scaled := gaussianMass_image (Z := X) ne (smul_right_injective F ne).injOn (fun x _ => norm_smul _ x) (s * r)
  rwa [inv_mul_cancel_left₀ hs.ne'] at scaled

theorem _root_.QL.IsBasis.grid (hb : IsBasis b X) (l : ℕ) :
    IsBasis (fun j => (2 ^ l : ℝ)⁻¹ • dualFamily b j) ((2 ^ l : ℝ)⁻¹ • Euclid.dual X) :=
  hb.dual.smul (by positivity)

theorem _root_.QL.IsBasis.gpt_mem_dual_iff (hb : IsBasis b X) (e : Coefficients k) :
    gridPoint b l e ∈ Euclid.dual X ↔ residueOf (2 ^ l) e = 0 := by
  rw [← hb.dual.latPoint_mem_smul_iff, mem_smul_iff (by positivity), gpt_eq, Nat.cast_pow, Nat.cast_two]

variable [FiniteDimensional ℝ F]

theorem _root_.QL.IsBasis.xLaw_map (hb : IsBasis b X) (hr : 0 < r) : (pointGaussian b r).map (latticePoint b) =
    cosetLaw X r 0 := by
  simpa only [add_zero] using! map_gaussianLaw_listed_add hb.isLat hr hb.point.toEquiv hb.coe_point 0

theorem _root_.QL.IsBasis.gLaw_map (hb : IsBasis b X) (hs : 0 < s) :
    (gridGaussian b l s).map (gridPoint b l) = cosetLaw ((2 ^ l : ℝ)⁻¹ • Euclid.dual X) s 0 := by
  rw [← (hb.grid l).xLaw_map hs, xLaw_grid, funext (latPoint_grid b l)]

/-! ## Theorem 19.6 (a) -/

/-- No point of a coset has a conditional probability above `1/ρ(N)`. -/
theorem Step.latticeGaussian_le {N : Submodule ℤ F} (h : IsDiscreteLattice N) (hs : 0 < s) (x : F) (w : N) :
    latticeGaussian N s (-x) w ≤ .ofReal (gaussianMass s (N : Set F))⁻¹ := by
  have e : rhoCoset s N (w + x) = rhoCoset s N x := add_comm x w ▸ rhoCoset_add_mem w.2 s x
  have h0 := gaussianMass_pos h hs
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ w)]
  refine ENNReal.ofReal_le_ofReal ((latticeGaussian_real h hs (-x) w).trans_le ?_)
  rw [neg_neg, sub_neg_eq_add, div_le_iff₀ (rhoCoset_pos h hs x), ← e, inv_mul_eq_div, le_div_iff₀ h0]
  exact gaussianWeight_mul_gaussianMass_le h hs _

/-- The mean of `p` is the mean of `p̄ ≤ 1/ρ(N)`. -/
theorem Step.lintegral_le_inv [MeasurableSpace F] [BorelSpace F] {N : Submodule ℤ F} (h : IsDiscreteLattice N)
    {ν : Measure F} [IsProbabilityMeasure ν] (hν : CondGauss N ν) {p : F → ℝ≥0∞} (hp : Measurable p)
    (le : ∀ e, ∑' w : N, p (e + w) ≤ 1) : ∫⁻ e, p e ∂ν ≤ .ofReal (gaussianMass 1 (N : Set F))⁻¹ := by
  have e := hν.lintegral_eq h hp (ψ := fun _ => 1) measurable_const fun _ _ _ => rfl
  simp only [mul_one] at e
  rw [e]
  refine (lintegral_mono fun x => ?_).trans_eq ((lintegral_const _).trans (by rw [measure_univ, mul_one]))
  rw [cosetLaw, PMF.lintegral_toMeasure_map _ _ hp]
  refine (ENNReal.tsum_le_tsum fun w => (mul_le_mul_left (latticeGaussian_le h one_pos x w) _).trans_eq
    (mul_comm ..)).trans
    ?_
  rw [ENNReal.tsum_mul_right]
  exact mul_le_of_le_one_left' (by simpa only [add_comm x, Function.comp] using le x)

/-- PAPER. P02 Theorem 19.6 (a), second sentence; P03 Theorem 2.6 (a): a randomized algorithm `κ`, and `e ∼ D_(𝔾,
s)`. -/
theorem rhoSet_dual_le_inv_succProb (hb : IsBasis b X) (hs : 0 < s) {κ : Coset k l → PMF (Coefficients k)}
    (hS : 0 < decodingProbability b l s κ) :
    gaussianMass s (Euclid.dual X : Set F) ≤ 1 / decodingProbability b l s κ := by
  classical
  borelize F
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have hN := hb.dual.smul (inv_ne_zero hs.ne')
  have hG := hN.smul (inv_ne_zero hR.ne')
  set c := fun j => (2 ^ l : ℝ)⁻¹ • s⁻¹ • dualFamily b j
  have add (e w : Coefficients k) : latticePoint c e + hN.point w = latticePoint c (e + 2 ^ l • w) := by
    rw [hN.coe_point, map_add, latPoint_nsmul, latPoint_smul (2 ^ l)⁻¹ _ w, Nat.cast_pow, Nat.cast_ofNat,
      smul_inv_smul₀ hR.ne']
  let p (x : F) : ℝ≥0∞ := ∑' e, ({latticePoint c e} : Set F).indicator (fun _ => κ (residueOf (2 ^ l) e) e) x
  have hp : Measurable p := .tsum fun e => measurable_const.indicator (measurableSet_singleton _)
  have p1 (e) : p (latticePoint c e) = κ (residueOf (2 ^ l) e) e := by
    simp only [p]
    rw [tsum_eq_single e fun e' h => Set.indicator_of_notMem (by simpa using hG.latticePoint_injective.ne h.symm) _]
    simp
  have h := Step.lintegral_le_inv hN.isLat ((condGauss_cosetLaw hG.isLat 0).mono le_inv_two_pow_smul) hp fun x => by
    by_cases hx : ∃ w : ↥(s⁻¹ • Euclid.dual X), p (x + w) ≠ 0
    · obtain ⟨w, hw⟩ := hx
      obtain ⟨e, he⟩ : ∃ e, x + w = latticePoint c e := by
        by_contra! no
        exact hw (by simp [p, no])
      rw [← (Equiv.addLeft w).tsum_eq, ← hN.point.toEquiv.tsum_eq]
      simpa only [LinearEquiv.coe_toEquiv, Equiv.coe_addLeft, Submodule.coe_add, ← add_assoc, he, add,
        p1] using tsum_coset_le κ e
    · simp_all
  rw [← hG.xLaw_map one_pos, PMF.lintegral_toMeasure_map _ _ hp, xLaw_smul hR, xLaw_smul hs, mul_one, mul_comm,
    ← gLaw_eq_xLaw, gaussianMass_scale hs, mul_one] at h
  simp only [p1] at h
  have h0 := gaussianMass_pos hb.dual.isLat hs
  have := ENNReal.toReal_le_of_le_ofReal (inv_pos.2 h0).le h
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at this
  rw [one_div, le_inv_comm₀ h0 hS]
  simpa only [ENNReal.toReal_mul] using! this

/-- PAPER. P02 Theorem 19.6 (a), first sentence; P03 Theorem 2.6 (a). -/
theorem Decoder.rhoSet_dual_le {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z) (hb : IsBasis b X)
    (hs : 0 < s) (hS : 0 < D.success b s) : gaussianMass s (Euclid.dual X : Set F) ≤ 1 / D.success b s :=
  rhoSet_dual_le_inv_succProb hb hs hS

/-- The proof of Theorem 19.6 (a) for `e ∼ ν_s`, with `N = X^*`; `p e` is the probability that the output on the coset
of `e` is `e`. -/
theorem lintegral_cgauss_le_inv [MeasurableSpace F] [BorelSpace F] {N : Submodule ℤ F} (h : IsDiscreteLattice N)
    (hs : 0 < s) {p : F → ℝ≥0∞} (hp : Measurable p) (le : ∀ e, ∑' w : N, p (e + w) ≤ 1) :
    ∫⁻ e, p e ∂gaussianMeasure F s ≤ .ofReal (gaussianMass s (N : Set F))⁻¹ := by
  obtain ⟨b, hb⟩ := exists_isBasis h
  have hN := hb.smul (inv_ne_zero hs.ne')
  have h' := Step.lintegral_le_inv hN.isLat (ν := gaussianMeasure F 1) ⟨volume, fun y _ => map_add_right_eq_self _ y, by
    simp [gaussMeasure_eq_withDensity one_pos]⟩
    (p := fun x => p (s • x)) (hp.comp (measurable_const_smul s)) fun x => by
      have := le (s • x)
      rw [← hb.point.toEquiv.tsum_eq] at this
      rw [← hN.point.toEquiv.tsum_eq]
      simpa only [LinearEquiv.coe_toEquiv, IsBasis.coe_point, latPoint_smul, smul_add, smul_inv_smul₀ hs.ne']
        using this
  rwa [gaussianMass_scale hs, ← lintegral_map hp (measurable_const_smul s), gaussianMeasure_map_smul, mul_one]
    at h'

open ProbabilityTheory in
/-- PAPER. P02 Theorem 19.6 (a), second sentence; P03 Theorem 2.6 (a): a randomized algorithm `κ` that sees only the
coset `e + X^*`, and `e ∼ ν_s` on `V`. -/
theorem rhoSet_dual_le_inv_kernel (h : IsDiscreteLattice X) (hs : 0 < s) [MeasurableSpace (linearSpan X)]
    [BorelSpace (linearSpan X)] (κ : Kernel (linearSpan X) (linearSpan X)) [IsMarkovKernel κ]
    (inv : ∀ e w : linearSpan X, (w : F) ∈ Euclid.dual X → κ (e + w) = κ e)
    {S : ℝ} (hS : 0 < S) (e : S = ∫ e, (κ e).real {e} ∂gaussianMeasure (linearSpan X) s) :
    gaussianMass s (Euclid.dual X : Set F) ≤ 1 / S := by
  obtain ⟨c, hc⟩ := exists_isBasis h.isLat_dual
  let c' (j) : linearSpan X := ⟨c j, h.linearSpan_dual.le (hc.linearSpan_eq.ge (subset_span ⟨j, rfl⟩))⟩
  have hN : IsBasis c' (spannedLattice c') := ⟨.of_comp (linearSpan X).subtype hc.indep, rfl⟩
  have ec (y) : ((latticePoint c' y : linearSpan X) : F) = latticePoint c y := by simp [latticePoint_apply, c']
  have hp : Measurable fun e => κ e {e} := by
    convert Kernel.measurable_kernel_prodMk_left (κ := κ) (measurableSet_diagonal (α := linearSpan X)) using 3
    ext; simp [eq_comm]
  have := countable_of_isLat hN.isLat
  have h' := lintegral_cgauss_le_inv hN.isLat hs hp fun e => by
    have (w : spannedLattice c') : κ (e + w) = κ e :=
      inv e w (by obtain ⟨y, rfl⟩ := hN.point.surjective w; rw [hN.coe_point, ec]; exact hc.latticePoint_mem y)
    simp only [this]
    rw [← measure_iUnion (fun _ _ ne => by simpa using ne) fun _ => .singleton _]
    exact prob_le_one
  rw [show gaussianMass s (spannedLattice c' : Set (linearSpan X)) = gaussianMass s (Euclid.dual X : Set F) by
    simp only [← hN.gaussianSum_eq, ← hc.gaussianSum_eq, ← ec, norm_coe]] at h'
  have h0 := gaussianMass_pos h.isLat_dual hs
  rw [one_div, le_inv_comm₀ h0 hS, e]
  exact (integral_toReal hp.aemeasurable (ae_of_all _ fun _ => measure_lt_top ..)).trans_le
    (ENNReal.toReal_le_of_le_ofReal (inv_pos.2 h0).le h')

/-- Lemma 19.4 without the circuit: an algorithm with finitely many possible outputs has a decoder with the same
laws. -/
theorem exists_decoder (κ : Coset k l → PMF (Coefficients k)) (fin : ∀ c, (κ c).support.Finite) :
    ∃ (N : ℕ) (D : Decoder k l (Fin N)), D.law = κ := by
  have outputs : (⋃ c, (κ c).support).Finite := Set.finite_iUnion fin
  obtain ⟨N, out, inj, range⟩ := outputs.fin_param
  have supp (c) : (κ c).support ⊆ Set.range out := range ▸ Set.subset_iUnion (fun c => (κ c).support) c
  have unit (c) : nsq (squareRootState (κ c) ∘ out) = 1 := by
    simpa [nsq] using Regev.sum_root_comp_mul inj (supp c) fun _ => 1
  obtain ⟨i, -⟩ := supp 0 (κ 0).support_nonempty.some_mem
  have : Nonempty (Fin N) := ⟨i⟩
  choose V unitary column using fun c => exists_unitary_mulVec_ket (unit c) i
  refine ⟨N, ⟨ctl V, ket i, out, isUnitary_ctl unitary, nsq_ket i, fun c c' z h => by
    simp [ctl_mulVec_tensorOfTwo_ket, tensorOfTwo_apply, h]⟩, funext fun c => PMF.eq_of_le fun v => ?_⟩
  by_cases hv : v ∈ (κ c).support
  · obtain ⟨z, rfl⟩ := supp c hv
    rw [Decoder.law_eq, Decoder.run_of_ctl _ rfl, column,
      ← ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact ((born_real (unit c) z).trans (norm_root_sq ..)).symm.trans_le (PMF.real_le_real_map ..)
  · exact (not_not.1 hv : κ c v = 0).trans_le zero_le

end QL.P02
