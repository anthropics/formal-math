/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Decode
public import QL.Cited.Reg09.States.State
public import QL.Cited.Reg09.States.Parts
import QL.Algo.Lattice.Basis.Babai
import QL.Algo.Lattice.Data.Size
import QL.Quantum.Built.Prepare.Regev.Window
import QL.Cited.Reg09.Classical.Conv
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational
import QL.Lattice.Euclid.Minkowski
import QL.LinAlg.Matrix.Inverse

/-! # Reg09, Section 3.2.2: from CVP to samples (Lemma 3.14)

The lattice is not scaled: the width `√w = √n/(√2 d)` of the samples is given by its square. A classical algorithm that
runs the circuit is a party with the interface `stepSig`; `IsStep ok C K` says that the circuit is run with a decoder
whose output on `y` has the law `C ξ y`. -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real Crypto Crypto.Quantum Ket Euclid
open Regev (Words Short onSecond Dilates fine coarse posDef_fine)
open scoped Kronecker

variable {n : ℕ} {Ξ : Type}

instance instEncQuery [Enc Ξ] : Enc (Query n Ξ) := ⟨fun x => enc (x.B, x.w, UnaryNumber.mk x.k, x.ξ)⟩

/-- `x mod 𝒫(L)`, `L = L(D)`, for the point `x` of `L/M` with the coefficient vector `a`. -/
@[expose] def residue (D : RatMatrix n n) (M : ℕ) (a : Coef n) : RatVector n := D *ᵥ fun i => ((a i % M : ℤ) : ℚ) / M

/-- The probability that `C` misses `(x mod 𝒫(L)) - x`, given `x mod 𝒫(L)`, `x ∼ D_(L/M,g)`. -/
@[expose] noncomputable def miss (D : RatMatrix n n) (M : ℕ) (g : ℝ) (C : RatVector n → PMF (Coef n)) : ℝ :=
  (gauss ((M : ℚ)⁻¹ • D) g).expectation fun a => (C (residue D M a)).prob {fun i => -(a i / M)}ᶜ

namespace Query

variable (x : Query n Ξ)

/-- The lattice is given by a basis, and the width is positive. -/
@[sign] structure Valid : Prop where
  pos : 1 ≤ n
  basis : HasIndependentColumns x.B
  width : 0 < x.w

/-- The basis that the LLL algorithm computes for Lemma 3.12. -/
noncomputable abbrev reduced : RatMatrix n n := lllOf ((x.fineBasis.den : ℚ) • x.fineBasis)

/-- The registers. -/
abbrev Regs : Type := Reg09.Regs n x.log x.width (Junk n x.bits) Spare

noncomputable instance : DecidableEq x.Regs := inferInstance
noncomputable instance : Fintype x.Regs := inferInstance
noncomputable instance : Enc x.Regs := inferInstance

/-- The state that `Tools.before` creates (`mat_before`). -/
@[expose]
noncomputable def before : x.Regs → ℂ := funMatrix (attach x.log) *ᵥ coordState x.bits x.fineBasis (1 / (4 * x.w))

/-- The operator of `Tools.fourier` on the second register (`mat_transform`). -/
@[expose] noncomputable def after : Matrix x.Regs x.Regs ℂ := (onSecond _ _ (ByBits.fourier x.acc x.log (Fin n))).op

/-- The inputs of the decoder. -/
@[expose] def Input (y : RatVector n) : Prop := ∃ a, y = residue (dualB x.B) x.modulus a

/-- The basis, the width and the precision, without the data for the decoder. -/
@[expose] def head : Query n Unit := ⟨x.B, x.w, x.k, ()⟩

/-- The possible outputs. -/
@[expose] def Output (a : Coef n) : Prop := ∀ i, |a i| ≤ 2 ^ (x.log + 2 * x.size + 4 * n)

/-- The probability that the decoder fails, at the width `1/(2 √w) = d/√(2 n)`. -/
@[expose]
noncomputable def fail (C : Ξ → RatVector n → PMF (Coef n)) : ℝ := miss (dualB x.B) x.modulus (1 / (2 * √x.w)) (C x.ξ)

/-- `K` is the law of the output for `x`, with a decoder whose output on `y` has the law `C y`. -/
@[expose] def IsRun (C : RatVector n → PMF (Coef n)) (K : PMF (Coef n)) : Prop :=
  Regev.Erases (replicateCol Unit x.before) Short.second (fun t => C (x.target t)) (uncompute fun _ => id) x.after
    (fun r => x.recover r.second) K

/-- The promise `d ≤ λ₁(L*)/2`; equality is allowed, for use in [PRS17, Theorem 6.2]. -/
@[expose] def Promise : Prop := √n / (√2 * √x.w) ≤ successiveMinimum (latticeOf (dualB x.B)) 1 / 2

end Query

/-- For `x` in `ok`, `K x` is the law of the quantum step with an approximation of `C`. -/
structure IsStep (ok : Query n Ξ → Prop) (C : Ξ → RatVector n → PMF (Coef n)) (K : Query n Ξ → PMF (Coef n)) :
    Prop where
  valid : ∀ x, ok x → x.Valid
  run : ∀ x, ok x → ∃ C', (∀ y, x.Input y → (C' y).totalVariation (C x.ξ y) ≤ 1 / 2 ^ (2 * x.k + 3)) ∧ x.IsRun C' (K x)

variable {D : RatMatrix n n} {M : ℕ} {g d δ : ℝ}

@[sign] theorem miss_nonneg (C : RatVector n → PMF (Coef n)) : 0 ≤ miss D M g C :=
  tsum_nonneg fun _ => mul_nonneg (PMF.real_nonneg ..) (PMF.pr_nonneg ..)

theorem miss_le_one (C : RatVector n → PMF (Coef n)) : miss D M g C ≤ 1 :=
  PMF.ex_le fun _ _ => PMF.pr_le_one ..

theorem miss_le_add {C C' : RatVector n → PMF (Coef n)}
    (h : ∀ a, (C (residue D M a)).totalVariation (C' (residue D M a)) ≤ δ) :
    miss D M g C ≤ miss D M g C' + δ :=
  PMF.ex_le_ex_add fun a _ => (PMF.pr_le_add_tv ..).trans (add_le_add_right (h a) _)

/-- A decoder with random data fails on average as often as one that draws them itself. -/
theorem ex_miss (μ : PMF Ξ) (C : Ξ → RatVector n → PMF (Coef n)) :
    (μ.expectation fun ξ => miss D M g (C ξ)) = miss D M g fun y => μ.bind (C · y) := by
  simp only [miss, PMF.pr_bind]
  exact PMF.Bdd.ex_comm

private theorem div_eq_add (hM : 0 < M) (a : ℤ) : (a : ℚ) / M = ((a % M : ℤ) : ℚ) / M + (a / M : ℤ) := by
  have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv a M)
  push_cast at this
  rw [← this]
  field_simp

theorem gap_residue (hM : 0 < M) (a : Coef n) :
    gap D (residue D M a) (fun i => -(a i / M)) = ‖toSpace (point ((M : ℚ)⁻¹ • D) a)‖ := by
  rw [gap, ← map_sub toSpace, residue, point, point, ← mulVec_sub, smul_mulVec, ← mulVec_smul]
  congr 3
  funext i
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_eq_add hM (a i)]
  simp

theorem Decodes.nonneg {C} (h : Decodes D d δ C) (hd : 0 ≤ d) : 0 ≤ δ :=
  (PMF.pr_nonneg ..).trans (h (point D 0) 0 (by simpa [gap]))

/-- By Lemma 2.5, it suffices to decode up to the distance `√n g`. -/
theorem Decodes.miss_le {C} (h : Decodes D d δ C) (hD : HasIndependentColumns D) (hM : 0 < M) (hg : 0 < g)
    (le : √n * g ≤ d) :
    miss D M g C ≤ δ + 1 / 4 ^ n :=
  (PMF.ex_le_add_pr (fun _ => PMF.pr_le_one ..) (h.nonneg (le_trans (by positivity) le))
    fun a _ ha => h _ _ ((gap_residue hM a).trans_le ((not_lt.1 ha).trans le))).trans
    (add_le_add_right (pr_gauss_tail (hD.smul (by positivity)) hg) δ)

/-- The three steps: the state `ψ`, the oracle `V`, which may err, the Fourier transform `F`. -/
theorem tv_around_le {l w : ℕ} {J N W : Type} [Fintype J] [Fintype N] [Fintype W] [DecidableEq J] [DecidableEq N]
    [DecidableEq W] [Zero N] [Nonempty J] [Nonempty W] {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (hn : 1 ≤ n)
    (inj : (cut (fine (2 ^ l) G)).InjOn (residueOf (2 ^ l)))
    (fits : ∀ a ∈ cut (fine (2 ^ l) G), Words.val (w := w) (residueOf _ a) = a) {χ : J → ℂ} (hχ : nsq χ = 1)
    {ψ : Regs n l w J N → ℂ} (unit : nsq ψ = 1) {ε : ℝ} (first : knorm (ψ - paired l w G χ) ≤ ε)
    {C : Words n l → PMF (Coef n)} {V} {ω : W → ℂ} {out} (run : Dilates C V ω out)
    {F : Apx (Words n l) (Words n l) N} (hF : F.Good δ) (ideal : F.ideal = fourierMatrix (2 ^ l) (Fin n))
    {rd : Words n l → Coef n} (recovers : ∀ y ∈ cut (coarse G), rd (residueOf _ y) = y) :
    let Ψ := around (onSecond _ _ F).op (fun r => V (Short.second r)) (uncompute out) (replicateCol Unit ψ) *ᵥ
      tensorOfTwo (ket ()) ω
    nsq Ψ = 1 ∧ ((born Ψ).map fun s => rd (Short.second s.1)).totalVariation (dualLaw G 0) ≤
      ε + √(2 * (truncLaw (fine (2 ^ l) G)).expectation fun a =>
        (C (residueOf _ a)).prob {fun i => -(a i / (2 ^ l : ℕ))}ᶜ) +
        (δ + 5 * 4⁻¹ ^ n) := by
  have last := (Regev.good_onSecond (X := Words n w) (A := J) hF).op
  have middle := isUnitary_erase (fun r : Regs n l w J N => run.unitary r.second) (uncompute_injective out)
  have start := isometry_replicateCol unit
  have measured := (tv_born_around_le _ _ last middle start run.unit (nsq_ket ()) (nsq_cleared hG hn inj hχ)
    fun r => rd (Short.second r)).trans
      (add_le_add ((replicateCol_mulVec_ket ψ).symm ▸ first) (knorm_uncompute_sub_le hG hn inj fits hχ run))
  exact ⟨by simp [nsq_mulVec_of_isometry _ (isometry_around last middle start), run.unit],
    (PMF.tv_triangle ..).trans (add_le_add measured (tv_fourier_le hG hn inj hχ hF ideal recovers))⟩

namespace Query

variable {x : Query n Ξ}

@[sign] theorem modulus_pos : 0 < x.modulus := Nat.two_pow_pos _

theorem residue_eq (a : Coef n) : residue (dualB x.B) x.modulus a = x.target (residueOf _ a) := by
  refine congrArg (dualB x.B *ᵥ ·) (funext fun i => ?_)
  rw [residueOf, modulus, ← ZMod.val_intCast, Int.cast_natCast]

theorem input_target (t : Words n x.log) : x.Input (x.target t) :=
  ⟨fun i => (t i).val, by rw [residue_eq]; congr 1; funext i; simp [residueOf]⟩

/-- The Gram matrix of `√w L*`. -/
@[expose]
noncomputable def gram (x : Query n Ξ) : Matrix (Fin n) (Fin n) ℝ := (x.w : ℝ) • ((dualB x.B)ᵀ * dualB x.B).map (↑)

private theorem quad_gram (a : Coef n) :
    (quad x.gram fun i => a i) = x.w * ‖toSpace (point (dualB x.B) a)‖ ^ 2 := by
  rw [gram, map_smul, point, norm_pt_mulVec_sq]
  exact congrArg (x.w * · : ℝ → ℝ) (quad_map (Rat.castHom ℝ) _ _)

theorem sqrt_width : √(1 / (4 * x.w) : ℚ) = 1 / (2 * √x.w) := by
  push_cast
  rw [sqrt_div zero_le_one, sqrt_one, sqrt_mul zero_le_four, show √4 = 2 from (sqrt_eq_iff_mul_self_eq zero_le_four
    zero_le_two).2 (by norm_num)]

variable (h : x.Valid)
include h

@[sign] private theorem Valid.width_pos : (0 : ℝ) < x.w := mod_cast h.width

theorem Valid.isBasis_fine : HasIndependentColumns x.fineBasis :=
  (isBasis_dualB h.basis).smul (inv_ne_zero (mod_cast modulus_pos.ne'))

theorem Valid.fineBasis_inv : x.fineBasis⁻¹ = (x.modulus : ℚ) • x.Bᵀ := by
  rw [fineBasis, fineOf, Matrix.inv_smul_of_ne (inv_ne_zero (mod_cast modulus_pos.ne')), inv_inv,
    inv_dualB h.basis]

theorem Valid.posDef_gram : x.gram.PosDef :=
  (Matrix.posDef_map_ratCast_iff.2 (isBasis_dualB h.basis).posDef).smul h.width_pos

private theorem Valid.inv_gram : x.gram⁻¹ = (x.w : ℝ)⁻¹ • (x.Bᵀ * x.B).map (↑) := by
  rw [gram, Matrix.inv_smul_of_ne h.width_pos.ne',
    show (map _ Rat.cast)⁻¹ = _ from inv_map_ringHom (Rat.castHom ℝ) _, dualB, transpose_transpose,
    transpose_nonsing_inv, ← Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv (x.Bᵀ * x.B) h.basis.posDef.isUnit_det]
  rfl

theorem Valid.dualLaw_gram : dualLaw x.gram 0 = gauss x.B √x.w := by
  rw [gauss_eq_formLaw, sq_sqrt h.width_pos.le, dualLaw, h.inv_gram]

theorem Valid.formLaw_fine : formLaw ((2 : ℝ) • fine x.modulus x.gram) 0 = gauss x.fineBasis (1 / (2 * √x.w)) := by
  rw [gauss_eq_formLaw, gram, div_pow, mul_pow, sq_sqrt h.width_pos.le]
  congr 1
  ext
  simp [fineBasis]
  ring

/-- The points of `L*/R` of norm less than `d`. -/
theorem Valid.mem_cut {a : Coef n} :
    a ∈ cut (fine x.modulus x.gram) ↔ ‖toSpace (point x.fineBasis a)‖ < √n / (√2 * √x.w) := by
  rw [cut, Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul, quad_gram, Fintype.card_fin,
    ← sqrt_mul zero_le_two, ← sqrt_div n.cast_nonneg, lt_sqrt (norm_nonneg _), lt_div_iff₀ (by positivity),
    fineBasis, point, point, smul_mulVec, toSpace_smul, norm_smul]
  simp only [Rat.cast_inv, Rat.cast_natCast, norm_inv, norm_natCast]
  ring_nf

/-- `R ≥ 2^(3n) λ_n(L*)` after the scaling by `√n/d = √(2 w) ≤ 2 √w`, with room for the precision `k`. -/
theorem Valid.le_modulus : 2 ^ (3 * n + 2 * x.k + 12) * (successiveMinimum (latticeOf (dualB x.B)) n * (2 * √x.w)) <
    x.modulus := by
  have inverse : leafCount x.B⁻¹ ≤ x.size := by simp [size, leafCount]; omega
  have row (i) : leafCount (x.B⁻¹ i) ≤ x.size :=
    (leafCount_apply_le (δ := fun _ => RatVector n) (x.B⁻¹ : RatMatrix n n) i).trans inverse
  have last : successiveMinimum (latticeOf (dualB x.B)) n ≤ 2 ^ (2 * x.size) := by
    refine (isBasis_dualB h.basis).lam_le le_rfl (by positivity) fun i => (norm_pt_le_leafCount _).trans ?_
    exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left 2 (row i))
  have square : (x.w : ℝ) ≤ 2 ^ x.size := by
    have bound := rat_abs_le_of_leafCount (x := x.w) (b := x.size) (by simp [size, leafCount]; omega)
    exact_mod_cast (le_abs_self _).trans bound
  have width : √x.w ≤ 2 ^ x.size := by
    rw [sqrt_le_left (by positivity)]
    exact square.trans (le_self_pow₀ (one_le_pow₀ one_le_two) two_ne_zero)
  calc _ ≤ 2 ^ (3 * n + 2 * x.k + 12) * (2 ^ (2 * x.size) * (2 * 2 ^ x.size) : ℝ) := by gcongr
    _ = 2 ^ (3 * n + 2 * x.k + 13 + 3 * x.size) := by ring
    _ < _ := by
        rw [modulus, log, logOf, Nat.cast_pow, Nat.cast_ofNat]
        exact pow_lt_pow_right₀ one_lt_two (by omega)

/-- Lemma 3.12 applies. -/
theorem Valid.wide : 2 ^ (2 * n + (n + 2 * x.k + 12)) * successiveMinimum (latticeOf x.fineBasis) n <
    √(1 / (4 * x.w) : ℚ) := by
  have pos : (0 : ℝ) < x.modulus := mod_cast modulus_pos
  rw [sqrt_width, fineBasis, latP_smul, Euclid.lam_smul (isLat_latP _), Rat.cast_inv, Rat.cast_natCast,
    abs_of_pos (inv_pos.2 pos), lt_div_iff₀ (by positivity), mul_left_comm _ _⁻¹, mul_assoc _⁻¹, inv_mul_lt_one₀ pos,
    mul_assoc, show 2 * n + (n + 2 * x.k + 12) = 3 * n + 2 * x.k + 12 by omega]
  exact h.le_modulus

omit h in
theorem fits : CoordFits x.bits x.fineBasis (1 / (4 * x.w)) := by
  rw [bits]
  exact coordFits_coordBits ..

/-- The first register holds the points of norm less than `d`. -/
theorem Valid.val_red (a) (ha : a ∈ cut (fine x.modulus x.gram)) : Words.val (w := x.width) (residueOf _ a) = a := by
  have radius : √n / (√2 * √x.w) ≤ 2 * √n * √(1 / (4 * x.w) : ℚ) := by logs
  exact fits.val_red h.isBasis_fine ((h.mem_cut.1 ha).le.trans radius)

theorem Valid.injOn (promise : x.Promise) : (cut (fine x.modulus x.gram)).InjOn (residueOf x.modulus) :=
  have : NeZero x.modulus := ⟨modulus_pos.ne'⟩
  injOn_cut h.posDef_gram fun c hc => by
    have short := Euclid.lam_one_le (point_mem (dualB x.B) c) fun e =>
      hc (by rw [← latCoef_point (isBasis_dualB h.basis) c, toSpace_eq_zero.1 e]; ext; simp [latCoef])
    have long := ((le_div_iff₀ two_pos).1 promise).trans short
    rw [quad_gram, Fintype.card_fin]
    calc (2 * n : ℝ) = x.w * (√n / (√2 * √x.w) * 2) ^ 2 := by
          simp only [mul_pow, div_pow, sq_sqrt n.cast_nonneg, sq_sqrt zero_le_two, sq_sqrt h.width_pos.le]
          field
      _ ≤ _ := by gcongr

omit h in
private theorem point_offset (t : Words n x.log) (c : Coef n) :
    point x.B (offset t c) = (point x.B fun i => (t i).val) - point ((x.modulus : ℚ) • x.B) c := by
  rw [point, point, point, smul_mulVec, ← mulVec_smul, ← mulVec_sub]
  exact congrArg _ (funext fun i => by simp [offset, modulus])

/-- As `λ₁(R L) = R λ₁(L) ≥ R/λ_n(L*) ≥ 2^(3n)`, Babai's algorithm recovers the short points. -/
theorem Valid.recover_red (y) (hy : y ∈ cut (coarse x.gram)) : x.recover (residueOf _ y) = y := by
  have hL := isLat_latP x.B
  have short : ‖toSpace (point x.B y)‖ ≤ √n * (2 * √x.w) := by
    have square : _ = quad ((x.Bᵀ * x.B).map (↑)) fun i => (y i : ℝ) :=
      (norm_pt_mulVec_sq x.B fun i => y i).trans (quad_map (Rat.castHom ℝ) _ _).symm
    simp only [cut, Set.mem_ofPred_eq, h.inv_gram, map_smul, Pi.smul_apply, smul_eq_mul, Fintype.card_fin,
      ← square] at hy
    have norm_sq : ‖toSpace (point x.B y)‖ ^ 2 < n * (2 * x.w) := by
      rwa [← mul_assoc, one_div, ← mul_inv, inv_mul_lt_iff₀' (by positivity)] at hy
    logs
  have dual := Euclid.one_le_lam_mul_lam_dual hL (i := 1) (j := n) (h.pos.trans h.basis.rk_latP.ge) h.basis.rk_latP.ge
    (by rw [h.basis.rk_latP]; omega)
  have last : 0 < successiveMinimum (latticeOf (dualB x.B)) n := (isBasis_dualB h.basis).lam_pos h.pos le_rfl
  rw [← h.basis.lat_inv_transpose, ← dualB] at dual
  have far : 2 ^ (3 * n) * (2 * √x.w) < successiveMinimum (latticeOf ((x.modulus : ℚ) • x.B)) 1 :=
    calc _ = 2 ^ (3 * n) * (successiveMinimum (latticeOf (dualB x.B)) n * (2 * √x.w)) /
      successiveMinimum (latticeOf (dualB x.B)) n := by field_simp
      _ < x.modulus / successiveMinimum (latticeOf (dualB x.B)) n := by
          gcongr
          refine h.le_modulus.trans_le' ?_
          gcongr
          exacts [one_le_two, by omega]
      _ ≤ x.modulus * successiveMinimum (latticeOf x.B) 1 := by
          rw [div_le_iff₀ last, mul_assoc]
          exact le_mul_of_one_le_right x.modulus.cast_nonneg dual
      _ = _ := by rw [latP_smul, Euclid.lam_smul hL, Rat.cast_natCast, Nat.abs_cast]
  rw [recover, nearest_eq (h.basis.smul (mod_cast modulus_pos.ne')) (c := fun i => -(y i / (2 ^ x.log : ℕ))),
    offset_red]
  rw [gap, ← map_sub toSpace, ← point_offset, offset_red]
  calc _ ≤ 2 ^ (n + 1) * (2 ^ n * (2 * √x.w)) := by
        grw [short, sqrt_natCast_le n, n.cast_le_two_pow]
        gcongr
        exact sqrt_le_self_iff.2 (.inr one_le_two)
    _ = 2 ^ (2 * n + 1) * (2 * √x.w) := by ring
    _ ≤ 2 ^ (3 * n) * (2 * √x.w) := by
        gcongr
        exacts [one_le_two, by have := h.pos; omega]
    _ < _ := far

theorem Valid.output_recover (t : Words n x.log) : x.Output (x.recover t) := fun i => by
  have hR := h.basis.smul (c := x.modulus) (mod_cast modulus_pos.ne')
  have residue : ‖toSpace (point x.B fun i => (t i).val)‖ ≤ 2 ^ n * 2 ^ (x.log + x.size + n) := by
    refine (norm_pt_le_sum _).trans ((Finset.sum_le_card_nsmul _ _ (2 ^ (x.log + x.size + n)) fun j _ => ?_).trans ?_)
    · exact_mod_cast (abs_mulVec_lt (T := x.B) (by simp [size, leafCount]) (fun j => by
        beta_reduce
        exact_mod_cast (t j).val_lt.le) j).le
    · rw [Finset.card_fin, nsmul_eq_mul]
      gcongr
      exact n.cast_le_two_pow
  have babai := hR.norm_babai_lllOf_le (point x.B fun i => (t i).val)
  have short : ‖toSpace (point x.B (x.recover t))‖ ≤ 2 ^ (x.log + x.size + 3 * n) := by
    rw [recover, point_offset, nearest, point_latCoef hR (hR.latP_lllOf.le (babai_mem _ _)), map_sub toSpace,
      norm_sub_rev]
    have factor : (2 : ℝ) ^ (n / 2 : ℝ) ≤ 2 ^ n := by logs
    grw [babai, distanceTo_le (zero_mem _), zero_sub, norm_neg, residue, factor]
    exact le_of_eq (by ring)
  have entry (j) : |point x.B (x.recover t) j| ≤ 2 ^ (x.log + x.size + 3 * n) := by
    have le_norm := (PiLp.norm_apply_le (toSpace (point x.B (x.recover t))) j).trans short
    rw [castPoint_apply, eq_ratCast, norm_eq_abs] at le_norm
    exact_mod_cast le_norm
  have coefficient := abs_mulVec_lt (T := x.B⁻¹) (β := x.size) (by simp [size, leafCount]; omega) entry i
  rw [point, inv_mulVec_cancel _ h.basis.det_ne_zero.isUnit,
    show x.log + x.size + 3 * n + x.size + n = x.log + 2 * x.size + 4 * n by omega] at coefficient
  exact_mod_cast coefficient.le

omit h in
theorem good_fourier : (ByBits.fourier x.acc x.log (Fin n)).Good (1 / 2 ^ (x.k + 2)) :=
  (ByBits.good_fourier _).mono (by logs [acc])

omit h in
theorem after_unitary : IsUnitary x.after := (Regev.good_onSecond (good_fourier (x := x))).op

/-- The state is close to `∑ ρ(x) |x, x mod 𝒫(L*)⟩`; `p` bounds the probability of `‖x‖ ≥ d`. -/
theorem Valid.exists_before_near : nsq x.before = 1 ∧ ∃ χ, nsq χ = 1 ∧ ∀ p,
    (gauss x.fineBasis (1 / (2 * √x.w))).prob (cut (fine x.modulus x.gram))ᶜ ≤ p →
      knorm (x.before - paired x.log x.width x.gram χ) ≤ 3 / 2 ^ n + 1 / 2 ^ (x.k + 2) + √(2 * p) := by
  obtain ⟨unit, ν, near⟩ := gap_coordState_le h.pos h.isBasis_fine h.wide fits
  refine ⟨(nsq_mulVec_of_isometry _ (funMatrix_isometry attach_injective) _).trans unit, squareRootState ν, nsq_root ν,
    fun p hp => knorm_attach_sub_le (near.trans ?_) ?_⟩
  · have : (n : ℝ) ≤ 2 ^ n := mod_cast n.lt_two_pow_self.le
    rw [stateErr, show n + (n + 2 * x.k + 12) = 2 * (n + (x.k + 2) + 4) by omega, pow_mul, sq_sqrt zero_le_two]
    refine add_le_add_right ?_ _
    calc (_ : ℝ) ≤ 16 * 2 ^ n / 2 ^ (n + (x.k + 2) + 4) := by gcongr; norm_num
      _ = _ := by field_simp; ring
  · rw [sqrt_width, ← h.formLaw_fine, PMF.tv_comm]
    exact (PMF.tv_given ..).trans (h.formLaw_fine ▸ hp)

theorem Valid.isometry_before : (replicateCol Unit x.before)ᴴ * replicateCol Unit x.before = 1 :=
  isometry_replicateCol h.exists_before_near.1

omit h in
theorem IsRun.output {C K} (run : x.IsRun C K) (h : x.Valid) : ∀ c ∈ K.support, x.Output c := by
  obtain ⟨W, _, _, _, V, ω, out, -, rfl⟩ := run
  intro c hc
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
  exact h.output_recover _

omit h in
/-- The distribution of the output; the oracle is a circuit that may err. -/
theorem IsRun.tv_le {C K} (run : x.IsRun C K) (h : x.Valid) (promise : x.Promise) : K.totalVariation (gauss x.B √x.w) ≤
    √(2 * miss (dualB x.B) x.modulus (1 / (2 * √x.w)) C) + 9 / 2 ^ n + 1 / 2 ^ (x.k + 1) := by
  have root : √(2 * 4⁻¹ ^ n) ≤ 1.5 / 2 ^ n := by logs
  have square : 5 * (4⁻¹ : ℝ) ^ n ≤ 3 / 2 ^ n := by logs
  obtain ⟨W, _, _, _, V, ω, out, run, rfl⟩ := run
  obtain ⟨unit, χ, hχ, first⟩ := h.exists_before_near
  have tail := h.formLaw_fine ▸ pr_cut_compl_le (posDef_fine (M := 2 ^ x.log) h.posDef_gram)
  rw [Fintype.card_fin] at tail
  have wrong : ((truncLaw (fine x.modulus x.gram)).expectation fun a => (C (x.target (residueOf _ a))).prob
      {fun i => -(a i / x.modulus)}ᶜ) ≤ miss (dualB x.B) x.modulus (1 / (2 * √x.w)) C + 4⁻¹ ^ n := by
    simp only [← residue_eq]
    refine (PMF.ex_le_add_tv _ _ (fun _ => PMF.pr_nonneg ..) fun _ => PMF.pr_le_one ..).trans (add_le_add_right ?_ _)
    rw [truncLaw, h.formLaw_fine]
    exact (PMF.tv_given ..).trans tail
  have steps := (tv_around_le h.posDef_gram h.pos (h.injOn promise) h.val_red hχ unit (first _ tail) run good_fourier
    (ByBits.ideal_fourier _) h.recover_red).2
  rw [h.dualLaw_gram] at steps
  refine steps.trans ((add_le_add_left (add_le_add_right
    (sqrt_le_sqrt (mul_le_mul_of_nonneg_left wrong zero_le_two)) _) _).trans ?_)
  grw [mul_add, Crypto.sqrt_add_le, root, square]
  exact le_of_eq (by ring)

end Query

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} {Ξ : Γ.ι → Type} {x : ∀ i, Query (n i) (Ξ i)}

theorem poly_query [∀ i, Enc (Ξ i)] {B : ∀ i, RatMatrix (n i) (n i)} {w : Γ.ι → ℚ} {k : Γ.ι → ℕ} {ξ : ∀ i, Ξ i}
    (hB : Poly Γ B) (hw : Poly Γ w) (hk : PolyU Γ k) (hξ : Poly Γ ξ) :
    Poly Γ fun i => (⟨B i, w i, k i, ξ i⟩ : Query (n i) (Ξ i)) := by poly

theorem poly_parts [∀ i, Enc (Ξ i)] (hx : Poly Γ x) : (Poly Γ fun i => (x i).B) ∧ (Poly Γ fun i => (x i).w) ∧
    (PolyU Γ fun i => (x i).k) ∧ Poly Γ fun i => (x i).ξ :=
  have h : Poly Γ fun i => ((x i).B, (x i).w, UnaryNumber.mk (x i).k, (x i).ξ) := hx.of_enc fun _ => rfl
  ⟨h.fst, h.snd.fst, h.snd.snd.fst, h.snd.snd.snd⟩

theorem poly_head [∀ i, Enc (Ξ i)] (hx : Poly Γ x) : Poly Γ fun i => (x i).head :=
  have ⟨hB, hw, hk, _⟩ := poly_parts hx
  poly_query hB hw hk .unit

variable (hx : Poly Γ fun i => (x i).head)
include hx

theorem head_parts : (Poly Γ fun i => (x i).B) ∧ (Poly Γ fun i => (x i).w) ∧ PolyU Γ fun i => (x i).k :=
  have ⟨hB, hw, hk, _⟩ := poly_parts hx
  ⟨hB, hw, hk⟩

theorem polyU_rank : PolyU Γ n := (head_parts hx).1.enum_of_matrix.un

private theorem polyU_size (inverse : Poly Γ fun i => (x i).B⁻¹) : PolyU Γ fun i => (x i).size :=
  have ⟨hB, hw, _⟩ := head_parts hx
  (hB.mk (inverse.mk hw)).un_leafCount

private theorem polyU_log_of (inverse : Poly Γ fun i => (x i).B⁻¹) : PolyU Γ fun i => (x i).log := by
  have := polyU_rank hx
  have := polyU_size hx inverse
  have := (head_parts hx).2.2
  poly [Query.log, Query.logOf]

theorem polyU_log : PolyU Γ fun i => (x i).log := polyU_log_of hx (head_parts hx).1.matrix_inv

theorem poly_modulus : Poly Γ fun i => (x i).modulus :=
  (Poly.const 2).nat_pow (polyU_log hx)

/-- `R` is computed from the basis of `L*`. -/
theorem poly_modulus_of_dual (hD : Poly Γ fun i => dualB (x i).B) : Poly Γ fun i => (x i).modulus :=
  (Poly.const 2).nat_pow (polyU_log_of hx (hD.transpose_sq.congr fun _ => transpose_transpose _))

/-- The outputs are small. -/
theorem small_output : Small Γ (fun i => Coef (n i)) fun i => (x i).Output :=
  have hn := (polyU_rank hx).bd
  have size := polyU_size hx (head_parts hx).1.matrix_inv
  Small.finPi hn (.int_abs_le_two_pow (by poly [polyU_log]))

end

namespace IsStep

variable {ok : Query n Ξ → Prop} {C : Ξ → RatVector n → PMF (Coef n)} {K : Query n Ξ → PMF (Coef n)} (h : IsStep ok C K)
include h

theorem tv_le (x) (hx : ok x) (promise : x.Promise) :
    (K x).totalVariation (gauss x.B √x.w) ≤ √(2 * x.fail C) + 9 / 2 ^ n + 1 / 2 ^ x.k := by
  obtain ⟨C', near, run⟩ := h.run x hx
  have close := miss_le_add (g := 1 / (2 * √x.w)) fun a => near _ ⟨a, rfl⟩
  have split := Crypto.sqrt_add_le (2 * x.fail C) ((1 / 2 ^ (x.k + 1)) ^ 2)
  rw [sqrt_sq (by positivity), show ((1 : ℝ) / 2 ^ (x.k + 1)) ^ 2 = 2 * (1 / 2 ^ (2 * x.k + 3)) by ring] at split
  have : √(2 * miss (dualB x.B) x.modulus (1 / (2 * √x.w)) C') ≤ _ :=
    (sqrt_le_sqrt (by rw [Query.fail]; linarith)).trans split
  linarith [run.tv_le (h.valid x hx) promise, show (1 : ℝ) / 2 ^ x.k = 2 * (1 / 2 ^ (x.k + 1)) by ring]

variable {B : RatMatrix n n} {w : ℚ} {k : ℕ} {μ : PMF Ξ} (hok : ∀ ξ ∈ μ.support, ok ⟨B, w, k, ξ⟩)
include hok

/-- The decoder may depend on data `ξ ∼ μ`; only its failure on Gaussian offsets matters. -/
theorem ex_tv_le_miss (promise : √n / (√2 * √w) ≤ successiveMinimum (latticeOf (dualB B)) 1 / 2) :
    (μ.expectation fun ξ => (K ⟨B, w, k, ξ⟩).totalVariation (gauss B √w)) ≤
      √(2 * miss (dualB B) (Query.modulus ⟨B, w, k, ()⟩) (1 / (2 * √w)) fun y => μ.bind (C · y)) + 9 / 2 ^ n +
        1 / 2 ^ k := by
  let f ξ := 2 * miss (dualB B) (Query.modulus ⟨B, w, k, ()⟩) (1 / (2 * √w)) (C ξ)
  have nonneg (ξ) : 0 ≤ f ξ := mul_nonneg zero_le_two (miss_nonneg _)
  have bounded : PMF.Bdd f := .of_mem_Icc fun ξ => ⟨nonneg ξ, mul_le_mul_of_nonneg_left (miss_le_one _) zero_le_two⟩
  calc _ ≤ (μ.expectation fun ξ => √(f ξ)) + (9 / 2 ^ n + 1 / 2 ^ k) :=
        PMF.ex_le_ex_add fun ξ hξ => (h.tv_le _ (hok ξ hξ) promise).trans_eq (add_assoc ..)
    _ ≤ _ := by
        rw [add_assoc, ← ex_miss, ← PMF.ex_const_mul]
        gcongr
        exact PMF.ex_sqrt_le nonneg

/-- Reg09 Lemma 3.14, the law. The printed radius is `d₀ = √n/(√2 √w)`; a decoder up to `d ≥ d₀/√2`, but for `δ`,
suffices. -/
theorem ex_tv_le (lt : √n / (√2 * √w) < successiveMinimum (latticeOf (dualB B)) 1 / 2) (le : √n / (2 * √w) ≤ d)
    (hC : Decodes (dualB B) d δ fun y => μ.bind (C · y)) :
    (μ.expectation fun ξ => (K ⟨B, w, k, ξ⟩).totalVariation (gauss B √w)) ≤ √(2 * δ) + 11 / 2 ^ n + 1 / 2 ^ k := by
  obtain ⟨ξ, hξ⟩ := μ.support_nonempty
  obtain ⟨-, hB, hw⟩ := h.valid _ (hok ξ hξ)
  have hδ := hC.nonneg (le_trans (by positivity) le)
  have missed := hC.miss_le (isBasis_dualB hB) (Query.modulus_pos (x := ⟨B, w, k, ()⟩)) (g := 1 / (2 * √w))
    (by positivity) (by rwa [mul_one_div])
  have tail : 2 * (1 / 4 ^ n : ℝ) ≤ (2 / 2 ^ n) ^ 2 := by logs
  grw [h.ex_tv_le_miss hok lt.le, missed, mul_add, tail, Crypto.sqrt_add_le,
    sqrt_sq (by positivity)]
  exact le_of_eq (by ring)

end IsStep

end QL.Reg09
