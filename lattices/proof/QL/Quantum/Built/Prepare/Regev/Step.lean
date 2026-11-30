/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Circuit
public import QL.Quantum.Built.Prepare.Klein
public import QL.Quantum.Built.Prepare.Fourier
import QL.Quantum.Built.Prepare.KleinOp
import QL.Quantum.Stages.Rules.Forms
import QL.Data.Matrix.Basic
public import QL.Quantum.Built.Prepare.Regev.Window
import QL.Num.Logs.Basic
import QL.LinAlg.Form.Rational

/-! # P01 Construction B.1 and Proposition B.2 in coordinates (the quantum step of Section 13.1)

The circuit `𝒞` enters through the distribution `K t` of its output on the coset `t`. -/

public section

namespace QL.Regev

open Real Matrix Crypto Crypto.Quantum QL.Ket
open scoped Kronecker

/-! Shortcuts: the search for these instances on nested registers exceeds its size limit. -/

instance {n : ℕ} : DecidableEq (Bits n) := inferInstance
instance {n : ℕ} : Fintype (Bits n) := inferInstance
noncomputable instance {m K : ℕ} {aSq ε : ℚ} : DecidableEq (KleinAnc m aSq ε K) := inferInstance
noncomputable instance {m K : ℕ} {aSq ε : ℚ} : Fintype (KleinAnc m aSq ε K) := inferInstance
noncomputable instance {m K : ℕ} {aSq ε : ℚ} : Enc (KleinAnc m aSq ε K) := inferInstance

namespace Size

variable (s : Size)

/-- For each coset the distribution of the output of a circuit `𝒞`. -/
abbrev Kernel : Type := Words s.m s.log → PMF (Option (Words s.m s.errWidth))

/-- `P(z)` for `z = x / M`. -/
noncomputable abbrev success (K : s.Kernel) (x : Fin s.m → ℤ) : ℝ := Regev.success Words.val K x

variable {s} {W : Type}

theorem subtract_injective (out : Words s.m s.log → W → Option (Words s.m s.errWidth)) (w : W) :
    (subtract out · w).Injective := fun _ _ e => by
  simp only [subtract, Short.minus, Short.second] at e
  grind

variable (s) in
/-- The basis state `|y⟩ ⊗ |0⟩`. -/
@[expose] def final [Zero W] (y : Words s.m s.outWidth) : s.Regs × W := ((0, y), 0)

variable (s)

theorem outWidth_le : s.outWidth ≤ 3 * s.bits + 6 := by
  have := logMod_le s.bits
  rw [outWidth, log]; omega

theorem val_widen (x : Words s.m s.errWidth) : (s.widen x).val = x.val := Words.val_red fun i => by
  have := (Nat.le_div_iff_mul_le two_pos).1 (x i).natAbs_valMinAbs_le
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this.trans_lt (Nat.pow_lt_pow_right one_lt_two (by rw [width]; omega))

/-- The point `x / M` differs from the representative of its coset by a point of `Λ`. -/
theorem div_eq_target_add (x : Fin s.m → ℤ) : (fun i => (x i : ℚ) / 2 ^ s.log) =
    s.target (residueOf _ x) + fun i => ((x i / (2 ^ s.log : ℕ) : ℤ) : ℚ) := by
  funext i
  have e := ZMod.val_intCast (n := 2 ^ s.log) (x i)
  have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv (x i) (2 ^ s.log : ℕ))
  rw [← e] at this
  push_cast at this
  simp only [target, residueOf, Pi.add_apply, ← this]
  field_simp
  norm_num

theorem val_scale {x : Fin s.m → ℤ} (h : ∀ i, |x i| * 2 < 2 ^ s.errWidth) :
    (s.scale fun i => (x i : ℚ) / 2 ^ s.log).val = x := by
  simpa [scale, mul_div_cancel₀] using Words.val_red h

/-- `P(z)` for a circuit that returns the rational coordinates of `z`. -/
theorem le_success (D : Words s.m s.log → PMF (Option (Fin s.m → ℚ))) {x : Fin s.m → ℤ}
    (h : ∀ i, |x i| * 2 < 2 ^ s.errWidth) : (D (residueOf _ x)).real (some fun i => (x i : ℚ) / 2 ^ s.log) ≤
      s.success (fun t => (D t).map (Option.map s.scale)) x := by
  rw [success, Regev.success, PMF.pr_map]
  refine (PMF.pr_singleton ..).ge.trans (PMF.pr_mono _ ?_)
  rintro _ rfl
  exact congrArg some (s.val_scale h)

end Size

namespace Step

variable (s : Step) {W : Type}

/-- The Gram matrix over `ℝ`. -/
abbrev gramR : Matrix (Fin s.m) (Fin s.m) ℝ := s.gram.map (↑)

/-- The discrete Gaussian of width `1` and center `c` on the dual lattice, on the integers `⟨y, e_i⟩`. -/
@[expose] noncomputable def law : PMF (Fin s.m → ℤ) := dualLaw s.gramR fun i => s.c i

/-- The number `δ_𝒞` of (13.1), in coordinates. -/
@[expose] noncomputable def miss (K : s.Kernel) : ℝ := Regev.miss Words.val K s.gramR

/-- The number `δ_Λ` of (13.1), in coordinates. -/
@[expose] noncomputable def mass : ℝ := formMass s.gramR 0 - 1

/-- Operation 1: the superposition and the phase. -/
@[expose] noncomputable def prep : Apx (Words s.m s.width × s.Anc) (Words s.m s.width × s.Anc) Spare :=
  ((ByBits.turnTo s.acc s.angle).left _).mul (.exact (kleinOp _ _ _ _ s.fine (1 / 4)))

/-- Operations 1 and 2. -/
@[expose] noncomputable def before : Matrix s.Regs s.Regs ℂ := (load (fun z => residueOf _ z.val) s.prep).op ⊗ₖ 1

/-- Operations 4 and 5. -/
@[expose] noncomputable def after : Matrix s.Regs s.Regs ℂ :=
  funMatrix s.unfold * (onSecond _ _ (ByBits.fourier s.acc s.log (Fin s.m))).op ⊗ₖ 1

/-- The hypotheses of Construction B.1. -/
@[sign] structure Input : Prop where
  posDef : s.gram.PosDef
  eps_pos : 0 < s.ε
  eps_le : s.ε ≤ 1 / 2
  len_le : leafCount (s.gram, s.c, s.ε) ≤ s.bits

/-- The same, for a lattice of positive rank. -/
structure Valid : Prop extends s.Input where
  pos : 1 ≤ s.m

/-- The assertions of the first sentence after Construction B.1. -/
structure Applies : Prop where
  rank_le : s.m ≤ s.bits
  diag_le : ∀ i, s.gramR i i ≤ 2 ^ s.bits
  superposition : KleinData (s.bits + 1) (s.ε / 2 ^ 5) s.fine (1 / 4)
  error_le : 5 * s.m * exp (-π * (s.bits + 1)) ≤ (2 ^ s.bits)⁻¹ / 2 ^ 5
  le_eps : ((2 : ℝ) ^ s.bits)⁻¹ / 2 ^ 5 ≤ s.ε / 2 ^ 5

variable [Fintype W] [DecidableEq W] (K : s.Kernel) (V : Words s.m s.log → Matrix W W ℂ)
  (out : Words s.m s.log → W → Option (Words s.m s.errWidth))

/-- P01 Construction B.1: the unitary circuit of the operations 1 to 5. `V t` is `𝒞°` on the coset `t`, `W` are its
qubits outside the input register, and `out` reads its output register. -/
@[expose] noncomputable def op : Matrix (s.Regs × W) (s.Regs × W) ℂ :=
  around s.after (fun r => V r.1.second) (Size.subtract out) s.before

/-- `V` is the unitary circuit `𝒞°`, and `out` reads its output. -/
abbrev Coherent [Zero W] : Prop := Dilates K V (ket 0) out

/-- `μ` is the distribution of the content of the register of `y` at the end of the circuit, for some unitary form of
`𝒞`. -/
@[expose] def IsLaw (μ : PMF (Words s.m s.outWidth)) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Zero W) (V : _ → Matrix W W ℂ) (out : _),
    s.Coherent K V out ∧ μ = (born (s.op V out *ᵥ ket 0)).map (·.1.2)

/-- The circuit is unitary; the state at its end and the distribution of `y` are within `δ` of the Gaussian ones. -/
structure Within [Zero W] (δ : ℝ) : Prop where
  unitary : IsUnitary (s.op V out)
  state : gap s.final Words.val (s.op V out *ᵥ ket 0) (squareRootState s.law) ≤ δ
  law : ((born (s.op V out *ᵥ ket 0)).map fun r => r.1.2.val).totalVariation s.law ≤ δ

/-- For every unitary form of `𝒞`, the state and the distribution of `y` are within `ε` of the Gaussian ones. -/
@[expose] def Samples : Prop := ∀ ⦃W : Type⦄ [Fintype W] [DecidableEq W] [Zero W] ⦃V : _ → Matrix W W ℂ⦄ ⦃out⦄,
  s.Coherent K V out → s.Within V out s.ε

/-- The hypotheses of Proposition B.2 on the errors, and `2 δ_𝒞 + 3 δ_Λ ≤ ε²/4`. -/
structure Rare : Prop where
  miss : s.miss K ≤ 1 / 2
  mass : s.mass ≤ 1 / 3
  sum : 2 * s.miss K + 3 * s.mass ≤ s.ε ^ 2 / 4

/-- `δ_𝒞 ≤ δ + Pr[A]` if `P(z) ≥ 1 - δ` outside `A`. -/
theorem miss_le {δ : ℝ} (hδ : 0 ≤ δ) {A : Set (Fin s.m → ℤ)} (h : ∀ x ∉ A, 1 - δ ≤ s.success K x) :
    s.miss K ≤ δ + (fineLaw (2 ^ s.log) s.gramR).prob A :=
  tsum_miss_le _ (fun _ => PMF.pr_nonneg ..) hδ h

/-! ## The operators of the circuit as it is printed -/

theorem mat_prepare : s.prepare.mat = s.before := by
  have phase : (Staged.onSnd fun x : (Words s.m s.width × s.Anc) × Words s.m s.log =>
      ByBits.phaseShift s.acc (s.angle x.1.1)).mat =
        (((ByBits.turnTo s.acc s.angle).left s.Anc).left (Words s.m s.log)).op := by
    ext
    simp [← ByBits.mat_phaseShift, Apx.left, Apx.conj, Apx.ctl, Ket.ctl, Prod.ext_iff, ← ite_and, and_comm]
  have idle : (s.prep.left (Words s.m s.log)).op =
      (((ByBits.turnTo s.acc s.angle).left s.Anc).left _).op * (kleinOp _ _ _ _ s.fine (1 / 4) ⊗ₖ 1) ⊗ₖ 1 := by
    have still (U : Matrix (Words s.m s.width × s.Anc) (Words s.m s.width × s.Anc) ℂ) :
        (U ⊗ₖ 1) ⊗ₖ 1 = ((Apx.exact (N := Spare) U).left (Words s.m s.log)).op := by
      ext
      simp [Apx.left, Apx.conj, Apx.ctl, Apx.exact, Ket.ctl, one_apply, ← ite_and, and_comm]
    simp only [still, prep, Apx.left, Apx.conj, Apx.ctl, Apx.mul, submatrix_mul_equiv, ctl_mul]
  simp only [prepare, Staged.mat_onFst_const, Staged.mat_tidy, Staged.mat_seq, Staged.mat_writes,
    mat_superposition, phase, before, load, Apx.mul, Apx.exact, idle, Matrix.mul_assoc]

theorem mat_finish : s.finish.mat = s.after := by
  rw [finish, Staged.mat_clean_seq]
  simp only [Staged.mat_onFst_const, Staged.mat_tidy, Staged.mat_seq, Staged.mat_writes,
    Staged.mat_through, Staged.mat_onSnd, ByBits.mat_fourierTransform]
  rfl

theorem mat_circuit (V : Words s.m s.log → Staged W W) (out) :
    (s.circuit V out).mat = s.op (fun t => (V t).mat) out := by
  simp only [circuit, Staged.mat_onFst_const, Staged.mat_seq, Staged.mat_writes, Staged.mat_adj, Staged.mat_onSnd,
    Staged.mat_clean, one_kronecker_one, Matrix.mul_one, mat_prepare, mat_finish, op, around, erase, Matrix.mul_assoc]

theorem mat_regev [Zero W] (V : Words s.m s.log → Staged W W) (out) :
    ((regev s V 0 out).mat · ()) = s.op (fun t => (V t).mat) out *ᵥ ket 0 := by
  ext r
  rw [regev, Staged.mat_map_seq, mat_circuit]
  simp [Prod.mk_zero_zero]

variable {s K V out}

theorem Coherent.isLaw [Zero W] (h : s.Coherent K V out) : s.IsLaw K ((born (s.op V out *ᵥ ket 0)).map (·.1.2)) :=
  ⟨W, _, _, _, V, out, h, rfl⟩

variable (s) in
/-- The basis state `|z⟩|t⟩`, with the ancillas of the superposition in the state `a`, for `p = (z, a)`. -/
private abbrev basis (p : Words s.m s.width × s.Anc) (t : Words s.m s.log) : s.Regs := (((p, t), 0), 0)

variable (s) in
/-- The function `f/‖f‖` of Step 1. -/
private noncomputable abbrev wave : (Fin s.m → ℤ) → ℂ := start (2 ^ s.log) s.gramR fun i => s.c i

omit [Fintype W] [DecidableEq W] in
private theorem subtracts : Subtracts s.basis (·.1.second) (fun t w => (out t w).map s.widen) (Size.subtract out) where
  place_inj _ _ _ _ e := ⟨congrArg (·.1.1.1) e, congrArg (·.1.second) e⟩
  read_place _ _ := rfl
  sub_inj := Size.subtract_injective out
  sub_place _ _ _ _ := rfl

private theorem miss_widen (K : s.Kernel) :
    Regev.miss Words.val (fun t => (K t).map (Option.map s.widen)) s.gramR = s.miss K := by
  simp only [miss, Regev.miss, Regev.success, PMF.pr_map, Set.preimage_ofPred_eq, Option.map_map, Function.comp_def,
    s.val_widen]

private theorem gap_rank_zero {w : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A] (μ : PMF (Fin 0 → ℤ)) :
    gap (·, (0 : A)) (Words.val (w := w)) (ket 0) (squareRootState μ) = 0 := by
  have sure (k) : squareRootState μ k = 1 := by
    have := μ.hasSum_real.tsum_eq
    rw [tsum_eq_single k fun _ hk => absurd (Subsingleton.elim ..) hk] at this
    simp [squareRootState, this]
  rw [← sq_eq_zero_iff, gap_sq (Prod.mk_left_injective _) Words.val_injective (hasSum_norm_root_sq _)]
  rw [dotProduct, Fintype.sum_subsingleton _ 0, Function.comp, Prod.mk_zero_zero]
  simp [sure, one_add_one_eq_two]

/-- The register of `y` is empty. -/
private theorem funMatrix_empty {B R Y : Type} [Fintype B] [Fintype R] [DecidableEq R] [DecidableEq Y] [Zero Y]
    (p : B → R) (φ : B → ℂ) : funMatrix (fun b => (p b, (0 : Y))) *ᵥ φ = tensorOfTwo (funMatrix p *ᵥ φ) (ket 0) := by
  rw [tensorOfTwo_ket, mulVec_mulVec, funMatrix_mul]

namespace Input

variable (h : s.Input)
include h

theorem sizes : Sizes (2 ^ s.log) s.gramR s.bits s.ε := by
  have two {b : ℕ} (h : b ≤ s.bits) : (2 : ℚ) ^ b ≤ 2 ^ s.bits := pow_le_pow_right₀ one_le_two h
  have : leafCount s.gram + (leafCount s.c + leafCount s.ε) ≤ s.bits := h.len_le
  have := card_lt_leafCount s.c
  refine ⟨by simp at *; omega, fun i => ?_, ?_, by simpa using Rat.cast_le (K := ℝ).2 h.eps_le, (isLeast_logMod _).1.2⟩
  · rw [gramR, map_apply]
    exact_mod_cast (le_abs_self _).trans ((rat_abs_lt_two_pow_leafCount _).le.trans
      (two ((leafCount_entry_le s.gram i i).trans (by omega))))
  · simpa using inv_two_pow_le_of_leafCount (K := ℝ) (b := s.bits) h.eps_pos (by omega)

theorem posDef_gramR : s.gramR.PosDef := Matrix.posDef_map_ratCast_iff.2 h.posDef

/-- After Construction B.1: `m ≤ β`, `‖e_i‖² ≤ 2^β`, Lemma A.11 applies in operation 1, and
`5 m exp(-π (β + 1)) ≤ 2^(-β)/2⁵ ≤ ε/2⁵`. -/
theorem applies (hm : 1 ≤ s.m) : s.Applies := by
  have pos : s.fine.PosDef := h.posDef.smul (by positivity)
  have hs := h.sizes
  obtain ⟨large, wide⟩ := hs.superposition
  have := h.eps_le
  refine ⟨by simpa using hs.rank_le, hs.diag_le, ⟨pos, by positivity, by linarith, by positivity, ?_, fun i => ?_⟩,
    by simpa using hs.error_le, by gcongr; exact hs.le_eps⟩
  · rw [le_div_iff₀ (by positivity)]
    simpa using large
  · refine (mul_le_mul_of_nonneg_left (gsSq_le_diag pos i) (by positivity)).trans ?_
    rw [← Rat.cast_le (K := ℝ)]
    convert wide i using 1
    · simp [fine, div_eq_inv_mul]
    · norm_num

/-- The bound `prepBits` is that of Lemma A.11 for the data scaled by `M²`, which have the same `kᵢ` and `μ_{ji}`. -/
private theorem fits (hm : 1 ≤ s.m) : KleinFits (s.bits + 1) s.fine (1 / 4) s.prepBits := by
  have hK := (h.applies hm).superposition
  have ne : ((2 ^ s.log) ^ 2 : ℚ)⁻¹ ≠ 0 := by positivity
  have scaled : KleinData (s.bits + 1) (s.ε / 2 ^ 5) s.gram ((2 ^ s.log) ^ 2 / 4) := by
    refine ⟨h.posDef, hK.ε_pos, hK.ε_le, hK.a_pos, hK.a_large, fun i => ?_⟩
    have wide := hK.wide i
    rwa [fine, gsSq_smul ne, mul_left_comm, inv_mul_le_iff₀ (by positivity), mul_one_div] at wide
  have width : leafCount ((2 ^ s.log) ^ 2 / 4 : ℚ) ≤ 4 * 2 + 2 * (2 * s.log) + 8 := by
    refine leafCount_rat_le_of_le (Nat.le_of_dvd (by norm_num) ?_) ?_
    · have den_dvd := Int.natCast_dvd.1 (Rat.den_dvd ((2 ^ s.log) ^ 2) 4)
      rw [Rat.divInt_eq_div] at den_dvd
      push_cast at den_dvd
      exact den_dvd
    · rw [abs_of_nonneg (by positivity), pow_mul']
      exact div_le_self (by positivity) (by norm_num)
  have aSq : leafCount (s.bits + 1 : ℚ) ≤ 4 * 0 + 2 * s.bits + 8 := by
    refine leafCount_rat_le_of_le (mod_cast (Rat.den_natCast (s.bits + 1)).le) ?_
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.lt_two_pow_self
  have short : leafCount s.gram + (leafCount ((2 ^ s.log) ^ 2 / 4 : ℚ) + leafCount (s.bits + 1 : ℚ)) ≤
      3 * s.bits + 4 * s.log + 24 := by
    have : leafCount s.gram + (leafCount s.c + leafCount s.ε) ≤ s.bits := h.len_le
    omega
  have fits_scaled := lem_superposition.fits (β := 3 * s.bits + 4 * s.log + 24) scaled short
  rw [Size.prepBits, fine]
  refine ⟨fun i => le_of_eq_of_le ?_ (fits_scaled.exp i), fun j i => by rw [gsMu_smul ne]; exact fits_scaled.mu j i⟩
  rw [Klein.exponent, Klein.exponent, gsSq_smul ne]
  congr 1
  field_simp

/-- Operation 1, the superposition. -/
theorem superposition : let U := kleinOp (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits s.width s.fine (1 / 4)
    IsUnitary U ∧ gap (·, 0) Words.val (U *ᵥ ket 0) (squareRootState (fineLaw (2 ^ s.log) s.gramR)) ≤ s.ε / 2 ^ 4 := by
  intro U
  obtain hm | hm := s.m.eq_zero_or_pos
  · obtain ⟨⟨m, ε, β, u⟩, G, c⟩ := s
    obtain rfl : m = 0 := hm
    have one : U = 1 := submatrix_one_equiv _
    rw [one, one_mulVec]
    exact ⟨.one, (gap_rank_zero _).trans_le (by positivity)⟩
  obtain ⟨-, -, hK, error_le, le_eps⟩ := h.applies hm
  have near := lem_superposition.distance (w := s.width) hK (h.fits hm) (by rw [Size.width]; omega)
  have law : formLaw (((1 / 4 : ℚ) : ℝ)⁻¹ • s.fine.map (↑)) 0 = fineLaw (2 ^ s.log) s.gramR :=
    congrArg (formLaw · 0) (by ext; simp [fine, div_eq_mul_inv, mul_assoc])
  rw [law] at near
  refine ⟨lem_superposition.unitary hK, near.trans ?_⟩
  push_cast
  linarith

/-- Proof of Proposition B.2, Step 1: the first register represents the differences `z - o` for all `z` in the support
of the state prepared in operation 1 and all contents `o` of the output register other than «none». -/
theorem val_sub {z a}
    (ne : (QL.superposition (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits s.width s.fine (1 / 4)).mat (z, a) 0 ≠ 0)
    (o : Words s.m s.errWidth) : Words.val (z - s.widen o) = Words.val z - o.val := by
  obtain ⟨w, width, out_le, reg_le⟩ : ∃ w, s.width = w + 1 ∧ s.errWidth ≤ w ∧
      kleinReg s.m (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits ≤ w := ⟨_, by rw [Size.width], le_max_left .., le_max_right ..⟩
  have difference : z - s.widen o = residueOf _ (Words.val z - o.val) := by
    funext i
    simp [Size.widen, residueOf, Words.val]
  rw [difference]
  refine Words.val_red fun i => ?_
  have point := ((h.fits i.pos).two_mul_abs_lt (by omega) ne i).trans_le (pow_le_pow_right₀ one_le_two reg_le)
  have output : |o.val i| * 2 ≤ 2 ^ w := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast ((Nat.le_div_iff_mul_le two_pos).1 (o i).natAbs_valMinAbs_le).trans
      (Nat.pow_le_pow_right two_pos out_le)
  calc |Words.val z i - o.val i| * 2 < 2 ^ w * 2 := by
        linarith [abs_sub (Words.val z i) (o.val i), show 2 * |Words.val z i| < 2 ^ w from point]
    _ = 2 ^ s.width := by rw [width, pow_succ]

private theorem good_turn : (ByBits.turnTo s.acc s.angle).Good (s.ε / 2 ^ 4) :=
  ByBits.good_turnTo_of_le s.acc (β := s.bits) (by rw [Size.acc]; omega) h.sizes.le_eps _

private theorem good_prep : s.prep.Good (s.ε / 2 ^ 4) :=
  (h.good_turn.left.mul (.exact h.superposition.1)).mono (add_zero _).le

private theorem good_fourier : (ByBits.fourier s.acc s.log (Fin s.m)).Good (s.ε / 2 ^ 4) :=
  (ByBits.good_fourier s.acc).mono <|
    calc _ ≤ 2 ^ s.log.size * (16 / 2 ^ s.acc : ℝ) := by gcongr; exact_mod_cast s.log.lt_size_self.le
      _ = (2 ^ s.bits)⁻¹ / 2 ^ 4 := by
        rw [Size.acc]
        field
      _ ≤ _ := by gcongr; exact h.sizes.le_eps

/-- P01 Construction B.1, operation 1: the phase is within `ε/2⁴`. -/
theorem approximates_phase : Approximates (Staged.onSnd fun k => ByBits.phaseShift s.acc (s.angle k)).mat
    (diagonal fun k => Complex.exp (2 * π * .I * (s.angle k : ℝ))) (s.ε / 2 ^ 4) := by
  rw [Staged.mat_onSnd, ByBits.mat_phaseShift]
  exact approximates_iff.2 ⟨h.good_turn.op, by simpa [ByBits.turnTo, Apx.aim] using h.good_turn.near⟩

/-- P01 Construction B.1, operation 4: the Fourier transform is within `ε/2⁴`. -/
theorem approximates_fourier :
    Approximates (ByBits.fourierTransform s.acc s.log (Fin s.m)).mat (fourierMatrix (2 ^ s.log) _) (s.ε / 2 ^ 4) := by
  rw [ByBits.mat_fourierTransform, ← ByBits.ideal_fourier s.acc]
  exact approximates_iff.2 ⟨h.good_fourier.op, h.good_fourier.near⟩

theorem before_unitary : IsUnitary s.before := isometry_kronecker_one (good_load _ h.good_prep).op

theorem after_unitary : IsUnitary s.after :=
  mul_isometry (funMatrix_isometry fun _ _ e => by simp only [unfold, Short.second] at e; grind)
    (isometry_kronecker_one (good_onSecond h.good_fourier).op)

theorem op_unitary (hV : ∀ t, IsUnitary (V t)) : IsUnitary (s.op V out) :=
  isometry_around h.after_unitary (isUnitary_erase (fun _ => hV _) (Size.subtract_injective out)) h.before_unitary

omit h in
/-- With the exact phases, operation 1 multiplies `|z⟩` by `exp(2πi ⟨c, z⟩)`. -/
private theorem ideal_prep (p : Words s.m s.width × s.Anc) : (s.prep.ideal *ᵥ ket 0) p =
    phase (2 ^ s.log) (fun i => s.c i) p.1.val *
      (kleinOp (s.bits + 1) (s.ε / 2 ^ 5) s.prepBits s.width s.fine (1 / 4) *ᵥ ket 0) p := by
  rw [prep, Apx.mul, Apx.ideal_left, ← mulVec_mulVec, kronecker_one_mulVec_apply]
  simp [ByBits.turnTo, Apx.aim, Apx.exact, mulVec_diagonal, phase, angle]

/-- With the exact phases, operation 1 ends within `ε/2⁴` of `f/‖f‖`. -/
private theorem gap_prep_le : gap (·, 0) Words.val (s.prep.ideal *ᵥ ket 0) s.wave ≤ s.ε / 2 ^ 4 := by
  refine le_of_eq_of_le ?_ h.superposition.2
  have unimodular (k) : star (phase (2 ^ s.log) (fun i => s.c i) k) * phase (2 ^ s.log) (fun i => s.c i) k = 1 := by
    rw [Complex.star_def, Complex.conj_mul', norm_phase]
    simp
  rw [← sq_eq_sq₀ gap_nonneg gap_nonneg, gap_sq (Prod.mk_left_injective _) Words.val_injective (hasSum_norm_start_sq _),
    gap_sq (Prod.mk_left_injective _) Words.val_injective (hasSum_norm_root_sq _),
    nsq_mulVec_of_isometry _ h.good_prep.ideal, nsq_mulVec_of_isometry _ h.superposition.1]
  congr 3
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Pi.star_apply, Function.comp, ideal_prep, start, star_mul']
  rw [mul_mul_mul_comm, unimodular, one_mul]

/-- Proof of Proposition B.2, Step 1: the state after operation 3 is within `ε/2³` of the unit vector `Υ`. -/
private theorem gapOn_third_le [Zero W] (run : s.Coherent K V out) :
    gapOn Words.val s.basis (erase (fun r => V r.1.second) (Size.subtract out) *ᵥ tensorOfTwo (s.before *ᵥ ket 0)
      (ket 0))
      (uncomputed Words.val V (ket 0) (fun t w => (out t w).map s.widen) s.wave) ≤ s.ε / 2 ^ 3 := by
  let loaded := funMatrix (fun p => s.basis p (residueOf _ p.1.val)) *ᵥ s.prep.ideal *ᵥ ket 0
  have phases : knorm (s.before *ᵥ ket 0 - loaded) ≤ s.ε / 2 ^ 4 := by
    have empty :
        loaded = tensorOfTwo (funMatrix (fun p => ((p, residueOf _ p.1.val), 0)) *ᵥ s.prep.ideal *ᵥ ket 0) (ket 0) :=
      funMatrix_empty ..
    rw [before, ← Prod.mk_zero_zero, ket, ← tensorOfTwo_single, kronecker_mulVec_tensorOfTwo, one_mulVec, empty,
      knorm_tensorOfTwo_sub, knorm_eq_sqrt (ket _), nsq_ket, sqrt_one, mul_one]
    linarith [knorm_load_sub_le (fun z => residueOf (2 ^ s.log) z.val) h.good_prep]
  have represents (z) (ne : (s.prep.ideal *ᵥ ket 0) (z, 0) ≠ 0) (t w) :
      Words.val (z - ((out t w).map s.widen).getD 0) =
        z.val - taken Words.val (fun t w => (out t w).map s.widen) (t, w) := by
    have prepared := right_ne_zero_of_mul ((ideal_prep (z, 0)).symm.trans_ne ne)
    rw [mulVec_single_one, ← mat_superposition] at prepared
    rw [taken]
    obtain _ | o := out t w
    · simp
    · simpa [s.val_widen] using h.val_sub prepared o
  have exact_phases := (subtracts.gapOn_erase (run.map fun _ => Option.map s.widen) Words.val_injective
    (hasSum_norm_start_sq fun i => s.c i) represents).trans_le h.gap_prep_le
  have third : knorm (erase (fun r => V r.1.second) (Size.subtract out) *ᵥ tensorOfTwo (s.before *ᵥ ket 0) (ket 0) -
      erase (fun r => V r.1.second) (Size.subtract out) *ᵥ tensorOfTwo loaded (ket 0)) ≤ s.ε / 2 ^ 4 := by
    rwa [← mulVec_sub, knorm_mulVec_of_isometry _ (isUnitary_erase (fun _ => run.unitary _) subtracts.sub_inj),
      knorm_tensorOfTwo_sub, knorm_eq_sqrt (ket _), nsq_ket, sqrt_one, mul_one]
  exact (gap_le_knorm_add _).trans ((add_le_add third exact_phases).trans_eq (by ring))

private theorem val_red_rep (j : Words s.m s.log) :
    Words.val (residueOf (2 ^ s.outWidth) (rep _ s.c j)) = rep _ (fun i => (s.c i : ℝ)) j := by
  rw [rep_cast]
  refine Words.val_red fun i => ?_
  have near := rep_mem_window _ (fun i => (s.c i : ℝ)) j i
  have small : |(s.c i : ℝ)| ≤ 2 ^ s.bits := by
    have : leafCount s.gram + (leafCount s.c + leafCount s.ε) ≤ s.bits := h.len_le
    exact_mod_cast (rat_abs_lt_two_pow_leafCount (s.c i)).le.trans
      (pow_le_pow_right₀ one_le_two ((leafCount_apply_le s.c i).trans (by omega)))
  have room : (2 : ℝ) ^ s.bits + 2 ^ s.log < 2 ^ s.outWidth / 2 := by logs [Size.outWidth]
  logs [near.1, near.2]

/-- Operation 5 is the only one that writes into the register of `y`, so that every outcome lies in `𝒬`. -/
theorem mem_window_of_ne [Zero W] {p : s.Regs × W} (ne : (s.op V out *ᵥ ket 0) p ≠ 0) :
    p.1.2.val ∈ window (2 ^ s.log) fun i => s.c i := by
  have idle {X Y : Type} [DecidableEq Y] {U : Matrix X X ℂ} {x y} (ne : (U ⊗ₖ (1 : Matrix Y Y ℂ)) x y ≠ 0) :
      U x.1 y.1 ≠ 0 ∧ x.2 = y.2 := by
    simpa [kroneckerMap_apply, one_apply, and_comm] using ne
  have control {x y : s.Regs × W} (ne : Ket.ctl (fun r : s.Regs => V r.1.second) x y ≠ 0) : x.1 = y.1 :=
    by_contra fun differ => ne (by simp [Ket.ctl, differ])
  replace ne : s.op V out p 0 ≠ 0 := by simpa using ne
  rw [Step.op, around, erase] at ne
  obtain ⟨prepared, ne, first⟩ := exists_of_mul_ne_zero ne
  obtain ⟨erased, last, ne⟩ := exists_of_mul_ne_zero ne
  obtain ⟨called, ne, forth⟩ := exists_of_mul_ne_zero ne
  obtain ⟨subtracted, back, middle⟩ := exists_of_mul_ne_zero ne
  obtain ⟨transformed, unfolded, fourier⟩ := exists_of_mul_ne_zero (idle last).1
  have empty : transformed.2 = 0 :=
    calc transformed.2 = erased.1.2 := (idle fourier).2
      _ = subtracted.1.2 := by rw [control (star_ne_zero.1 back)]
      _ = called.1.2 := by_contra fun differ => middle (by simp [funMatrix_apply, Prod.ext_iff, Size.subtract, differ])
      _ = prepared.1.2 := by rw [control forth]
      _ = 0 := (idle (idle first).1).2
  have written : p.1 = s.unfold transformed := by_contra fun differ => unfolded (by simp [funMatrix_apply, differ])
  rw [written, unfold, empty, zero_add, h.val_red_rep]
  exact rep_mem_window _ _ _

/-- The operations 4 and 5 on a state `φ` of the second register. -/
private theorem gap_after_le (φ : Words s.m s.log → ℂ) (μ : PMF (Fin s.m → ℤ)) :
    gap (0, ·) Words.val (s.after *ᵥ funMatrix (fun t => ((place 0 t, 0) : s.Regs)) *ᵥ φ) (squareRootState μ) ≤
      s.ε / 2 ^ 4 * knorm φ + gap id (rep _ fun i => (s.c i : ℝ)) (fourierMatrix _ _ *ᵥ φ) (squareRootState μ) := by
  let y (j : Words s.m s.log) : Words s.m s.outWidth := residueOf _ (rep _ s.c j)
  have val : Words.val ∘ y = rep _ fun i => (s.c i : ℝ) := funext h.val_red_rep
  have inj : y.Injective := .of_comp (f := Words.val) (val ▸ rep_injective ..)
  have last (j) : s.unfold (place 0 j, 0) = (0, y j) := by
    simp [unfold, place, Short.second, y, h.val_red_rep, red_rep]
  have iso := funMatrix_isometry (f := s.unfold) fun _ _ e => by simp only [unfold, Short.second] at e; grind
  refine (gap_le_knorm_add (funMatrix s.unfold *ᵥ funMatrix (fun t => (place 0 t, 0)) *ᵥ fourierMatrix _ _ *ᵥ φ)).trans
    (add_le_add ?_ (le_of_eq ?_))
  · rw [after, ← mulVec_mulVec, ← mulVec_sub, knorm_mulVec_of_isometry _ iso, funMatrix_empty, funMatrix_empty,
      kronecker_mulVec_tensorOfTwo, one_mulVec, knorm_tensorOfTwo_sub, knorm_eq_sqrt (ket _), nsq_ket, sqrt_one,
      mul_one, ← ByBits.ideal_fourier s.acc]
    exact knorm_onSecond_sub_le h.good_fourier φ
  · rw [mulVec_mulVec, funMatrix_mul, funext last, ← val]
    exact (gap_eq_of_factor (Prod.mk_right_injective _) Words.val_injective inj (hasSum_norm_root_sq μ).summable
      _).trans
      (gap_funMatrix (emb := id) ((Prod.mk_right_injective _).comp inj))

/-- Proof of Proposition B.2, Step 5: the qubits of `𝒞` return to their first state, and the distances add up. -/
private theorem gap_le [Zero W] (run : s.Coherent K V out) (hC : s.miss K ≤ 1 / 2) (hΛ : s.mass ≤ 1 / 3) :
    gap s.final Words.val (s.op V out *ᵥ ket 0) (squareRootState s.law) ≤ √(2 * s.miss K + 3 * s.mass) + s.ε / 2 := by
  obtain ⟨unit, second⟩ := subtracts.gapOn_normed_le (run.map fun _ => Option.map s.widen) Words.val_injective
    (funext fun _ => ZMod.valMinAbs_zero _) h.posDef_gramR (fun i => s.c i) hΛ ((miss_widen K).trans_le hC)
  have erased := (knorm_sub_le_gapOn ..).trans (add_le_add (h.gapOn_third_le run) second)
  have first := (knorm_around_sub_le (B := s.before) (s.before *ᵥ ket 0) _ h.after_unitary
    (isUnitary_erase (fun _ => run.unitary _) subtracts.sub_inj) run.unit (ket 0)).trans (add_le_add le_rfl erased)
  rw [sub_self, knorm_eq_sqrt 0, nsq_zero, sqrt_zero, zero_add] at first
  have last := h.gap_after_le (normed (per _ (start (2 ^ s.log) s.gramR fun i => s.c i))) s.law
  have window := h.sizes.gap_per_amp_le h.posDef_gramR (fun i => s.c i) hΛ
  rw [knorm_eq_sqrt (normed _), unit, sqrt_one, fourierMatrix_normed_per_start h.posDef_gramR,
    ← gap_funMatrix (Prod.mk_left_injective (0 : W))] at last
  rw [miss_widen, tensorOfTwo_single, Prod.mk_zero_zero, tensorOfTwo_ket] at first
  refine (gap_le_knorm_add _).trans ((add_le_add first last).trans ?_)
  have : (0 : ℝ) < s.ε := Rat.cast_pos.2 h.eps_pos
  rw [law, mul_one]
  calc _ ≤ s.ε / 2 ^ 3 + √(2 * s.miss K + 3 * s.mass) + (s.ε / 2 ^ 4 + s.ε / 2 ^ 3) :=
        add_le_add le_rfl (add_le_add le_rfl window)
    _ = √(2 * s.miss K + 3 * s.mass) + 5 / 16 * s.ε := by ring
    _ ≤ _ := by linarith

/-- P01 Proposition B.2, in the coordinates of the basis; "the quantum step for an inner product `S`" of Section 13.1.
The circuit `𝒞` is given by `𝒞°`; the bound depends on it only through the numbers `P(z)`. -/
theorem prop_regev [Zero W] (run : s.Coherent K V out) (hC : s.miss K ≤ 1 / 2) (hΛ : s.mass ≤ 1 / 3) :
    s.Within V out (√(2 * s.miss K + 3 * s.mass) + s.ε / 2) := by
  have unitary := h.op_unitary (out := out) run.unitary
  have state := h.gap_le run hC hΛ
  have unit : nsq (s.op V out *ᵥ ket 0) = 1 := by rw [nsq_mulVec_of_isometry _ unitary, nsq_ket]
  exact ⟨unitary, state, (tv_map_born_le_gap (emb := s.final) (fun _ _ e => congrArg (·.1.2) e) Words.val_injective
    (fun _ => rfl) unit _).trans state⟩

/-- With such errors the distance is at most `ε`. -/
theorem samples (rare : s.Rare K) : s.Samples K := fun _ _ _ _ _ _ run =>
  have pos : (0 : ℝ) < s.ε := Rat.cast_pos.2 h.eps_pos
  have root_le : √(2 * s.miss K + 3 * s.mass) ≤ s.ε / 2 :=
    (Real.sqrt_le_left (half_pos pos).le).2 (rare.sum.trans_eq (by ring))
  have le : √(2 * s.miss K + 3 * s.mass) + s.ε / 2 ≤ s.ε := by linarith
  have near := h.prop_regev run rare.miss rare.mass
  ⟨near.unitary, near.state.trans le, near.law.trans le⟩

theorem tv_le {μ : PMF (Words s.m s.outWidth)} (hμ : s.IsLaw K μ) (hC : s.miss K ≤ 1 / 2) (hΛ : s.mass ≤ 1 / 3) :
    (μ.map Words.val).totalVariation s.law ≤ √(2 * s.miss K + 3 * s.mass) + s.ε / 2 := by
  obtain ⟨W, _, _, _, V, out, run, rfl⟩ := hμ
  rw [PMF.map_comp]
  exact (h.prop_regev run hC hΛ).law

end Input

end Step

end QL.Regev
