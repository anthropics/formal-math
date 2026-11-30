/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Staged
public import QL.P01.Pair.Prepare.Strings
import QL.Algo.Lattice.Rat.Sizes
import QL.P01.Pair.Prepare.Deviation
import QL.Quantum.Built.Prepare.FineOp
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
import QL.Quantum.Stages.Rules.Forms
public import QL.Quantum.Built.Prepare.Fine
import QL.LinAlg.Matrix.Denominator

/-! # Preparation of class states: the state of Theorem 34.3 (Section 34.4) -/

public section

namespace QL.Pair

open Crypto Crypto.Quantum Matrix QL.Ket Real
open Sieve (permRep)

section
variable {ι : Type} [Fintype ι] [Enumeration ι] {r ν d : ℕ} {D : Input ι r} {RM : ℝ} {aSq R₁Sq : ℚ}

/-! ## The registers of the sampler -/

variable [Enc ι]

/-- The hypotheses of Theorem 34.3, but for the bits of `ε`: the registers depend on `ε` itself, and its bits count for
the construction of the circuit only, where `ε` is a parameter. -/
structure CopyInput (D : Input ι r) (RM : ℝ) (β d ν : ℕ) (aSq R₁Sq ε : ℚ) : Prop extends D.Data RM d ν aSq R₁Sq where
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  leafCount_D : leafCount D ≤ β
  leafCount_R : leafCount R₁Sq ≤ β
  leafCount_a : leafCount aSq ≤ β

namespace CopyInput

variable {β : ℕ} {ε : ℚ} (h : CopyInput D RM β d ν aSq R₁Sq ε)

/-- The circuit of Lemma 34.2 for `L`, `(e_i)`, `a²`, `s²` and the error bound `ε / ν`. -/
@[expose] noncomputable def column (_h : CopyInput D RM β d ν aSq R₁Sq ε) :
    (Fin r → ZMod (2 ^ copyWidth r β ν aSq ε)) × CopyAnc r β ν aSq ε → ℂ :=
  fineOp aSq (ε / ν) (kleinBits (copyBits β)) _ (gramOn D.S.bilin D.e) (aSq * R₁Sq) *ᵥ ket 0

/-- The register of the circuit of Theorem 34.3. -/
abbrev Reg : Type := h.good.Reg (copyWidth r β ν aSq ε) (CopyAnc r β ν aSq ε)

/-- The state that the circuit of Theorem 34.3 prepares. -/
@[expose] noncomputable def state : h.Reg → ℂ := h.good.stateFrom h.column

/-- `Θ ⊗ |0⟩` -/
noncomputable abbrev ideal : h.Reg → ℂ := h.good.ideal _ 0

include h

private theorem r_le : r ≤ β :=
  calc r = Enumeration.card (Fin r) := (Enumeration.card_fin r).symm
    _ ≤ leafCount D.v := (card_lt_leafCount D.v).le
    _ ≤ leafCount D := by size
    _ ≤ β := h.leafCount_D

private theorem R_le : R₁Sq ≤ 2 ^ β := (le_abs_self _).trans (rat_abs_le_of_leafCount h.leafCount_R)

private theorem one_le_ν : 1 ≤ ν := h.one_le.trans h.toData.classData.le_ν

private theorem posDef_gram_e : (gramOn D.S.bilin D.e).PosDef := h.posDef.isInner.posDef h.isBasis_e.indep

/-- The Gram matrix of `(e_i)` has a denominator of at most `2 β` bits. -/
private theorem exists_den_gram : ∃ N, 0 < N ∧ N ≤ 2 ^ (2 * β) ∧ ∀ i j, Den N (gramOn D.S.bilin D.e i j) := by
  obtain ⟨N, N_pos, N_le, den⟩ := (Ht.of_leafCount D.S).exists_den_pair (Ht.of_leafCount (of D.b))
  have sizes : leafCount D.S + leafCount (of D.b) ≤ β := le_trans (by size : _ + leafCount D.b ≤ _) h.leafCount_D
  have mem (i) := h.basis.spannedLattice_eq.ge (h.isBasis_e.mem i)
  exact ⟨N, N_pos, N_le.trans (by gcongr; omega), fun i j => den _ (mem i) _ (mem j)⟩

private theorem inv_det_le : (gramOn D.S.bilin D.e).det⁻¹ ≤ 2 ^ (2 * β * β) := by
  obtain ⟨N, N_pos, N_le, den⟩ := h.exists_den_gram
  calc (gramOn D.S.bilin D.e).det⁻¹ ≤ N ^ r := by
        simpa using inv_le_of_inv_le₀
          (by positivity) (Matrix.inv_pow_le_det (mod_cast N_pos) h.posDef_gram_e.det_pos den)
    _ ≤ 2 ^ (2 * β * β) := by logs [h.r_le]

/-- Proof of Theorem 34.3, Step 1: the data of Lemma 34.2, but for the parameter `ε / ν`, have polynomially many
bits. -/
theorem bits_data : leafCount (gramOn D.S.bilin D.e, aSq * R₁Sq, aSq) ≤ copyBits β := by
  obtain ⟨N, N_pos, N_le, den⟩ := h.exists_den_gram
  have entry (i j) : leafCount (gramOn D.S.bilin D.e i j) ≤ 4 * (2 * β) + 2 * (3 * β) + 8 :=
    leafCount_rat_le_of_le (((den i j).den_le N_pos).trans N_le)
      (abs_entry_le h.posDef_gram_e h.isShortBasis_e.reduced h.gsSq_le h.R_le h.r_le i j)
  have index : leafCount (Enumeration.list : List (Fin r)) ≤ β :=
    (leafCount_enum_le D.v).trans (le_trans (by size) h.leafCount_D)
  have form := leafCount_matrix_le_of_le entry
  have width := (leafCount_rat_mul_lt aSq R₁Sq).le.trans
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (max_le h.leafCount_a h.leafCount_R)))
  have rank := h.r_le
  have pos : 1 ≤ β := h.one_le.trans rank
  rw [Enumeration.card_fin] at form
  calc leafCount (gramOn D.S.bilin D.e) + (leafCount (aSq * R₁Sq) + leafCount aSq)
      ≤ β + (β * β + β * β * (4 * (2 * β) + 2 * (3 * β) + 8)) + (2 ^ 2 * (β + 1) + β) := by
        gcongr
        exacts [form.trans (by gcongr), h.leafCount_a]
    _ ≤ copyBits β := by
      rw [copyBits]
      nlinarith [Nat.mul_le_mul pos pos, Nat.mul_le_mul (Nat.mul_le_mul_left β pos) pos]

theorem kleinData : KleinData aSq (ε / ν) (gramOn D.S.bilin D.e) (aSq * R₁Sq) where
  pos := h.posDef_gram_e
  ε_pos := div_pos h.ε_pos (mod_cast h.one_le_ν)
  ε_le := (div_le_self h.ε_pos.le (mod_cast h.one_le_ν)).trans h.ε_le
  a_pos := h.a_pos
  a_large := by classical exact h.toData.estimates.exp_le
  wide i := mul_le_mul_of_nonneg_left (h.gsSq_le i) h.a_pos.le

/-- The registers represent all vectors of norm at most `s_*`. -/
theorem wide (z : Fin r → ℤ) (hz : len D.S (latticePoint D.e z) ≤ radius r d (aSq * R₁Sq)) (i : Fin r) :
    2 * |z i| < 2 ^ copyWidth r β ν aSq ε := by
  have le_width : 3 * β ^ 2 + β + ν + 2 ≤ copyWidth r β ν aSq ε := le_max_right ..
  have short : ((quad D.S (latticePoint D.e z) : ℚ) : ℝ) ≤ 2 ^ (ν + β) :=
    calc ((quad D.S (latticePoint D.e z) : ℚ) : ℝ) ≤ radius r d (aSq * R₁Sq) ^ 2 := (sqrt_le_iff.1 hz).2
      _ ≤ ν * R₁Sq := h.radius_sq_le
      _ ≤ 2 ^ (ν + β) := by logs [h.R_le, h.R₁_pos, h.one_le_ν]
  refine two_mul_abs_lt h.posDef_gram_e h.isShortBasis_e.reduced h.gsSq_le h.R_le h.inv_det_le h.r_le
    (a := ν + β) (by nlinarith) ?_ i
  rw [quad_gram]
  exact_mod_cast short

private theorem nsq_column : nsq h.column = 1 :=
  (nsq_mulVec_of_isometry _ h.kleinData.isUnitary_fineOp _).trans (nsq_ket _)

theorem nsq_state : nsq h.state = 1 := h.good.nsq_stateFrom h.nsq_column

/-- Proof of Theorem 34.3, Steps 1 and 2: the distance from `Θ ⊗ |0⟩`, up to a global phase, if each of the `ν`
registers is within `ε / ν` of the Gaussian state. -/
theorem exists_knorm_sub_le_of_gap
    {c : ℂ} (hc : ‖c‖ = 1) (near : gap (·, 0) (fun z k => (z k).valMinAbs) h.column
    (c • squareRootState (formLaw (((aSq * R₁Sq : ℚ) : ℝ)⁻¹ • (gramOn D.S.bilin D.e).map (Rat.cast : ℚ → ℝ)) 0)) ≤
      (ε / ν : ℚ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ knorm (h.state - c • h.ideal) ≤ √(8 * r * ν * exp (-d)) + ε := by
  classical
  have ν_pos : (0 : ℝ) < ν := mod_cast h.one_le_ν
  refine ⟨c ^ ν, by rw [norm_pow, hc, one_pow], ?_⟩
  calc knorm (h.state - c ^ ν • h.ideal) ≤ √(2 * (4 * r * ν * exp (-d))) + ν * (ε / ν) :=
        h.good.knorm_stateFrom_sub_le h.nsq_column hc (by simpa [coordForm] using near) h.wide
          (fun Y hY => h.recover_eq _ hY.1 hY.2) h.one_sub_pr_le
    _ = √(8 * r * ν * exp (-d)) + ε := by
      rw [mul_div_cancel₀ _ ν_pos.ne']
      ring_nf

/-- The contents of the register as strings. -/
@[expose] noncomputable def toReg : h.Reg → CopyReg r β ν aSq ε := Prod.map Scheme.Ok.toStr id

/-- The sampler, from `|0⟩`. -/
private noncomputable def sampler (_h : CopyInput D RM β d ν aSq R₁Sq ε) :
    Staged Unit ((Fin r → ZMod (2 ^ copyWidth r β ν aSq ε)) × CopyAnc r β ν aSq ε) :=
  .seq (.map fun _ => 0) (fineSuperposition aSq (ε / ν) (kleinBits (copyBits β)) _ (gramOn D.S.bilin D.e) (aSq * R₁Sq))

/-- The stages that follow the computation of the bases, on the finite register and with `F` in one step. -/
noncomputable def stages : Staged Unit h.Reg :=
  classStages h.sampler h.good.forward fun l =>
    ((backward D.S D.held (aSq * R₁Sq) (Scheme.Ok.toStr l)).1, h.good.backward l)

private theorem along_stages : h.stages.Along id h.toReg (classStages h.sampler
    (forward D.S D.Ω D.held (aSq * R₁Sq * (r + 2 * d) / 3)) (backward D.S D.held (aSq * R₁Sq))) :=
  h.good.along_classStages h.good.toStr_injective h.good.enc_toStr h.toData.forward_eq h.toData.backward_toStr _

private theorem mat_stages : h.stages.mat = replicateCol Unit h.state := by
  have column : (fun y => h.sampler.mat y ()) = h.column := by
    rw [sampler, Staged.mat_map_seq, mat_fineSuperposition, column, mulVec_single_one]
    rfl
  ext x
  exact congrFun ((h.good.mat_classStages h.sampler _).trans (congrArg _ column)) x

theorem restricts_prep : Restricts id h.toReg (replicateCol Unit h.state) (D.prep β d ν aSq R₁Sq ε).mat := by
  classical
  simp only [Input.prep, Input.afterBases, Staged.mat_given, Input.bases_reductions, ← h.mat_stages]
  rw [mat_classStagesBy (F := forward D.S D.Ω D.held (aSq * R₁Sq * (r + 2 * d) / 3))]
  · exact h.along_stages.mat
  · exact mat_computing_writes ..

/-- The stage `U_γ ⊗ 1` acts on the basis states that occur as `γ` does. -/
theorem restricts_move {X : Matrix ι ι ℚ} {γ : D.V ≃ₗ[ℤ] D.V} (mem : X ∈ nn D.L D.L)
    (ind : Induces (quot D.L D.M) X γ) :
    Restricts h.toReg h.toReg (((permRep (D.V ≃ₗ[ℤ] D.V) h.good.Store).beside _).act γ)
      (D.move D.held X).mat := by
  classical
  let Z := Samples ν r (copyWidth r β ν aSq ε) (CopyAnc r β ν aSq ε)
  let U := Pair.move (ν := ν) D.S D.held X
  let both : Matrix _ _ ℂ := (funMatrix fun s => (U s, s)).submatrix (fun s => (s, U.invFun s)) id
  have act : ((permRep (D.V ≃ₗ[ℤ] D.V) h.good.Store).beside Z).act γ =
      (Staged.onFst fun _ => .step (funMatrix (γ • ·))).mat := by
    ext
    simp [Sieve.Representation.beside, permRep, Ket.ctl, one_apply]
  have stage : (D.move D.held X).mat = (Staged.onFst fun _ : Z => .step both).mat := by
    simp only [Input.move, Staged.mat_onFst, ↓Staged.mat_seq_clean, Staged.mat_given, Staged.mat_seq_adj_map,
      mat_computing_writes, Staged.mat_step]
    rfl
  have inj := h.good.toStr_injective
  have forth := h.toData.move_toStr mem ind
  have back := h.toData.invFun_move_toStr mem ind
  have part : Restricts Scheme.Ok.toStr Scheme.Ok.toStr (funMatrix fun l : h.good.Store => γ • l) both := by
    refine ⟨inj, inj, fun l l' => ?_, fun s l off => ?_, fun l s off => ?_⟩
    · simp [both, U, funMatrix_apply, forth, back, inj.eq_iff, inv_smul_eq_iff]
    · exact ite_eq_right fun e => off ⟨_, (forth l).symm.trans (congrArg Prod.fst e).symm⟩
    · exact ite_eq_right fun e => off ⟨_, (back l).symm.trans (congrArg Prod.snd e)⟩
  rw [act, stage]
  exact (Staged.Along.onFst (C := fun _ => .step both) Function.injective_id inj inj fun _ => .step part).mat

end CopyInput

/-! ## The hypotheses can be satisfied -/

private theorem isFrame_const {L : Submodule ℤ (Fin 1 → ℚ)} {c : ℚ} (ne_zero : c ≠ 0) (mem : (fun _ => c) ∈ L) :
    IsFrame 1 L (fun _ _ : Fin 1 => c) ((c : ℝ) ^ 2) where
  card := rfl
  mem _ := mem
  indep := linearIndependent_unique_iff.2 fun zero => ne_zero (congrFun zero 0)
  short i := by simpa [quad, sq, dotProduct] using (Rat.cast_le (K := ℝ)).2 (quad_gs_le .one (fun _ _ : Fin 1 => c) i)

private theorem isBasis_const {c : ℚ} (ne_zero : c ≠ 0) {L : Submodule ℤ (Fin 1 → ℚ)}
    (eq : act (c • 1) ℤ^1 = L) : IsBasis (fun _ _ : Fin 1 => c) L ℚ := by
  refine ⟨linearIndependent_unique_iff.2 fun zero => ne_zero (congrFun zero 0), eq ▸ Submodule.ext fun y => ?_⟩
  rw [mem_span_iff_latticePoint, mem_act]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fun _ => z 0, fun _ => ⟨_, rfl⟩, by ext; simp [latticePoint_apply, smul_mulVec, mul_comm]⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := hx 0
    exact ⟨fun _ => n, by ext j; simp [latticePoint_apply, smul_mulVec, Subsingleton.elim j 0, hn, mul_comm]⟩

/-- `L = ℤ` and `M = 8 ℤ`, with the vectors `1` and `1/8`. -/
private def sample : Input (Fin 1) 1 :=
  ⟨1, integerVectors _, act ((8 : ℚ) • 1) ℤ^1, [], fun _ _ => 1, fun _ _ => 1 / 8, fun _ _ => 1,
    fun _ _ => 8⟩

private theorem ok_sample : sample.Ok (1 : ℚ) ((1 / 8) ^ 2) where
  posDef := .one
  latL := inferInstanceAs ((integerVectors _).IsLattice ℚ)
  latM := isLattice_act (g₁ := (8 : ℚ)⁻¹ • 1) (by simp)
  le := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(2 : ℤ) • y, Submodule.smul_mem _ _ hy, by ext; simp; ring⟩
  valid := nofun
  frame := by simpa [sample] using isFrame_const (L := integerVectors _) one_ne_zero fun _ => ⟨1, rfl⟩
  frame' := by
    have dual : (fun _ => 1 / 8) ∈ sharp sample.S sample.M := by
      refine mem_sharp.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      exact (hy 0).imp fun n hn => by simp [sample, dotProduct, hn]
    simpa [sample] using isFrame_const (by norm_num) dual
  basis := isBasis_const one_ne_zero (by simp [sample])
  basis' := isBasis_const (by norm_num) rfl

/-- A witness: the hypotheses of Theorem 34.3 can be satisfied. -/
theorem exists_copyInput : ∃ (D : Input (Fin 1) 1) (RM : ℝ) (β d ν : ℕ) (aSq R₁Sq ε : ℚ),
    CopyInput D RM β d ν aSq R₁Sq ε := by
  obtain ⟨ν, number⟩ := exists_nat_ge (8 * (9 : ℕ) * ((1 : ℕ) + 2 * (9 : ℕ)) * exp (π * (100 : ℚ) / 32))
  have width : 64 / 15 * log (13 * (1 : ℕ) * √((1 : ℕ) + 2 * (9 : ℕ))) ≤ π * (100 : ℚ) := by interval
  have data : sample.Data (1 / 8) 9 ν 100 1 :=
    ⟨ok_sample, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num, width, number⟩
  exact ⟨sample, _, leafCount sample + leafCount (1 : ℚ) + leafCount (100 : ℚ), _, _, _, _, 1 / 2,
    data, by norm_num, le_rfl, by omega, by omega, by omega⟩

end

end QL.Pair
