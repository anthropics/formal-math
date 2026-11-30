/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.States.PartOne
import QL.Quantum.Staged.Written.Applied
public import QL.Quantum.Built.Prepare.Angle
import QL.Quantum.Built.Prepare.KleinOp
import QL.Quantum.Built.Prepare.Quick
import QL.Quantum.Built.Prepare.Regev.Circuit
import QL.Quantum.Stages.Rules.Forms
import QL.Data.Sizes.Rules
import QL.Poly.Tactic.Reuse.Unpack
public import QL.Close.Long.Basic
public import QL.Quantum.GateSets.Wording

/-! # The circuits of Fact A.10 (b) and Lemma A.11 are written out -/

public section

namespace QL

open Crypto Matrix Real Common ByBits Regev Ket

variable {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table)

/-! ## Fact A.10 (b) -/

/-- The numbers `j` and `e` are given. -/
private abbrev angles : Ctx := Tape.shown (fun p : ℕ × ℕ => (UnaryNumber.mk p.1, UnaryNumber.mk p.2)) fun p => p.1 + p.2

private theorem short_angles :
    PBd (Tape.bare fun p : ℕ × ℕ => p.1 + p.2) fun p => leafCount (UnaryNumber.mk p.1, UnaryNumber.mk p.2) :=
  (PBd.sz.add (.const 2)).of_le fun p => by
    change _ ≤ p.1 + p.2 + 2
    size

private theorem poly_angles : PolyU angles (·.1) ∧ PolyU angles (·.2) :=
  have both : Poly angles fun p => (UnaryNumber.mk p.1, UnaryNumber.mk p.2) := ⟨.inp, short_angles.via id .sz⟩
  ⟨both.fst, both.snd⟩

private theorem fine_angles : ((QCtx.of angles).reg fun p => Bits p.1).Fine :=
  (QCtx.Fine.of (poly_angles.1.un_add poly_angles.2) (short_angles.via id .sz)).ext (.bits poly_angles.1.bd)

private theorem within_errorBits {A N : Type} [Fintype A] [DecidableEq A] [Fintype N] [DecidableEq N] [Zero N]
    {U : Matrix (A × N) (A × N) ℂ} {U₀ : Matrix A A ℂ} {ε : ℝ} (pos : 0 < ε)
    (h : Approximates U U₀ (2⁻¹ ^ errorBits ε)) : Approximates U U₀ ε := by
  have le : (2⁻¹ : ℝ) ^ errorBits ε ≤ ε := by
    rw [inv_pow, inv_le_comm₀ (by positivity) pos, ← one_div, ← Real.rpow_natCast,
      ← Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
    exact Nat.le_ceil _
  exact ⟨h.1, fun φ => (h.2 φ).trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))⟩

/-- The phase shift is controlled by a bit `c a` of a register. -/
private theorem stg_shiftOn {A : Type} [Enc A] [Enc.Injective A] {c : A → ZMod 2}
    (reg : ((QCtx.of angles).reg fun p => Bits p.1).Reg fun _ => A)
    (hc : Poly (((QCtx.of angles).reg fun p => Bits p.1).on fun _ => A) fun q => c q.2.1) :
    QStg ((QCtx.of angles).reg fun p => Bits p.1) False ⊤ ⊤ fun q =>
      Staged.onSnd fun a => shiftBy q.1.2 q.1.1 q.2.1 (c a) :=
  .onSnd_all fine_angles.ok reg
    (stg_shiftBy (fine_angles.ok.ext reg) poly_angles.2 poly_angles.1 Poly.var.weaken hc)

include words

/-- A circuit on a qubit and the ancilla is written out. -/
private theorem exists_twoQubits {U : ∀ p : ℕ × ℕ, Bits p.1 → Staged (ZMod 2 × Spare) (ZMod 2 × Spare)}
    (h : QStg ((QCtx.of angles).reg fun p => Bits p.1) False ⊤ ⊤ fun q => U q.1 q.2.1) :
    ∃ᵈ (s : Tape.Source) (C : ℕ),
      ∀ p : ℕ × ℕ, BuildsOn 𝒢 s.det (UnaryNumber.mk p.1, UnaryNumber.mk p.2) (((p.1 + p.2 : ℕ) + 2) ^ C) (U p)
      (fun _ => twoQubits) fun _ => twoQubits :=
  h.exists_buildsOn words short_angles fine_angles (.const (UnaryNumber.mk 2))
    (fun _ _ => Fin.consEquiv fun _ => ZMod 2)
    (Poly.var.fst.fin_cons Poly.var.snd) ((Poly.var.app (j := fun _ => (0 : Fin 2)) .fin_zero).mk Poly.var.fin_tail)
    fun _ _ _ => rfl

/-- Fact A.10 (b): the circuit for the rotation of a qubit is written out. -/
theorem rotation_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), RotationCircuit 𝒢 s.det C := by
  obtain ⟨s, C, built⟩ := exists_twoQubits words (U := fun p => rotateBy p.2 p.1)
    (stg_rotateBy fine_angles.ok poly_angles.2 poly_angles.1 .var)
  refine ⟨s, C, Means.quick, fun j ε pos => ⟨by simpa using built (j, errorBits ε), fun k => within_errorBits pos ?_⟩⟩
  generalize errorBits ε = e
  have alone := (good_rotReg e j fun _ : Unit => k).conj (Equiv.punitProd _).symm
  convert alone.approximates using 1
  · ext
    simp [Apx.conj, ← mat_rotateBy, Ket.ctl]
  · ext
    simp [Apx.conj, ideal_rotReg, Ket.ctl, mul_div_assoc]

/-- Fact A.10 (b): the circuit for the phase shift of a qubit is written out. -/
theorem phase_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), PhaseCircuit 𝒢 s.det C := by
  obtain ⟨s, C, built⟩ := exists_twoQubits words (U := fun p k => Staged.onSnd (shiftBy p.2 p.1 k))
    (stg_shiftOn (.zmod (.const 2)) .var)
  refine ⟨s, C, Means.quick, fun j ε pos => ⟨by simpa using built (j, errorBits ε), fun k => within_errorBits pos ?_⟩⟩
  generalize errorBits ε = e
  convert (good_shiftReg e j (fun _ : ZMod 2 => k) (· = 1)).approximates using 1
  · rw [Staged.mat_onSnd, mat_shiftBy e j (fun _ => k) fun c => c]
  · simp [ideal_shiftReg, mul_div_assoc]

/-- Fact A.10 (b): the circuit for the phase shift without a control is written out. -/
theorem shift_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), ShiftCircuit 𝒢 s.det C := by
  obtain ⟨s, C, built⟩ := QStg.exists_buildsOn words short_angles
    (U := fun p (k : Bits p.1) => Staged.onSnd fun _ : Unit => shiftBy p.2 p.1 k 1) fine_angles
    (stg_shiftOn .unit (.const 1)) (.const (UnaryNumber.mk 1)) (fun _ _ => Equiv.punitProd _) Poly.var.snd
    (Poly.unit.mk .var) (string := fun _ _ x => [x.2 0 = 1]) fun _ _ _ => rfl
  refine ⟨s, C, Means.quick, fun j ε pos => ⟨by simpa using built (j, errorBits ε), fun k => within_errorBits pos ?_⟩⟩
  generalize errorBits ε = e
  convert (good_shiftReg e j (fun _ : Unit => k) fun _ => (1 : ZMod 2) = 1).approximates using 1
  · rw [Staged.mat_onSnd, mat_shiftBy e j (fun _ => k) fun _ => 1]
  · simp [ideal_shiftReg, mul_div_assoc]

/-! ## Lemma A.11 -/

omit words

/-- The parameters of Lemma A.11. -/
structure KleinPar : Type where
  (m β : ℕ)
  (aSq ε : ℚ)
  ε_pos : 0 < ε
  ε_le : ε ≤ 1 / 2
  a_pos : 0 < aSq
  a_large : exp (-π * aSq) ≤ 1 / (24 * m)
  le : m ≤ β
  bits : leafCount (ε, aSq) ≤ β

instance {m β aSq ε} : Enc.Injective (KleinInput m β aSq ε) :=
  ⟨fun ⟨G, s, _, _, _⟩ ⟨G', s', _, _, _⟩ e => by cases Enc.Injective.inj (a₁ := (G, s)) (a₂ := (G', s')) e; rfl⟩

/-- The parts of the data have at most `β` bits. -/
structure KleinInput.Sizes {m β aSq ε} (x : KleinInput m β aSq ε) : Prop where
  input : leafCount (x.G, x.sSq) ≤ β
  data : leafCount (x.G, x.sSq, aSq) ≤ β
  parameters : leafCount (ε, aSq) ≤ β
  rank : m ≤ β

theorem KleinInput.sizes {m β aSq ε} (x : KleinInput m β aSq ε) : x.Sizes := by
  have sum : leafCount x.G + (leafCount aSq + (leafCount x.sSq + leafCount ε)) ≤ β := x.bits
  have rank := rows_le_leafCount x.G
  refine ⟨?_, ?_, ?_, by omega⟩ <;> simp only [leafCount_pair] <;> omega

/-- The distribution `D_(Λ,s)` in the coordinates of the basis. -/
theorem KleinInput.law_eq {m β aSq ε} (x : KleinInput m β aSq ε) :
    formLaw ((x.sSq : ℝ)⁻¹ • x.G.map (↑)) 0 = gaussianLaw fun z => (quad x.G (z ·) / x.sSq : ℚ) :=
  congrArg gaussianLaw (funext fun z => by
    simp only [Pi.zero_apply, sub_zero, map_smul, Pi.smul_apply, div_eq_inv_mul, Rat.cast_mul, Rat.cast_inv]
    exact congrArg _ ((congrArg _ (castVec_intCast (Rat.castHom ℝ) z).symm).trans (quad_map (Rat.castHom ℝ) ..)))

namespace KleinPar

/-- What the program is given. -/
abbrev told (i : KleinPar) := (UnaryNumber.mk i.m, UnaryNumber.mk i.β, i.ε, i.aSq)

/-- The bound for the steps is polynomial in this number. -/
abbrev size (i : KleinPar) : ℕ := i.β + ⌈i.aSq⌉₊

theorem short : PBd (Tape.bare size) fun i => leafCount i.told :=
  (((PBd.const 3).mul .sz).add (.const 2)).of_le fun i => by
    change leafCount i.told ≤ 3 * (i.β + ⌈i.aSq⌉₊) + 2
    size [i.le, i.bits]

/-- The parameters, if there is an input. -/
abbrev of {m β aSq ε} (x : KleinInput m β aSq ε) (ε_pos : 0 < ε) (ε_le : ε ≤ 1 / 2) (a_pos : 0 < aSq)
    (a_large : exp (-π * aSq) ≤ 1 / (24 * m)) : KleinPar :=
  ⟨m, β, aSq, ε, ε_pos, ε_le, a_pos, a_large, x.sizes.rank, x.sizes.parameters⟩

end KleinPar

include words in
/-- Lemma A.11: the circuit is written out. -/
theorem superposition_circuit : ∃ᵈ (s : Tape.Source) (C : ℕ), SuperpositionCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  let Γ := Tape.shown KleinPar.told KleinPar.size
  let Q := (QCtx.of Γ).reg fun i => KleinInput i.m i.β i.aSq i.ε
  have told : Poly Γ KleinPar.told := ⟨.inp, KleinPar.short.via id .sz⟩
  unpack told with hm hβ hε ha
  have ceil : PBd Γ fun i => ⌈i.aSq⌉₊ := PBd.sz.of_le fun _ => Nat.le_add_left ..
  have fine : Q.Fine :=
    (QCtx.Fine.of (hβ.un_add (.of_bd ha.rat_natCeil ceil)) told.2).ext (.of_le hβ.bd fun _ x _ => x.sizes.input)
  have input : Poly Q.all fun j => j.2.1 := .var
  unpack input with hG hs
  have hK : PolyU Γ fun i => kleinBits i.β := hβ.un_mul (hβ.un_add (.const (UnaryNumber.mk 4)))
  have hw := PolyU.kleinReg hm ha ceil hε hK
  have circuit := lem_superposition.staged (rev := False) fine.ok hm ha ceil hε hK hw hG hs
    fun j => ⟨j.2.1.posDef, j.1.ε_pos, j.1.ε_le, j.1.a_pos, j.1.a_large, j.2.1.wide⟩
  have zero := (Poly.words_zero hm hw).mk (.kleinAnc_zero hm ha ceil hε hK)
  obtain ⟨s, C, built⟩ := QStg.exists_builds words KleinPar.short fine
    (U := fun i (x : KleinInput i.m i.β i.aSq i.ε) => .seq (.map fun _ : Unit => 0)
      (superposition i.aSq i.ε (kleinBits i.β) (kleinReg i.m i.aSq i.ε (kleinBits i.β)) x.G x.sSq))
    (circuit.onZero (fine.ok.poly zero))
  refine ⟨s, C, fun m β aSq ε _ ε_pos ε_le a_pos a_large => ⟨fun ⟨x⟩ => ?_, fun x => ?_⟩⟩
  · simpa using built (.of x ε_pos ε_le a_pos a_large) ⟨x⟩
  · have data : KleinData aSq ε x.G x.sSq := ⟨x.posDef, ε_pos, ε_le, a_pos, a_large, x.wide⟩
    have near := lem_superposition.distance data (lem_superposition.fits data x.sizes.data) le_rfl
    rw [x.law_eq, mulVec_single_one, ← mat_superposition] at near
    simp only [Staged.mat_map_seq]
    exact .of_gap_prod near Words.val_injective (hasSum_norm_root_sq _).summable

end QL
