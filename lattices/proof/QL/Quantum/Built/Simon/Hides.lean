/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Control
import QL.Quantum.Uniform.Rules
public import QLStatement.Base.Registers.Representations
public import Mathlib.Analysis.Matrix.PosDef
public import QLStatement.Base.Registers.Qubits
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Data.Rat.Star
public import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
public import Mathlib.Data.Nat.Bitwise
public import Crypto.Util.Sqrt

/-! # States that hide a subgroup; the operations of Fourier sampling (3.1, 4.1, 4.7)

A register is a finite type `Y` of basis states. -/

public section

namespace QL.Sieve

open F2 Crypto Crypto.Quantum Matrix QL.Ket
open scoped Kronecker

variable {Γ Γ' Y Z : Type} [Group Γ] [Group Γ'] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- PAPER. P01 Definition 4.1: `Representation` is a homomorphism into the unitary group. -/
theorem Representation.exists_iff_hom {Γ Y : Type} [Group Γ] [Fintype Y] [DecidableEq Y] (act : Γ → Matrix Y Y ℂ) :
    (∃ Δ : Representation Γ Y, Δ.act = act) ↔ ∃ φ : Γ →* unitaryGroup Y ℂ, ∀ g, φ g = act g := by
  refine ⟨fun ⟨Δ, e⟩ => ⟨⟨⟨fun g => ⟨_, mem_unitaryGroup_iff'.2 (Δ.unitary g)⟩, Subtype.ext Δ.act_one⟩,
    fun g h => Subtype.ext (Δ.act_mul g h)⟩, congrFun e⟩, fun ⟨φ, e⟩ => ⟨⟨fun g => φ g, ?_, fun g h => ?_, fun g =>
      mem_unitaryGroup_iff'.1 (φ g).2⟩, funext e⟩⟩ <;> simp

/-- The representation by permutations of the basis states. -/
@[expose] def permRep (Γ Y : Type) [Group Γ] [Fintype Y] [DecidableEq Y] [MulAction Γ Y] : Representation Γ Y where
  act g := funMatrix (g • ·)
  act_one := by simp
  act_mul g h := by simp [mul_smul]
  unitary g := funMatrix_isometry (MulAction.injective g)

/-- The representation on a register beside further qubits, on which `Γ` does not act. -/
@[expose] def Representation.beside (Δ : Representation Γ Y) (Z : Type) [Fintype Z] [DecidableEq Z] :
    Representation Γ (Y × Z) where
  act g := Δ.act g ⊗ₖ 1
  act_one := by rw [Δ.act_one, one_kronecker_one]
  act_mul g h := by rw [Δ.act_mul, ← mul_kronecker_mul, Matrix.one_mul]
  unitary g := (Δ.unitary g).kronecker (by simp [IsUnitary])

variable {Δ : Representation Γ Y} {K : Subgroup Γ} {Φ : Y → ℂ}

theorem Representation.act_inv (Δ : Representation Γ Y) (g : Γ) : Δ.act g⁻¹ = (Δ.act g)ᴴ := by
  rw [← Matrix.one_mul (Δ.act g⁻¹), ← Δ.unitary g, Matrix.mul_assoc, ← Δ.act_mul, mul_inv_cancel, Δ.act_one,
    Matrix.mul_one]

namespace Hides

theorem nsq_eq (h : Hides Δ K Φ) : nsq Φ = 1 := by
  simpa [Δ.act_one, braket_self] using h.one 1 K.one_mem

theorem fixed (h : Hides Δ K Φ) {g : Γ} (hg : g ∈ K) : Δ.act g *ᵥ Φ = Φ := by
  have h0 : nsq (Φ - Δ.act g *ᵥ Φ) = 0 := by
    rw [nsq_sub, h.one g hg, nsq_mulVec_of_isometry _ (Δ.unitary g), h.nsq_eq]; norm_num
  exact (sub_eq_zero.1 (nsq_eq_zero_iff.1 h0)).symm

open Classical in
theorem braket_act (h : Hides Δ K Φ) (g g' : Γ) :
    braket (Δ.act g *ᵥ Φ) (Δ.act g' *ᵥ Φ) = if g⁻¹ * g' ∈ K then 1 else 0 := by
  have e : braket (Δ.act g *ᵥ Φ) (Δ.act g' *ᵥ Φ) = braket Φ (Δ.act (g⁻¹ * g') *ᵥ Φ) := by
    rw [Δ.act_mul, ← mulVec_mulVec, braket_mulVec _ Φ, Δ.act_inv, conjTranspose_conjTranspose]
  rw [e]
  split
  exacts [h.one _ ‹_›, h.zero _ ‹_›]

/-- A global phase does not matter. -/
theorem smul (h : Hides Δ K Φ) {c : ℂ} (hc : ‖c‖ = 1) : Hides Δ K (c • Φ) := by
  have e (g) : braket (c • Φ) (Δ.act g *ᵥ (c • Φ)) = braket Φ (Δ.act g *ᵥ Φ) := by
    rw [mulVec_smul, braket_smul_left, braket_smul_right, ← mul_assoc, Complex.star_def, Complex.conj_mul', hc]
    simp
  exact ⟨fun g hg => (e g).trans (h.one g hg), fun g hg => (e g).trans (h.zero g hg)⟩

theorem beside (h : Hides Δ K Φ) {ψ : Z → ℂ} (hψ : nsq ψ = 1) : Hides (Δ.beside Z) K (tensorOfTwo Φ ψ) := by
  have e (g) : braket (tensorOfTwo Φ ψ) ((Δ.beside Z).act g *ᵥ tensorOfTwo Φ ψ) = braket Φ (Δ.act g *ᵥ Φ) := by
    simp [Representation.beside, kronecker_mulVec_tensorOfTwo, braket_tensorOfTwo, braket_self, hψ]
  exact ⟨fun g hg => (e g).trans (h.one g hg), fun g hg => (e g).trans (h.zero g hg)⟩

/-- PAPER. P01 Lemma 32.4 (a). -/
theorem comp (h : Hides Δ K Φ) (ι : Γ' →* Γ) : Hides (Δ.comp ι) (K.comap ι) Φ :=
  ⟨fun _ hg => h.one _ hg, fun _ hg => h.zero _ hg⟩

/-- Transport along an isometry that commutes with the representations. -/
theorem map (h : Hides Δ K Φ) {Δ' : Representation Γ Z} {E : Matrix Z Y ℂ} (hE : Eᴴ * E = 1)
    (comm : ∀ g, Δ'.act g * E = E * Δ.act g) : Hides Δ' K (E *ᵥ Φ) := by
  have e (g) : braket (E *ᵥ Φ) (Δ'.act g *ᵥ E *ᵥ Φ) = braket Φ (Δ.act g *ᵥ Φ) := by
    rw [mulVec_mulVec, comm, ← mulVec_mulVec, braket_mulVec, mulVec_mulVec, hE, one_mulVec]
  exact ⟨fun g hg => (e g).trans (h.one g hg), fun g hg => (e g).trans (h.zero g hg)⟩

end Hides

/-! ## Fourier sampling -/

variable {n : ℕ}

theorem walsh_norm : ((√2 : ℂ)⁻¹ ^ n) * ((√2 : ℂ)⁻¹ ^ n) = (2 ^ n : ℂ)⁻¹ := by
  rw [← mul_pow, Crypto.inv_sqrt_two_mul_self, inv_pow]

theorem isUnitary_walsh : IsUnitary (walsh n) := by
  rw [walsh_eq_piKron]
  exact isUnitary_piKron fun _ => isUnitary_had

/-- Hadamard gates, `|v⟩|Ξ⟩ ↦ |v⟩ Δ(F v) |Ξ⟩`, Hadamard gates; the first register is the outcome. -/
@[expose] noncomputable def sampleOp (Δ : Representation Γ Y) (F : V n → Γ) : Matrix (V n × Y) (V n × Y) ℂ :=
  walsh n ⊗ₖ 1 * ctl (fun v => Δ.act (F v)) * walsh n ⊗ₖ 1

/-- `2^(-n) ∑ v, (-1)^(o·v) Δ(F v)`; for `F z = 2^i z` this is the operator `P_η` of P01 Lemma 4.2. -/
@[expose] noncomputable def component (Δ : Representation Γ Y) (F : V n → Γ) (o : V n) : Matrix Y Y ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ v, (sgn (o ⬝ᵥ v) : ℂ) • Δ.act (F v)

theorem isUnitary_sampleOp (Δ : Representation Γ Y) (F : V n → Γ) : IsUnitary (sampleOp Δ F) := by
  have hw : IsUnitary (walsh n ⊗ₖ (1 : Matrix Y Y ℂ)) := isUnitary_walsh.kronecker (by simp [IsUnitary])
  exact (hw.mul (isUnitary_ctl fun _ => Δ.unitary _)).mul hw

theorem sampleOp_mulVec (Δ : Representation Γ Y) (F : V n → Γ) (Φ : Y → ℂ) :
    sampleOp Δ F *ᵥ tensorOfTwo (ket 0) Φ = fun x => (component Δ F x.1 *ᵥ Φ) x.2 := by
  have e (v) : (fun b => tensorOfTwo (walsh n *ᵥ ket 0) Φ (v, b)) = (√2 : ℂ)⁻¹ ^ n • Φ := by
    ext
    simp [tensorOfTwo_apply, walsh]
  ext x
  rw [sampleOp, ← mulVec_mulVec, ← mulVec_mulVec, kronecker_mulVec_tensorOfTwo, one_mulVec, ctl_mulVec]
  simp only [e, component, smul_mulVec, mulVec_smul, sum_mulVec, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
    Finset.mul_sum, ← walsh_norm]
  rw [mulVec, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => by simp [walsh, one_apply]; ring

end QL.Sieve
