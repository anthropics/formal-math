/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Rules
public import QL.Quantum.Uniform.Op
public import QL.Ket.Distance.Operator

/-! # Operators that are carried out up to an error (P01 Convention A.9, Distances)

Distances between operators are taken in the operator norm on the subspace on which the ancilla qubits are in the state
`|0⟩`. -/

public section

namespace QL

open Crypto Quantum Matrix Ket
open scoped Kronecker

namespace Ket

variable {A B C N : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype N] [DecidableEq N] [Zero N]

/-- `U`, with the ancillas `N`, is within `ε` of `U₀`. -/
@[expose] def Near (U : Matrix (B × N) (A × N) ℂ) (U₀ : Matrix B A ℂ) (ε : ℝ) : Prop :=
  ∀ φ, knorm (U *ᵥ tensorOfTwo φ (ket 0) - tensorOfTwo (U₀ *ᵥ φ) (ket 0)) ≤ ε * knorm φ

namespace Near

variable {U : Matrix (B × N) (A × N) ℂ} {U₀ : Matrix B A ℂ} {ε ε' : ℝ}

theorem mono (h : Near U U₀ ε) (e : ε ≤ ε') : Near U U₀ ε' :=
  fun φ => (h φ).trans (mul_le_mul_of_nonneg_right e (knorm_nonneg φ))

theorem kronecker_one (U₀ : Matrix B A ℂ) : Near (U₀ ⊗ₖ (1 : Matrix N N ℂ)) U₀ 0 := fun φ => by
  rw [kronecker_mulVec_tensorOfTwo, one_mulVec]; simp

theorem smul (h : Near U U₀ ε) {z : ℂ} (hz : ‖z‖ = 1) : Near (z • U) (z • U₀) ε := fun φ => by
  have scaled : tensorOfTwo ((z • U₀) *ᵥ φ) (ket (0 : N)) = z • tensorOfTwo (U₀ *ᵥ φ) (ket 0) := by
    ext
    simp [tensorOfTwo_apply, smul_mulVec]
  rw [scaled, smul_mulVec, ← smul_sub, knorm_phase_smul hz]
  exact h φ

theorem mul [DecidableEq A] [DecidableEq B] {V : Matrix (C × N) (B × N) ℂ} {V₀ : Matrix C B ℂ} (hV : Near V V₀ ε')
    (h : Near U U₀ ε) (iV : Vᴴ * V = 1) (iU : U₀ᴴ * U₀ = 1) : Near (V * U) (V₀ * U₀) (ε' + ε) := fun φ => by
  have second := hV (U₀ *ᵥ φ)
  rw [knorm_mulVec_of_isometry _ iU] at second
  rw [← mulVec_mulVec, ← mulVec_mulVec, add_mul, add_comm]
  refine (knorm_sub_le _ (V *ᵥ tensorOfTwo (U₀ *ᵥ φ) (ket 0)) _).trans (add_le_add (le_of_eq_of_le ?_ (h φ)) second)
  rw [← mulVec_sub, knorm_mulVec_of_isometry _ iV]

/-- The error is bounded for each content of the controlling register. -/
theorem ctl [DecidableEq C] {U : C → Matrix (B × N) (A × N) ℂ} {U₀ : C → Matrix B A ℂ} (h : ∀ c, Near (U c) (U₀ c) ε)
    (h0 : 0 ≤ ε) : Near ((ctl U).submatrix (Equiv.prodAssoc C B N) (Equiv.prodAssoc C A N)) (ctl U₀) ε := fun φ => by
  rw [← knorm_comp_equiv (Equiv.prodAssoc C B N).symm]
  refine knorm_le_of_slices h0 fun c => le_of_eq_of_le (congrArg _ (funext fun _ => ?_)) (h c fun a => φ (c, a))
  simp [Fintype.sum_prod_type, mulVec, dotProduct, Ket.ctl, tensorOfTwo_apply]

/-- The form with the embedding of the register. -/
theorem funMatrix [DecidableEq A] [DecidableEq B] (h : Near U U₀ ε) (φ : A → ℂ) :
    knorm (U *ᵥ funMatrix (·, 0) *ᵥ φ - funMatrix (·, 0) *ᵥ U₀ *ᵥ φ) ≤ ε * knorm φ := by
  simpa only [← tensorOfTwo_ket] using h φ

end Near

end Ket

/-- An operator `ideal`, and the operator `op` that carries it out approximately with the ancillas `N`. -/
structure Apx (B A N : Type) : Type where
  /-- what the circuit does -/
  op : Matrix (B × N) (A × N) ℂ
  /-- what it is meant to do -/
  ideal : Matrix B A ℂ

namespace Apx

variable {A B C N : Type}

/-- An operator that is carried out exactly. -/
@[expose] def exact [DecidableEq N] (U : Matrix B A ℂ) : Apx B A N := ⟨U ⊗ₖ 1, U⟩

/-- First `X`, then `Y`, with the same ancillas. -/
@[expose]
def mul [Fintype B] [Fintype N] (Y : Apx C B N) (X : Apx B A N) : Apx C A N := ⟨Y.op * X.op, Y.ideal * X.ideal⟩

/-- `X c`, where `c` is the content of a further register. -/
@[expose] def ctl [DecidableEq C] (X : C → Apx B A N) : Apx (C × B) (C × A) N :=
  ⟨(Ket.ctl fun c => (X c).op).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..), Ket.ctl fun c => (X c).ideal⟩

/-- The same operator on a register that is arranged in another way. -/
@[expose] def conj (X : Apx B B N) (e : C ≃ B) : Apx C C N :=
  ⟨X.op.submatrix (e.prodCongr (.refl N)) (e.prodCongr (.refl N)), X.ideal.submatrix e e⟩

/-- `X 0`, `X 1`, … one after the other. -/
@[expose] def prod [DecidableEq N] [Fintype A] [DecidableEq A] [Fintype N] {r : ℕ} (X : Fin r → Apx A A N) :
    Apx A A N :=
  ⟨prodRev fun l => (X l).op, prodRev fun l => (X l).ideal⟩

/-- The inverse of a unitary operator. -/
@[expose] def adj (X : Apx B A N) : Apx A B N := ⟨X.opᴴ, X.idealᴴ⟩

/-- The circuit of `X`, regarded as an approximation of `U`. -/
@[expose] def aim (X : Apx B A N) (U : Matrix B A ℂ) : Apx B A N := ⟨X.op, U⟩

/-- A register `C` that is not touched. -/
@[expose]
def left (C : Type) [DecidableEq C] (X : Apx B B N) : Apx (B × C) (B × C) N := (ctl fun _ : C => X).conj (.prodComm ..)

/-- The register `C` is counted among the ancillas. -/
@[expose] def inside (Y : Apx (A × C) (A × C) N) (U : Matrix A A ℂ) : Apx A A (C × N) :=
  ⟨Y.op.submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm, U⟩

theorem ideal_left [DecidableEq C] (X : Apx B B N) : (X.left C).ideal = X.ideal ⊗ₖ 1 := by
  ext p q; simp [left, conj, ctl, Ket.ctl, one_apply]

variable [DecidableEq N] [Fintype A] [Fintype B] [Fintype C] [Fintype N] [Zero N] [DecidableEq A]

/-- Both operators are isometries, and they are within `ε` of each other. -/
structure Good (X : Apx B A N) (ε : ℝ) : Prop where
  op : X.opᴴ * X.op = 1
  ideal : X.idealᴴ * X.ideal = 1
  nonneg : 0 ≤ ε
  near : Near X.op X.ideal ε

namespace Good

variable {X : Apx B A N} {ε ε' : ℝ}

theorem mono (h : X.Good ε) (e : ε ≤ ε') : X.Good ε' := ⟨h.op, h.ideal, h.nonneg.trans e, h.near.mono e⟩

theorem exact {U : Matrix B A ℂ} (h : Uᴴ * U = 1) : (exact U : Apx B A N).Good 0 :=
  ⟨isometry_kronecker_one h, h, le_rfl, .kronecker_one U⟩

theorem mul [DecidableEq B] {Y : Apx C B N} (hY : Y.Good ε') (h : X.Good ε) : (Y.mul X).Good (ε' + ε) :=
  ⟨mul_isometry hY.op h.op, mul_isometry hY.ideal h.ideal, add_nonneg hY.nonneg h.nonneg,
    hY.near.mul h.near hY.op h.ideal⟩

theorem ctl [DecidableEq C] {X : C → Apx B A N} (h0 : 0 ≤ ε) (h : ∀ c, (X c).Good ε) : (ctl X).Good ε := by
  refine ⟨?_, ?_, h0, .ctl (fun c => (h c).near) h0⟩ <;>
    simp only [Apx.ctl, conjTranspose_submatrix, submatrix_mul_equiv, ctl_conjTranspose, ctl_mul, (h _).op, (h _).ideal,
      ctl_one, submatrix_one_equiv]

theorem conj [DecidableEq B] [DecidableEq C] {X : Apx B B N} (h : X.Good ε) (e : C ≃ B) : (X.conj e).Good ε := by
  refine ⟨?_, ?_, h.nonneg, fun φ => ?_⟩
  iterate 2 simp only [Apx.conj, conjTranspose_submatrix, submatrix_mul_equiv, h.op, h.ideal, submatrix_one_equiv]
  have := h.near (φ ∘ e.symm)
  rw [knorm_comp_equiv, ← knorm_comp_equiv (e.prodCongr (.refl N))] at this
  simp only [Apx.conj, submatrix_mulVec_equiv]
  exact this

theorem prod_sum {r : ℕ} {X : Fin r → Apx A A N} {ε : Fin r → ℝ} (h : ∀ l, (X l).Good (ε l)) :
    (prod X).Good (∑ l, ε l) := by
  induction r with
  | zero => simpa [Apx.prod, Apx.exact, prodRev] using exact (U := (1 : Matrix A A ℂ)) (N := N) (by simp)
  | succ r ih =>
    rw [Fin.sum_univ_succ, add_comm (ε 0)]
    simpa only [Apx.prod, prodRev_succ] using! (ih fun l => h l.succ).mul (h 0)

theorem prod {r : ℕ} {X : Fin r → Apx A A N} (h : ∀ l, (X l).Good ε) : (prod X).Good (r * ε) := by
  simpa using prod_sum h

variable [DecidableEq B] [DecidableEq C] {X : Apx B B N}

theorem adj (h : X.Good ε) : X.adj.Good ε := by
  have op := IsUnitary.adj h.op
  have id := IsUnitary.adj h.ideal
  refine ⟨op, id, h.nonneg, fun φ => ?_⟩
  have := h.near (X.idealᴴ *ᵥ φ)
  rwa [knorm_mulVec_of_isometry X.idealᴴ id, mulVec_mulVec, mul_eq_one_comm.1 h.ideal, one_mulVec, ← knorm_neg, neg_sub,
    ← knorm_mulVec_of_isometry X.opᴴ op, mulVec_sub, mulVec_mulVec, h.op, one_mulVec] at this

open scoped Matrix.Norms.L2Operator in
theorem aim {U : Matrix B B ℂ} (h : X.Good ε) (hU : IsUnitary U) (near : ‖X.ideal - U‖ ≤ ε') :
    (X.aim U).Good (ε + ε') := by
  refine ⟨h.op, hU, add_nonneg h.nonneg ((norm_nonneg _).trans near),
    fun φ => (knorm_sub_le _ (tensorOfTwo (X.ideal *ᵥ φ) (ket 0)) _).trans ?_⟩
  rw [add_mul, knorm_tensorOfTwo_sub, ← sub_mulVec]
  exact add_le_add (h.near φ) (by simpa [knorm_eq_sqrt (ket _), Apx.aim] using knorm_le_of_norm_le near φ)

theorem left (h : X.Good ε) : (X.left C).Good ε := (Good.ctl h.nonneg fun _ => h).conj _

omit [Fintype A] [Fintype C] [Fintype N] [DecidableEq A] in
private theorem tensorOfTwo_ket_inside [Zero C] (ψ : A → ℂ) :
    tensorOfTwo ψ (ket (0 : C × N)) = tensorOfTwo (tensorOfTwo ψ (ket 0)) (ket 0) ∘
      (Equiv.prodAssoc A C N).symm := by
  ext ⟨a, u, v⟩
  simp [tensorOfTwo_apply, Pi.single_apply, Prod.ext_iff, ite_and]
  grind

/-- The register `C` is blank before and, ideally, after. -/
theorem inside [Zero C] {Y : Apx (A × C) (A × C) N} (h : Y.Good ε) {U : Matrix A A ℂ} (hU : IsUnitary U)
    (clean : ∀ φ, Y.ideal *ᵥ tensorOfTwo φ (ket 0) = tensorOfTwo (U *ᵥ φ) (ket 0)) : (Y.inside U).Good ε := by
  refine ⟨IsUnitary.submatrix h.op _, hU, h.nonneg, fun φ => ?_⟩
  have near := h.near (tensorOfTwo φ (ket 0))
  rw [clean] at near
  rw [tensorOfTwo_ket_inside, tensorOfTwo_ket_inside, Apx.inside, submatrix_mulVec_equiv, Function.comp_assoc,
    Equiv.symm_symm, Equiv.symm_comp_self, Function.comp_id]
  exact (knorm_comp_equiv _ (_ - _)).trans_le (near.trans_eq (by simp [knorm]))

/-- The state that is prepared from `|0⟩`, when `C` is counted among the ancillas. -/
theorem knorm_inside_sub_le [Zero A] [Zero C] {Y : Apx (A × C) (A × C) N} (h : Y.Good ε) (U : Matrix A A ℂ)
    (φ : A → ℂ) :
    knorm ((Y.inside U).op *ᵥ ket 0 - funMatrix (·, 0) *ᵥ φ) ≤
      ε + knorm (Y.ideal *ᵥ ket 0 - funMatrix (·, 0) *ᵥ φ) := by
  have near := (h.near (ket 0)).trans_eq (by simp [knorm] : _ = ε)
  have rest := knorm_tensorOfTwo_sub (Y.ideal *ᵥ ket 0) (tensorOfTwo φ (ket 0)) (ket (0 : N))
  rw [knorm_eq_sqrt (ket _), nsq_ket, Real.sqrt_one, mul_one] at rest
  rw [← tensorOfTwo_ket, ← tensorOfTwo_ket, ← Prod.mk_zero_zero, ket, ← tensorOfTwo_single, tensorOfTwo_ket_inside,
    tensorOfTwo_ket_inside, Apx.inside, submatrix_mulVec_equiv, Function.comp_assoc, Equiv.symm_symm,
    Equiv.symm_comp_self, Function.comp_id, tensorOfTwo_single]
  exact (knorm_comp_equiv _ (_ - _)).trans_le ((knorm_sub_le ..).trans (add_le_add near rest.le))

end Good

end Apx

end QL
