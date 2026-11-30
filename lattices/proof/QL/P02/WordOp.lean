/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Given

/-! # Uniform circuits with foreign gates and without calls

`C.op E` is the operator of a template without registers when the foreign gates act as `E` says. -/

public section

namespace QL

open Crypto Quantum Matrix Ket
open scoped Kronecker

namespace HCirc

variable {ι κ ρ : Type} [Fintype ι] [DecidableEq ι] {C D : HCirc ι (Fin 0)} {E : HEnv} {a o : ℕ}

/-- The operator of a template without registers. -/
@[expose] noncomputable def op (C : HCirc ι (Fin 0)) (E : HEnv) : Matrix (ι → Bool) (ι → Bool) ℂ :=
  (C.mat (HBox.empty E)).submatrix (·, Fin.elim0) (·, Fin.elim0)

theorem op_mulVec (φ : (ι → Bool) → ℂ) :
    C.op E *ᵥ φ = fun y => C.act (HBox.empty E) (fun p => φ p.1) (y, Fin.elim0) := by
  funext y
  rw [← mat_mulVec]
  exact Fintype.sum_equiv (Equiv.prodUnique _ (Fin 0 → Unit)).symm _ _ fun z =>
    congrArg (fun v => C.mat _ _ (z, v) * φ z) (Subsingleton.elim ..)

/-- The gates of a circuit as a template. -/
theorem op_hgates {G : Type} [Gates G] [Gates.Matrices G] [Spelling G] [Spelling.Sound G E] {n : ℕ}
    (l : List (Placed n G)) : (of (l.flatMap Placed.hgates)).op E =
      (circuitOperator l).submatrix (bitsEquiv n).symm (bitsEquiv n).symm :=
  ext_iff_mulVec.2 fun φ => funext fun y => by
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective y
    rw [op_mulVec, submatrix_mulVec_equiv, Function.comp_apply, Equiv.symm_apply_apply]
    exact Placed.act_flatMap l ..

variable [HMode] [Phase]

theorem WF.isUnitary_op (h : C.WF 0 0) (E : HEnv) : IsUnitary (C.op E) := by
  have whole : IsUnitary (C.mat (HBox.empty E)) := by
    ext p q
    have kept := (h.braket_act (β := HBox.empty E) (ket p) (ket q)).trans (braket_ket ..)
    rw [← mat_mulVec, ← mat_mulVec, mulVec_single_one, mulVec_single_one] at kept
    exact kept
  exact whole.submatrix (Equiv.prodUnique (ι → Bool) (Fin 0 → Unit)).symm

end HCirc

theorem HCirc.WF.gatesOp_circ {mode : HMode} {_ : Phase} {ι : Type} [Fintype ι] [DecidableEq ι]
    {C : HCirc ι (Fin 0)} {E : HEnv} {a o} (wf : C.WF a o) : @gatesOp E _ _ _ C.circ = C.op E :=
  ext_iff_mulVec.2 fun ψ => by
    rw [op_mulVec, Circ.WF.gatesOp_mulVec (ex := E) wf.circ]
    exact funext fun y => (wf.act_circ (.empty E) (ψ ·.1) y _).symm

end QL
