/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Staged.QForms
public import QLStatement.Base.Tie.Circuit.Hadamard
import QL.Quantum.Stages.Rules.Forms

/-! # The Hadamard gate under a control that is computed -/

public section

namespace QL

open Matrix Staged

@[simp] theorem Staged.mat_hadamardIf (c : Bool) : (hadamardIf c).mat = if c then Ket.had else 1 := by
  ext y x
  cases c <;> simp [hadamardIf, controlledHadamard, Ket.ctl, one_apply]

/-- The bit is computed, controls the gate, and is uncomputed. -/
theorem QStg.hadamardIf [Extra] [Extra.Had] {Q : QCtx} {rev : Prop} (hQ : Q.Ok) {c : Q.all.ι → Bool}
    (hc : Poly Q.all c) : QStg Q rev ⊤ ⊤ fun j => hadamardIf (c j) := by
  have gate := Extra.Had.gate hQ
  have unitary : Ket.IsUnitary (Ket.ctl fun c : Bool => if c then Ket.had else 1) :=
    Ket.isUnitary_ctl fun c => by
      cases c
      exacts [by simp [Ket.IsUnitary], Ket.isUnitary_had]
  have held : QStg Q rev (fun j (y : Bool × ZMod 2) => y.1 = c j) (fun j y => y.1 = c j) fun _ => .holds (enc ·.1) :=
    .holds hQ ((QStg.src gate).mono fun _ _ _ => trivial) [false] fun _ _ _ => rfl
  refine .through (P' := fun j y => y.1 = c j) (.map hQ (.of_small (QCtx.Reg.zmod (.const 2)))
    ((QStg.src gate).mono fun _ _ _ => trivial) (fun _ => Prod.snd) (hc.weaken.mk .var) Poly.var.snd
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun _ _ y control =>
      ⟨y.2, trivial, fun _ => ⟨fun e => congrArg Prod.snd e, fun e => Prod.ext control.symm e⟩⟩)
    (held.seq (.seq (.tidy (.unitaryOn gate (fun _ => mul_eq_one_comm.1 unitary) fun _ x y ne => ?_)) held))
  rw [by_contra fun off : ¬y.1 = x.1 => ne (ite_eq_right off)]

end QL
