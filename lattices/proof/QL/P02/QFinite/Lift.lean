/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.QFinite.Sample
public import QL.P02.QWords
public import QL.Quantum.Listing.Written.Fresh

/-! # Words for the rotations and phase shifts in templates -/

public section

namespace QL

open Matrix HCirc

variable [mode : HMode] [Phase] (E : HEnv)

namespace P02

variable {E} [Turns] {W : Bool → ℕ → ℕ → HCirc (Fin (Turns.spare + 2)) (Fin 0)} (h : Turns.Worded E W)
include h

private theorem Turns.Worded.stg (k : Bool) {Q : QCtx} {e d : Q.par.ι → ℕ} (hQ : Q.Ok) (he : PolyU Q.par e)
    (hd : PolyU Q.par d) : letI := mode.extra E
    QStg Q True ⊤ ⊤ fun j => .step (((W k (e (Q.π j)) (d (Q.π j))).op E).submatrix (turnWires _) (turnWires _)) := by
  let _ := mode.extra E
  obtain ⟨word, cost⟩ := h.poly (k := fun _ => k) (.const k) he hd
  have wires : PolyU Q.par fun _ => Turns.spare + 2 := h.spare.un_add (.un_const 2)
  have gate := QOp.gates hQ wires (word.hcirc_circ cost) fun i => (h.wf k (e i) (d i) 0 0).circ
  have bit : Q.Reg fun _ => ZMod 2 := .zmod (.const 2)
  refine .unitary ((gate.conj ((bit.prod bit).prod (.bits (hQ.pbd h.spare.bd))) (e := fun _ => turnWires _) ?_ ?_).congr
    fun j => congrArg (submatrix · _ _) ?_) fun _ => mul_eq_one_comm.1 (((h.wf _ _ _ 0 0).isUnitary_op E).submatrix _)
  · have rest : Poly (Q.on fun _ => Two × Bits Turns.spare) fun p => p.2.1.2 := Poly.var.snd
    exact Poly.var.fst.fst.bitEquiv.fin_cons (Poly.var.fst.snd.bitEquiv.fin_cons
      (.lam (.fin h.spare) (Poly.bitEquiv (by poly))))
  · have later : Poly ((Q.on fun _ => Fin (Turns.spare + 2) → Bool).all fun _ => Fin Turns.spare)
        fun p => p.2.1.succ.succ := (Poly.var.fin_val.nat_add (.const 2)).fin_mk
    have read m lt : Poly (β := fun _ => ZMod 2) (Q.on fun _ => Fin (Turns.spare + 2) → Bool) fun p =>
        finTwoEquiv.symm (p.2.1 ⟨m, lt⟩) :=
      have wire : Poly (Q.on fun _ => Fin (Turns.spare + 2) → Bool) fun _ => (⟨m, lt⟩ : Fin _) := (Poly.const m).fin_mk
      .bitEquiv_symm (by poly)
    have rest : Poly (β := fun _ => Bits Turns.spare) (Q.on fun _ => Fin (Turns.spare + 2) → Bool) fun p k =>
        finTwoEquiv.symm (p.2.1 k.succ.succ) := .lam (.fin h.spare) (Poly.bitEquiv_symm (by poly))
    exact ((read 0 (by omega)).mk (read 1 (by omega))).mk rest
  · exact (h.wf k _ _ 0 0).gatesOp_circ

private theorem Turns.Worded.uniform : @Turns.Uniform _ _ (mode.extra E) :=
  letI := mode.extra E
  ⟨h.spare, fun hQ he hd => (h.stg false hQ he hd).oneWay.congr fun _ => congrArg _ (h.rot ..).symm,
    fun hQ he hd => (h.stg true hQ he hd).congr fun _ => congrArg _ (h.shift ..).symm⟩

theorem Turns.Worded.built : @Turns.Built _ _ (.only E) _ :=
  letI := Among.only E
  ⟨⟨E, rfl⟩, _, h.uniform, inferInstance⟩

/-- Circuits that are written out apply the operators. -/
theorem Turns.Worded.spelt : ∃ _ : Extra, Turns.Uniform ∧ @Extra.Hosted _ (.only E) _ :=
  ⟨_, h.uniform, inferInstance⟩

end P02

end QL
