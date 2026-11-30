/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Uniform.Coins
import QL.Quantum.Uniform.Rules
import QL.Close.Short.FP
import QL.Quantum.Listing.Trusted.Template
public import QL.Close.Party.Bridge
public import QLStatement.Base.Tie.Party.Course
import QL.Close.Short.ToPoly
public import QL.Quantum.Texts.Law

/-! # The judgment `QKer` and the trusted notion `QPT` -/

public section

namespace QL

open Cryptography Common

/-! ## Uniform circuits with measurements and trusted circuits -/

namespace QKer

/-- A trusted circuit that is computed is run on the input of zeros. -/
theorem outcome {Q : QCtx} (hQ : Q.Ok) {C : Q.all.ι → QuantumCircuit} (hC : Poly Q.all C) (wf : ∀ j, (C j).WellFormed) :
    QKer Q fun j => outcome (C j) :=
  law hQ hC wf (.lam (.fin hC.circuit_a) (.const false))

variable {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {K : ∀ i, PMF (β i)}

/-- The circuit in the trusted format. -/
theorem exists_circuit (h : QKer (.of Γ) K) : ∃ (C : Γ.ι → QuantumCircuit) (out : ∀ i, List Bool → β i), Poly Γ C ∧
    (∀ i, (C i).WellFormed ∧ K i = (Cryptography.outcome (C i)).map (out i)) ∧
    Poly (Γ.ext (fun _ => List Bool) fun i l => l ∈ (Cryptography.outcome (C i)).support) fun p => out p.1 p.2.1 := by
  obtain ⟨μ, decode, coded, spec⟩ := h.exists_code
  obtain ⟨_, bound, small⟩ := coded.small_out
  obtain ⟨w, hw, le⟩ := h.ok.unary _ ((PBd.const 2).mul bound)
  have bits := coded.map (f := fun i v => padTo (w i) v.prefixCode) (.pad_bits hw.weaken Poly.var.val_prefixCode)
  obtain ⟨T, hT, cost, unit⟩ := (bits.weaken (X := fun _ => Fin 0 → Bool) (P := fun _ _ => True)
    (QCtx.Reg.pi (.fin (.un_const 0)) .bool)).unit h.ok (.un_const 0) hw
  have read i : (Cryptography.outcome ((T i).circuit .empty)).map BinaryTree.parse = μ i := by
    have law := (HUnit.law_circuit (unit i).1 QuantumCircuit.wf_empty fun _ => false).trans ((unit i).2 _ _ _ trivial)
    refine (congrArg (fun ν => (PMF.map List.ofFn ν).map BinaryTree.parse) ((PMF.map_id _).symm.trans law)).trans ?_
    refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ?_)
    refine (PMF.bind_congr_support fun v hv => congrArg PMF.pure ?_).trans (PMF.bind_pure _)
    have fits : v.prefixCode.length ≤ w i :=
      ((Nat.le_succ _).trans_eq v.length_prefixCode).trans ((Nat.mul_le_mul_left 2 (small i v hv)).trans (le i))
    exact (congrArg BinaryTree.parse (ofFn_padTo fits)).trans (BinaryTree.parse_prefixCode_append ..)
  refine ⟨fun i => (T i).circuit .empty, fun i l => decode i (.parse l),
    hT.hunit_circuit cost (.const _),
    fun i => ⟨(unit i).1.circuit QuantumCircuit.wf_empty, by rw [(spec i).1, ← read, PMF.map_comp]; rfl⟩,
    Poly.var.val_parse.val_hd.of_enc fun p => (spec p.1).2 _ ?_⟩
  exact read p.1 ▸ (PMF.mem_support_map_iff ..).2 ⟨_, p.2.2, rfl⟩

end QKer

/-! ## The trusted notion -/

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {K : ∀ i, PMF (β i)}

theorem Cryptography.QPT.qker (h : QPT x K) : QKer (.of (.given x)) K :=
  have ⟨_, f, hC, H, hf⟩ := h
  ((QKer.outcome .given hC.poly fun i => (H i).1).map (f := f) (hf.poly.le Ctx.ext_le_given)).congr
    fun i => (H i).2.symm

theorem QKer.qpt (h : QKer (.of (.given x)) K) : QPT x K :=
  have ⟨C, f, hC, H, hf⟩ := h.exists_circuit
  have g := Poly.given (ι := Σ i, {y // y ∈ (Cryptography.outcome (C i)).support}) (x := fun p => (x p.1, p.2.1))
  ⟨C, f, hC.fp, H, (hf.feed (f := f) g.fst.le_given g.snd fun p => p.2.2).fp⟩

end

end QL
