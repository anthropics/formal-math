/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Applying
import QL.Quantum.Listing.Trusted.Block
import QL.Quantum.Uniform.Template.Flat
public import QL.Quantum.Built.Party.Enact
import QL.Quantum.Built.Universal.Rounds
import QL.Quantum.Stages.Rules.Forms

/-! # The universal circuit: the gates of the circuit in the input register are applied one by one -/

public section

namespace QL

open Common Cryptography

/-- Deferred measurement: the gates one by one give the outcome of the circuit. -/
theorem Common.QuantumCircuit.WellFormed.hasLaw_applied {C : QuantumCircuit} (h : C.WellFormed) {N : ℕ}
    (le : C.gates.length ≤ N) :
    (C.applied N).HasLaw (outcome C) := by
  have all := (Staged.mat_map_seq (fun (_ : Unit) _ => false) _).trans
    (congrArg (Matrix.submatrix · id _) (QuantumCircuit.mat_rounds (Staged.mat_holds fun y => enc (List.ofFn y))
      C.gates N))
  rw [List.take_of_length_le le] at all
  have state := funext fun y => congrFun₂ all y ()
  have law := Trial.HasLaw.born ((congrArg _ state).trans C.nsq_gates)
    fun y => List.ofFn fun k : Fin C.outputQubits => y ((k.natAdd C.inputQubits).castAdd C.otherQubits)
  rw [state] at law
  rw [outcome, ← h.law_gates, PMF.map_comp]
  exact law

/-- The circuits `C j` are part of the input. -/
theorem QTrial.applied {Q : QCtx} (hQ : Q.Ok) {N : Q.par.ι → ℕ} (hN : PolyU Q.par N) {C : Q.all.ι → QuantumCircuit}
    (hC : Poly Q.all C) : QTrial Q fun j => (C j).applied (N (Q.π j)) := by
  have hn := (hC.circuit_a.un_add hC.circuit_o).un_add hC.circuit_w
  have qubits : Q.Occ (fun j => Fin ((C j).inputQubits + (C j).outputQubits + (C j).otherQubits) → Bool) ⊤ :=
    .of_small (QCtx.Reg.pi (.fin hn) .bool)
  have gates : Poly Q.all fun j => (C j).gates := hC.circuit_steps.list_filterMap Poly.var.sum_getLeft?
  have gate : Poly (Q.round N).all fun p => (C p.1).gates[p.2.1.n]?.toList :=
    (gates.weaken.list_getElem?_un .var).option_toList
  have step := QStg.step (QOp.placed (hQ.round N) hn.weaken gate)
  have held := step.seq (.holdsCopy (v := fun _ y => enc (List.ofFn y)) step.ok step.tgt (Poly.ofFn_fun .var))
  have output {P} :
      Poly (Q.all.ext (fun j => Fin ((C j).inputQubits + (C j).outputQubits + (C j).otherQubits) → Bool) P)
        fun p (k : Fin (C p.1).outputQubits) =>
      p.2.1 ((k.natAdd (C p.1).inputQubits).castAdd (C p.1).otherQubits) :=
    .lam (.fin hC.circuit_o.weaken) (.app (f := fun p : (Ctx.all (Q.all.ext _ P) _).ι => p.1.2.1) Poly.var.weaken
      (Poly.fin_natAdd hC.circuit_a.toPoly.weaken⁺ .var).fin_castAdd)
  exact .born ((QStg.blank hQ hn).seq
    (.iter (S := fun j _ => Fin ((C j).inputQubits + (C j).outputQubits + (C j).otherQubits) → Bool)
    (P := fun _ _ => ⊤) hQ hN qubits held)) output.ofFn_fun

/-- The box answers the circuits in `ok` by their outcomes. -/
@[expose] def HBox.Outcomes {a o : ℕ} (β : HBox a o) (ok : QuantumCircuit → Prop) : Prop :=
  ∀ C, ok C → β.answer reading C = (outcome C).map some

/-- The universal circuit as a unit. -/
theorem exists_applying [HMode] {Γ : Ctx} {ok : Γ.ι → QuantumCircuit → Prop} (hΓ : (QCtx.of Γ).Ok)
    (short : Small Γ (fun _ => QuantumCircuit) ok) (wf : ∀ i C, ok i C → C.WellFormed) (a o : Γ.ι → ℕ) :
    ∃ (a' o' : Γ.ι → ℕ) (U : ∀ i, HUnit (a' i) (o' i)),
    PolyU Γ a' ∧ PolyU Γ o' ∧ Poly Γ U ∧ PBd Γ (fun i => (U i).cost) ∧ ∀ i, ∃ hU : (U i).WF (a i) (o i),
      Builds (a i) (o i) (applying (ok i)) (U i) ∧ ∀ β, ((U i).box hU β).Outcomes (ok i) := by
  obtain ⟨b, hb, small⟩ := short
  obtain ⟨N, hN, room⟩ := hΓ.exists_le hb
  have ha' : PolyU Γ fun i => 2 * N i := (Poly.un_const 2).un_mul hN
  have ho' : PolyU Γ fun i => 2 * (2 * N i + 1) := (Poly.un_const 2).un_mul ha'.un_succ
  have size i C (h : ok i C) : leafCount C ≤ N i := (small i C h).trans (room i)
  have fits i C (h : ok i C) : (bitsOf C).length ≤ 2 * N i :=
    (length_bitsOf_le C).trans (Nat.mul_le_mul_left 2 (size i C h))
  have gates i C (h : ok i C) : C.gates.length ≤ N i := (List.length_filterMap_le ..).trans
    ((Nat.le_add_left ..).trans (C.size_le_leafCount.trans (size i C h)))
  have spelt i C (h : ok i C) (y : List Bool) (e : y.length = C.outputQubits) : leafCount y ≤ 2 * N i + 1 :=
    (leafCount_bits_le y).trans
      (by have : C.inputQubits + C.outputQubits + C.otherQubits + _ ≤ _ :=
        C.size_le_leafCount.trans (size i C h); omega)
  let Held := HoldsInput (fun i => 2 * N i) ok
  let Q := (QCtx.of Γ).ext (fun i => Fin (2 * N i) → Bool) Held
  have hQ : Q.Ok := hΓ.ext ((QCtx.Reg.pi (Q := .of Γ) (.fin ha') .bool).mono fun _ _ _ => trivial)
  have hC : Poly Q.all fun p => p.2.2.choose := Poly.var.le (le_inputHeld fits ha')
  have trial := QTrial.applied hQ hN hC
  have calls := (HCalls.of (a := a) (o := o) trial (.of_small trial.small) fun _ _ => id).map (P' := ⊤)
    (f := fun p y => writeOut (2 * (2 * N p.1 + 1)) (some y))
    (.pad_bits ho'.weaken⁺ ((Poly.const true).cons (Poly.val_prefixCode Poly.var.enc)))
    (.of_small (QCtx.Reg.pi (Q := Q) (.fin ho'.weaken) .bool)) fun _ _ _ => trivial
  let R (W : Type) i (C : QuantumCircuit) : Caller W 0 (Fin (2 * (2 * N i + 1)) → Bool) :=
    (Caller.of (C.applied (N i))).map fun y => writeOut _ (some y)
  obtain ⟨w, D, hU, ⟨m, hm, cost⟩, unit⟩ := HCalls.unitOn (ok := Held)
    (R := fun 𝓑 i x => R 𝓑.T i x.2.choose) calls hΓ ha' ho'
  refine ⟨_, _, _, ha', ho', hU, ((PBd.const 3).mul hm).of_le cost, fun i => ?_⟩
  obtain ⟨hU, -, runs⟩ := unit i
  replace runs (𝓑 : Plug) (good : 𝓑.Good (a i) (o i)) : (HUnit.mk (w i) _ (D i)).RunsOn 𝓑 (a i) (o i)
      (fun C : Subtype (ok i) => padTo _ (bitsOf C.1)) fun C => R 𝓑.T i C.1 := by
    let code (C : Subtype (ok i)) : Subtype (Held i) := ⟨padTo _ (bitsOf C.1), C.1, C.2, rfl⟩
    have chosen C : (code C).2.choose = C.1 := congrArg Subtype.val (inputHeld_eq fits C.2)
    have same : (fun x : Subtype (Held i) => R 𝓑.T i x.2.choose) ∘ code = fun C => R 𝓑.T i C.1 :=
      funext fun C => congrArg (R 𝓑.T i) (chosen C)
    exact same ▸ (runs 𝓑 good).comp (φ := code) fun C C' e => Subtype.ext (by rw [← chosen, e, chosen])
  refine ⟨hU, fun 𝓑 ready => ?_, fun β C h => ?_⟩
  · have := ready.finite
    obtain ⟨V, carries, implements⟩ := (runs 𝓑 ready.good).purify (hT := hU)
    refine ⟨_, _, carries, N i, fun C h => ⟨gates i C h, fits i C h, fun y e => ?_⟩, ?_⟩
    · have := length_bitsOf y
      have := spelt i C h y e
      omega
    · have start : (fun g : Fin 0 → 𝓑.T => (fun _ : Fin (w i) => false, 𝓑.emb ∘ g)) =
          fun _ => (fun _ => false, fun _ => 𝓑.zero) := funext fun _ => Prod.ext rfl (funext nofun)
      exact start ▸ implements
  · have law := (runs _ (Plug.good_single (β := β))).hasLaw hU ⟨C, h⟩
    rw [HBox.answer, ite_eq_left (fits i C h),
      law.unique ((Caller.HasLaw.of ((wf i C h).hasLaw_applied (gates i C h))).map _), PMF.map_comp]
    refine PMF.bind_congr_support fun y hy => congrArg PMF.pure (reading_writeOut fun _ e => ?_)
    obtain ⟨z, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    exact Option.some.inj e ▸ Nat.mul_le_mul_left 2 (spelt i C h _ List.length_ofFn)

end QL
