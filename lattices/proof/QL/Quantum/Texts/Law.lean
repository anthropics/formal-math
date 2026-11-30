/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Uniform.Coins
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Texts.Calls.Typed
import QL.Quantum.Listing.Universal.Gate
import QL.Quantum.Ops.Calls.FillPoly
public import QL.Quantum.Listing.Trusted.Given
import QL.Quantum.Uniform.Template.Flat
public import QL.Quantum.Texts.Basic
import QL.Quantum.Listing.Units.Single

/-! # The laws of uniform circuits

`QKer Q K`: a uniform circuit carries out some staged circuit whose output has the distribution `K`. -/

public section

namespace QL

open Crypto Quantum Matrix Ket QL.BinaryTree Staged Hole

variable {Q Q' : QCtx} {W X Y Z : Q.all.ι → Type} [∀ j, Enc (W j)] [∀ j, Enc (X j)] [∀ j, Enc (Y j)] [∀ j, Enc (Z j)]

/-- The output of a uniform circuit has the distribution `K j`. -/
def QKer [ph : Phase] (Q : QCtx) {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] (K : ∀ j, PMF (Y j)) : Prop :=
  ∃ R, QTrial Q R ∧ ∀ j, (R j).HasLaw (K j)

namespace QKer

variable [Phase] {K K' : ∀ j, PMF (Y j)}

theorem ok (h : QKer Q K) : Q.Ok := have ⟨_, h, _⟩ := h; h.ok

theorem congr (h : QKer Q K) (e : ∀ j, K j = K' j) : QKer Q K' := funext e ▸ h

/-- Prepare a state, measure, and read the output off the outcome. -/
theorem born [∀ j, Fintype (W j)] [∀ j, Nonempty (W j)] [∀ j, Enc.Injective (W j)] {ψ : ∀ j, W j → ℂ} (h : QState Q ψ)
    {out : ∀ j, W j → Y j} (ho : Poly (Q.on W) fun p => out p.1 p.2.1) : QKer Q fun j => (born (ψ j)).map (out j) :=
  ⟨_, .born (.step h) (ho.extMono fun _ _ _ => trivial), fun j => .born (h.nsq_eq j) _⟩

theorem map (h : QKer Q K) {f : ∀ j, Y j → Z j}
    (hf : Poly (Q.all.ext Y fun j y => y ∈ (K j).support) fun p => f p.1 p.2.1) : QKer Q fun j => (K j).map (f j) :=
  have ⟨_, h, law⟩ := h
  ⟨_, h.map (hf.extMono fun j _ => (law j).mem_support.2), fun j => (law j).map _⟩

theorem via {Y : Q'.all.ι → Type} [∀ j, Enc (Y j)] {K : ∀ j, PMF (Y j)} (h : QKer Q' K) (hQ : Q.Ok) {φ₀ φ}
    (H : Q.Hom Q' φ₀ φ) : QKer Q fun j => K (φ j) :=
  have ⟨_, h, law⟩ := h
  ⟨_, h.via hQ H, fun _ => law _⟩

theorem weaken (h : QKer Q K) {P : ∀ j, X j → Prop} (hX : Small Q.all X P) : QKer (Q.ext X P) fun p => K p.1 :=
  h.via (h.ok.ext hX) (.weaken Q X P)

/-- An object that is used several times is computed once and kept on a register. -/
theorem share (hQ : Q.Ok) {x : ∀ j, X j} (hx : Poly Q.all x)
    (h : (Q.ext X fun j v => v = x j).Ok → Poly (Q.all.ext X fun j v => v = x j) (fun p => x p.1) →
      QKer (Q.ext X fun j v => v = x j) fun p => K p.1) : QKer Q K :=
  (h (hQ.ext (.of_le hx.leafCount fun _ _ e => e ▸ le_rfl))
    ((Poly.var.congr fun p => p.2.2).resize hx.leafCount.weaken)).via hQ (.cut (P := fun j v => v = x j) hx fun _ =>
      rfl)

theorem le {Γ Δ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {K : ∀ i, PMF (β i)} (h : QKer (.of Γ) K)
    (hΔ : (QCtx.of Δ).Ok) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : QKer (.of Δ) fun j => K (φ j) := h.via hΔ (.of hφ)

/-- The circuit as a job; `dec` reads every tree as an output. -/
theorem job (h : QKer Q K) {dec : ∀ j, BinaryTree → Y j} (hd : Poly (Q.on fun _ => BinaryTree) fun p => dec p.1 p.2.1)
    (de : ∀ j y, dec j (enc y) = y) :
    ∃ (J : Q.all.ι → Job) (out : ∀ j, List Bool → Y j), Poly Q.all J ∧ (∀ j, Circ.WF (J j).gates) ∧
      Poly (Q.on fun _ => List Bool) (fun p => out p.1 p.2.1) ∧ ∀ j, K j = (J j).law.map (out j) :=
  have ⟨_, h, law⟩ := h
  have ⟨J, out, hJ, wf, ho, runs⟩ := h.job hd de
  ⟨J, out, hJ, wf, ho, fun j => (law j).unique ((runs j).hasLaw (wf j))⟩

/-- The circuit puts out a tree that begins with the output. -/
theorem exists_code (h : QKer Q K) : ∃ (μ : Q.all.ι → PMF BinaryTree) (decode : ∀ j, BinaryTree → Y j), QKer Q μ ∧
    ∀ j, K j = (μ j).map (decode j) ∧ ∀ v ∈ (μ j).support, v.hd = enc (decode j v) := by
  classical
  obtain ⟨R, h, law⟩ := h
  obtain ⟨code, coded, spec⟩ := h.exists_code
  obtain ⟨J, read, -, wf, -, runs⟩ := coded.job (dec := fun _ v => v) .var fun _ _ => rfl
  have codes j := (runs j).hasLaw (wf j)
  let decode j (v : BinaryTree) : Y j := if h : ∃ t, (R j).amp t ≠ 0 ∧ code j t = v then (R j).out h.choose
    else (K j).support_nonempty.some
  have decode_code j t (ne : (R j).amp t ≠ 0) : decode j (code j t) = (R j).out t :=
    have ex : ∃ t', (R j).amp t' ≠ 0 ∧ code j t' = code j t := ⟨t, ne, rfl⟩
    (dite_eq_left ex).trans (congrArg _ ((spec j t ne).2 _ ex.choose_spec.1 ex.choose_spec.2))
  refine ⟨_, decode, ⟨_, coded, codes⟩, fun j => ⟨?_, fun v hv => ?_⟩⟩
  · exact (law j).unique (((codes j).map (decode j)).congr_out fun t ne => (decode_code j t ne).symm)
  · obtain ⟨t, ne, rfl⟩ := (codes j).mem_support.1 hv
    exact (spec j t ne).1.trans (congrArg enc (decode_code j t ne).symm)

theorem small_out (h : QKer Q K) : Small Q.all Y fun j y => y ∈ (K j).support :=
  have ⟨_, h, law⟩ := h
  h.small.mono fun j _ => (law j).mem_support.1

end QKer

/-- A circuit that is part of the input is executed by a uniform circuit. -/
theorem QKer.jobLaw (hQ : Q.Ok) {J : Q.all.ι → Job} (hJ : Poly Q.all J) (wf : ∀ j, ∀ g ∈ (J j).gates, g.WF) :
    QKer Q fun j => (J j).law := by
  refine share hQ hJ fun hQ hJ => ?_
  have hw : PolyU (Q.all.ext _ fun j v => v = J j) fun p => (J p.1).w := PolyT.hd hJ
  exact born (out := fun _ => List.ofFn) (QState.mulVec (QOp.job hQ hJ fun p => wf p.1)
    (.ket hQ (.pi (.fin hw) .bool) (.lam (.fin hw) (.const false)))) Poly.var.ofFn_fun

/-- A template with copies of a circuit that is given is a circuit. -/
theorem QKer.hjobLaw (hQ : Q.Ok) {C : Q.all.ι → Common.QuantumCircuit} (hC : Poly Q.all C) (wf : ∀ j, (C j).WellFormed)
    {J : Q.all.ι → HJob} (hJ : Poly Q.all J) (cost : PBd Q.all fun j => (J j).cost)
    (wf' : ∀ j, (J j).WF (C j).inputQubits (C j).outputQubits) :
    QKer Q fun j => (J j).law ((C j).box (wf j) (C j).blank) := by
  have filled j : ((J j).fill (C j).unit).WF 0 0 := (wf' j).fill ((wf j).unit 0 0)
  have cost' : PBd Q.all fun j => ((J j).fill (C j).unit).cost :=
    (by size [Poly.cost_circuit_unit, HJob.cost_fill_le])
  refine share hQ hJ fun hQ hJ => ?_
  have job := (hJ.hjob_fill hC.circuit_unit.weaken hC.cost_circuit_unit.weaken).hjob_toJob cost'.weaken
  refine ((QKer.jobLaw hQ job fun p => (filled p.1).toJob).map (f := fun p l => l.take (J p.1).w)
    (.list_take_un (HJob.polyU_w hJ).weaken .var)).congr fun ⟨j, _⟩ => ?_
  rw [HJob.law_toJob (filled j) (by rw [HJob.r_fill, Common.QuantumCircuit.r_unit, mul_zero]) .empty,
    HJob.law_fill (wf' j) ((wf j).unit 0 0), (Common.QuantumCircuit.emb_unit (wf j)).job_law (wf' j)]

/-- A trusted circuit that is computed is run on an input that is computed. -/
theorem QKer.law (hQ : Q.Ok) {C : Q.all.ι → Common.QuantumCircuit} (hC : Poly Q.all C) (wf : ∀ j, (C j).WellFormed)
    {z : ∀ j, Fin (C j).inputQubits → Bool} (hz : Poly Q.all z) :
    QKer Q fun j => ((C j).law (z j)).map List.ofFn := by
  let J j := HJob.once (C j).outputQubits (.ofFn (z j))
  have w j : (J j).WF (C j).inputQubits (C j).outputQubits := by
    simpa [J] using HJob.wf_once (C j).outputQubits (.ofFn (z j))
  have hc : PBd Q.all fun j => (J j).cost :=
    (((PBd.const 4).mul (hC.circuit_a.bd.add hC.circuit_o.bd)).add (.const 2)).of_le fun j => by
      simpa [J] using HJob.cost_once_le (C j).outputQubits (.ofFn (z j))
  refine share hQ hC fun hQ hC => ?_
  have run := hjobLaw hQ hC (fun p => wf p.1) (.hjob_once hC.circuit_o hz.ofFn_fun.weaken) hc.weaken fun p => w p.1
  refine (run.map (f := fun p l => l.take (C p.1).outputQubits) (.list_take_un hC.circuit_o.weaken .var)).congr
    fun ⟨j, _⟩ => ?_
  rw [← Common.QuantumCircuit.law_box (wf j), ← HJob.law_once]

namespace QKer

variable {K : ∀ j, PMF (Y j)} {P : ∀ j, Y j → Prop}

/-- The circuit as a template without calls. -/
private theorem calls [HMode] [Phase] [∀ j, Enc.Injective (Y j)] (h : QKer Q K) (small : Small Q.all Y P)
    (holds : ∀ j, ∀ y ∈ (K j).support, P j y) : ∃ R : ∀ j, Trial (Y j), (∀ j, (R j).HasLaw (K j)) ∧
      HCalls Q (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) (fun _ => 0) P fun _ j => .of (R j) :=
  have ⟨R, h, law⟩ := h
  ⟨R, law, .of h (.of_small small) fun j y occurs => holds j y ((law j).mem_support.2 occurs)⟩

/-! ## The circuit without its measurements -/

variable {Γ : Ctx} {a' o' : Γ.ι → ℕ}

/-- A unit that is constructed from the parameters, with the input `x` on its input wires and the bits `K ⟨i, x⟩` on
its output wires. -/
theorem unit [HMode] [Phase] {ok : ∀ i, (Fin (a' i) → Bool) → Prop}
    {K : ∀ p : (Γ.ext _ ok).ι, PMF (Fin (o' p.1) → Bool)} (h : QKer ((QCtx.of Γ).ext _ ok) K) (hΓ : (QCtx.of Γ).Ok)
    (ha' : PolyU Γ a') (ho' : PolyU Γ o') : ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, (T i).WF 0 0 ∧ ∀ wf (β : HBox 0 0) x hx, ((T i).box wf β).law x = K ⟨i, x, hx⟩ := by
  obtain ⟨R, law, built⟩ := h.calls h.small_out fun _ _ => id
  obtain ⟨w, D, hT, ⟨_, hm, cost⟩, spec⟩ := HCalls.unitOn (R := fun _ i x => .of (R ⟨i, x⟩)) built hΓ ha' ho'
  exact ⟨_, hT, ((PBd.const 2).mul hm).of_le cost, fun i => ⟨(spec i).1, fun wf β x hx =>
    (((spec i).2.2 _ Plug.good_single).hasLaw wf ⟨x, hx⟩).unique (.of (law ⟨i, x, hx⟩))⟩⟩

end QKer

end QL
