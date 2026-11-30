/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Checker
import QL.Quantum.Listing.Units.Stepwise
import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Listing.Read.Requests

/-! # Paper 2, Part 3: a circuit of Lemma 19.4 is written down once and then applied -/

public section

namespace QL.P02

open Common Alg

variable [HMode] [Phase]

/-- A unit whose gates outside the calls are classical, in the trusted format, is a written circuit over the gates of
the machine. -/
private theorem builds_writtenIn {a o a' o' j : ℕ} {B : Construction} {U : HUnit a' o'} (builds : Builds a o B U)
    (wf : U.WF a o) (chain : U.Chain j) :
    Builds a o (@Construction.writtenIn (.of Crypto.Gate) B (enc (UnaryNumber.mk a', UnaryNumber.mk o', U.template))
      (Chained · j))
      U.expand := by
  intro 𝓑 ready
  have stepwise := HUnit.carries_socket ready.good
    (fun g ψ y h => by simpa [circuitOperator] using applies_native _ [g] ψ y h) wf.expand
    (chain.plain wf).hgates_template
  have single (β : HBox a o) (plain : β.Plain) := builds _ (Plug.ready_single plain trivial)
  have native := wf.mono (ph' := .all) .refl fun _ => trivial
  let _ := Phase.all
  have everywhere (C : Common.QuantumCircuit) (hC : C.WellFormed) (ins : C.inputQubits = a)
      (outs : C.outputQubits = o) :
      ∃ 𝓓 : Socket a' o', B C.socket 𝓓 ∧ U.template.Carries C 𝓓 := by
    subst ins outs
    obtain ⟨𝓓, _, carries, made⟩ := single (C.box hC C.blank .trivial) (QuantumCircuit.plain_box hC _)
    exact ⟨𝓓, Plug.socket_single hC C.blank .trivial ▸ made, carries.template native⟩
  exact ⟨_, _, stepwise, _, _, U.template.blocks, rfl, chained_machine chain, native.template (G := Crypto.Gate),
    native.reads_template (G := Crypto.Gate), rfl, everywhere⟩

/-- The circuits `U i`, which apply each copy of the given circuit once, are written down in the line `line`; the
algorithm reads them and their numbers of input and output qubits from this record. -/
theorem Realized.afterChain_reading {Γ : Ctx} {a o a' o' j : Γ.ι → ℕ} {U : ∀ i, HUnit (a' i) (o' i)}
    {B : Γ.ι → Construction} (builds : ∀ i, Builds (a i) (o i) (B i) (U i)) (poly : Poly Γ U)
    (cost : PBd Γ fun i => (U i).cost) (wf : ∀ i, (U i).WF (a i) (o i)) (chain : ∀ i, (U i).Chain (j i)) [Among]
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {A : ∀ i, Printed (γ i)} {G : ∀ i, HBox (a' i) (o' i) → PMF (γ i) → Prop}
    (line : List ℕ) (h : ∀ {v : Γ.ι → BinaryTree}, Poly Γ v → let Δ := Γ.ext _ fun i x => x = v i
      PolyU Δ (a' ·.1) → PolyU Δ (o' ·.1) → Realized Δ (a' ·.1) (o' ·.1) (A ·.1) fun p => G p.1) :
    Realized Γ a o (fun i => (A i).afterChain line (j i) (B i)) fun i β μ =>
      ∃ β' e, ((U i).box (wf i) β).Emb β' e ∧ G i β' μ := by
  let v i := enc (UnaryNumber.mk (a' i), UnaryNumber.mk (o' i), (U i).template)
  let Δ := Γ.ext (fun _ => BinaryTree) fun i x => x = v i
  have record : Poly Γ v := poly.share fun unit => (unit.hunit_a.mk (unit.hunit_o.mk unit.hunit_template)).enc
  have written : Poly Δ fun p => (UnaryNumber.mk (a' p.1), UnaryNumber.mk (o' p.1), (U p.1).template) :=
    Poly.var.of_enc (·.2.2)
  have read : Poly Δ fun p => (U p.1).expand :=
    P03.poly_unit_of_template written.snd.snd written.fst written.snd.fst fun p => (chain p.1).plain (wf p.1)
  have steps : PBd Δ fun p => (U p.1).expand.cost :=
    ((PBd.const 3).mul cost.weaken).of_le fun _ => HUnit.cost_expand_le
  obtain ⟨c, h⟩ := h record written.fst written.snd.fst
  have applied := (h.calls (c' := fun p : Δ.ι => c ⟨p.1, _, rfl⟩) fun ⟨_, _, rfl⟩ => le_rfl).after read steps
    (fun p => (wf p.1).expand)
    (fun p => (builds_writtenIn (builds p.1) (wf p.1) (chain p.1)).among)
    fun p _ once => once.fill (chain p.1).single.expand
  refine ⟨fun i => c ⟨i, _, rfl⟩ * (U i).expand.calls, .recorded line record
    (P := fun i _ => (A i).after (@Construction.writtenIn (.of Crypto.Gate) (B i) (v i) (Chained · (j i))))
    (applied.imp fun p β μ good => ⟨_, _, HUnit.emb_expand_pad (wf p.1) β, good⟩) fun i _ _ follows => ?_⟩
  obtain ⟨s, V, printed, serves⟩ := follows.within (f := fun t => (Alg.step line (v i)).bind fun _ => t)
    fun serves => .bind (.step ..) fun _ _ => serves
  exact ⟨s, V, ⟨v i, printed⟩, serves⟩

/-- The same for an algorithm that knows these numbers. -/
theorem Realized.afterChain {Γ : Ctx} {a o a' o' j : Γ.ι → ℕ} {U : ∀ i, HUnit (a' i) (o' i)}
    {B : Γ.ι → Construction} (builds : ∀ i, Builds (a i) (o i) (B i) (U i)) (poly : Poly Γ U)
    (cost : PBd Γ fun i => (U i).cost) (wf : ∀ i, (U i).WF (a i) (o i)) (chain : ∀ i, (U i).Chain (j i)) [Among]
    {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {A : ∀ i, Printed (γ i)} {G} (line : List ℕ) (h : Realized Γ a' o' A G) :
    Realized Γ a o (fun i => (A i).afterChain line (j i) (B i)) fun i β μ =>
      ∃ β' e, ((U i).box (wf i) β).Emb β' e ∧ G i β' μ :=
  .afterChain_reading builds poly cost wf chain line fun _ _ _ => h.elim fun _ h => ⟨_, h.le Ctx.Le.refl.ext⟩

end QL.P02
