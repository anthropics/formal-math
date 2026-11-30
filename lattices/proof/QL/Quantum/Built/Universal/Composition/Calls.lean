/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Listing.Units.Templates
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Built.Universal.Jobs
public import QLStatement.Base.Tie.Given.Made
import QL.Quantum.Built.Universal.Unitary

/-! # P03 Section 2.1: composition

An algorithm with calls to a subroutine is a text over `holeSig` (a run is a template with one call). Its steps are
counted as in Fact 2.2: `HFast Γ a o 1 c t` bounds them, in every run, by a polynomial in the size of `Γ`, which
contains `b` and `t₀`. -/

public section

namespace QL.P03

open QL.Common

variable {Γ : Ctx} {a o c a' o' : Γ.ι → ℕ} {P : ∀ i, (Fin (a' i) → Bool) → Prop} {G : Type} [Gates G] [Spelling G]

/-- A family of units gives, with any circuit `V` in the place of the box, unitary implementations with `poly · (1 +
|V|)` gates that contain `c` copies of `V` or of its inverse; they are computed in polynomial time, and from the last
two fields `QL.NearLng.hunit_circuit_trim` gives quasi-linear time. -/
structure Composes (Γ : Ctx) (a o c : Γ.ι → ℕ) {a' o' : Γ.ι → ℕ} (T : ∀ i, HUnit (a' i) (o' i))
    (G : Type := Crypto.Gate) [Gates G] [Enc G] [Spelling G] : Prop where
  poly : Poly (Γ.ext (fun _ => QuantumCircuit G) fun _ _ => True) fun p => (T p.1).circuit p.2.1.trim
  gates : Γ.Bdd fun i m => ∀ (V : QuantumCircuit G), V.inputQubits = a i → V.outputQubits = o i →
    ((T i).circuit V.trim).size ≤ m * (1 + V.gates.length)
  copies : ∀ i, (T i).calls ≤ c i
  unit : Poly Γ T
  cost : PBd Γ fun i => (T i).cost

theorem Composes.of [Enc G] [Spelling.Polys G] [Gates.Bounded G] {T : ∀ i, HUnit (a' i) (o' i)} (h : Poly Γ T)
    (hc : PBd Γ fun i => (T i).cost) (ha : PBd Γ a) (ho : PBd Γ o) (calls : ∀ i, (T i).calls ≤ c i) :
    Composes Γ a o c T G := by
  obtain ⟨k, hk, bound⟩ := Gates.Bounded.exists_bound (G := G)
  refine ⟨h.weaken.hunit_circuit hc.weaken Poly.var.circuit_trim,
    ⟨_, ((PBd.const 100).mul hc).mul ((ha.add ho).add (hk.add (.const 1))),
      fun i V e e' => HUnit.size_circuit_le.trans ?_⟩, calls, h, hc⟩
  have := QuantumCircuit.size_trim_le_of_arity (C := V) fun g => (bound g).1
  rw [mul_assoc _ (_ + (k + 1))]
  refine Nat.mul_le_mul_left _ ?_
  nlinarith [Nat.zero_le ((a i + o i) * V.gates.length)]

variable [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [mode : HMode] [Phase] [Hosts G]

/-- The circuit that results from a unit and `V` has the law of the unit with the box of `V`. -/
theorem implements_circuit {a' o' : ℕ} {T : HUnit a' o'} {V : QuantumCircuit G} (hT : T.WF V.inputQubits V.outputQubits)
    (hV : V.WellFormed) :
    (T.circuit V.trim).Implements ⊤ (T.box hT (V.box hV V.blank E)).law := by
  have wf := HUnit.WF.circuit (C := V.trim) hT hV.trim
  obtain ⟨_, trim⟩ := QuantumCircuit.emb_trim hV
  obtain ⟨_, written⟩ := HUnit.emb_circuit (C := V.trim) hT hV.trim
  refine ⟨wf, HUnit.unitary_circuit, fun x _ => ?_⟩
  exact ((QuantumCircuit.law_box wf x E).symm.trans (written.law x)).trans ((trim.unit hT).law x).symm

@[inherit_doc implements_circuit]
theorem orc_circuit_trim {a' o' : ℕ} {T : HUnit a' o'} {V : QuantumCircuit G} (hT : T.WF V.inputQubits V.outputQubits)
    (hV : V.WellFormed) {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] :
    ((T.circuit V.trim).solver : RandomFunction I O) =
      (T.box hT (V.box hV V.blank E)).orc I O :=
  have ⟨_, trim⟩ := QuantumCircuit.emb_trim hV
  (HUnit.orc_circuit (C := V.trim) hT hV.trim I O).trans (trim.unit hT).orc.symm

variable [Enc G] [Spelling.Polys G] [Gates.Bounded G] [HSlot.Listed]

/-- The unitary implementation of a text. If `keep` holds, the calls and their directions, listed in `p`, do not depend
on the run (some may be left out), and there is one copy for each. Otherwise only the length of `p` counts, and there
are two copies for each member (proof of Lemma 18.8). -/
theorem composition_fixed {c : (Γ.ext _ P).ι → ℕ} {t : ∀ p : (Γ.ext _ P).ι, Alg holeSig (Fin (o' p.1) → Bool)}
    (h : HFast (Γ.ext _ P) (fun p => a p.1) (fun p => o p.1) (fun _ => 1) c t) (hΓ : (QCtx.of Γ).Ok)
    (ha : PolyU Γ a) (ho : PolyU Γ o) (ha' : PolyU Γ a') (ho' : PolyU Γ o') {keep : Bool} {p : Γ.ι → List Bool}
    (hp : Poly Γ p)
    (fixed : ∀ x h y, (t x).Shown (.aloud holeAns) h y → ((Hole.flagsOf h).map (keep && ·)).Sublist (p x.1))
    (allow : mode.allow := by trivial) :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Composes Γ a o (fun i => Hole.applications keep (p i)) T G ∧
      (∀ i, (T i).WF (a i) (o i) ∧ (T i).calls = Hole.applications keep (p i) ∧ (T i).OnFixed) ∧
      ∀ i w l, let V : QuantumCircuit G := ⟨a i, o i, w, l⟩
        ∀ hV : V.WellFormed, (∀ μ : (Fin (a' i) → Bool) → PMF (Fin (o' i) → Bool),
          (∀ x hx, (t ⟨i, x, hx⟩).Dist (holeLaws (V.box hV V.blank E)) (μ x)) →
            ((T i).circuit V.trim).Implements (P i) μ) ∧
        ∀ A : _ → Printed (Fin (o' i) → Bool),
          (∀ x hx, Universal.Spells (.single (V.box hV V.blank E)) (a i) (o i) (A x) (t ⟨i, x, hx⟩) False) →
          ((T i).template G).Builds V (implementing (fun x : Subtype (P i) => .ofFn x.1)
            (fun _ l (k : Fin (o' i)) => l.getD k false) (A ·.1) False) (a' i) (o' i) := by
  let back i (b : {b // ∃ x, P i x ∧ b = padTo (a' i) (.ofFn x)}) : Subtype (P i) :=
    ⟨b.1, have ⟨x, hx, e⟩ := b.2; (e.trans (padTo_ofFn x)).symm ▸ hx⟩
  obtain ⟨T, hT, cost, H⟩ := h.exists_spelling (Y := fun i _ => Fin (o' i) → Bool) hΓ
    ((QCtx.Reg.pi (Q := .of Γ) (.fin ha') .bool).mono fun _ _ _ => trivial) ha ho hp fixed ha' ho'
    (code := fun _ => .ofFn) (back := back) (Ctx.Le.refl.ext.cut .var fun z => (back z.1 z.2).2)
    (fun _ x _ => Subtype.ext (padTo_ofFn x)) (read := fun i _ => padTo (o' i)) (write := fun _ _ => id) .var
    (fun _ y _ => padTo_ofFn y) allow
  choose wf calls laws tied using H
  refine ⟨T, .of hT cost ha.bd ho.bd fun i => (calls i).1.le, fun i => ⟨wf i, calls i⟩, fun i w l hV =>
    ⟨fun μ hμ => ?_, fun A spelt => ?_⟩⟩
  · have I := implements_circuit (V := ⟨a i, o i, w, l⟩) (wf i) hV
    have law x hx := laws i (wf i) (QuantumCircuit.box _ hV (QuantumCircuit.blank _) E) x hx
    simp only [padTo_ofFn, PMF.map_id'] at law
    exact ⟨I.wf, I.unitary, fun x hx => (I.law x trivial).trans ((law x hx).unique (hμ x hx))⟩
  · obtain ⟨𝓢, _, carries, built⟩ := tied i A _ (Plug.ready_single (QuantumCircuit.plain_box hV E)) spelt
    exact ⟨𝓢, Plug.socket_single hV _ E ▸ built, carries.template (wf i)⟩

end QL.P03
