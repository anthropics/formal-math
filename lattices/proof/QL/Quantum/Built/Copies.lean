/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Chain
public import QL.Quantum.Listing.Trusted.Template
import QL.Comb.Fun
import QL.Poly.Tactic.Reuse.Keep

/-! # Coins as qubits in the state `(|0⟩ + |1⟩)/√2`, and circuits on copies of an advice -/

public section

namespace QL

open Crypto Quantum Matrix Ket Function

variable {a o a' o' c : ℕ}

/-- The box with another vector in the place of the advice. -/
noncomputable abbrev HBox.start (β : HBox a o) (ψ : β.W → ℂ) (h : nsq ψ = 1) : HBox a o :=
  { β with adv := ψ, nsq_adv := h }

theorem HBox.Emb.nsq_map {β β' : HBox a o} {e} (h : β.Emb β' e) {ψ : β.W → ℂ} (hψ : nsq ψ = 1) :
    nsq (funMatrix e *ᵥ ψ) = 1 := (nsq_mulVec_of_isometry _ (funMatrix_isometry h.inj) ψ).trans hψ

theorem HBox.Emb.start {β β' : HBox a o} {e} (h : β.Emb β' e) {ψ : β.W → ℂ} (hψ : nsq ψ = 1) :
    (β.start ψ hψ).Emb (β'.start _ (h.nsq_map hψ)) e := { h with adv := rfl }

/-! ## Coins -/

/-- The last `c` input wires become the first further wires. -/
@[expose] def Hole.inWire (a c o w : ℕ) : Fin (a + c) ⊕ Fin o ⊕ Fin w → Fin a ⊕ Fin o ⊕ Fin (c + w) :=
  Sum.elim (fun k => (finSumFinEquiv.symm k).elim .inl fun i => .inr (.inr (i.castAdd w)))
    fun k => .inr (k.map id (Fin.natAdd c))

namespace HUnit

@[expose, inherit_doc Hole.inWire, reducible]
def inward (T : HUnit (a' + c) o') : HUnit a' o' := ⟨c + T.w, T.r, T.gates.on (Hole.inWire a' c o' T.w) id⟩

variable {T : HUnit (a' + c) o'}

theorem inWire_injective {w} : (Hole.inWire a' c o' w).Injective := by
  rintro (i | i | i) (j | j | j) <;> (try induction i using Fin.addCases) <;> (try induction j using Fin.addCases) <;>
    simp [Hole.inWire, Fin.castAdd_ne_natAdd, (Fin.castAdd_ne_natAdd _ _).symm]

theorem WF.inward [HMode] [Phase] (h : T.WF a o) : T.inward.WF a o := by
  refine ⟨h.wf.on inWire_injective injective_id, h.reads.on _ ?_⟩
  rintro (i | i) hi
  exacts [rfl, nomatch hi]

theorem cost_inward : T.inward.cost = T.cost := by
  simp only [cost, inward, HCirc.cost_on]
  omega

theorem Chain.inward {j : ℕ} (h : T.Chain j) : T.inward.Chain j := by
  refine ⟨h.regs, (HCirc.flags_on ..).trans h.flags, .trans ?_ h.order, h.classical.on fun g hg => ?_⟩
  · refine (congrArg _ (HCirc.unroll_on ..)).trans ((List.flatMap_map ..).trans (List.flatMap_congr fun g _ => ?_))
    cases g <;> rfl
  · rcases g with (_ | _ | _) | _ | _ | _ | _ <;> exact hg

/-- A qubit in the state `(|0⟩ + |1⟩)/√2` for each coin, qubits in the state `|0⟩`, and the copies of the advice. -/
@[expose] noncomputable def plus (T : HUnit (a' + c) o') {W : Type} (φ : W → ℂ)
    (p : (Fin (c + T.w) → Bool) × (Fin T.r → W)) : ℂ :=
  (√2 : ℝ)⁻¹ ^ c * tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => φ)
    (fun k : Fin T.w => p.1 (k.natAdd c), p.2)

/-- The coins and the rest. -/
private def split (T : HUnit (a' + c) o') (W : Type) :
    (Fin c → Bool) × (Fin T.w → Bool) × (Fin T.r → W) ≃ (Fin (c + T.w) → Bool) × (Fin T.r → W) :=
  (Equiv.prodAssoc ..).symm.trans ((Fin.appendEquiv c T.w).prodCongr (.refl _))

private theorem nsq_coins : nsq (fun _ : Fin c → Bool => (((√2 : ℝ)⁻¹ : ℝ) : ℂ) ^ c) = 1 := by
  simp [nsq, pow_right_comm _ c 2]

theorem nsq_plus (β : HBox a o) : nsq (T.plus β.adv) = 1 := by
  refine ((split T β.W).sum_comp fun p => ‖T.plus β.adv p‖ ^ 2).symm.trans (.trans ?_ (nsq_dep (nsq_coins (c := c))
    (φ := fun _ => tensorOfTwo (ket fun _ : Fin T.w => false) (tensorOfFamily fun _ : Fin T.r => β.adv)) fun _ => by
      simp [β.nsq_adv]))
  exact Finset.sum_congr rfl fun p _ => by simp [plus, split, Fin.appendEquiv]

/-- The unit with its coins in superposition. -/
@[expose]
noncomputable def plusBox [HMode] [Phase] (T : HUnit (a' + c) o') (h : T.WF a o) (β : HBox a o) : HBox a' o' :=
  (T.inward.box h.inward β).start (T.plus β.adv) (nsq_plus β)

private theorem born_coins : born (fun _ : Fin c → Bool => (((√2 : ℝ)⁻¹ : ℝ) : ℂ) ^ c) = PMF.uniformOfFintype _ :=
  PMF.ext_real fun r => by rw [born_real nsq_coins]; simp [PMF.real, pow_right_comm _ c 2]

/-- Qubits that are only used as controls may be measured at once. -/
theorem law_plusBox [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (x : Fin a' → Bool) : (T.plusBox h β).law x =
    (PMF.uniformOfFintype (Fin c → Bool)).bind fun r => (T.box h β).law (Fin.append x r) := by
  let E (p : (Fin c → Bool) × (Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → β.W)) :=
    (p.2.1, split T β.W (p.1, p.2.2))
  have hE : E.Injective := fun p q e => by
    have := (split T β.W).injective (congrArg Prod.snd e)
    exact Prod.ext (congrArg Prod.fst this :) (Prod.ext (congrArg Prod.fst e :) (congrArg Prod.snd this :))
  let χ : HAmp (Fin a' ⊕ Fin o' ⊕ Fin (c + T.w)) (Fin T.r) β.W :=
    fun p => tensorOfTwo (ket fun _ => false) (T.plus β.adv)
    (fun k : Fin o' => p.1 (.inr (.inl k)), fun k => p.1 (.inr (.inr k)), p.2)
  have pull := HCirc.pulls_on (C := T.gates) (β := β) inWire_injective injective_id (fun _ => false) (fun _ => β.zero) χ
  have moved r z : (Function.extend (Hole.inWire a' c o' T.w) (T.at' (W := β.W) (Fin.append x r) z).1 fun _ => false,
      Function.extend id (T.at' (Fin.append x r) z).2 fun _ => β.zero) = T.inward.at' x (E (r, z)) := by
    refine Prod.ext (inWire_injective.extend_eq ?_ ?_) (extend_id ..)
    · rintro (i | i | i) <;> (try induction i using Fin.addCases) <;>
        simp [Hole.inWire, at', E, split, Fin.appendEquiv]
    · rintro (i | i | i) hi
      · exact (hi (.inl (i.castAdd _)) (by simp [Hole.inWire])).elim
      · exact (hi (.inr (.inl i)) rfl).elim
      · induction i using Fin.addCases with
        | left i => exact (hi (.inl (i.natAdd _)) (by simp [Hole.inWire])).elim
        | right i => exact (hi (.inr (.inr i)) rfl).elim
  let run r := T.mat β (Fin.append x r) *ᵥ tensorOfTwo (ket fun _ => false) (T.box h β).adv
  have after : (T.inward.mat β x *ᵥ tensorOfTwo (ket fun _ => false) (T.plus β.adv)) ∘ E =
      fun p => (((√2 : ℝ)⁻¹ : ℝ) : ℂ) ^ c * run p.1 p.2 := funext fun ⟨r, z⟩ => by
    refine (congrFun (h.inward.act_at β x χ) _).symm.trans ((congrArg _ (moved r z).symm).trans
      ((congrFun pull _).trans ((congrFun (h.act_at β _ _) z).trans ?_)))
    refine (congrFun (congrArg _ (funext fun q => ?_)) z).trans
      (congrFun (mulVec_smul _ ((((√2 : ℝ)⁻¹ : ℝ) : ℂ) ^ c) (tensorOfTwo (ket fun _ => false) (T.box h β).adv)) z)
    refine (congrArg χ (moved r q)).trans ?_
    simp [χ, at', E, split, Fin.appendEquiv, plus, tensorOfTwo_apply, box, mul_left_comm]
    rfl
  have ran r : nsq (run r) = 1 := (T.box h β).nsq_run _
  refine (congrArg _ (born_eq_map hE after ((T.plusBox h β).nsq_run x) (nsq_dep nsq_coins ran))).trans ?_
  refine (PMF.map_comp ..).trans ?_
  rw [born_dep nsq_coins ran, born_coins, PMF.map_bind]
  exact congrArg _ (funext fun r => PMF.map_comp ..)

end HUnit

/-! ## The circuit on copies of an advice -/

namespace HUnit

open Common

variable {G : Type} [Gates G] [Spelling G] (T : HUnit a' o') (C : QuantumCircuit G)

/-- The place of a further wire of the unit, and of a further qubit of a copy, in the circuit. -/
@[expose] def spot (k : Fin T.w ⊕ Fin T.r × Fin C.otherQubits) : Fin (T.circuit C).otherQubits :=
  C.unit.wire (w := T.expand.w) (r := T.expand.r)
    (k.map (Fin.castLE w_le_expand) fun p => (p.1.cast r_expand.symm, .inl (p.2.castAdd _)))

/-- The basis state of the circuit for one of the unit. -/
@[expose] noncomputable def laid (p : (Fin T.w → Bool) × (Fin T.r → BitVec C.otherQubits)) :
    BitVec (T.circuit C).otherQubits :=
  .ofFnLE (Function.extend (T.spot C) (Sum.elim p.1 fun q => (p.2 q.1)[q.2]) fun _ => false)

variable {T C}

theorem spot_injective : (T.spot C).Injective := wire_injective.comp ((Fin.castLE_injective _).sumMap fun _ _ e =>
  Prod.ext (Fin.cast_injective r_expand.symm (congrArg Prod.fst e :))
    (Fin.castAdd_injective _ _ (Sum.inl_injective (congrArg Prod.snd e :))))

/-- The circuit acts on the qubits `spot` as the unit does on its wires and registers. -/
theorem emb_spot [Gates.Matrices G] [Gates.Lawful G] {E : HEnv} [Spelling.Sound G E] [HMode] [Phase] [Hosts G]
    (h : T.WF C.inputQubits C.outputQubits) (hC : C.WellFormed) :
    (T.box h (C.box hC C.blank E)).Emb ((T.circuit C).box (h.circuit hC) (QuantumCircuit.blank _) E) (T.laid C) := by
  have emb := (emb_expand_pad h _).trans (((QuantumCircuit.emb_unit (E := E) hC).unit h.expand).trans
    ((emb_lay h.expand (hC.unit 0 0) _).trans
      (emb_bare (G := G) (h.expand.fill (hC.unit 0 0)) (elem_fill elem_expand QuantumCircuit.elem_unit) r_fill)))
  have read {w r} (p) (k) : (C.unit.lay (w := w) (r := r) () p).1 (C.unit.wire k) = (C.unit.spread p).1 k :=
    wire_injective.extend_apply (C.unit.spread p).1 (fun _ => false) k
  have off {w r} (p) (i) (h : ¬∃ k, C.unit.wire k = i) : (C.unit.lay (w := w) (r := r) () p).1 i = false :=
    extend_apply' (C.unit.spread p).1 (fun _ => false) i h
  refine cast (congrArg _ (funext fun p => congrArg BitVec.ofFnLE (spot_injective.extend_eq ?_ ?_).symm)) emb
  · rintro (k | ⟨r, q⟩) <;> refine (read ..).trans ?_
    · exact (Fin.castLE_injective w_le_expand).extend_apply p.1 (fun _ => false) k
    · exact Fin.append_left (fun i : Fin C.otherQubits => (p.2 r)[i]) (fun _ : Fin 0 => false) q
  · intro i hi
    by_cases e : ∃ k, C.unit.wire (w := T.expand.w) (r := T.expand.r) k = i
    · obtain ⟨k | ⟨r, q | q⟩, rfl⟩ := e <;> refine (read ..).trans ?_
      · exact extend_apply' (f := Fin.castLE w_le_expand) p.1 (fun _ => false) k fun ⟨k', e⟩ => hi (.inl k') (e ▸ rfl)
      · exact (hi (.inr (r.cast r_expand, q)) rfl).elim
      · rfl
    · exact off _ _ e

end HUnit

theorem Poly.hunit_inward {Γ : Ctx} {a' o' c : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i + c i) (o' i)} (h : Poly Γ T)
    (ha : PolyU Γ a') (hc : PolyU Γ c) : Poly Γ fun i => (T i).inward := by
  refine h.once ?_
  keep h
  exact hunit_mk ha h.hunit_o (hc.un_add (HUnit.polyU_w h)) (HUnit.polyU_r h)
    (hcirc_on (e := fun i => Hole.inWire (a' i) (c i) (o' i) (T i).w) (f := fun _ => id) h.hunit_gates
      (sum_elim var (sum_elim (fin_sumEquiv_symm ha.toPoly.weaken⁺ var) var.inl var.fin_castAdd.inr.inr)
        (sum_map var var (hc.toPoly.weaken.weaken.weaken.fin_natAdd var)).inr) var)

end QL
