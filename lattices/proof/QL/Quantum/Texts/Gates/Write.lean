/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Copies.Template
import QL.Quantum.Listing.Read.Kinds
import QL.Quantum.Density.Read
import QL.Quantum.Texts.Gates.Assemble
import QL.Comb.Digits

/-! # A template is written out with the gates of the given circuit -/

public section

namespace QL

open Common Density

variable {G : Type} [Gates G] {a o w k t r : ℕ}

namespace Common.Template

/-- The number of a qubit: the copies of the advice come first, then the qubits of the template, then the registers. -/
@[expose] def number (k w t r : ℕ) : ℕ ⊕ ℕ × ℕ → ℕ
  | .inl i => k * r + i
  | .inr (j, i) => if i < k then k * j + i else k * r + t + (w * j + i)

private theorem block_lt {k r j i : ℕ} (hj : j < r) (hi : i < k) : k * j + i < k * r :=
  (Nat.add_lt_add_left hi _).trans_le (Nat.mul_le_mul_left k hj)

@[inherit_doc number, expose] def place (k w t r : ℕ) : Fin t ⊕ Fin r × Fin w ↪ Fin (k * r + (t + w * r)) where
  toFun q := ⟨number k w t r (q.map (·.1) (Prod.map (·.1) (·.1))), by
    rcases q with i | ⟨j, i⟩
    · exact Nat.add_lt_add_left (i.2.trans_le (Nat.le_add_right ..)) _
    · have := block_lt j.2 i.2
      have := block_lt (k := k) (i := i) j.2
      simp only [number, Sum.map_inr, Prod.map_apply]
      split <;> omega⟩
  inj' := by
    rintro (i | ⟨j, i⟩) (i' | ⟨j', i'⟩) e <;>
      simp only [number, Sum.map_inl, Sum.map_inr, Prod.map_apply, Fin.mk.injEq] at e
    · exact congrArg _ (Fin.ext (by omega))
    · have := block_lt (k := k) (i := i') j'.2
      split at e <;> omega
    · have := block_lt (k := k) (i := i) j.2
      split at e <;> omega
    · have := block_lt (k := k) (i := i) j.2
      have := block_lt (k := k) (i := i') j'.2
      have same : j.1 = j' ∧ i.1 = i' := by
        split_ifs at e with low low' low'
        exacts [Nat.eq_of_mul_add_eq low low' (by lia), by omega, by omega, Nat.eq_of_mul_add_eq i.2 i'.2 (by lia)]
      exact congrArg _ (Prod.ext (Fin.ext same.1) (Fin.ext same.2))

variable (U : Density.StepList (a + o + w) G)

/-- The steps that stand for a gate or a call. -/
@[expose] def Step.write {n : ℕ} (p : Fin t ⊕ Fin r × Fin w ↪ Fin n) : Step t r G → Density.StepList n G
  | .gate g => [(Density.Step.gate g).along (.trans .inl p)]
  | .call inv ins outs j =>
    if h : (called p ins outs j).length = a + o + w ∧ (called p ins outs j).Nodup then
      (bif inv then U.inv else U).map (.along ⟨fun q => (called p ins outs j).get (q.cast h.1.symm),
        (List.nodup_iff_injective_get.1 h.2).comp (Fin.cast_injective _)⟩)
    else []
  | _ => []

/-- The template written out with copies of `U`, for `k` qubits of advice. -/
@[expose] def write (T : Template G) (k : ℕ) : Routine k G :=
  ⟨T.registerCount, T.qubits + w * T.registerCount, T.steps.flatMap (Step.write U (place k w T.qubits T.registerCount)),
    .ofFn (place k w T.qubits T.registerCount ∘ .inl)⟩

theorem writtenAs_steps {T : Template G} (wf : T.WellFormed a o) (plain : T.Plain) {n : ℕ}
    (p : Fin T.qubits ⊕ Fin T.registerCount × Fin w ↪ Fin n) :
    List.Forall₂ (Step.WrittenAs U p) T.steps (T.steps.map (Step.write U p)) := by
  refine List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun s hs => ?_)
  have fine := wf s hs
  have simple := plain s hs
  cases s with
  | gate => rfl
  | call inv ins outs j =>
    have fits := fits_called (p := p) (j := j) fine
    exact ⟨_, List.ext_getElem (List.length_ofFn.trans fits.1.symm) fun _ _ _ => List.getElem_ofFn _,
      dite_eq_left fits⟩
  | _ => exact simple.elim

theorem writtenAs_write {T : Template G} (wf : T.WellFormed a o) (plain : T.Plain) (le : k ≤ w) :
    T.WrittenAs U (T.write U k) :=
  ⟨rfl, le, place k w T.qubits T.registerCount, _, fun _ _ low => ite_eq_left low, rfl, writtenAs_steps U wf plain _,
    List.flatMap_def⟩

end Common.Template

section
variable [Enc G] {Γ : Ctx} {a o w k t r n m : Γ.ι → ℕ}

/-- A step is moved to other qubits, from the list of their numbers. -/
theorem Density.poly_along {s : ∀ i, Step (m i) G} {e : ∀ i, Fin (m i) ↪ Fin (n i)} (hs : Poly Γ s)
    (he : Poly Γ fun i => List.ofFn (e i)) : Poly Γ fun i => (s i).along (e i) :=
  have numbers : Poly Γ fun i => (List.ofFn (e i)).map (·.1) := he.list_map Poly.var.fin_val
  poly_along_of (f := fun i => (((List.ofFn (e i)).map (·.1)).getD · 0)) hs (by poly) (by simp)

/-- The gates of a circuit as steps. -/
theorem Density.poly_gates {C : Γ.ι → Common.QuantumCircuit G} (hC : Poly Γ C) :
    Poly Γ fun i => (C i).gates.map Step.gate :=
  hC.circuit_placed.list_map (poly_gate .var)

private theorem poly_place (hk : PolyU Γ k) (hw : PolyU Γ w) (ht : PolyU Γ t) (hr : PolyU Γ r)
    {q : ∀ i, Fin (t i) ⊕ Fin (r i) × Fin (w i)} (hq : Poly Γ q) :
    Poly Γ fun i => Template.place (k i) (w i) (t i) (r i) (q i) := by
  have numbers : Poly Γ fun i => (q i).map (·.1) (Prod.map (·.1) (·.1)) := hq.of_enc fun i => by
    rcases q i with _ | ⟨_, _⟩ <;> rfl
  have number : Poly Γ fun i => ((q i).map (·.1) (Prod.map (·.1) (·.1))).elim (k i * r i + ·)
      fun x : ℕ × ℕ => if x.2 < k i then k i * x.1 + x.2 else k i * r i + t i + (w i * x.1 + x.2) := by poly
  exact number.of_enc fun i => by rcases q i with _ | ⟨_, _⟩ <;> rfl

section
variable {U : ∀ i, Density.StepList (a i + o i + w i) G} {p : ∀ i, Fin (t i) ⊕ Fin (r i) × Fin (w i) ↪ Fin (n i)}
  (hU : Poly Γ U) (hw : PolyU Γ w)
  (hp : Poly (Γ.all fun i => Fin (t i) ⊕ Fin (r i) × Fin (w i)) fun x => p x.1 x.2.1)
include hU hw hp

private theorem poly_call {c : ∀ i, Bool × List (Fin (t i)) × List (Fin (t i)) × Fin (r i)} (hc : Poly Γ c)
    (wf : ∀ i, (c i).2.1.length = a i ∧ (c i).2.2.1.length = o i ∧ ((c i).2.1 ++ (c i).2.2.1).Nodup) :
    Poly Γ fun i => Template.Step.write (U i) (p i) (.call (c i).1 (c i).2.1 (c i).2.2.1 (c i).2.2.2) := by
  have wires : Poly Γ fun i => ((c i).2.1 ++ (c i).2.2.1).map (p i ∘ .inl) := by poly
  have register : Poly Γ fun i => List.ofFn fun j => p i (.inr ((c i).2.2.2, j)) := by poly
  have qubits : Poly Γ fun i => Template.called (p i) (c i).2.1 (c i).2.2.1 (c i).2.2.2 := wires.list_append register
  refine qubits.share ?_
  keep qubits
  refine Poly.congr ?_ fun i => (dite_eq_left (Template.fits_called (wf i))).symm
  refine (hc.fst.cond_bool (poly_inv hU).weakenSub hU.weakenSub).list_map
    (Density.poly_along .var (qubits.weaken.congr ?_))
  exact fun x => List.ext_getElem ((Template.fits_called (wf x.1)).1.trans List.length_ofFn.symm)
    fun _ _ _ => by rw [List.getElem_ofFn]; rfl

theorem poly_step_write {s : ∀ i, Template.Step (t i) (r i) G} (ht : PolyU Γ t) (hs : Poly Γ s)
    (wf : ∀ i b ins outs j, s i = .call b ins outs j → ins.length = a i ∧ outs.length = o i ∧ (ins ++ outs).Nodup) :
    Poly Γ fun i => (s i).write (U i) (p i) := by
  have wires : Poly Γ fun i => List.ofFn (Function.Embedding.inl.trans (p i)) :=
    .list_ofFn ht (hp.feed (f := fun i q => p i q) Ctx.Le.refl.ext Poly.var.inl fun _ => trivial)
  refine (Poly.sum_elim (f := fun i g => Template.Step.write (U i) (p i) (.gate g)) (g := fun i => Sum.elim
    (fun c => Template.Step.write (U i) (p i) (.call c.1 c.2.1 c.2.2.1 c.2.2.2)) fun _ => [])
    (poly_template_view hs) ?_ (.sum_elim .var (poly_call hU.weaken⁺ hw.weaken⁺ (by poly) .var fun x => ?_) .nil)).congr
    fun i => by cases s i <;> rfl
  · exact (Density.poly_along (poly_gate .var) wires.weaken).cons .nil
  · have call := x.1.2.2.trans (congrArg Sum.inr x.2.2)
    generalize x.2.1 = c at call ⊢
    cases e : s x.1.1 <;> rw [e] at call <;> cases call
    exact wf _ _ _ _ _ e

end

theorem poly_write {U : ∀ i, Density.StepList (a i + o i + w i) G} {T : Γ.ι → Template G} (hU : Poly Γ U)
    (hk : PolyU Γ k) (hw : PolyU Γ w) (hT : Poly Γ T) (size : PBd Γ fun i => (T i).size)
    (wf : ∀ i, (T i).WellFormed (a i) (o i)) : Poly Γ fun i => (T i).write (U i) (k i) := by
  have ht := polyU_template_w hT
  have hr := polyU_template_r hT
  have steps :
      Poly Γ fun i =>
        (T i).steps.flatMap (·.write (U i) (Template.place (k i) (w i) (T i).qubits (T i).registerCount)) := by
    refine (poly_template_steps hT size).list_flatMap (poly_step_write hU.weaken hw.weaken ?_ ht.weaken .var ?_)
    · exact poly_place hk.weaken⁺ hw.weaken⁺ ht.weaken⁺ hr.weaken⁺ .var
    · intro p _ _ _ _ call
      simpa only [call, Template.Step.Formed] using wf p.1 _ p.2.2
  have out : Poly Γ fun i => List.ofFn (Template.place (k i) (w i) (T i).qubits (T i).registerCount ∘ .inl) :=
    .list_ofFn ht (poly_place hk.weaken hw.weaken ht.weaken hr.weaken Poly.var.inl)
  exact hr.mk ((ht.un_add (hw.un_mul hr)).mk (steps.mk (out.list_map Poly.var.fin_val)))

theorem Density.polyU_outcomes {R : ∀ i, Routine (k i) G} (hR : Poly Γ R) :
    PolyU Γ fun i => (R i).out.length * 2 + 1 :=
  have parts :
      Poly Γ fun i => (UnaryNumber.mk (R i).copyCount, UnaryNumber.mk (R i).zeroQubits, (R i).circuit,
        (R i).out.map (·.1)) :=
    hR
  have measured : PolyU Γ fun i => (R i).out.length := parts.snd.snd.snd.un_length.congr (by simp)
  (measured.un_mul (.const (UnaryNumber.mk 2))).un_succ

end

end QL
