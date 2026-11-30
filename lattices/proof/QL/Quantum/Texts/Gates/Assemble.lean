/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Density.Unitary
import QL.Quantum.Density.Read
public import QL.Quantum.GateSets.Templates.Letters
public import QL.Quantum.Texts.Gates.Down
public import QLStatement.Base.Tie.Given.Copies
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.Lagrange

/-! # Circuits with measurements, and their unitary implementations, are written in polynomial time -/

public section

namespace QL

open Density

open Crypto Matrix

namespace Density

section
variable {G : Type} [Gates G] [Enc G] {Γ : Ctx} {n s m w : Γ.ι → ℕ}

/-- The CNOT gate is known. -/
class Cnot.Poly (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Cnot G] : Prop where
  gate : QL.Poly.Constant (enc (Cnot.gate : G))

theorem poly_wireRange {k : Γ.ι → ℕ} (hw : PolyU Γ w) (hs : PolyU Γ s) (hk : PolyU Γ k) :
    Poly Γ fun i => wires (w i) (s i) (k i) := .list_take hk.toPoly (.list_drop hs.toPoly (PolyEnum.fin hw))

/-- A gate as a step. -/
theorem poly_gate {g : ∀ i, Placed (n i) G} (hg : Poly Γ g) : Poly Γ fun i => Step.gate (g i) :=
  ((Poly.const 0).enc.val_cons hg.enc).of_enc fun _ => (enc_gate _).symm

/-- A step is moved to other qubits, whose numbers are computed one by one. -/
theorem poly_along_of {s : ∀ i, Step (m i) G} {e : ∀ i, Fin (m i) ↪ Fin (n i)} {f : Γ.ι → ℕ → ℕ} (hs : Poly Γ s)
    (hf : Poly (Γ.all fun _ => ℕ) fun p => f p.1 p.2.1) (numbers : ∀ i q, (e i q).1 = f i q) :
    Poly Γ fun i => (s i).along (e i) := by
  have view : Poly Γ fun i => (s i).view := hs
  have moved : Poly Γ fun i => (s i).view.2.2.map (f i) := by poly
  refine (view.fst.mk (view.snd.fst.mk moved)).of_enc fun i => congrArg enc ?_
  cases s i <;> simp [Step.view, Step.along, Placed.move, List.map_ofFn, Function.comp_def, numbers]

/-- The circuit is moved up by `s` qubits. -/
theorem poly_circuit_along {C : ∀ i, StepList (n i) G} (h : Poly Γ C) (hs : Poly Γ s) {e : ∀ i, Fin (n i) ↪ Fin (w i)}
    (he : ∀ i j, (e i j).1 = s i + j.1) : Poly Γ fun i => (C i).map (Step.along (e i)) :=
  h.list_map (poly_along_of (f := fun p => (s p.1 + ·)) .var (by poly) fun p => he p.1)

theorem poly_step_inv {s : ∀ i, Step (n i) G} (h : Poly Γ s) : Poly Γ fun i => (s i).inv :=
  have view : Poly Γ fun i => (s i).view := h
  (((view.fst.eq (.const 2)).ite' (.const 2) ((Poly.const 1).nat_sub view.fst)).mk view.snd).of_enc fun i => by
    cases s i <;> rfl

theorem poly_inv {C : ∀ i, StepList (n i) G} (h : Poly Γ C) : Poly Γ fun i => (C i).inv := by
  poly [poly_step_inv, StepList.inv]

private theorem view_cnot [Gates.Matrices G] [Cnot G] {w : ℕ} (i j : Fin w) (h : i ≠ j) :
    (Step.cnot i j h : Step w G).view = (0, enc (Cnot.gate : G), [i.1, j.1]) :=
  congrArg (fun l : List ℕ => ((0 : ℕ), enc (Cnot.gate : G), l)) (List.ext_getElem (by simp [Cnot.two])
    fun k _ h => by rcases k with _ | _ | k <;> simp at h ⊢)

variable [Gates.Matrices G] [Cnot G] [Cnot.Poly G]

private theorem poly_cnot {i j : ∀ x, Fin (w x)} (hi : Poly Γ fun x => (i x).1) (hj : Poly Γ fun x => (j x).1)
    (h : ∀ x, i x ≠ j x) : Poly Γ fun x => (Step.cnot (i x) (j x) (h x) : Step (w x) G) :=
  ((Poly.const (0 : ℕ)).mk (by poly)).of_enc fun _ =>
    congrArg enc (view_cnot ..).symm

private theorem poly_cnots {l l' : ∀ i, List (Fin (w i))} (h : Poly Γ l) (h' : Poly Γ l') :
    Poly Γ fun i => StepList.cnots (G := G) (l i) (l' i) := by poly [poly_cnot, StepList.cnots]

theorem poly_defer {C : ∀ i, StepList (n i) G} (hn : Poly Γ n) (h : Poly Γ C) : Poly Γ fun i => (C i).defer := by
  refine h.un_length.list_ofFn ?_
  have hg : Poly (Γ.all fun i => Fin (C i).length) fun p => (C p.1)[p.2.1].view :=
    Poly.list_getElem (h := fun p : (Γ.all fun i => Fin (C i).length).ι => p.2.1.2) h.weaken Poly.var.fin_val
  have hk : Poly (Γ.all fun i => Fin (C i).length) fun p => n p.1 + p.2.1.1 := by poly
  refine ((hg.fst.eq (.const 2)).ite' ((Poly.const 0).mk ((Cnot.Poly.gate (G := G)).mk
    (hg.snd.snd.list_append (hk.cons .nil)))) hg).of_enc fun p => ?_
  change enc _ = enc ((C p.1)[p.2.1].defer p.2.1).view
  rcases (C p.1)[p.2.1] with g | g | i
  · rfl
  · rfl
  · rw [Step.defer, view_cnot]
    rfl

theorem poly_coherent {D : Γ.ι → Device G} (h : Poly Γ D) (hs : Poly Γ s) {e : ∀ i, Fin (D i).width ↪ Fin (w i)}
    (he : ∀ i j, (e i j).1 = s i + j.1) {ins outs : ∀ i, List (Fin (w i))} (hi : Poly Γ ins) (ho : Poly Γ outs) :
    Poly Γ fun i => (D i).coherent (e i) (ins i) (outs i) := by
  obtain ⟨ha, hb, hC, input, output⟩ := poly_device h
  have moved {l : ∀ i, List (Fin ((D i).adviceQubits + (D i).zeroQubits))} (hl : Poly Γ l) :
      Poly Γ fun i => (l i).map fun j => e i (j.castAdd _) :=
    hl.list_map ((hs.weaken.nat_add Poly.var.fin_val).of_enc fun p => congrArg enc (he _ (p.2.1.castAdd _)).symm)
  exact ((poly_cnots hi (moved input)).list_append
    (poly_circuit_along (poly_defer (ha.un_add hb).toPoly hC) hs he)).list_append (poly_cnots (moved output) ho)

theorem poly_called {D : Γ.ι → Device G} (h : Poly Γ D) : Poly Γ fun i => (D i).called := by
  refine h.once ?_
  keep h
  obtain ⟨ha, hb, hC, hi, ho⟩ := poly_device h
  have registers := hi.un_length.un_add ho.un_length
  have all := registers.un_add ((ha.un_add hb).un_add hC.un_length)
  exact poly_coherent h registers.toPoly (fun _ _ => rfl) (by poly [poly_wireRange])
    (by poly [poly_wireRange])

end

end Density

/-! ## Other sets of gates -/

variable {G : Type} [Gates G] [Gates.Matrices G]

namespace QuantumGame

instance Letters.cnot [Enc G] [Letters G] : Cnot G :=
  have has : (Letters.letter (G := G) .cnot).isSome := Letters.basic _ (by simp)
  have is := Letters.is_letter (Option.some_get has).symm
  ⟨(Letters.letter .cnot).get has, is.1, is.2.2⟩

end QuantumGame

namespace Density

instance [Enc G] [Letters G] [Letters.Fast G] : Cnot.Poly G := ⟨fun {_} =>
  ((Letters.Fast.letter (G := G) (.const .cnot)).enc.val_tl).congr fun _ => by
    rw [← Option.some_get (Letters.basic (G := G) .cnot (by simp))]; rfl⟩

end Density

end QL
