/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QL.Quantum.GateSets.Templates.Letters
public import PaperDetails.Common.Devices

/-! # The codes of steps and circuits; the parts of devices are read in polynomial time -/

public section

namespace QL

open Density

namespace Density

section
variable {n : ℕ}

variable {G : Type} [Gates G]

theorem enc_gate [Enc G] (g : Placed n G) : enc (Step.gate g) = enc (0 : ℕ) ⫶ enc g := by
  have : enc (List.ofFn fun j => (g.qubit j).1) = enc (List.ofFn g.qubit) := by
    rw [enc_eq_list, enc_eq_list, List.map_ofFn, List.map_ofFn]; rfl
  exact congrArg (fun v => _ ⫶ _ ⫶ v) this

theorem enc_inverse [Enc G] (g : Placed n G) : enc (Step.inverse g) = enc (1 : ℕ) ⫶ enc g :=
  congrArg (fun v : BinaryTree => enc (1 : ℕ) ⫶ v.tl) (enc_gate g)

end

/-! ## Circuits are determined by their codes -/

section
variable {G : Type} [Gates G] [Enc G] {a w : ℕ}

instance [Enc.Injective G] : Enc.Injective (Step w G) := ⟨fun s s' e => by
  have same := Enc.Injective.inj (α := ℕ × BinaryTree × List ℕ) e
  cases s <;> cases s' <;> simp only [Step.view, Prod.mk.injEq, Enc.Injective.inj.eq_iff] at same <;> try omega
  · exact congrArg _ (Enc.Injective.inj (BinaryTree.cons.inj ((enc_gate _).symm.trans (e.trans (enc_gate _)))).2)
  · exact congrArg _ (Enc.Injective.inj (BinaryTree.cons.inj ((enc_inverse _).symm.trans (e.trans (enc_inverse _)))).2)
  · rw [Fin.ext (List.singleton_injective same.2.2)]⟩

instance [Enc.Injective G] : Enc.Injective (Routine a G) := ⟨fun ⟨k, b, C, out⟩ ⟨k', b', C', out'⟩ e => by
  obtain ⟨hk, e⟩ := BinaryTree.cons.inj e
  obtain ⟨hb, e⟩ := BinaryTree.cons.inj e
  cases Enc.Injective.inj (α := UnaryNumber) hk
  cases Enc.Injective.inj (α := UnaryNumber) hb
  have same := Enc.Injective.inj (α := StepList _ G × List ℕ) e
  simpa [List.map_injective_iff.2 Fin.val_injective |>.eq_iff] using same⟩

end

end Density

variable {Γ : Ctx}

namespace Density

theorem poly_device {G : Type} [Gates G] [Enc G] {D : Γ.ι → Device G} (h : Poly Γ D) :
    PolyU Γ (fun i => (D i).adviceQubits) ∧ PolyU Γ (fun i => (D i).zeroQubits) ∧ Poly Γ (fun i => (D i).circuit) ∧
      Poly Γ (fun i => (D i).input) ∧ Poly Γ fun i => (D i).output :=
  have h : Poly Γ fun i => (unary (D i).adviceQubits, unary (D i).zeroQubits,
      (D i).circuit, (D i).input.map (·.1), (D i).output.map (·.1)) := h
  ⟨h.fst.un_length.congr (by simp), h.snd.fst.un_length.congr (by simp), h.snd.snd.fst,
    h.snd.snd.snd.fst.of_enc fun _ => enc_map_finVal _, h.snd.snd.snd.snd.of_enc fun _ => enc_map_finVal _⟩

end Density

end QL
