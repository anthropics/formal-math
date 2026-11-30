/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Models.Circuits
public import Crypto.Quantum.Definite

/-! # Gates on numbered wires

A list of gates acts on states (`run`) and, if its wires fit, is a circuit (`exists_placed`). A wire that is no target
keeps a definite value (`definite_run`), and states that differ in such a value do not interfere (`weight_add`): this is
why a measurement may be deferred. -/

namespace Crypto.Complexity.Gates

open Matrix Quantum

variable {N lo i : ℕ} {G : RawGate} {Gs Gs' : List RawGate} {ψ ψ' : Ket N} {b : Bool}

/-- A gate applied to a state. -/
@[expose] public noncomputable def apply (G : RawGate) (ψ : Ket N) : Ket N :=
  onWires G.1.mat (fun j => G.2.getD j 0) N *ᵥ ψ

/-- Gates applied in order. -/
@[expose] public noncomputable def run (Gs : List RawGate) (ψ : Ket N) : Ket N := Gs.foldl (fun ψ G => apply G ψ) ψ

/-- A placed gate acts as its numbers say. -/
public theorem apply_raw (p : Placed N) (ψ : Ket N) : apply p.raw ψ = p.apply ψ := by
  have wires : (fun j : Fin p.gate.numQubits => p.raw.2.getD j 0) = fun j => (p.wires j : ℕ) := by
    funext j; simp [Placed.raw]
  exact congrArg (· *ᵥ ψ) ((congrArg (onWires _ · N) wires).trans (onWires_eq _ _ (Fin.val_injective.comp p.inj)))

/-- No gate changes nothing. -/
@[simp] public theorem run_nil : run [] ψ = ψ := rfl

/-- The first gate acts first. -/
@[simp] public theorem run_cons : run (G :: Gs) ψ = run Gs (apply G ψ) := rfl

/-- Lists act one after the other. -/
@[simp] public theorem run_append : run (Gs ++ Gs') ψ = run Gs' (run Gs ψ) := List.foldl_append

/-- Gates are linear. -/
public theorem run_add : run Gs (ψ + ψ') = run Gs ψ + run Gs ψ' := by
  induction Gs generalizing ψ ψ' <;> simp [apply, mulVec_add, *]

/-- The gates of a circuit apply its operator. -/
public theorem run_raw (ps : List (Placed N)) : run (ps.map Placed.raw) ψ = QCirc.operator ps *ᵥ ψ := by
  induction ps generalizing ψ with
  | nil => exact (one_mulVec ψ).symm
  | cons p ps ih => rw [List.map_cons, run_cons, ih, apply_raw, QCirc.operator_cons_mulVec]

/-- A list without repetitions, around one of its members: the gates before and after a selected one. -/
public theorem exists_split {α : Type} {l : List α} {a : α} (nodup : l.Nodup) (mem : a ∈ l) :
    ∃ pre post, l = pre ++ a :: post ∧ (∀ b ∈ pre, b ≠ a) ∧ ∀ b ∈ post, b ≠ a := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
  exact ⟨pre, post, rfl, by grind, by grind⟩

/-! ## Gates that fit -/

/-- The last wire, the only one whose value a gate can change. -/
public abbrev target (G : RawGate) : ℕ := G.2.getLastD 0

/-- The gate has its number of wires, distinct and below `N`; its target is not below `lo`. -/
@[expose] public def Fits (lo N : ℕ) (G : RawGate) : Prop :=
  G.2.length = G.1.numQubits ∧ G.2.Nodup ∧ (∀ w ∈ G.2, w < N) ∧ lo ≤ target G

/-- More wires and lower targets may be allowed. -/
public theorem Fits.mono {lo' N' : ℕ} (h : Fits lo N G) (low : lo' ≤ lo) (le : N ≤ N') : Fits lo' N' G :=
  ⟨h.1, h.2.1, fun w hw => (h.2.2.1 w hw).trans_le le, low.trans h.2.2.2⟩

/-- A gate that fits is a placed gate. -/
public theorem Fits.exists_placed (h : Fits lo N G) : ∃ p : Placed N, p.raw = G :=
  have lt (j : Fin G.1.numQubits) : j < G.2.length := j.2.trans_eq h.1.symm
  ⟨⟨G.1, fun j => ⟨G.2[j.1]'(lt j), h.2.2.1 _ (List.getElem_mem _)⟩, fun _ _ e =>
    Fin.ext (h.2.1.getElem_inj_iff.1 (congrArg Fin.val e))⟩,
    Prod.ext rfl (List.ext_getElem (by simp [Placed.raw, h.1]) (by simp [Placed.raw]))⟩

/-- Gates that fit are those of a circuit. -/
public theorem exists_placed (h : ∀ G ∈ Gs, Fits lo N G) : ∃ ps : List (Placed N), ps.map Placed.raw = Gs := by
  induction Gs with
  | nil => exact ⟨[], rfl⟩
  | cons G Gs ih =>
    obtain ⟨⟨p, rfl⟩, ps, rfl⟩ := And.intro (h G (.head _)).exists_placed (ih fun _ hG => h _ (.tail _ hG))
    exact ⟨p :: ps, rfl⟩

/-! ## Wires with a definite value -/

/-- A gate on other wires leaves the value. -/
public theorem definite_apply_off (h : Definite ψ i b) (p : Placed N) (off : ∀ j, (p.wires j : ℕ) ≠ i) :
    Definite (p.apply ψ) i b :=
  (congrArg (· *ᵥ ψ) (onWires_eq _ _ (Fin.val_injective.comp p.inj)) ▸ h.onWires p.gate.mat off :)

/-- So does a gate with another target. -/
theorem definite_apply (h : Definite ψ i b) (p : Placed N) (ne : target p.raw ≠ i) : Definite (p.apply ψ) i b := by
  obtain ⟨g, q, inj⟩ := p
  cases g
  case h | s | t => exact definite_apply_off h _ fun j => Subsingleton.elim (α := Fin 1) j 0 ▸ ne
  all_goals
    rw [Placed.apply_of_permutes _ _ (by simp)]
    exact fun z hz => h _ (by rwa [Placed.perm, gateMap, getLsbD_flipIf, ite_eq_right (by exact ne.symm)])

/-- So do gates that fit and have other targets. -/
public theorem definite_run (h : Definite ψ i b) (ok : ∀ G ∈ Gs, Fits lo N G ∧ target G ≠ i) :
    Definite (run Gs ψ) i b := by
  induction Gs generalizing ψ with
  | nil => exact h
  | cons G Gs ih =>
    obtain ⟨⟨fits, ne⟩, rest⟩ := List.forall_mem_cons.1 ok
    obtain ⟨p, rfl⟩ := fits.exists_placed
    rw [run_cons, apply_raw]
    exact ih (definite_apply h p ne) rest

/-- The probability of the event `E`. -/
@[expose] public noncomputable def weight (E : BitVec N → Prop) [DecidablePred E] (ψ : Ket N) : ℝ :=
  ∑ z with E z, ‖ψ z‖ ^ 2

/-- States that differ in the value of a wire do not interfere. -/
public theorem weight_add {E : BitVec N → Prop} [DecidablePred E] (h : Definite ψ i false) (h' : Definite ψ' i true) :
    weight E (ψ + ψ') = weight E ψ + weight E ψ' := by
  rw [weight, weight, weight, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases e : z.getLsbD i
  exacts [by simp [h' z (by simp [e])], by simp [h z (by simp [e])]]

end Crypto.Complexity.Gates
