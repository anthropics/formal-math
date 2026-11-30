/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Finite
public import QL.Quantum.Listing.Reversible.Flips
import QL.Comb.List.Basic
import Crypto.Util.List
public import QL.Quantum.Ops.Typed.Basic

/-! # Lists of NOT, controlled-NOT and Toffoli gates as elementary operations; numbered ancillas -/

public section

namespace QL

theorem Gate.targets_subset_wires {ι : Type} (g : Gate ι) : g.targets ⊆ g.wires := by
  cases g <;> simp [targets, wires]

namespace Part1

open Crypto Matrix Ket

variable {ι : Type} {𝒢 : Set QGate}

/-- The NOT gate with `k ≤ 2` controls. -/
@[expose] def QGate.flip (k : ℕ) : QGate := [not, cnot].getD k toffoli

theorem QGate.flip_mem (k : ℕ) : flip k ∈ reversible := by
  rcases k with _ | _ | _ <;> simp [flip, reversible]

section
variable [Fintype ι] [DecidableEq ι]

private theorem exists_on_eq {f : RGate ι} (h : f.Valid) : ∃ e : Fin (QGate.flip f.1.length).k ↪ ι,
    List.ofFn e = f.1 ++ [f.2] ∧ (QGate.flip f.1.length).on e = funMatrix f.act := by
  obtain ⟨_ | ⟨a, _ | ⟨b, _ | _⟩⟩, i⟩ := f
  · exact ⟨qubit i, rfl, (QGate.on_not _).trans (congrArg _ (funext fun x => by simp [RGate.act]))⟩
  · have ne : a ≠ i := by simpa [RGate.Valid, eq_comm] using h
    exact ⟨qubitPair ne, rfl, (QGate.on_cnot _).trans (congrArg _ (funext fun x => by simp [RGate.act]))⟩
  · let e : Fin 3 ↪ ι := ⟨![a, b, i], List.nodup_ofFn.1 (by simp [RGate.Valid] at h ⊢; grind)⟩
    exact ⟨e, rfl, (QGate.on_toffoli e).trans (congrArg _ (funext fun x => by simp [RGate.act, e]))⟩
  · exact absurd h.1 (by simp)

variable (h𝒢 : QGate.reversible ⊆ 𝒢)

/-- The elementary operations for a list of valid gates. -/
noncomputable def Elem.flips (l : Toff ι) (wf : l.WF) : List (Elem 𝒢 ι) :=
  l.pmap (fun f valid => .gate ⟨.flip f.1.length, h𝒢 (QGate.flip_mem _)⟩ (exists_on_eq valid).choose) wf

variable {h𝒢} {l : Toff ι} {wf : l.WF}

/-- Each gate stands on its controls and its target, and acts on bits as it should. -/
theorem Elem.forall₂_flips : List.Forall₂ (fun f o => ∃ e : Fin (QGate.flip f.1.length).k ↪ ι,
    o = .gate ⟨.flip f.1.length, h𝒢 (QGate.flip_mem _)⟩ e ∧ List.ofFn e = f.1 ++ [f.2] ∧
      (QGate.flip f.1.length).on e = funMatrix f.act) l (flips h𝒢 l wf) := by
  induction l with
  | nil => exact .nil
  | cons f l ih => exact .cons ⟨_, rfl, (exists_on_eq (wf f (.head _))).choose_spec⟩ ih

theorem Elem.measured_flips : ∀ o ∈ flips h𝒢 l wf, o.measured = none := fun _ ho =>
  have ⟨_, _, _, placed, _⟩ := Crypto.forall₂_mem_right forall₂_flips ho
  placed ▸ rfl

theorem Elem.controls_flips {i : ι} (h : ∀ f ∈ l, f.2 ≠ i) : ∀ o ∈ flips h𝒢 l wf, o.Controls i := fun o ho => by
  obtain ⟨f, mem, e, rfl, -, on⟩ := Crypto.forall₂_mem_right forall₂_flips ho
  rw [Controls, on]
  exact controls_funMatrix fun _ => Function.update_of_ne (h f mem).symm ..

theorem Elem.prod_flips : prod (flips h𝒢 l wf) = funMatrix l.run := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    refine (congrArg₂ (· * ·) ih (exists_on_eq (wf f (.head _))).choose_spec.2).trans ?_
    rw [funMatrix_mul]
    rfl

end

/-! ## Numbered ancillas -/

/-- The further qubits `N` are in the state `|0⟩`. -/
abbrev fresh {κ : Type} (N : Type) (x : κ → Bool) : κ ⊕ N → Bool := Sum.elim x fun _ => false

/-- The same for numbered ancillas. -/
abbrev clean (A : ℕ) : (ι → Bool) → ι ⊕ Fin A → Bool := fresh (Fin A)

end Part1

end QL
