/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Ops.Calls.Poly
public import QLStatement.Base.Model.Quantum
public import QL.Poly.Basic
public import PaperDetails.Common.Code

/-! # The kinds of steps of a trusted template; its parts are read in polynomial time -/

public section

namespace QL

open Common

variable {G : Type} [Gates G]

/-- A step as a member of a sum. -/
@[expose] def Common.Template.Step.view {w r : ℕ} : Template.Step w r G →
    Placed w G ⊕ (Bool × List (Fin w) × List (Fin w) × Fin r) ⊕ (Fin r × Fin w) ⊕ Fin w × Fin r × Fin r
  | .gate g => .inl g
  | .call b ins outs k => .inr (.inl (b, ins, outs, k))
  | .zero k t => .inr (.inr (.inl (k, t)))
  | .swap c k k' => .inr (.inr (.inr (c, k, k')))

/-- A gate or a call. -/
@[expose] def Common.Template.Step.Simple {w r : ℕ} : Template.Step w r G → Prop
  | .zero .. | .swap .. => False
  | _ => True

theorem Common.Template.Plain.simple {T : Template G} (h : T.Plain) : ∀ s ∈ T.steps, s.Simple := fun s hs => by
  have := h s hs
  cases s <;> exact this

variable [Enc G] {Γ : Ctx} {w r : Γ.ι → ℕ} {s : ∀ i, Template.Step (w i) (r i) G} {T : Γ.ι → Template G}

theorem poly_template_view (h : Poly Γ s) : Poly Γ fun i => (s i).view := by
  have k : Poly Γ fun i => (s i).view.elim (fun _ => 0) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) fun _ => 3)) :=
    h.enc.val_hd.of_enc fun i => by cases s i <;> rfl
  have x := h.enc.val_tl
  have z : Poly Γ fun _ => BinaryTree.nil := .const _
  have u : Poly Γ fun _ => BinaryTree.nil ⫶ BinaryTree.nil := .const _
  exact ((k.eq (.const 0)).ite' (z.val_cons x) (u.val_cons ((k.eq (.const 1)).ite' (z.val_cons x) (u.val_cons
    ((k.eq (.const 2)).ite' (z.val_cons x) (u.val_cons x)))))).of_enc fun i => by cases s i <;> rfl

theorem poly_blocks (h : Poly Γ T) : Poly Γ fun i => (T i).blocks := by poly

theorem polyU_template_w (h : Poly Γ T) : PolyU Γ fun i => (T i).qubits :=
  PolyT.hd h

theorem polyU_template_r (h : Poly Γ T) : PolyU Γ fun i => (T i).registerCount :=
  PolyT.hd (PolyT.tl h)

theorem poly_template_steps (h : Poly Γ T) (hs : PBd Γ fun i => (T i).size) : Poly Γ fun i => (T i).steps :=
  (poly_blocks h).list_flatMap (.list_repeat Poly.var.fst Poly.var.snd (hs.weaken.of_le fun p =>
    (List.sublist_flatten_of_mem (List.mem_map_of_mem
      (f := fun b : ℕ × List _ => (List.replicate b.1 b.2).flatten) p.2.2)).length_le.trans (Nat.le_add_left ..)))

end QL
