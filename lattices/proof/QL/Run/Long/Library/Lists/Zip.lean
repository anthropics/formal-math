/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Library.Lists.Pass
import QL.Run.Long.Rules.Shared

/-! # Long lists: two lists side by side -/

public section

namespace QL.Lng

open Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T n : Γ.ι → ℕ} {α β γ σ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] {P : ∀ i, α i → Prop} {a : ∀ i, α i}
  {l : ∀ i, List (α i)} {l' : ∀ i, List (β i)} {s : ∀ i, σ i}

/-- The pair of two objects, if both are there. -/
private theorem both {ρ : Γ.ι → Type} [∀ i, Enc (ρ i)] {x : ∀ i, Option (α i)} {y : ∀ i, Option (β i)} {r : ∀ i, ρ i}
    {f : ∀ i, α i × β i → ρ i} (hx : Lng Γ V T M x) (hy : Lng Γ V T M y) (hr : Lng Γ V T M r)
    (hf : ∀ {Δ V T M} {φ : Δ.ι → Γ.ι} {z}, Lng Δ V T M z → Lng Δ V T M fun j => f (φ j) (z j)) :
    Lng Γ V T M fun i => (x i).elim (r i) fun a => (y i).elim (r i) fun b => f i (a, b) :=
  hx.option_elim hr.weakenSub (hy.weakenHid.option_elim hr.weakenHid.weakenSub
    (hf (hx.option_content.weakenHid.mk hy.weakenHid.option_content)))

theorem zip (h : Lng Γ V T M l) (h' : Lng Γ V T M l') : Lng Γ V T M fun i => (l i).zip (l' i) := by
  let I i (p : List (α i) × List (β i) × Unit × List (α i × β i)) :=
    p.1 <:+ l i ∧ p.2.1 <:+ l' i ∧ p.2.2.2 ++ p.1.zip p.2.1 = (l i).zip (l' i)
  have room := (h.sizeM.add h'.sizeM).of_le fun _ => leafCount_zip_le ..
  refine refit (fst (scan (r := fun i => ((l i).zip (l' i), ())) (g := fun i => (l i, l' i, (), [])) (fun _ p => p)
    (fun i p => p.1.head?.elim (.inr ()) fun x => p.2.1.head?.elim (.inr ()) fun y =>
      .inl ((), [(x, y)], false, true, true))
    (fun _ => Alg.passOn) I (fun _ p => leafCount p.1.head? + leafCount p.2.1.head?)
    (fun _ p => 4 * (leafCount p.1 + leafCount p.2.1)) h h' (const ())
    (fun _ => ⟨⟨List.suffix_rfl, List.suffix_rfl, rfl⟩, rfl⟩) ?more ?stop ?body ((h.size.add h'.size).mul (.const 4))
    (.of_fit room fun i _ ⟨p, hp, e⟩ => e ▸ hp.2.2 ▸ leafCount_le_of_sublist (List.sublist_append_left ..))))
    ((h.size.add h'.size).of_le fun _ => leafCount_zip_le ..) room
  case more =>
    rintro i ⟨_ | ⟨x, u⟩, _ | ⟨y, v⟩, _, o⟩ _ ⟨hu, hv, rest⟩ ⟨⟩
    have := (enc x).size_pos
    have := (enc y).size_pos
    exact ⟨⟨(u.suffix_cons x).trans hu, (v.suffix_cons y).trans hv, by simpa using rest⟩, by simp [leafCount]; omega,
      rfl⟩
  case stop =>
    rintro i ⟨u, v, _, o⟩ _ ⟨-, -, rest⟩ e
    have := leafCount_head?_le u
    have := leafCount_head?_le v
    have := (enc u).size_pos
    have := (enc v).size_pos
    exact ⟨by cases u <;> cases v <;> simp_all, by simp only [leafCount] at *; omega⟩
  case body =>
    have fits {δ : Γ.ι → Type} [∀ i, Enc (δ i)] {w : ∀ i, List (δ i)} (hw : Lng Γ V T M w)
        {u : ∀ p : (Γ.hid _ I).ι, List (δ p.1)} (sub : ∀ p, u p <:+ w p.1) :
        Fit (Γ.hid _ I) (fun p => M p.1) fun p => leafCount (u p).head? := hw.sizeM.succ.weaken.of_le fun p =>
      (leafCount_head?_le _).trans (Nat.succ_le_succ (leafCount_le_of_sublist (sub p).sublist))
    refine both (Γ := Γ.hid _ I) (f := fun _ z => .inl ((), [z], false, true, true))
      (var (.of_nat_le fun _ => le_add_right le_self_add) (fits h (·.2.2.1)))
      (tail (var (.of_nat_le fun _ => le_add_right le_add_self) (fits h' (·.2.2.2.1)))) (const ()).inr fun z => ?_
    exact ((const ()).mk ((z.cons nil).mk (const (false, true, true)))).inl

end QL.Lng
