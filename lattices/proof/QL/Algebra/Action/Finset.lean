/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algebra.Action.Canonical
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Data.Finset.Powerset

/-! # Operations on finite sets commute with the action of a group -/

public section

namespace QL

open Finset
open scoped Pointwise

variable {H α β γ : Type} [Group H] [MulAction H α] [MulAction H β] [DecidableEq α] [DecidableEq β] (g : H)
  {s : Finset α}

attribute [canonical] card_smul_finset smul_finset_nonempty smul_finset_eq_empty smul_mem_smul_finset_iff
  smul_finset_subset_smul_finset_iff smul_left_cancel_iff Prod.smul_fst Prod.smul_snd Pi.smul_apply ne_eq
attribute [canonical ←] smul_finset_union smul_finset_sdiff smul_ite

@[canonical] theorem forall_smul {p : α → Prop} : (∀ a ∈ g • s, p a) ↔ ∀ a ∈ s, p (g • a) := forall_mem_image

@[canonical] theorem exists_smul {p : α → Prop} : (∃ a ∈ g • s, p a) ↔ ∃ a ∈ s, p (g • a) := exists_mem_image

@[canonical] theorem filter_smul_left (p : α → Prop) [DecidablePred p] :
    (g • s).filter p = g • s.filter fun a => p (g • a) := filter_image

@[canonical] theorem image_smul_left [DecidableEq γ] (f : α → γ) : (g • s).image f = s.image fun a => f (g • a) :=
  image_image

@[canonical] theorem image_smul_right (t : Finset γ) (f : γ → α) : (t.image fun a => g • f a) = g • t.image f :=
  image_image.symm

@[canonical] theorem biUnion_smul_left [DecidableEq γ] (f : α → Finset γ) :
    (g • s).biUnion f = s.biUnion fun a => f (g • a) := image_biUnion

@[canonical] theorem biUnion_smul_right (t : Finset γ) (f : γ → Finset α) :
    (t.biUnion fun a => g • f a) = g • t.biUnion f := (biUnion_image ..).symm

theorem filter_smul {p q : α → Prop} [DecidablePred p] [DecidablePred q] (h : ∀ a ∈ s, q (g • a) ↔ p a) :
    (g • s).filter q = g • s.filter p := by rw [filter_smul_left, filter_congr h]

theorem biUnion_smul {f f' : α → Finset β} (h : ∀ a ∈ s, f' (g • a) = g • f a) :
    (g • s).biUnion f' = g • s.biUnion f := by rw [biUnion_smul_left, biUnion_congr rfl h, biUnion_smul_right]

@[canonical high] theorem biUnion_id_smul (P : Finset (Finset α)) : (g • P).biUnion id = g • P.biUnion id :=
  biUnion_smul g fun _ _ => rfl

@[canonical] theorem sup_smul_left [SemilatticeSup γ] [OrderBot γ] (f : α → γ) :
    (g • s).sup f = s.sup fun a => f (g • a) := sup_image ..

@[canonical high] theorem sup_id_smul (P : Finset (Finset α)) : (g • P).sup id = g • P.sup id := by
  rw [sup_eq_biUnion, sup_eq_biUnion, biUnion_id_smul]

@[canonical] theorem product_smul (s : Finset α) (t : Finset β) : (g • s) ×ˢ (g • t) = g • s ×ˢ t := by
  ext ⟨a, b⟩
  simp [← inv_smul_mem_iff]

@[canonical] theorem offDiag_smul (s : Finset α) : (g • s).offDiag = g • s.offDiag := by
  ext; simp [← inv_smul_mem_iff]

@[canonical] theorem powersetCard_smul (s : Finset α) (k : ℕ) : (g • s).powersetCard k = g • s.powersetCard k := by
  ext; simp [← inv_smul_mem_iff, subset_smul_finset_iff]

@[canonical] theorem erase_smul (a : α) : (g • s).erase (g • a) = g • s.erase a :=
  (image_erase (MulAction.injective g) ..).symm

@[canonical] theorem disjoint_smul {t : Finset α} : Disjoint (g • s) (g • t) ↔ Disjoint s t :=
  disjoint_image (MulAction.injective g)

@[canonical] theorem smul_mem_smul_pair {A : Finset (α × β)} {a : α} {b : β} : (g • a, g • b) ∈ g • A ↔ (a, b) ∈ A :=
  smul_mem_smul_finset_iff (b := (a, b)) g

@[canonical] theorem disjSum_empty_smul : (g • s).disjSum (∅ : Finset β) = g • s.disjSum ∅ := by
  ext (a | a) <;> simp [← inv_smul_mem_iff, Sum.smul_inl, Sum.smul_inr]

@[canonical] theorem empty_disjSum_smul : (∅ : Finset β).disjSum (g • s) = g • disjSum ∅ s := by
  ext (a | a) <;> simp [← inv_smul_mem_iff, Sum.smul_inl, Sum.smul_inr]

@[canonical] theorem ite_empty_smul (p : Prop) [Decidable p] : ite p (g • s) ∅ = g • ite p s ∅ := by split <;> simp

end QL
