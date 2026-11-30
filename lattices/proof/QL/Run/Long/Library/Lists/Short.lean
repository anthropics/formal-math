/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Library.Lists.Zip
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Comb.List.Fold

/-! # Long lists of short members, treated by polynomial-time functions -/

public section

namespace QL.Lng

open Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {α β σ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] [∀ i, Enc (σ i)]
  {l : ∀ i, List (α i)} {s : ∀ i, σ i}

section
variable (hl : Lng Γ V T M l) (small : Small Γ α fun i x => x ∈ l i)
include hl small

theorem flatMap_small {f : ∀ i, α i → List (β i)} (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) :
    Lng Γ V T M fun i => (l i).flatMap (f i) := by
  obtain ⟨K, hK, le⟩ := small.image (f := f) hf
  have size i : leafCount ((l i).flatMap (f i)) ≤ (l i).length * K i + 1 := (leafCount_flatten_le _).trans
    ((leafCount_le_mul (List.forall_mem_map.2 fun x hx => le i _ ⟨x, hx, rfl⟩)).trans_eq (by rw [List.length_map]))
  have room := (hl.fitM_length.mul_right hK).succ.of_le size
  exact (flatMap (fun _ _ => 0) hl (unhide (c := fun _ _ => 0) (f := f) small (.small hf)) .sum_map_zero room).refit
    ((hl.fit_length.mul_right hK).succ.of_le size) room

theorem map_small {f : ∀ i, α i → β i} (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) :
    Lng Γ V T M fun i => (l i).map (f i) :=
  (flatMap_small (f := fun i x => [f i x]) hl small (hf.cons .nil)).congr fun _ => List.map_eq_flatMap.symm

theorem filter_small {q : ∀ i, α i → Bool} (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1) :
    Lng Γ V T M fun i => (l i).filter (q i) :=
  hl.filter (fun _ _ => 0) (unhide (c := fun _ _ => 0) (f := q) small (.small hq)) .sum_map_zero

theorem all_small {q : ∀ i, α i → Bool} (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1) :
    Lng Γ V T M fun i => (l i).all (q i) := by
  refine (filter_small (q := fun i x => !q i x) hl small hq.bool_not).eq_nil.decide.congr fun i => ?_
  rw [Bool.eq_iff_iff]
  simp

variable {f : ∀ i, σ i → α i → σ i} (I : ∀ i, σ i → Prop) (hs : Poly Γ s) (hI : Small Γ σ I)
  (inv : ∀ i u, u <+: l i → I i (u.foldl (f i) (s i)))
  (hf : Poly (Γ.ext (fun i => σ i × α i) fun i p => I i p.1 ∧ p.2 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2)
include hs hI inv hf

/-- The states of a fold before the last one, and the last one. -/
private theorem states : Lng Γ V T M fun i => (((l i).scanl (f i) (s i)).dropLast, (l i).foldl (f i) (s i)) := by
  let Δ := Γ.hid (fun i => List (α i) × α i) fun i x => x.1 ++ [x.2] <+: l i
  have holds (p : Δ.ι) : I _ (p.2.1.val.1.foldl (f _) (s _)) ∧ p.2.1.val.2 ∈ l _ :=
    ⟨inv _ _ ((List.prefix_append ..).trans p.2.2), p.2.2.subset (by simp)⟩
  have state := hI.weaken.leafCount_le fun p : Δ.ι => (holds p).1
  have member := small.weaken.leafCount_le fun p : Δ.ι => (holds p).2
  have inputs := (var_short (V := fun p : Δ.ι => V p.1) (T := fun _ => 0) (M := fun p : Δ.ι => M p.1) state).tail.mk
    (var_short member)
  have body := app (Γ := Δ) (f := fun p z => (f p.1 z.1 z.2, [z.1])) inputs (state.add member) ((hf.feed
    (f := fun i (z : σ i × α i) => f i z.1 z.2) Ctx.Le.refl.ext⁺ .var fun p => p.2.2 ▸ holds p.1).mk
      (Poly.var.fst.cons .nil))
  have fits {A} (h : Fit Γ A fun i => (l i).length) : Fit Γ A fun i => leafCount ((l i).scanl (f i) (s i)).dropLast :=
    .list hI h fun i => ⟨by simp, fun _ hx => List.of_mem_scanl (inv i) (List.mem_of_mem_dropLast hx)⟩
  have last {A} : Fit Γ A fun i => leafCount ((l i).foldl (f i) (s i)) :=
    .of_bd (hI.leafCount_le fun i => inv i _ List.prefix_rfl)
  exact (pass (S := fun i u => u.foldl (f i) (s i)) (O := fun i u => (u.scanl (f i) (s i)).dropLast)
    (fun i u _ => [u.foldl (f i) (s i)]) (fun _ _ _ => 0) hl (.small hs) (by simp)
    (fun _ _ _ _ => List.dropLast_scanl_concat ..)
    (body.congr fun _ => by simp) fit_idle (fits hl.fitM_length)).refit
      ((fits hl.fit_length).add last) ((fits hl.fitM_length).add last)

theorem foldl_small : Lng Γ V T M fun i => (l i).foldl (f i) (s i) :=
  (states hl small I hs hI inv hf).snd.refit_short (hI.leafCount_le fun i => inv i _ List.prefix_rfl)

end

end QL.Lng
