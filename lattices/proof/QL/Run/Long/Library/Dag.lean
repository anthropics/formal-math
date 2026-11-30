/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Rules.Shared
import QL.Run.Long.Library.Lists.Tables
public import QLStatement.Base.Model.Complexity
public import QL.Run.Long.Library.Beads.Sort
import QL.Run.Long.Library.Rulers
import QL.Comb.List.Basic

/-! # Lists of short lists are treated in a batch; entries of a table for the operands of gates -/

namespace QL

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {G α β γ : Γ.ι → Type} [∀ i, Enc (G i)]
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]

namespace Lng

/-- The members of the lists, and a mark after each list. -/
private abbrev marked {δ : Type} (L : List (List δ)) : List (Option δ) := L.flatMap fun g => g.map .some ++ [.none]

/-- What a member or a mark contributes to the word of the list of lists. -/
private def piece {δ : Type} [Enc δ] (o : Option δ) : List Bool :=
  o.elim [false, true] fun x => true :: (enc x).prefixCode

private theorem pieces_marked {δ : Type} [Enc δ] (L : List (List δ)) :
    (true :: (marked L).flatMap piece).dropLast ++ [false] = (enc L).prefixCode := by
  have one (u : List δ) : (u.map .some).flatMap piece ++ [false] = (enc u).prefixCode := by
    induction u with
    | nil => rfl
    | cons x u ih => simp [piece, BinaryTree.prefixCode, ← ih]
  induction L with
  | nil => rfl
  | cons u L ih =>
    have first :
        true :: (marked (u :: L)).flatMap piece = (true :: (enc u).prefixCode) ++ true :: (marked L).flatMap piece := by
      simp [← one, piece]
    rw [first, List.dropLast_append_cons, List.append_assoc, ih]
    simp [BinaryTree.prefixCode]

/-- A place that is marked is filled with the next member. -/
private def place {δ : Type} (c : Option Bool) (a : Option δ) : Option (Option δ × Bool × Bool) :=
  c.map fun c => (bif c then a else .none, true, c)

private theorem walk_place {δ : Type} (t : List (Option δ)) :
    walkBoth place (t.map Option.isSome) (t.filterMap id) = t := by
  induction t with
  | nil => simp [walkBoth, place]
  | cons o t ih => rw [walkBoth]; cases o <;> simpa [place] using ih

end Lng

public section

/-- Two values for each member of a list. -/
theorem Beads.both {δ : Γ.ι → Type} {u : ∀ i, List (δ i)} {f : ∀ i, δ i → α i} {g : ∀ i, δ i → β i}
    (h : Beads Γ V T M fun i => (u i).map (f i)) (h' : Beads Γ V T M fun i => (u i).map (g i)) :
    Beads Γ V T M fun i => (u i).map fun x => (f i x, g i x) := (h.zip h').congr fun _ => List.zip_map'

/-- A function is applied to the members of short lists; it is computed on all of them at once. -/
theorem Beads.map_parts {u : ∀ i, List (γ i × List (α i))} {f : ∀ i, α i → β i} (h : Beads Γ V T M u)
    (hf : Beads Γ (fun i => enc (u i) :: V i) T M (fun i => (u i).flatMap Prod.snd) →
      Beads Γ (fun i => enc (u i) :: V i) T M fun i => ((u i).flatMap Prod.snd).map (f i)) :
    Beads Γ V T M fun i => (u i).map fun g => (g.1, g.2.map (f i)) := by
  refine h.once fun h => ?_
  generalize (fun i => enc (u i) :: V i) = V at h hf ⊢
  have values := hf (h.flatMap Poly.var.snd)
  have places := h.flatMap (f := fun _ g => g.2.map (fun _ => true) ++ [false]) (by poly)
  have placed : Beads Γ V T M fun i => Lng.marked ((u i).map fun g => g.2.map (f i)) := by
    refine (places.walkBoth values (step := fun _ => Lng.place) (by rintro i (_ | c) a _ _ _ ⟨⟩; simp)
      (by poly [Lng.place])).congr fun i => (congrArg₂ _ ?_ ?_).trans (Lng.walk_place _)
    all_goals induction u i <;> simp_all [Function.comp_def]
  have word := (placed.flatMap (f := fun _ => Lng.piece) (by poly [Lng.piece])).cons (.const true)
  obtain ⟨k, hk, short⟩ := h.small
  have parts : Beads Γ V T M fun i => (u i).map fun g => g.2.map (f i) :=
    { lng := .of_prefixCode (word.lng.dropLast.append (.const [false])) fun _ => Lng.pieces_marked _
      small := (values.small.list hk).mono fun i => List.forall_mem_map.2 fun g hg =>
        ⟨(List.length_map _).trans_le ((length_lt_leafCount g.2).le.trans ((Nat.le_add_left ..).trans (short i g hg))),
          List.forall_mem_map.2 fun x hx => List.mem_map_of_mem (List.mem_flatMap.2 ⟨g, hg, hx⟩)⟩
      lg := h.lg.log2_mono fun _ => (List.length_map _).le }
  exact (h.map (f := fun _ => Prod.fst) Poly.var.fst).both parts

namespace Lng

variable {tb : ∀ i, List (α i)} {d : ∀ i, α i} {key : ∀ i, β i → ℕ} {f : ∀ i, β i → α i → γ i} {P : ∀ i, α i → Prop}
  {Q : ∀ i, β i → Prop} (ht : Lng Γ V T M tb) (lg : PBd Γ fun i => (tb i).length.log2) (hd : Poly Γ d)
  (small : Small Γ α P) (small' : Small Γ β Q) (pt : ∀ i, ∀ a ∈ tb i, P i a) (pd : ∀ i, P i (d i))
  (hk : Poly (Γ.ext β Q) fun p => key p.1 p.2.1)
  (hf : Poly (Γ.ext (fun i => β i × α i) fun i p => Q i p.1 ∧ P i p.2) fun p => f p.1 p.2.1.1 p.2.1.2)
include ht lg hd small small' pt pd hk hf

/-- Each member of a list is combined with an entry of a table. -/
private theorem map_getD {l : ∀ i, List (β i)} (hl : Beads Γ V T M l) (pl : ∀ i, ∀ b ∈ l i, Q i b) :
    Beads Γ V T M fun i => (l i).map fun b => f i b ((tb i).getD (key i b) (d i)) := by
  refine Beads.once { hl with small := small'.mono pl } fun members => ?_
  have table : Beads Γ (fun i => enc (l i) :: V i) T M tb := ⟨ht.tail, small.mono pt, lg⟩
  have entries := table.getDs (members.map (hk.extMono pl)) hd
  have good i (p : β i × α i) (h : p ∈ (l i).zip (((l i).map (key i)).map fun j => (tb i).getD j (d i))) :
      Q i p.1 ∧ P i p.2 := by
    obtain ⟨j, -, e⟩ := List.mem_map.1 (List.of_mem_zip h).2
    exact ⟨pl i _ (List.of_mem_zip h).1, e ▸ List.getD_of_forall (pt i) (pd i) j⟩
  refine ((members.zip entries).map (f := fun i p => f i p.1 p.2) (hf.extMono₂ good)).congr fun i => ?_
  rw [List.map_map, ← List.map_id (l i), List.map_map, List.zip_map', List.map_map, List.map_map]
  rfl

/-- The same for the operands of a list of gates. -/
theorem map_getD_operands {l : ∀ i, List (G i × List (β i))} (hl : Lng Γ V T M l)
    (lg' : PBd Γ fun i => (l i).length.log2) (gates : Small Γ (fun i => G i × List (β i)) fun i g => g ∈ l i)
    (pl : ∀ i, ∀ g ∈ l i, ∀ b ∈ g.2, Q i b) :
    Lng Γ V T M fun i => (l i).map fun g => (g.1, g.2.map fun b => f i b ((tb i).getD (key i b) (d i))) := by
  refine (Beads.map_parts (f := fun i b => f i b ((tb i).getD (key i b) (d i))) ⟨hl, gates, lg'⟩ fun operands =>
    map_getD ht.tail lg hd small small' pt pd hk hf operands fun i b hb => ?_).lng
  obtain ⟨g, hg, hb⟩ := List.mem_flatMap.1 hb
  exact pl i g hg b hb

end Lng

end

end QL
