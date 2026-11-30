/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Library.Beads.Basic
import QL.Run.Long.Library.Lists.Tables

/-! # Short results from long lists of short objects -/

public section

namespace QL

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {α σ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (σ i)]
  {s : ∀ i, σ i} {l : ∀ i, List (α i)}

namespace Beads

variable (h : Beads Γ V T M l)
include h

theorem length : Bead Γ V T M fun i => (l i).length := ⟨h.lng.length h.lg, h.lg.leafCount_of_log2 fun _ => le_rfl⟩

/-- A fold whose states satisfy `I`. -/
theorem foldl {f : ∀ i, σ i → α i → σ i} (I : ∀ i, σ i → Prop) (hs : Poly Γ s) (hI : Small Γ σ I)
    (inv : ∀ i u, u <+: l i → I i (u.foldl (f i) (s i)))
    (hf : Poly (Γ.ext (fun i => σ i × α i) fun i p => I i p.1 ∧ p.2 ∈ l i) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Bead Γ V T M fun i => (l i).foldl (f i) (s i) :=
  .of_small (h.lng.foldl_small h.small I hs hI inv hf) hI fun i => inv i _ List.prefix_rfl

section
variable {q : ∀ i, α i → Bool} (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1)
include hq

theorem all : Bead Γ V T M fun i => (l i).all (q i) := .of_bool (h.lng.all_small h.small hq)
theorem countP : Bead Γ V T M fun i => (l i).countP (q i) :=
  (h.filter hq).length.congr fun _ => List.countP_eq_length_filter.symm
theorem any : Bead Γ V T M fun i => (l i).any (q i) :=
  ((h.countP hq).app (f := fun _ c => decide (0 < c)) ((Poly.const 0).nat_lt .var).decide).congr fun _ => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, List.countP_pos_iff, List.any_eq_true]

end

private theorem argAux {r : ∀ i, α i → α i → Prop} [∀ i, DecidableRel (r i)]
    (hr : Poly (Γ.ext (fun i => α i × α i) fun i p => p.1 ∈ l i ∧ p.2 ∈ l i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Bead Γ V T M fun i => (l i).foldl (List.argAux (r i)) .none := by
  refine h.foldl (fun i o => ∀ x ∈ o, x ∈ l i) .none h.small.option (fun i u hu => ?_)
    (.optionCases (.fst .var) (.some (.snd Poly.var.weakenSub)) (.ite' (.feed₂ (f := r) hr Ctx.Le.refl.ext⁺
      (.snd Poly.var.weaken) .var fun p => ⟨p.1.2.2.2, p.1.2.2.1 _ p.2.2⟩) (.some (.snd Poly.var.weaken)) (.some .var)))
  refine u.foldlRecOn (motive := fun o : Option (α i) => ∀ x ∈ o, x ∈ l i) _ nofun fun o best y hy => ?_
  have new : y ∈ l i := hu.subset hy
  cases o <;> grind [List.argAux]

variable {κ : Γ.ι → Type} [∀ i, Preorder (κ i)] [∀ i, DecidableLT (κ i)] {f : ∀ i, α i → κ i}

theorem argmin
    (hf : Poly (Γ.ext (fun i => α i × α i) fun i p => p.1 ∈ l i ∧ p.2 ∈ l i) fun p => f p.1 p.2.1.1 < f p.1 p.2.1.2) :
    Bead Γ V T M fun i => (l i).argmin (f i) := h.argAux (r := fun i x y => f i x < f i y) hf

theorem argmax
    (hf : Poly (Γ.ext (fun i => α i × α i) fun i p => p.1 ∈ l i ∧ p.2 ∈ l i) fun p => f p.1 p.2.1.2 < f p.1 p.2.1.1) :
    Bead Γ V T M fun i => (l i).argmax (f i) := h.argAux (r := fun i x y => f i y < f i x) hf

end Beads

end QL
