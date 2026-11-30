/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Paced.Calls
public import QL.Text.Alg.Memory.Array.Shared
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Cases
import QL.Run.Long.Rules.Texts

/-! # Arrays inside subroutines

`Stored` is `Paced` for texts whose parts keep data in arrays. -/

public section

open scoped ENNReal

namespace QL

open Alg Keeper

/-- One program carries out `u i` on the long objects `V i` in time `(T i + 1) · poly`, with memory `(M i + 1) · poly`
on stacks and `R i` short cells of the shared memory. -/
@[expose] def Stored (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) (R : Γ.ι → ℕ)
    {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (ans : ∀ i, AllowedAnswers (S i)) (u : ∀ i, Alg (S i) (β i)) : Prop :=
  ∃ w t, PBd Γ w ∧ Paced Γ V T M (fun i => (ans i).add cellAns) t ∧ ∀ i, ActsAs (ans i) (w i) (R i) (t i) (u i)

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {T T' R R' w : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
  {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  [∀ i, Enc (γ i)] {ans : ∀ i, AllowedAnswers (S i)} {u u' : ∀ i, Alg (S i) (β i)}
  {P : ∀ i, α i → Prop} {a : ∀ i, α i}

omit [∀ i, SigBig (S i)] in
theorem Feas.claim {pace : Pace} {p : Γ.ι → Prop} :
    Feas Γ (fun i => (ans i).add cellAns) fun i => .claim (p i) := .ask (by poly) .unit

namespace Stored

/-- A text on the memory that is worth no more than `u`. -/
theorem intro {t : ∀ i, Alg (S i ⊞ cellSig) (β i)} (hw : PBd Γ w)
    (paced : Paced Γ V T M (fun i => (ans i).add cellAns) t) (le : ∀ i, Cheaper (ans i) (w i) (R i) (t i) (u i))
    (narrow : ∀ i, (t i).Asks ((ans i).add cellAns) (Sum.elim ⊤ (Narrow (w i))))
    (onto : ∀ i, (u i).Sure (ans i) ((t i).Out ((ans i).add cellAns))) {n : Γ.ι → ℕ}
    (rounds : ∀ i, (u i).events (.on (ans i)) ≤ n i) (hn : Fit Γ (fun i => T i) n) : Stored Γ V T M R ans u :=
  have claimed := paced.bind (k := fun i a => (claim ((u i).Out (ans i) a)).bind fun _ => .pure a)
    (.bindFeas .claim (fun _ => .ask ⟨rfl, fun _ => rfl⟩) (.long paced.var.weaken))
  ⟨w, _, hw, (Paced.big .cost (fun _ => by simp [events]) hn.succ).bindSmall .unit
    claimed.weaken, fun i => (le i).sealed (narrow i) (onto i) (rounds i)⟩

/-- A text without arrays. -/
theorem paced (h : Paced Γ V T M ans u) : Stored Γ V T M R ans u := ⟨_, _, .const 0, h.inl, fun _ => .inl⟩

@[inherit_doc Paced.mimic]
theorem mimic {m : Γ.ι → ℕ} (h : Stored Γ V T M R ans u) (e : ∀ i, Mimics (ans i) (u i) (u' i))
    (rounds : ∀ i, (u' i).events (.on (ans i)) ≤ m i) (hm : Fit Γ (fun i => T i) m) : Stored Γ V T M R ans u' :=
  have ⟨_, _, hw, paced, acts⟩ := h
  intro hw paced (fun i ω k E f s μ hE => ((acts i).le ω k E f s μ hE).trans_eq (e i ω k E f μ hE))
    (fun i => (acts i).narrow) (fun i => (e i).symm.sure (acts i).onto) rounds hm

@[inherit_doc Paced.events]
theorem events (h : Stored Γ V T M R ans u) : ∃ n, Fit Γ (fun i => T i) n ∧ ∀ i, (u i).events (.on (ans i)) ≤ n i :=
  have ⟨_, _, _, paced, acts⟩ := h
  paced.events.imp fun _ h => ⟨h.1, fun i => ((acts i).slow 0).trans (h.2 i)⟩

@[inherit_doc Paced.mimic_le]
theorem mimic_le (h : Stored Γ V T M R ans u) (e : ∀ i, Mimics (ans i) (u i) (u' i))
    (fewer : ∀ i, (u' i).events (.on (ans i)) ≤ (u i).events (.on (ans i))) : Stored Γ V T M R ans u' :=
  have ⟨_, time, rounds⟩ := h.events
  h.mimic e (fun i => (fewer i).trans (rounds i)) time

theorem mono (h : Stored Γ V T M R ans u) (hT : Fit Γ (fun i => T' i) T) (hM : FitM Γ M' M) (hR : ∀ i, R i ≤ R' i) :
    Stored Γ V T' M' R' ans u :=
  have ⟨w, t, hw, paced, acts⟩ := h
  ⟨w, t, hw, paced.mono hT hM, fun i => (acts i).mono le_rfl (hR i)⟩

end Stored

local_rules [le, cond] Stored

namespace Stored

/-- One family of texts and one bound serve for all values of a small object. -/
theorem of_ext {β : ∀ i, α i → Type} [∀ i y, Enc (β i y)] {f : ∀ i y, Alg (S i) (β i y)}
    {V : (Γ.ext α P).ι → List BinaryTree} {T : (Γ.ext α P).ι → ℕ} {M : (Γ.ext α P).ι → ℕ∞}
    (h : Stored (Γ.ext α P) V T M (fun p => R p.1) (fun p => ans p.1) fun p => f p.1 p.2.1) (small : Small Γ α P) :
    ∃ (w : Γ.ι → ℕ) (k : ∀ i y, Alg (S i ⊞ cellSig) (β i y)), PBd Γ w ∧
      Paced (Γ.ext α P) V T M (fun p => (ans p.1).add cellAns) (fun p => k p.1 p.2.1) ∧
      ∀ i y, P i y → ActsAs (ans i) (w i) (R i) (k i y) (f i y) := by
  obtain ⟨_, t, hw, paced, acts⟩ := h
  obtain ⟨w, hw, le⟩ := hw.of_ext small
  obtain ⟨k, rfl⟩ := Ctx.exists_curry (fun i y => (f i y).inl) t
  exact ⟨w, k, hw, paced, fun i y h => (acts ⟨i, y, h⟩).mono (le ..) le_rfl⟩

variable {k : ∀ i, β i → Alg (S i) (γ i)}

/-- The output of `u` is a long object. -/
theorem bind (h : Stored Γ V T M R ans u)
    (hk : Stored (Γ.hid β fun i => (u i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
      (fun p => M p.1) (fun p => R p.1) (fun p => ans p.1) fun p => k p.1 p.2.1.val) :
    Stored Γ V T M R ans fun i => (u i).bind (k i) := by
  obtain ⟨w, t, hw, paced, acts⟩ := h
  obtain ⟨w', k', hw', paced', acts'⟩ :=
    of_ext (α := fun i => Hid (β i)) (β := fun i _ => γ i) (f := fun i y => k i y.val) hk .hid
  exact ⟨_, _, hw.max hw', paced.bind (k := fun i y => k' i ⟨y⟩)
    (paced'.le (Ctx.Le.refl.ext.hide _ fun p => (acts _).sure _ p.2.2)), fun i =>
      ((acts i).mono (le_max_left ..) le_rfl).bind fun y o => (acts' i ⟨y⟩ o).mono (le_max_right ..) le_rfl⟩

/-- A short object is computed from long ones and handed to the small machine. -/
theorem given (ha : Lng Γ V T M a) (short : PBd Γ fun i => leafCount (a i))
    (h : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) → Stored (Γ.ext α fun i x => x = a i) (fun p => V p.1)
      (fun p => T p.1) (fun p => M p.1) (fun p => R p.1) (fun p => ans p.1) fun p => u p.1) : Stored Γ V T M R ans u :=
  have ⟨w, k, hw, paced, acts⟩ := of_ext (β := fun i _ => β i) (f := fun i _ => u i)
    (h (Poly.var.congr fun p => p.2.2)) (.of_le short fun _ _ e => e ▸ le_rfl)
  ⟨w, _, hw, .load (f := k) ha short paced, fun i => acts i _ rfl⟩

end Stored

end QL
