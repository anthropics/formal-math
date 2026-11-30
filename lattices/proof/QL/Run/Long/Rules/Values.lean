/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Rules.Det
import QL.Run.Long.Rules.Trees
public import QL.Run.Long.Rules.Basic

/-! # Long data: values -/

public section

namespace QL

open QL.BinaryTree Alg

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {T T' : Γ.ι → ℕ} {α β : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] {R : Γ.ι → Prop} {a a' : ∀ i, α i} {b : ∀ i, β i} {l : ∀ i, List (α i)}

theorem PBd.leafCount_bool {c : Γ.ι → Bool} : PBd Γ fun i => leafCount (c i) :=
  (Small.bool (P := fun _ _ => True)).leafCount_le fun _ => trivial

theorem PBd.leafCount_prop : PBd Γ fun i => leafCount (R i) := by
  classical
  simp only [leafCount, enc_prop]
  exact PBd.leafCount_bool

namespace Lng

theorem congr (h : Lng Γ V T M a) (e : ∀ i, a i = a' i) : Lng Γ V T M a' := funext e ▸ h

private theorem events_charge {δ : Type} (n : ℕ) (x : δ) :
    (charge (S := noInterface) n x).events (.on ⊤) ≤ (n + 1 : ℕ) := by
  simp [events, wp_charge]

theorem of_enc (h : Lng Γ V T M a) (e : ∀ i, enc (a i) = enc (b i)) : Lng Γ V T M b := by
  obtain ⟨K, hK, pays⟩ := h.big.pays
  refine h.big.refine (fun i _ => a i) (.const 1) (fun _ => .of_le fun _ _ _ _ _ _ _ => ?_)
    (fun i _ o => ⟨out_charge.2 rfl, out_charge.1 o ▸ e i⟩) (fun _ => nofun) ⟨K, hK, fun i ω m E x y f μ hE => ?_⟩
  · simp only [wp_charge_apply, le_refl]
  · simpa only [wp_charge_apply, leafCount, e] using pays i ω m E x y (fun _ => f (b i)) μ hE

theorem mono (h : Lng Γ V T M a) (hT : Fit Γ (fun i => T' i) T) (hM : FitM Γ M' M) : Lng Γ V T' M' a :=
  of_sure (h.big.mono hM) (fun _ _ => out_charge.1) (fun _ => rfl) (fun i => T i + 1)
    (fun _ => events_charge ..) hT.succ

theorem monoT (h : Lng Γ V T M a) (hT : Fit Γ (fun i => T' i) T) : Lng Γ V T' M a := h.mono hT .refl

theorem mono_le (h : Lng Γ V T M a) (e : ∀ i, T i ≤ T' i) : Lng Γ V T' M a :=
  h.monoT (.of_nat_le fun i => (e i).trans (Nat.le_succ _))

local_rules [le] Lng

/-! ## Reading and sharing -/

theorem const {δ : Type} [Enc δ] (x : δ) : Lng Γ V T M fun _ => x := small (.const x)

theorem nil : Lng Γ V T M fun i => ([] : List (α i)) := small .nil

/-- The newest long object. -/
theorem var (hT : Fit Γ (fun i => T i) fun i => leafCount (a i)) (hM : Fit Γ M fun i => leafCount (a i)) :
    Lng Γ (fun i => enc (a i) :: V i) T M a := (head hT hM).of_enc fun _ => rfl

/-- The newest long object is not longer than an object that can be computed. -/
theorem var_of_le {V' : Γ.ι → List BinaryTree} (h : Lng Γ V' T M b) (le : ∀ i, leafCount (a i) ≤ leafCount (b i)) :
    Lng Γ (fun i => enc (a i) :: V i) T M a := var (h.size.of_le le) (h.sizeM.of_le le)

/-- The newest long object is short. -/
theorem var_short (short : PBd Γ fun i => leafCount (a i)) : Lng Γ (fun i => enc (a i) :: V i) T M a :=
  var (.of_bd short) (.of_bd short)

/-- A short object is handed to the small machine. -/
theorem given (ha : Lng Γ V T M a) (small : PBd Γ fun i => leafCount (a i))
    (h : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
      Lng (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) fun p => b p.1) :
    Lng Γ V T M b :=
  have both := ha.big.bindSmall (k := fun i _ => charge (T i) (b i)) ⟨_, small, fun _ _ o => out_charge.1 o ▸ le_rfl⟩
    ((h (Poly.var.congr fun p => p.2.2)).le (Ctx.Le.refl.ext.cut .var fun p => out_charge.1 p.2.2))
  of_sure both (fun _ _ ⟨_, _, second⟩ => out_charge.1 second) (fun _ => rfl) (fun i => T i + 1 + (T i + 1))
    (fun _ => by simp [events, wp_charge]) (Fit.refl.succ.add Fit.refl.succ)

/-- A polynomial-time function of a short object. -/
theorem app {f : ∀ i, α i → β i} (ha : Lng Γ V T M a) (small : PBd Γ fun i => leafCount (a i))
    (hf : Poly (Γ.ext α fun i x => x = a i) fun p => f p.1 p.2.1) : Lng Γ V T M fun i => f i (a i) :=
  ha.given small fun _ => .small (hf.congr fun p => congrArg (f p.1) p.2.2)

/-! ## Values -/

theorem toVal (h : Lng Γ V T M a) : Lng Γ V T M fun i => enc (a i) := h.of_enc fun _ => rfl

theorem mk (ha : Lng Γ V T M a) (hb : Lng Γ V T M b) : Lng Γ V T M fun i => (a i, b i) :=
  (ha.toVal.val_cons hb.toVal).of_enc fun _ => rfl

theorem fst {p : ∀ i, α i × β i} (h : Lng Γ V T M p) : Lng Γ V T M fun i => (p i).1 :=
  h.toVal.val_hd.of_enc fun _ => rfl

theorem snd {p : ∀ i, α i × β i} (h : Lng Γ V T M p) : Lng Γ V T M fun i => (p i).2 :=
  h.toVal.val_tl.of_enc fun _ => rfl

theorem inl (h : Lng Γ V T M a) : Lng Γ V T M fun i => (.inl (a i) : α i ⊕ β i) :=
  ((const false).mk h).of_enc fun _ => rfl

theorem inr (h : Lng Γ V T M b) : Lng Γ V T M fun i => (.inr (b i) : α i ⊕ β i) :=
  ((const true).mk h).of_enc fun _ => rfl

theorem some (h : Lng Γ V T M a) : Lng Γ V T M fun i => Option.some (a i) := ((const true).mk h).of_enc fun _ => rfl

theorem cons (h : Lng Γ V T M a) (hl : Lng Γ V T M l) : Lng Γ V T M fun i => a i :: l i := (h.mk hl).of_enc fun _ => rfl

theorem list_tail (h : Lng Γ V T M l) : Lng Γ V T M fun i => (l i).tail :=
  h.toVal.val_tl.of_enc fun i => by cases l i <;> rfl

theorem eq_nil (h : Lng Γ V T M l) : Lng Γ V T M fun i => l i = [] :=
  h.toVal.val_eq_nil.congr fun i => by cases l i <;> simp

protected theorem eq_true {c : Γ.ι → Bool} (h : Lng Γ V T M c) : Lng Γ V T M fun i => c i = true :=
  h.of_enc fun i => by rw [enc_prop]; simp

protected theorem decide [∀ i, Decidable (R i)] (h : Lng Γ V T M R) : Lng Γ V T M fun i => decide (R i) :=
  h.of_enc fun _ => enc_prop _

end Lng

end QL
