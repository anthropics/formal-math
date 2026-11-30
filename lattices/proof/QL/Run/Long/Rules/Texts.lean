/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Ask.Check
import QL.Run.Long.Rules.Cases
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
public import QL.Run.Long.Rules.Basic

/-! # Long data: the rules for texts without loops

Reading a long object takes time, which the text pays by `after N` or `charge N`. -/

public section

namespace QL

open Alg

variable {Γ Δ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {N N' : Γ.ι → ℕ}
  {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
  {α β γ σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] [∀ i, Enc (σ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t t' : ∀ i, Alg (S i) (β i)} {P : ∀ i, α i → Prop} {R : Γ.ι → Prop} {a : ∀ i, α i}

namespace Big

theorem same (h : Big Γ V M ans t) (e : ∀ i, Same (ans i) (t i) (t' i)) : Big Γ V M ans t' := by
  obtain ⟨K, hK, pays⟩ := h.pays
  exact h.refine (fun _ b => b) (.const 1) (fun i => (e i).refines) (fun i _ o => ⟨(e i).out.2 o, rfl⟩)
    (fun i _ => (e i).asked.2) ⟨K, hK, fun i => (e i).pays (pays i)⟩

theorem cost : Big Γ V M ans fun i => cost (N i) :=
  (long (T := N) (f := fun _ => ()) (.small .unit)).same fun _ _ _ _ _ _ _ _ => rfl

/-! ## The cost at the start -/

theorem after (h : Big Γ V M ans t) : Big Γ V M ans fun i => after (N i) (t i) :=
  cost.bindSmall .unit h.weaken

theorem after_mono (h : Big Γ V M ans fun i => .after (N i) (t i)) (hN : Fit Γ (fun i => N' i) N) :
    Big Γ V M ans fun i => .after (N' i) (t i) := by
  obtain ⟨K, hK, pays⟩ := h.pays
  obtain ⟨L, hL, le⟩ := hN.exists_nat
  have credit i : (t i).Credit (ans i) (K i * (N i + 2)) (K i * (L i + 2)) leafCount :=
    (pays i).of_after.mono le_rfl (Nat.le_mul_of_pos_right _ (by omega))
  have enough i : K i * (N i + 2) ≤ K i * (L i + 2) * (N' i + 2) := by
    have cost := le i
    rw [mul_assoc]
    gcongr
    nlinarith
  exact h.refine (fun _ b => b) (((PBd.const 1).add hL).add (.const 1)) (fun i => .after (le i) .refl)
    (fun _ _ o => ⟨out_after.2 (out_after.1 o), rfl⟩) (fun _ _ o => asked_after.2 (asked_after.1 o))
    ⟨_, hK.mul (hL.add (.const 2)), fun i => (credit i).after (enough i)⟩

theorem of_after (h : Big Γ V M ans fun i => .after (N i) (t i)) (hN : PBd Γ N) : Big Γ V M ans t := by
  obtain ⟨K, hK, pays⟩ := h.pays
  exact h.refine (fun _ b => b) (((PBd.const 1).add hN).add (.const 1)) (fun _ => .after_left .refl)
    (fun _ _ o => ⟨out_after.2 o, rfl⟩) (fun _ _ => asked_after.2)
    ⟨_, (hK.mul (hN.add (.const 2))).max hK, fun i => (pays i).of_after.pays⟩

theorem twice (h : Big Γ V M ans fun i => .after (N i) (.after (N i) (t i))) :
    Big Γ V M ans fun i => .after (N i) (t i) :=
  (h.same fun _ => .after_after).after_mono (Fit.refl.add .refl).succ

/-! ## One text after another -/

section
variable {k : ∀ i, β i → Alg (S i) (γ i)} {f : ∀ i, β i → γ i}

/-- The output of `t` has been paid for: it may be read once more. -/
theorem bindRead (h : Big Γ V M ans t)
    (hk : Big (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => .after (leafCount p.2.1.val) (k p.1 p.2.1.val)) :
    Big Γ V M ans fun i => (t i).bind (k i) := by
  obtain ⟨K, hK, pays⟩ := h.pays
  obtain ⟨_, hL, pays'⟩ := hk.pays
  obtain ⟨L, hL, le⟩ := hL.of_hid
  have second i b (o : (t i).Out (ans i) b) : (Alg.after (leafCount b) (k i b)).Pays (ans i) (L i) leafCount :=
    (pays' ⟨i, ⟨b⟩, o⟩).mono (le ..)
  exact (h.bind (k := fun i b => .after (leafCount b) (k i b)) hk).refine (fun _ b => b) (hK.add (.const 1))
    (fun i => (pays i).refines_bind) (fun _ _ ⟨b, o, o'⟩ => ⟨⟨b, o, out_after.2 o'⟩, rfl⟩)
    (fun _ _ => .imp_right fun ⟨b, o, o'⟩ => ⟨b, o, asked_after.2 o'⟩)
    ⟨_, (hL.add (.const 1)).mul ((PBd.const 2).add hK), fun i => (pays i).bind_after (second i)⟩

/-- A function of the output that takes linear time is free. -/
theorem map (h : Big Γ V M ans t)
    (hf : Lng (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => leafCount p.2.1.val)
      (fun p => M p.1)
      fun p => f p.1 p.2.1.val) : Big Γ V M ans fun i => (t i).bind fun b => .pure (f i b) :=
  h.bindRead (k := fun i b => .pure (f i b)) (long hf)

end

/-! ## Objects that are computed before the text -/

variable {f : ∀ i, α i → Alg (S i) (β i)}

theorem feedHid (hf : Big (Γ.hid α P) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1.val) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {x : ∀ j, α (φ j)}
    (h : ∀ j, P (φ j) (x j)) :
    Big Δ (fun j => enc (x j) :: V (φ j)) (fun j => M (φ j)) (fun j => ans (φ j)) fun j => f (φ j) (x j) :=
  hf.le (hφ.hide x h)

/-- A long object is computed and stored. -/
theorem share (ha : Lng Γ V N M a) (h : Big Γ (fun i => enc (a i) :: V i) M ans t) :
    Big Γ V M ans fun i => .after (N i) (t i) :=
  have both := (long ha).bind (k := fun i _ => t i) (h.weaken.congrV fun p => by rw [out_charge.1 p.2.2])
  both.same fun _ => .charge_bind

local_rules Big

/-- A short object is computed from long ones and handed to the small machine. -/
theorem load (ha : Lng Γ V N M a) (small : PBd Γ fun i => leafCount (a i))
    (hf : Big (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1) :
    Big Γ V M ans fun i => .after (N i) (f i (a i)) := by
  have short : Small Γ α fun i => (Alg.charge (N i) (a i)).Out (ans i) :=
    .of_le small fun _ _ o => out_charge.1 o ▸ le_rfl
  have both := (long (ha.refit (.of_bd small) (.of_bd small))).bindSmall short
    (hf.feed Ctx.Le.refl.ext .var fun p => out_charge.1 p.2.2)
  exact both.same fun _ => .charge_bind

/-- The newest long object is short. -/
theorem loadVar (small : PBd Γ fun i => leafCount (a i))
    (hf : Big (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1) :
    Big Γ (fun i => enc (a i) :: V i) M ans fun i => f i (a i) :=
  (load (N := fun _ => 0) (.var (.of_bd small) (.of_bd small)) small hf.tail).of_after (.const 0)

theorem unhide (small : Small Γ α P) (hf : Big (Γ.ext α P) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1) :
    Big (Γ.hid α P) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1.val := by
  obtain ⟨_, hm, le⟩ := small
  exact loadVar (Γ := Γ.hid α P) (f := fun p => f p.1) (hm.weaken.of_le fun p => le _ _ p.2.2)
    (hf.feed Ctx.Le.refl.ext⁺ .var fun p => p.2.2 ▸ p.1.2.2)

/-- Both objects are short. -/
theorem unhide₂ {Q : ∀ i, α i × σ i → Prop} {f : ∀ i, α i → σ i → Alg (S i) (β i)}
    (small : Small Γ (fun i => α i × σ i) Q)
    (hf : Big (Γ.ext (fun i => α i × σ i) Q) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2) :
    Big (Γ.hid (fun i => α i × σ i) Q) (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => f p.1 p.2.1.val.1 p.2.1.val.2 := by
  have short {δ : (Γ.hid _ Q).ι → Type} [∀ p, Enc (δ p)] {y : ∀ p, δ p} {W : _ → List BinaryTree}
      (le : ∀ p, leafCount (y p) ≤ leafCount p.2.1.val) :
      Lng (Γ.hid _ Q) (fun p => enc (y p) :: W p) (fun _ => 0) (fun p => M p.1) y :=
    .var ((FitAll.of_small (M := fun _ => (0 : ℕ)) small).var.of_le le) ((FitAll.of_small small).var.of_le le)
  have pair : Lng (Γ.hid _ Q) (fun p => enc p.2.1.val.1 :: enc p.2.1.val.2 :: V p.1) (fun _ => 0) (fun p => M p.1)
      fun p => p.2.1.val := (short fun _ => Nat.le_add_right ..).mk (short fun _ => Nat.le_add_left ..).tail
  exact (share pair ((unhide (f := fun i z => f i z.1 z.2) small hf).vars [0] 3)).of_after (.const 0)

/-! ## Cases on long objects -/

theorem iteLong [∀ i, Decidable (R i)] (h : Lng Γ V N M R)
    (ht : Big (Γ.sub R) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1) fun p => t p.1)
    (ht' : Big (Γ.sub fun i => ¬R i) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1) fun p => t' p.1) :
    Big Γ V M ans fun i => .after (N i) (if R i then t i else t' i) :=
  load (f := fun i _ => if R i then t i else t' i) h .leafCount_prop
    (ite (Poly.var.congr fun p => p.2.2) (ht.feedSub Ctx.Le.refl.ext⁺ fun p => p.2)
      (ht'.feedSub Ctx.Le.refl.ext⁺ fun p => p.2))

theorem prodSplitLong {x : ∀ i, α i × γ i} (h : Lng Γ V N M x)
    (ht : Big Γ (fun i => enc (x i).1 :: enc (x i).2 :: V i) M ans t) : Big Γ V M ans fun i => .after (N i) (t i) :=
  (share h.snd (share h.fst.tail ht)).twice

theorem optionSplitLong {x : ∀ i, Option (α i)} {F : ∀ i, Option (α i) → Alg (S i) (β i)} (h : Lng Γ V N M x)
    (hn : Big (Γ.sub fun i => x i = .none) (fun p => V p.1) (fun p => M p.1) (fun p => ans p.1) fun p => F p.1 .none)
    (hf : Big (Γ.hid α fun i a => x i = .some a) (fun p => enc p.2.1.val :: V p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => F p.1 (.some p.2.1.val)) :
    Big Γ V M ans fun i => .after (N i) (F i (x i)) := by
  have test : Lng Γ V N M fun i => x i = .none := h.toVal.val_hd.val_eq_nil.congr fun i => by cases x i <;> simp
  let content (p : (Γ.sub fun i => ¬x i = .none).ι) : α p.1 := (x p.1).get (Option.isSome_iff_ne_none.2 p.2)
  have full (p : (Γ.sub fun i => ¬x i = .none).ι) : x p.1 = .some (content p) := (Option.some_get _).symm
  have read := h.toVal.val_tl.weakenSub.of_enc (b := content) fun p => by rw [full p]; rfl
  have present := share read (feedHid (f := fun i a => F i (.some a)) hf Ctx.Le.refl.sub full)
  refine ((iteLong (t := fun i => .after (N i) (F i (x i))) test (after (hn.congr fun p => ?_))
    (present.congr fun p => ?_)).congr fun _ => by rw [ite_self]).twice
  · rw [p.2]
  · rw [← full p]

end Big

end QL
