/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.GuardSound
public import Crypto.Comp.Loop
public import Crypto.Lang.Sound.Slots
import Crypto.Asm.Lift
import Crypto.Asm.While

/-! # The code of loops is correct -/

namespace Crypto.Lang

open Asm
open Prog (Store awt)

variable {S : Set Cell} {C D : Store} {E : Env} {nd na d t n T : ℕ} {N : ℕ × ℕ} {V : Store → Prop}

theorem exec_leave {x : Test} (h : x = .zero d ∨ ∃ b, x = .eq (.reg t) b ∧ b.eval D.aregs ≤ T) (hd : nd ≤ d)
    (ht : na ≤ t) : ∃ D', Exec (leave x) (temps nd na) T D D' 0 ∧ x.Holds D' ∧ (leave x).cost T 0 ≤ 1 + awt T := by
  obtain rfl | ⟨b, rfl, hb⟩ := h
  · exact ⟨_, .atom hd le_rfl, by simp [Test.Holds], Nat.le_add_right ..⟩
  · have := awt_le_of_cheap (T := T) (.inl hb)
    have e : b.eval (Function.update D.aregs t (b.eval D.aregs)) = b.eval D.aregs := by
      cases b; exacts [by simp [Function.update_apply], rfl]
    exact ⟨_, .atom ht (Nat.add_le_add_left this 1), by simp [Test.Holds, e], le_rfl⟩

namespace Slots

variable {σ : Slots} (hσ : ∀ s ∈ σ.all, s.Valid S E.nd E.na T N C n V) (hS : temps E.nd E.na ⊆ S)
  (hV : ∀ D D', V D → Agree (temps E.nd E.na) D D' → V D')

include hσ hS hV

/-- The loop rule: `J i x D m` holds before round `i`, after `m` steps in the bodies. -/
public theorem runs_loopUntil {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {p M wd} {body : Code Ω Ξ} {g : Fin n → α → Comp Θ α}
    {J : ℕ → α → Store → ℕ → Prop} {x₀ : α} {G : Guard} {c : Fin n → α → Prop} {T' N' L : ℕ} (exit : (σ.exit E).isSome)
    (hM : .temps E.nd E.na ≤ M)
    (hJ : ∀ i x D m D', J i x D m → Agree (temps E.nd E.na) D D' → J i x D' m) (hJV : ∀ i x D m, J i x D m → V D)
    (start : J 0 x₀ C 0)
    (round : ∀ (i : Fin n) x D m, J i x D m → AllSlots (Slot.At C (Slot.during n i) D) E.nd E.na σ.all →
      body.Runs Θ p M wd D (g i x) fun x' D' m' => J (i + 1) x' D' (m + m') ∧
        Agree (S \ (temps E.nd E.na \ temps (σ.env E).nd (σ.env E).na)) D D')
    (decides : ∀ (i : Fin n) x D m, J i x D m → AllSlots (Slot.At C (Slot.during n i) D) E.nd E.na σ.all →
      G.Decides (σ.env E).nd (σ.env E).na T' N' D (c i x))
    (stop : ∀ (i : Fin n) x D m, J i x D m → c i x → J n x D m ∧ 2 + awt T ≤ L) :
    (σ.loopUntil E G body).Runs Θ p M wd C (forUntil c g x₀) fun x D m =>
      ∃ m', J n x D m' ∧ m ≤ σ.loopCost E T N n (G.around T' N' false false) + L + m' := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 exit
  obtain ⟨C₂, j, setup, at₀, test⟩ := exec_start hσ hS hx
  have hM' : ⟨temps E.nd E.na \ {(.addr, E.na + σ.all.length)}, 0⟩ ≤ M :=
    ⟨Set.sdiff_subset.trans hM.cells, zero_le⟩
  have inner : temps (σ.env E).nd (σ.env E).na ⊆ temps E.nd E.na \ {(.addr, E.na + σ.all.length)} :=
    Set.subset_union_right.trans block_subset
  -- The slots are at the positions `f`, and the end of the loop stands in its register.
  let At (f : Bool → ℕ) (i y D m) := J i y D m ∧ Agree (S \ {(.addr, E.na + σ.all.length)}) C₂ D ∧
    AllSlots (Slot.At C f D) E.nd E.na σ.all
  have move {f f' i y D m D'} (h : At f i y D m) (e : Agree (temps E.nd E.na \ {(.addr, E.na + σ.all.length)}) D D')
      (at' : AllSlots (Slot.At C f' D') E.nd E.na σ.all) : At f' i y D' m :=
    ⟨hJ _ _ _ _ _ h.1 (e.mono Set.sdiff_subset), h.2.1.trans (e.mono (Set.sdiff_subset_sdiff_left hS)), at'⟩
  -- The slots step down and the guard is tested.
  have enter (i : Fin n) {y D m} (h : At (Slot.between n i) i y D m) {β} {s : Comp Θ β} {P} {c₁ c₂ : Code Ω Ξ}
      (pos : c i y → ∀ D₁, ∀ k ≤ (σ.block E Slot.before).cost T N.2 + G.around T' N' false false + 1,
        At (Slot.during n i) i y D₁ m → c₁.Runs Θ p M wd D₁ s (after k P))
      (neg : ¬c i y → ∀ D₁, ∀ k ≤ (σ.block E Slot.before).cost T N.2 + G.around T' N' false false,
        At (Slot.during n i) i y D₁ m → c₂.Runs Θ p M wd D₁ s (after k P)) :
      ((σ.block E Slot.before).andThen (G.ite c₁ c₂)).Runs Θ p M wd D s P := by
    obtain ⟨D₀, down, at₁⟩ := exec_step hσ hS hV (fun s hs _ _ _ hd hd' ht ht' =>
      Slot.exec_before (hσ s hs) hd hd' ht ht' i.2) (hJV _ _ _ _ h.1) h.2.2
    have h₀ := move h down.agree at₁
    have kept {D₁} (e : Agree (temps (σ.env E).nd (σ.env E).na) D₀ D₁) : At (Slot.during n i) i y D₁ m :=
      move h₀ (e.mono inner) (at_congr hσ at₁ ((inner.trans Set.sdiff_subset).trans hS)
        (Set.disjoint_sdiff_right.mono_left (temps_mono le_rfl (Nat.le_succ _))) e)
    have := G.around_le_succ T' N'
    refine down.runs hM' fun m₀ hm₀ => (decides i y D₀ m h₀.1 at₁).ite_around ⟨inner.trans hM'.cells, zero_le⟩
      (s₁ := false) (s₂ := false) nofun nofun (fun hc D₁ m₁ hm₁ e => ?_) fun hc D₁ m₁ hm₁ e => ?_
    · exact (pos hc D₁ (m₀ + m₁) (by omega) (kept e)).mono fun _ _ _ h => by simpa only [after, Nat.add_assoc] using h
    · exact (neg hc D₁ (m₀ + m₁) (by omega) (kept e)).mono fun _ _ _ h => by simpa only [after, Nat.add_assoc] using h
  simp only [loopUntil, loopCost, hx, Option.getD_some]
  refine setup.runs hM fun m₀ hm₀ => (Code.runs_forUntil (I := fun i => At (Slot.between n i) i) (J := J n) (L := L)
    (R := (σ.block E Slot.before).cost T N.2 + G.around T' N' false false + (σ.block E Slot.after).cost T N.2 +
      x.2.size + 1) (fun i hi _ D _ h => (test D h.2.1).2 i hi h.2.2) (fun _ _ _ => And.left) ?leave ?round
    ⟨hJ _ _ _ _ _ start setup.agree, .refl _ _, at₀⟩).mono fun _ _ _ ⟨m', h, le⟩ => ⟨m', h, by omega⟩
  case leave =>
    refine fun i y D m h hc => enter i h (fun _ D₁ k hk h₁ => ?_) (absurd hc)
    obtain ⟨D₂, out, holds, le⟩ := exec_leave (test D₁ h₁.2.1).1 (Nat.le_add_right ..) (Nat.le_add_right ..)
    obtain ⟨ended, hL⟩ := stop i y D₂ m (hJ _ _ _ _ _ h₁.1 out.agree) hc
    exact out.runs hM fun _ _ => .skip ⟨holds, ended, by omega⟩
  case round =>
    refine fun i y D m h hc => enter i h (absurd · hc) fun _ D₁ k hk h₁ => ?_
    refine .seq_done ((round i y D₁ m h₁.1 h₁.2.2).mono fun y' D₂ m₂ ⟨next, same⟩ => ?_)
    have at₂ := at_congr hσ h₁.2.2 Set.sdiff_subset (Set.disjoint_left.2 fun y hy hy' => hy.2 <| by
      revert hy'; obtain ⟨_ | _ | _, _⟩ := y <;> simp +contextual [slotRegs, env, Nat.le_of_lt]) same
    have h₂ : At (Slot.during n i) (i + 1) y' D₂ (m + m₂) :=
      ⟨next, h₁.2.1.trans (same.mono (Set.sdiff_subset_sdiff_right (by simp [env]))), at₂⟩
    obtain ⟨D₃, up, at₃⟩ := exec_step hσ hS hV (fun s hs _ _ _ hd hd' ht ht' =>
      Slot.exec_after (hσ s hs) hd hd' ht ht' i.2) (hJV _ _ _ _ next) at₂
    exact up.runs hM' fun _ _ => .skip ⟨m₂, move h₂ up.agree at₃, by omega⟩

/-- The rule for a loop that makes all its rounds. -/
public theorem runs_loop {Ω Ξ α : Type} {Θ : QSig Ω Ξ} {p M wd} {body : Code Ω Ξ} {g : Fin n → α → Comp Θ α}
    {J : ℕ → α → Store → ℕ → Prop} {x₀ : α} (exit : (σ.exit E).isSome) (hM : .temps E.nd E.na ≤ M)
    (hJ : ∀ i x D m D', J i x D m → Agree (temps E.nd E.na) D D' → J i x D' m) (hJV : ∀ i x D m, J i x D m → V D)
    (start : J 0 x₀ C 0)
    (round : ∀ (i : Fin n) x D m, J i x D m → AllSlots (Slot.At C (Slot.during n i) D) E.nd E.na σ.all →
      body.Runs Θ p M wd D (g i x) fun x' D' m' => J (i + 1) x' D' (m + m') ∧
        Agree (S \ (temps E.nd E.na \ temps (σ.env E).nd (σ.env E).na)) D D') :
    (σ.loop E body).Runs Θ p M wd C (forM g x₀) fun x D m =>
      ∃ m', J n x D m' ∧ m ≤ σ.loopCost E T N n 0 + m' :=
  (runs_loopUntil hσ hS hV (G := .const false) (c := fun _ _ => False) (T' := 0) (N' := 0) (L := 0) exit hM hJ hJV
    start round (fun _ _ _ _ _ _ => Guard.decides_false) nofun).congr
    (by simp [forUntil_const])

end Slots

end Crypto.Lang
