/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Two
public import QLStatement.Base.Routines.Sockets
public import QL.Quantum.Listing.Units.Single
import QL.Comb.Fun

/-! # Boxes and units as operators; constants in the input register -/

public section

namespace QL

open Crypto Quantum Ket Matrix Function Staged

variable {a o a' o' n A O : ℕ}

/-- The box as a circuit of one step. -/
@[reducible, expose] noncomputable def HBox.stepOf (β : HBox a o) : Socket a o := ⟨β.W, β.zero, fun x => step (β.V x)⟩

variable {β : HBox a o}

/-! ## Constants in the input register -/

private theorem extend_fixWire {w : ℕ} (b : Fin n → Bool) (y : Fin A → Bool) (u : Fin O → Bool) (v : Fin w → Bool) :
    Function.extend (Hole.fixWire n A O w) (Sum.elim (Fin.append b y) (Sum.elim u v)) (fun _ => false) =
      Sum.elim y (Sum.elim u (Fin.append b v)) := by
  refine HUnit.fixWire_injective.extend_eq ?_ ?_
  · rintro (i | i | i)
    · induction i using Fin.addCases <;> simp [Hole.fixWire]
    · rfl
    · simp [Hole.fixWire]
  · rintro (i | i | i) hi
    · exact (hi (.inl (i.natAdd n)) (by simp [Hole.fixWire])).elim
    · exact (hi (.inr (.inl i)) rfl).elim
    · induction i using Fin.addCases with
      | left i => exact (hi (.inl (i.castAdd A)) (by simp [Hole.fixWire])).elim
      | right i => exact (hi (.inr (.inr i)) rfl).elim

private theorem extend_narrowWire {w : ℕ} (ha : a' ≤ A) (y : Fin a' → Bool) (u : Fin O → Bool) (v : Fin w → Bool) :
    Function.extend (Hole.narrowWire a' o' A O w) (Sum.elim (padTo A (.ofFn y)) (Sum.elim u v))
      (fun _ => false) = Sum.elim y (Sum.elim (padTo o' (.ofFn u))
        (Fin.append (Fin.append (fun _ => false) fun i => if i.1 < o' then false else u i) v)) := by
  refine HUnit.narrowWire_injective.extend_eq ?_ ?_
  · rintro (i | i | i) <;> simp only [Hole.narrowWire, Sum.elim_inl, Sum.elim_inr] <;> (try split_ifs with h) <;>
      simp_all [padTo]
  · rintro (i | i | i) hi
    · exact (hi (.inl (i.castLE ha)) (by simp [Hole.narrowWire])).elim
    · have out : O ≤ i := Nat.le_of_not_lt fun lt => hi (.inr (.inl ⟨i, lt⟩)) (by simp [Hole.narrowWire])
      simp [padTo, out]
    · induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i => simp
        | right i =>
          have kept : i.1 < o' := by_contra fun ge => hi (.inr (.inl i)) (by simp [Hole.narrowWire, ge])
          simp [kept]
      | right i => exact (hi (.inr (.inr i)) rfl).elim

section
variable {𝓑 : Plug}

theorem HUnit.Carries.fix {T : HUnit (n + a') o'} {𝓢 e} (h : T.Carries 𝓑 a o 𝓢 e) (c : Fin n → Bool) :
    ∃ e', (T.fix c).Carries 𝓑 a o (𝓢.fixed c) e' := by
  classical
  let E : (Fin n → Bool) × 𝓢.W ↪ (Fin (n + T.w) → Bool) × (Fin T.r → 𝓑.W) :=
    ⟨fun p => (Fin.append p.1 (e p.2).1, (e p.2).2), fun p q same => by
      obtain ⟨wires, regs⟩ := Prod.mk.inj same
      exact Prod.ext (funext fun i => by simpa using congrFun wires (i.castAdd _))
        (e.injective (Prod.ext (funext fun i => by simpa using congrFun wires (i.natAdd _)) regs))⟩
  have apart := apart_at (T := T.fix c) (injective_id.prodMap E.injective)
  have ne (i : Fin n) (j : Fin T.w) : i.castAdd T.w ≠ j.natAdd n := fun e => by simp [Fin.ext_iff] at e; omega
  let l : List (Fin a' ⊕ Fin o' ⊕ Fin (n + T.w)) :=
    ((List.finRange n).filter c).map fun i => .inr (.inr (i.castAdd T.w))
  have flips := HCirc.flips_nots (ρ := Fin T.r) (l := l) (((List.nodup_finRange n).filter _).map fun _ _ => by simp)
  let write (p : (Fin o' → Bool) × (Fin n → Bool) × 𝓢.W) := (p.1, fun i => p.2.1 i ^^ c i, p.2.2)
  let place (y : Fin a' → Bool) (p : (Fin o' → Bool) × (Fin n → Bool) × 𝓢.W) :
      (Fin a' ⊕ Fin o' ⊕ Fin (n + T.w) → Bool) × (Fin T.r → 𝓑.W) :=
    (Sum.elim y (Sum.elim p.1 (Fin.append p.2.1 (e p.2.2).1)), (e p.2.2).2)
  have moves y p : (place y (write p)).1 = fun k => (place y p).1 k ^^ decide (k ∈ l) := by
    funext k
    rcases k with i | i | i
    · simp [l, place]
    · simp [l, place, write]
    · induction i using Fin.addCases <;> simp [l, place, write, ne]
  have writes := Plug.Carries.flips (a := a) (o := o) (mode := .all) (ph := .all) flips
    (HCirc.all_of.2 (List.forall_mem_map.2 fun _ _ => ⟨zero_le_two, .nil, nofun⟩)) (f := fun _ => write)
    (place := place) apart fun y p => Prod.ext (by convert moves y p) rfl
  have held : 𝓑.Carries a o True ([] : HCirc _ (Fin T.r))
      (fun _ : Fin a' → Bool => holdsBits fun p : _ × _ × 𝓢.W => p.2.1)
      (fun p => some ((), place p.1 p.2)) fun p => some ((), place p.1 p.2) := by
    refine Acts.holds_firstOf (e := fun i => .inl (.inr (.inr (.castAdd T.w i)))) (fun _ _ => by simp)
      (Lined.Keeps.straight_firstOf (.of fun _ _ _ step => .inl ⟨_, _, rfl, rfl, step⟩)) apart ?_
    rintro p _ ⟨⟩ k
    simp [Plug.acts, place]
  let swap : (Fin o' → Bool) × (Fin n → Bool) × 𝓢.W ≃ Σ _ : Fin n → Bool, (Fin o' → Bool) × 𝓢.W :=
    ⟨fun p => ⟨p.2.1, p.1, p.2.2⟩, fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
  have inputs : Injective fun y : Σ _ : Fin a' → Bool, Fin n → Bool => Fin.append y.2 y.1 := by
    rintro ⟨y, b⟩ ⟨y', b'⟩ same
    obtain rfl : y = y' := funext fun i => by simpa using congrFun same (i.natAdd _)
    obtain rfl : b = b' := funext fun i => by simpa using congrFun same (i.castAdd _)
    rfl
  have called := Plug.Carries.among (Compiles.pull h.2 inputs) HUnit.fixWire_injective (.of ?_) injective_id
    (fun _ _ => false) (fun _ _ => 𝓑.zero) id fun _ _ _ _ => id
  · refine ⟨E, ?_, cast (congrArg (Compiles _ · _ _ _) Plug.list_append.symm) (writes.seq (held.seq (Compiles.renamed
      (fun _ => swap) (fun _ => swap.symm) apart apart (.ctl ?_))))⟩
    · refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd h.1 :)
      change Fin.append (fun _ => false) (e 𝓢.zero).1 i = false
      induction i using Fin.addCases <;> simp [h.1]
    · simpa only [Option.map_some, HUnit.at', extend_fixWire, extend_id] using! called
  · rintro d _ _ ⟨k, l, rfl, rfl, step⟩
    exact ⟨k.natAdd n, l.natAdd n, rfl, rfl, (congrArg (n + ·) step).trans (Nat.add_assoc ..).symm⟩

theorem HUnit.Carries.narrow {T : HUnit A O} {𝓢 e} (h : T.Carries 𝓑 a o 𝓢 e) (ha : a' ≤ A) (ho : o' ≤ O) :
    ∃ e', (T.narrow a' o').Carries 𝓑 a o (𝓢.narrowed a' ho) e' := by
  let E : ({k : Fin O // ¬k < o'} → Bool) × 𝓢.W ↪ (Fin (A + O + T.w) → Bool) × (Fin T.r → 𝓑.W) :=
    ⟨fun p => (Fin.append (Fin.append (fun _ => false) fun k => if h : k < o' then false else p.1 ⟨k, h⟩) (e p.2).1,
      (e p.2).2), fun p q same => by
      obtain ⟨wires, regs⟩ := Prod.mk.inj same
      exact Prod.ext (funext fun k => by simpa [k.2] using congrFun wires ((k.1.natAdd _).castAdd _))
        (e.injective (Prod.ext (funext fun i => by simpa using congrFun wires (i.natAdd _)) regs))⟩
  let join : (Fin o' → Bool) × ({k : Fin O // ¬k < o'} → Bool) × 𝓢.W ≃ (Fin O → Bool) × 𝓢.W :=
    ⟨fun p => (fun k => if h : k < o' then p.1 ⟨k, h⟩ else p.2.1 ⟨k, h⟩, p.2.2),
      fun p => (p.1 ∘ .castLE ho, fun k => p.1 k, p.2),
      fun p => Prod.ext (funext fun k => dite_eq_left k.2) (Prod.ext (funext fun k => dite_eq_right k.2) rfl),
      fun p => Prod.ext (funext fun k => by dsimp only; split <;> rfl) rfl⟩
  have inputs : Injective fun y : Fin a' → Bool => padTo A (.ofFn y) := fun y y' same =>
    funext fun i => by simpa [padTo] using congrFun same (i.castLE ha)
  have placed (y : Fin a' → Bool) (u : Fin O → Bool) (s : 𝓢.W) :
      Function.extend (Hole.narrowWire a' o' A O T.w) (Sum.elim (padTo A (.ofFn y)) (Sum.elim u (e s).1))
        (fun _ => false) = Sum.elim y (Sum.elim (u ∘ .castLE ho) (E (fun k => u k, s)).1) := by
    have outs : padTo o' (.ofFn u) = u ∘ .castLE ho := funext fun k => by simp [padTo, k.2.trans_le ho, Fin.castLE]
    exact outs ▸ extend_narrowWire ha y u (e s).1
  have called := Plug.Carries.among (h.2.pull inputs) (HUnit.narrowWire_injective (a' := a') (o' := o')) (.of ?_)
    injective_id (fun _ _ => false) (fun _ _ => 𝓑.zero) id fun _ _ _ _ => id
  · have apart := apart_at (T := T.narrow a' o') (injective_id.prodMap E.injective)
    refine ⟨E, ?_, Compiles.renamed (fun _ => join) (fun _ => join.symm) apart apart ?_⟩
    · refine Prod.ext (funext fun i => ?_) (congrArg Prod.snd h.1 :)
      change Fin.append (Fin.append _ fun k : Fin O => if h : k < o' then false else false) (e 𝓢.zero).1 i = false
      induction i using Fin.addCases with
      | left i => induction i using Fin.addCases <;> simp
      | right i => simp [h.1]
    · simpa only [Option.map_some, HUnit.at', placed, extend_id] using! called
  · rintro d _ _ ⟨k, l, rfl, rfl, step⟩
    exact ⟨k.natAdd _, l.natAdd _, rfl, rfl, (congrArg (A + O + ·) step).trans (Nat.add_assoc ..).symm⟩

end

theorem HUnit.mat_single (T : HUnit a' o') : T.mat ((Plug.single β).box a o) = T.mat β :=
  have cast {β' : HBox a o} (e : β' = β) : HEq (T.mat β') (T.mat β) := e ▸ .rfl
  eq_of_heq (cast Plug.box_single)

theorem HUnit.carries_stepOf [HMode] [Phase] {T : HUnit a' o'} (hT : T.WF a o) (β : HBox a o) :
    ∃ e, T.Carries (.single β) a o (T.box hT β).stepOf e := by
  have carries := carries_step (𝓑 := .single β) (hT := hT)
  rw [mat_single] at carries
  exact ⟨_, carries⟩

open Classical in
/-- On the basis states of the text the unit acts as the text does. -/
theorem HUnit.Carries.embeds [HMode] [Phase] {T : HUnit a' o'} {𝓢 e} [Fintype 𝓢.W]
    (h : T.Carries (.single β) a o 𝓢 e) (hT : T.WF a o) (x) :
    Embeds (Prod.map id e) (T.mat β x) (𝓢.circuit x).mat := by
  have acts := (good_plug _ hT 𝓢 e h).embeds false x
  rw [text_plug] at acts
  rw [← mat_single, ← upTo_plug _ hT 𝓢 e h.1 (m := (plug _ hT 𝓢 e h.1).len)
    (α := (plug _ hT 𝓢 e h.1).alt) (t := (plug _ hT 𝓢 e h.1).text) le_rfl x]
  exact acts

end QL
