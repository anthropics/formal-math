/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Silence
public import QL.Host.Device.Record
public import QL.Machine.Text.Withheld
public import QL.Host.Device.Passage

/-! # The program of a device that records, without the calls of the recorder -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Comp ITree
open QL.BinaryTree hiding id

variable {Ω : Type}

theorem mute_sent {Ξ β : Type} {ar : Arity Ω Ξ} (l : List Word) (t : Comp (recording ar).qsig β) :
    mute (sent l t) = mute t := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

section
variable [DecidableEq Ω] {ar : Arity Ω Empty} {P : Prog (Adjoin Ω) Empty} {ps : List ℕ} {input : List Word} {N s : ℕ}

theorem Keeps.silence (h : Keeps (recording ar) P ps input N s) : Keeps ar (silence P) ps input N s :=
  ⟨qubitsWith_silence h.qubits, fun T hT => stops_silence (h.halts T hT)⟩

theorem Makes.silence {B : ℕ} {t : Comp (recording ar).qsig (Fin B → Word)} (h : Makes P ps input N s t) :
    Makes (silence P) ps input N s (mute t) :=
  ⟨h.toKeeps.silence, fun T hT => (outputWords_silence T B).trans (congrArg _ (h.output T hT))⟩

end

namespace Device

variable {D : Device Ω} {echo : Bool} {c : BinaryTree} {Λ : ℕ} {μ : ℕ → Word} {l : List Word}

universe u in
/-- Without its marks the program is related to the run of `c` as the handler of `D` says. -/
theorem rel_mute {X : Type u} {R : Comp (D.Θ (low.eval Λ)) (Fin (mid.eval Λ) → Word) → X → Prop} {halt : BinaryTree → X}
    {stop : X} {host : BinaryTree → (BinaryTree → X) → X}
    (hH : Handles (D.handler Λ) ((), (), (), (), ()) (400 * mid.eval Λ + 400) R host)
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) (h₁ : ∀ y, R (.done (outWords _ y)) (halt y))
    (h₂ : R (.done fun _ => 0) stop) (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) :
    R (mute ((D.noting echo).den c Λ μ))
      (rounds halt stop host (mid.eval Λ) (start (low.eval Λ) l) (c ⫶ nil)) := by
  have run := rel_noting (echo := echo) (Φ := fun t => R (mute t)) (mark := fun _ x => x) (host := host) (κ := .done)
    (fun F v w g G f hm hv fits next => ?_)
    (fun _ _ _ h => (congrArg (R · _) (mute_sent ..)).mpr h) room h₁ h₂ hμ
  · simp only [Bool.cond_self, recorded_id] at run
    exact (congrArg (R <| mute ·) (bind_done _) ▸ run :)
  · simp only [mute_bind, mute_mapNames (beside _) rfl, ITree.bind_assoc] at next ⊢
    exact hH v w g _ f hm hv fits next

/-- The program of a device that renders the service. -/
theorem obeys_mute {S : Interface} [InterfaceCode S] {A : ℕ} {σ : Service (D.ar (low.eval Λ)) S}
    (serves : σ.RenderedBy (D.handler Λ) ((), (), (), (), ()) 0 (400 * mid.eval Λ + 400))
    (small : ((D.noting echo).handler Λ).ancillas ≤ A)
    (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ) (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0) :
    Obeys σ 0 A (mid.eval Λ) (start (low.eval Λ) l) (c ⫶ nil) (mute ((D.noting echo).den c Λ μ)) where
  isScoped := scoped_mute (scoped_den (D := D.noting echo) μ)
  total := total_mute (total_den μ)
  fits := qubitsWithin_mute (qubitsWithin_den small μ)
  any f := rel_mute (serves.any f) room (fun _ => .done) .done hμ
  mean K f := rel_mute (serves.mean K f) room (fun _ => .done) .done hμ

/-- A run without the host is a classical computation. -/
theorem mute_den {y : BinaryTree} (room : low.eval Λ + (3 * textSize c + 5) ≤ mid.eval Λ)
    (hμ : ∀ i < low.eval Λ, μ i = l.getD i 0)
    (h : rounds some none (fun _ _ => none) (mid.eval Λ) (start (low.eval Λ) l) (c ⫶ nil) = some y) :
    mute ((D.noting echo).den c Λ μ) = .done (outWords _ y) :=
  rel_mute (R := fun t o => ∀ y ∈ o, t = .done (outWords (mid.eval Λ) y)) (halt := some) (stop := none)
    (host := fun _ _ => none) (fun _ _ _ _ _ _ _ _ _ => nofun) room (fun _ _ e => Option.some.inj e ▸ rfl) nofun hμ y h

variable (D echo) in
/-- `P` is a program `P'` without its marks, and `P'` makes `n` rounds of `c` at the level `L` from the words `l`. -/
@[expose] def Noted [DecidableEq Ω] (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (L n : ℕ) (l : List Word)
    (c : BinaryTree) : Prop :=
  ∃ Λ μ P' N s, low.eval Λ = L ∧ mid.eval Λ = n ∧ Voices P' P ∧ L + (3 * textSize c + 5) ≤ n ∧
    (∀ i < L, μ i = l.getD i 0) ∧
    Makes (ar := recording (D.ar (low.eval Λ))) P' ps input N s ((D.noting echo).den c Λ μ)

end Device

end QL.Machine
