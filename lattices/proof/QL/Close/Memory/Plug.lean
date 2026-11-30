/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Memory.Access
public import QL.Run.Long.Library.Beads.Sort
public import QLStatement.Base.Tie.Party.Marks
public import QL.Close.Long.Oracle
public import QL.Close.Long.After
public import QL.Close.Long.Quantum
public import QLStatement.Base.Machine.Guest.Plugged

/-! # The programs with a subroutine are hosts: one text for all guests -/

public section

namespace QL

open Crypto Machine

variable {Ωg Ωm Ω : Type} [Fintype Ωm] [DecidableEq Ωm]

/-- The site stands in the code for the calls of the program on tapes. -/
private theorem isHost_voiced (s : Tape.Source) {xc : Prog Ωm Empty → Tape.Ext (Adjoin Ω)} {site : Asm.Site _ _ Ωm _}
    (calls : ∀ b, Sited site fun A => xc A b) : IsHost fun A => s.voiced (xc A) := by
  unfold Tape.Source.voiced Tape.hostProgram
  exact Sited.isHost (.seq .const (.seq (Tape.sited_runC calls) .const))

private theorem isHost_loud (s : Tape.Source) {xc : Prog Ωm Empty → Tape.Ext Ω} {site : Asm.Site _ _ Ωm _}
    (calls : ∀ b, Sited site fun A => xc A b) : IsHost fun A => s.loud (xc A) :=
  isHost_voiced s fun b => (calls b).mapNames some

private theorem isHost_prog (s : Tape.Source) {xc : Prog Ωm Empty → Tape.Ext Ω} {site : Asm.Site _ _ Ωm _}
    (calls : ∀ b, Sited site fun A => xc A b) : IsHost fun A => s.prog (xc A) :=
  (isHost_loud s calls).silence

/-- A program without names is called where `xc` says. -/
private theorem isHost_closed (s : Tape.Source) {xc : Prog Empty Empty → Tape.Ext Empty} (k : Bool)
    (here : ∀ A, xc A k = Tape.closedC A) (other : ∀ A, xc A (!k) = xc .nil (!k)) :
    IsHost fun A => s.prog (xc A) := by
  obtain ⟨site, called⟩ : ∃ site, Sited site (Tape.closedC (Ω := Empty)) :=
    ⟨{ wid := _, emb := _, h := _, hq := _, frame := _ }, .run _⟩
  refine isHost_prog s (site := site) fun b => ?_
  obtain rfl | rfl := Bool.eq_or_eq_not b k
  exacts [funext here ▸ called, funext other ▸ .const]

private theorem Machine.IsHost.tame {F : Prog Ωg Empty → Prog Ω Empty} (h : IsHost F) : Plugged fun A => F A.tame :=
  h.imp fun _ ⟨_, plug⟩ A classical => by simp only [Prog.tame_eq classical, plug]

theorem Tape.Source.plugged_detWith (s : Tape.Source) : Plugged s.detWith :=
  (isHost_closed s true (fun _ => rfl) fun _ => rfl).tame

theorem Tape.Source.plugged_either (s : Tape.Source) (M : Bool → Prog Empty Empty) (k : Bool) :
    Plugged fun A => s.either (Function.update M k A) := by
  have calls := isHost_closed s (xc := fun A b => Tape.closedC (Function.update (fun b => (M b).tame) k A b)) k
    (fun _ => by simp) fun _ => by simp
  simpa only [Tape.Source.either, Function.apply_update (fun _ => Prog.tame) M k] using calls.tame

/-- The first of two programs whose coins and records are passed on. -/
private theorem isHost_handing {Ω : Type} (s : Tape.Source) (B : Prog Ω Empty) :
    IsHost fun A => (taking (s.prog (Tape.extHand A))).before B :=
  (isHost_taking.comp (isHost_prog s fun | false => Tape.sited_nativeC | true => .const)).before B

/-- The host hands the value that it computes with its guest over to a quantum algorithm. -/
theorem Tape.Source.plugged_onQ (s w : Tape.Source) (P : Common.PolyQuantumProgram) :
    Plugged fun A => s.onQ (w.detWith A) P :=
  have inner := (isHost_closed w (xc := Tape.extDet) true (fun _ => rfl) fun _ => rfl).louder.mapNames
    (Option.map Empty.elim)
  ((isHost_handing s P.prog).comp inner).tame.imp fun _ plug A classical => .trans (by
    beta_reduce
    rw [Tape.Source.onQ, Tape.Source.relaying, Tape.Source.handing, Prog.tame_eq
      ((Prog.classical_mapNames ..).2 (classical_louder (w.classical_detWith A)))]; rfl) (plug A classical)

end QL
