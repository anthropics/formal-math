/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Silence
public import QL.Machine.Text.Withheld
public import Crypto.Spec.Respelling
public import QLStatement.Base.Tie.Guest.Clocked
import QL.Machine.Text.Respells

/-! # A host without the calls of the recorder; programs that are hosts, with one text for all guests -/

public section

namespace QL.Machine

open Crypto

variable {Ωg Ξg Ωm Ξm Ω Ω' Ξ : Type}

/-- The host without the calls of the recorder. -/
@[expose] def silentHost (H : HostProgram Ωg Ξg (Adjoin Ω) Ξ) (hosts : H.Hosts) : HostProgram Ωg Ξg Ω Ξ :=
  H.respell silence id hosts

theorem plug_silentHost (H : HostProgram Ωg Ξg (Adjoin Ω) Ξ) (hosts : H.Hosts) (A : Prog Ωg Ξg)
    [own : Withheld none (H.plug A)] : (silentHost H hosts).plug A = silence (H.plug A) :=
  H.plug_respell (Respells.renameCalls id).toRespells hosts own.withholds

/-- `F A` is a host with the guest `A`. -/
@[expose] def IsHost (F : Prog Ωg Ξg → Prog Ω Ξ) : Prop := ∃ H : HostProgram Ωg Ξg Ω Ξ, H.Hosts ∧ ∀ A, F A = H.plug A

namespace IsHost

variable {F : Prog Ωg Ξg → Prog Ω Ξ}

theorem comp {F : Prog Ωm Ξm → Prog Ω Ξ} {G : Prog Ωg Ξg → Prog Ωm Ξm} (outer : IsHost F) (inner : IsHost G) :
    IsHost fun A => F (G A) :=
  have ⟨H, hosts, plug⟩ := outer
  have ⟨H', _, plug'⟩ := inner
  ⟨H.comp H', hosts.comp H', fun A => by simp only [HostProgram.plug_comp, plug, plug']⟩

theorem respell {φ : Prog Ω Ξ → Prog Ω' Ξ} {f} (hφ : Prog.Respells φ f) (own : ∀ A, (F A).Withholds (f · = none)) :
    IsHost F → IsHost fun A => φ (F A)
  | ⟨H, hosts, plug⟩ => ⟨H.respell φ f hosts, by cases H; exacts [hosts.elim, trivial], fun A =>
    (congrArg φ (plug A)).trans (H.plug_respell hφ hosts (plug A ▸ own A)).symm⟩

theorem silence {F : Prog Ωg Ξg → Prog (Adjoin Ω) Ξ} (h : IsHost F) [own : ∀ A, Withheld none (F A)] :
    IsHost fun A => silence (F A) :=
  h.respell (Respells.renameCalls id).toRespells fun A => (own A).withholds

/-- A spelling that drops no name. -/
private theorem renamed {φ : Prog Ω Ξ → Prog Ω' Ξ} {f : Ω → Ω'} (hφ : Prog.Respells φ (some ∘ f)) :
    IsHost F → IsHost fun A => φ (F A) :=
  respell hφ fun A => by convert (F A).withholds_bot; simp

theorem louder (h : IsHost F) : IsHost fun A => louder (F A) := h.renamed Respells.louder.toRespells

theorem mapNames (h : IsHost F) (f : Ω → Ω') : IsHost fun A => (F A).mapNames f id := h.renamed (.mapNames f)

end IsHost

end QL.Machine
