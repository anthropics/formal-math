/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Hosts
public import QL.Machine.Compose.Value

/-! # Code that runs a guest at one site is a host -/

public section

namespace QL

open Crypto Machine

variable {Ωm Ξm Ω Ξ Ω' : Type} [Fintype Ωm] [DecidableEq Ωm] [Fintype Ξm] [DecidableEq Ξm]

/-- The code `k A` is a body with `A` at the site `s`. -/
def Sited (s : Asm.Site Ω Ξ Ωm Ξm) {r} (k : Prog Ωm Ξm → Asm.Code Ω Ξ r) : Prop :=
  ∃ body : Asm.Code (Ω ⊕ Fin 1) Ξ r, ∀ A, k A = body.plug s A

namespace Sited

variable {s : Asm.Site Ω Ξ Ωm Ξm} {k k' : Prog Ωm Ξm → Asm.Code Ω Ξ}

theorem const {c : Asm.Code Ω Ξ} : Sited s fun _ => c := ⟨_, fun A => (c.plug_mapNames s A).symm⟩

theorem same (o : Ω) : Sited s fun _ => .same o := ⟨.same (.inl o), fun _ => rfl⟩

theorem run (b) : Sited s (s.run · b) := ⟨.call (.inr 0) b, fun _ => rfl⟩

theorem seq : Sited s k → Sited s k' → Sited s fun A => .seq (k A) (k' A)
  | ⟨c, e⟩, ⟨c', e'⟩ => ⟨.seq c c', fun A => congrArg₂ _ (e A) (e' A)⟩

theorem code : Sited s k → Sited s fun A => (.code (k A) : Asm.Code Ω Ξ (.binding false))
  | ⟨c, e⟩ => ⟨.code c, fun A => congrArg Asm.Code.code (e A)⟩

/-- The site stands in the handlers of another guest. -/
theorem host {Ω'' Ξ'' : Type} [Fintype Ω''] [DecidableEq Ω''] [Fintype Ξ''] [DecidableEq Ξ''] {wid emb G fr b}
    {h : Prog Ωm Ξm → Ω'' → Asm.Code Ω Ξ (.binding false)} {names : Ξ'' → Ξ} (handlers : ∀ o, Sited s (h · o)) :
    Sited s fun A => .host wid emb G (h A) (fun o => .qsame (names o)) fr b := by
  choose body plug using handlers
  exact ⟨.host wid emb G body (fun o => .qsame (names o)) fr b, fun A =>
    congrArg (Asm.Code.host wid emb G · _ fr b) (funext (plug · A))⟩

theorem mapNames (f : Ω → Ω') : Sited s k →
    Sited { s with h o := (s.h o).mapNames f id, hq o := (s.hq o).mapNames f id } fun A => (k A).mapNames f id
  | ⟨c, e⟩ => ⟨c.mapNames (Sum.map f id) id, fun A => by
    refine (congrArg _ (e A)).trans <| (Asm.Code.subst_subst ..).trans <|
      .trans (congrArg (c.subst · _) (funext ?_)) (Asm.Code.subst_subst ..).symm
    rintro (_ | _) <;> rfl⟩

theorem isHost : Sited s k → IsHost fun A => (k A).assemble
  | ⟨body, plug⟩ => ⟨body.hostText s .guest, trivial, fun A =>
    (congrArg _ (plug A)).trans (body.plug_hostText s .guest A).symm⟩

end Sited

end QL
