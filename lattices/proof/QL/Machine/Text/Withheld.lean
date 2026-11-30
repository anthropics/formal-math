/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace
public import QLStatement.Base.Machine.Guest.Behind
public import Crypto.Lang.Program.Reduction
public import QL.Tactic.Small

/-! # Programs that hand a name on to no subprogram -/

public section

namespace QL

open Crypto Prog Asm

variable {Ω Ω' Ξ Ξ' : Type}

/-- `Prog.Withholds` for one name, found from the way in which the program is put together. -/
class Withheld (o : Ω) (P : Prog Ω Ξ) : Prop where
  withholds : P.Withholds (· = o)

mutual
/-- The notion of the statements is that of the library. -/
private theorem withholds_iff {o : Ω} : (P : Prog Ω Ξ) → (Withholds o P ↔ P.Withholds (· = o))
  | .nil => .rfl
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ h hq _) _) P =>
    and_congr (forall_congr' fun n => ((withholdsBound_iff (h n)).trans (by grind)).symm) <|
      and_congr (forall_congr' fun n => ((withholdsBound_iff (hq n)).trans (by simp)).symm) (withholds_iff P)
  | .cons (.call (.name _) _) P | .cons (.atom _) P | .cons (.aje ..) P | .cons (.qgate ..) P | .cons (.measure ..) P
  | .cons (.qcall ..) P | .cons (.jmp _) P | .cons (.jz ..) P => withholds_iff P
private theorem withholdsBound_iff {o : Ω} {N : Type} {m : N → Prop} : (b : Binding Ω Ξ N) →
    (b.Withholds (· = o) m ↔ (∀ n, handedOn b = some n → ¬m n) ∧ WithholdsBound o b)
  | .code P => (withholds_iff P).symm.trans (and_iff_right nofun).symm
  | .same _ => by simp [handedOn, Binding.Withholds, WithholdsBound]
end

theorem voices_silence (P : Prog (Adjoin Ω) Ξ) [h : Withheld none P] : Voices P (silence P) :=
  ⟨rfl, (withholds_iff P).2 h.withholds⟩

theorem Withholds.withheld {o : Ω} {P : Prog Ω Ξ} (h : Withholds o P) : Withheld o P := ⟨(withholds_iff P).1 h⟩

namespace Withheld

variable {o : Ω} {P Q : Prog Ω Ξ}

instance : Withheld o (.nil : Prog Ω Ξ) := ⟨trivial⟩
instance [h : Withheld o P] {u} : Withheld o (.cons (.atom u) P) := ⟨h.withholds⟩

section
variable {c : Code Ω Ξ} (avoids : c.Avoids False (· = o))
include avoids

theorem emit [h : Withheld o P] (pc : ℕ) : Withheld o (c.emit pc P) := ⟨avoids.emit pc h.withholds⟩

theorem assembleWith [h : Withheld o P] (p : Pool) : Withheld o (c.assembleWith p P) :=
  ⟨avoids.assembleWith p h.withholds⟩

theorem assemble : Withheld o c.assemble := assembleWith avoids _

end

/-- A host hands on what its code hands on. -/
theorem hostText [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {Ωg Ξg : Type} {s : Site Ω Ξ Ω' Ξ'} {body}
    {inner : HostProgram Ωg Ξg Ω' Ξ'} {A} (avoids : (Code.plug s body (inner.plug A)).Avoids False (· = o)) :
    Withheld o ((Code.hostText s body inner).plug A) :=
  Code.plug_hostText s .. ▸ assemble avoids

theorem reduction [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {ar : Arity Ω' Ξ'} {Θ : QSig Ω Ξ}
    {n ℓ m m' s Q} (X : Lang.Reduction ar Θ n ℓ m m' s Q) (G)
    (kept : ∀ x o' hi ho, X.host.call x = .same o' hi ho → o' ≠ o) : Withheld o (X.text.plug G) :=
  have ⟨call, qcall⟩ := X.host.avoids_site X.env (X.operand X.width) (X.operand X.level) kept
  hostText <| X.plug_body G ▸ X.avoids_around id nofun
    ⟨nofun, fun x => (call x).mono nofun le_rfl, fun x => (qcall x).mono id le_top⟩

private theorem withholds_cons {n} {i : Instr Ω Ξ} (head : (cons i nil).Withholds n) (rest : P.Withholds n) :
    (cons i P).Withholds n := by
  rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _
  case call.text => exact ⟨head.1, head.2.1, rest⟩
  all_goals exact rest

private theorem withholds_later {n} (k : ℕ) : (P : Prog Ω Ξ) → P.Withholds n → (P.later k).Withholds n
  | .nil, h => h
  | .cons i P, h => by
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _
    case call.text => exact ⟨h.1, h.2.1, withholds_later k P h.2.2⟩
    all_goals exact withholds_later k P h

theorem behind [own : Withheld o P] {l : List (Instr Ω Ξ)} (h : ∀ i ∈ l, (cons i nil).Withholds (· = o)) :
    Withheld o (P.behind l) :=
  ⟨List.foldrRecOn l _ (withholds_later _ P own.withholds) fun _ rest i mem => withholds_cons (h i mem) rest⟩

end Withheld

end QL
