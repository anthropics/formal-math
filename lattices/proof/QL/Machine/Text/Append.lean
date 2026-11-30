/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Text.Tail
public import Crypto.Spec.Respelling

/-! # Texts that are put one after the other

A text that is put behind another has its jumps moved by the size of the first. -/

public section

namespace Crypto.Prog

variable {Ω Ξ : Type}

/-- `P`, then `Q`. -/
@[expose] def andThen (P Q : Prog Ω Ξ) : Prog Ω Ξ := P.append (Q.later P.size)

/-- The texts one after the other. -/
@[expose] def chain (Ps : List (Prog Ω Ξ)) : Prog Ω Ξ := Ps.foldr andThen .nil

/-- Store instructions. -/
@[expose] def atoms (l : List Atom) : Prog Ω Ξ := l.foldr (fun u => .cons (.atom u)) .nil

theorem size_atoms (l : List Atom) : (atoms l : Prog Ω Ξ).size = l.length := by
  induction l <;> simp_all [atoms, size]

theorem atoms_append (l : List Atom) (P : Prog Ω Ξ) : (atoms l).append P = l.foldr (fun u => .cons (.atom u)) P := by
  induction l <;> simp_all [atoms, append]

/-- No text is called. -/
@[expose] def flat : Prog Ω Ξ → Bool
  | .nil => true
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) ..) _) _ => false
  | .cons _ P => P.flat

theorem length_andThen (P Q : Prog Ω Ξ) : (P.andThen Q).length = P.length + Q.length := by
  rw [andThen, length_append, length_later]

theorem length_of_flat : (P : Prog Ω Ξ) → P.flat → P.length = P.size
  | .nil, _ => rfl
  | .cons i P, h => by
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> simp only [flat, Bool.false_eq_true] at h <;>
      simp only [length, size, length_of_flat P h, Nat.add_comm]

theorem withholds_append_of_flat {n} {Q : Prog Ω Ξ} (h : Q.Withholds n) :
    (P : Prog Ω Ξ) → P.flat → (P.append Q).Withholds n
  | .nil, _ => h
  | .cons i P, flat => by
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _
    case call.text => cases flat
    all_goals exact withholds_append_of_flat h P flat

end Crypto.Prog
