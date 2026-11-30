/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Prologue
public import Crypto.Machine.Host
public import QL.Machine.Text.Placed
public import QLStatement.Base.Machine.Guest.Behind

/-! # The tail call: some instructions, then the text of a given program

`A.behind l` runs the instructions `l` and goes on as `A`, in the same frame: the calls of `A` are not served by
handlers, so the steps of the two parts add. -/

public section

namespace Crypto

open ITree Crypto.Comp

variable {Ω Ξ : Type} (l : List (Instr Ω Ξ))

namespace Prog

theorem at?_later (k : ℕ) : (P : Prog Ω Ξ) → (pc : ℕ) → (P.later k).at? pc = (P.at? pc).map (.later k)
  | .nil, _ | .cons .., 0 => rfl
  | .cons _ P, pc + 1 => at?_later k P pc

private theorem size_later (k : ℕ) : (P : Prog Ω Ξ) → (P.later k).size = P.size
  | .nil => rfl
  | .cons _ P => congrArg (· + 1) (size_later k P)

theorem length_later (k : ℕ) : (P : Prog Ω Ξ) → (P.later k).length = P.length
  | .nil => rfl
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) ..) _) P | .cons (.call (.name _) _) P
  | .cons (.atom _) P | .cons (.aje ..) P | .cons (.qgate ..) P | .cons (.measure ..) P
  | .cons (.qcall ..) P | .cons (.jmp _) P | .cons (.jz ..) P => by
    simp only [later, Instr.later, length, length_later k P]

theorem classical_later (k : ℕ) : (P : Prog Ω Ξ) → (P.later k).classical = P.classical
  | .nil => rfl
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) ..) _) P | .cons (.call (.name _) _) P
  | .cons (.atom _) P | .cons (.aje ..) P | .cons (.jmp _) P | .cons (.jz ..) P => by
    simp only [later, Instr.later, classical, classical_later k P]
  | .cons (.qgate ..) _ | .cons (.measure ..) _ | .cons (.qcall ..) _ => rfl

theorem classical_foldr (P : Prog Ω Ξ) :
    classical (l.foldr cons P) = (classical (l.foldr cons nil) && P.classical) := by
  induction l with
  | nil => rfl
  | cons i _ ih => rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> simp [classical, ih, Bool.and_assoc]

theorem Classical.behind {A : Prog Ω Ξ} (h : A.Classical) (hl : Classical (l.foldr cons nil)) :
    (A.behind l).Classical := by
  rw [Classical, Prog.behind, classical_foldr, classical_later, hl, h]; rfl

theorem toList_behind (A : Prog Ω Ξ) : (A.behind l).toList = l ++ (A.later l.length).toList := toList_foldr ..

theorem at?_behind (A : Prog Ω Ξ) (pc : ℕ) :
    (A.behind l).at? (pc + l.length) = (A.at? pc).map (.later l.length) := by
  rw [← getElem?_toList, toList_behind, List.getElem?_append_right (Nat.le_add_left ..), Nat.add_sub_cancel,
    getElem?_toList, at?_later]

theorem size_behind (A : Prog Ω Ξ) : (A.behind l).size = A.size + l.length := by
  rw [← length_toList, toList_behind, List.length_append, length_toList, size_later, add_comm]

theorem length_behind (A : Prog Ω Ξ) : (A.behind l).length = (Prog.nil.behind l).length + A.length := by
  simp only [behind]
  generalize l.length = k
  induction l with
  | nil => simp [length_later, length]
  | cons i l ih =>
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> simp only [List.foldr, length, ih, add_assoc]

/-! ## The run of `A.behind l` from the end of `l` on is the run of `A` -/

theorem placed_behind (A : Prog Ω Ξ) : Placed A (A.behind l) (· + l.length) (· + l.length) :=
  ⟨fun j i hi => ⟨by rw [at?_behind, hi]; cases i <;> rfl, rfl⟩, fun _ => Nat.add_right_comm ..⟩

variable {α : Type} {Θ : QSig Ω Ξ} {A P : Prog Ω Ξ} {w pc : ℕ} {C D : Store} {t : Comp Θ α}

theorem tree_behind (fuel : ℕ) : (A.behind l).tree Θ w l.length D fuel = A.tree Θ w 0 D fuel := by
  simpa using (placed_behind l A).tree (fun j => by simp [size_behind]) 0 D fuel

/-- The tail call. The store `D` differs from `C` in the record of the input only. -/
theorem Runs.behind {R : α → Store → ℕ → Prop} (same : D.forget = C.forget)
    (h : A.Runs Θ w 0 C t fun a E κ => R a E.forget κ.steps) (mono : ∀ a E m n, m ≤ n → R a E n → R a E m) :
    (A.behind l).Runs Θ w l.length D t fun a E κ => R a E.forget κ.steps := by
  refine ((h.of_forget_eq same).along (φ := id) h.total id fun fuel => rel_eq.2 (tree_behind l fuel)).mono ?_
  rintro _ _ _ ⟨_, _, rfl, le, _, _, result, store, steps⟩
  exact mono _ _ _ _ (le.1.trans steps) (store ▸ result)

/-! ## Straight-line code -/

theorem at?_of_drop_toList {i rest} (text : P.toList.drop pc = i :: rest) : P.at? pc = some i := by
  rw [← getElem?_toList, ← Nat.add_zero pc, ← List.getElem?_drop, text]; rfl

/-- The store instructions `us`, which stand in `P` from `pc` on. -/
theorem Runs.block {R : α → Store → ℕ → Prop} {us : List Atom} (text : us.map .atom <+: P.toList.drop pc)
    (h : P.Runs Θ w (pc + us.length) (Asm.execAtoms us C).1 t fun a E κ =>
      R a E ((Asm.execAtoms us C).2 + κ.steps)) :
    P.Runs Θ w pc C t fun a E κ => R a E κ.steps := by
  induction us generalizing pc C R with
  | nil => simpa [Asm.execAtoms] using h
  | cons u us ih =>
    obtain ⟨rest, e⟩ := text
    refine .atom (at?_of_drop_toList e.symm) (ih (R := fun a E k => R a E (u.cost C + k)) ⟨rest, ?_⟩ ?_)
    · rw [← List.drop_drop, ← e]; rfl
    · simpa only [Asm.execAtoms, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using h

end Prog

end Crypto
