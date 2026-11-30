/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Prologue

/-! # Positions in emitted code -/

namespace Crypto.Asm

variable {Ω Ξ : Type} {P rest : Prog Ω Ξ} {pc : ℕ}

public theorem drop_test {t : Test} {l : ℕ} (h : P.drop pc = t.emit l rest) : P.drop (pc + t.size) = rest := by
  rw [Prog.drop_add, h]; cases t <;> rfl

public theorem drop_code {c : Code Ω Ξ} {pc' : ℕ} (h : P.drop pc = c.emit pc' rest) : P.drop (pc + c.size) = rest := by
  induction c using Code.stmt_induction generalizing pc pc' rest with
  | skip => exact h
  | seq _ _ ih₁ ih₂ => exact Nat.add_assoc .. ▸ ih₂ (ih₁ h)
  | ite t c₁ c₂ ih₁ ih₂ =>
    have := ih₁ ((P.drop_add _ 1).trans (congrArg (·.drop 1) (ih₂ (drop_test h))))
    simpa only [Code.size, Nat.add_assoc] using this
  | loop t c t' ih => simpa only [Code.size, Nat.add_assoc] using drop_test (ih (drop_test h))
  | _ => exact (P.drop_add _ 1).trans (congrArg (·.drop 1) h)

public theorem Code.drop_assembleWith (c : Code Ω Ξ) (p : Pool) (rest : Prog Ω Ξ) :
    (c.assembleWith p rest).drop p.length = c.emit p.length rest := by
  have (l : List Prog.Atom) (P : Prog Ω Ξ) : Prog.drop (l.foldr (fun u => .cons (.atom u)) P) l.length = P := by
    induction l; exacts [rfl, ‹_›]
  exact (congrArg (Prog.drop _) p.length_load.symm).trans (this ..)

public theorem Code.at?_assembleWith (c : Code Ω Ξ) (p : Pool) (rest : Prog Ω Ξ) (j : ℕ) :
    (c.assembleWith p rest).at? (p.length + c.size + j) = rest.at? j := by
  rw [Prog.at?_eq, Prog.drop_add, drop_code (drop_assembleWith ..), ← Prog.at?_eq]

/-- The jumps of emitted code stay inside it. -/
public theorem Code.target_emit (c : Code Ω Ξ) (pc : ℕ) {j t : ℕ} {i : Instr Ω Ξ} (h : (c.emit pc .nil).at? j = some i)
    (e : i.target = some t) : pc ≤ t ∧ t ≤ pc + c.size := by
  let Inside (P : Prog Ω Ξ) := ∀ j i t, P.at? j = some i → i.target = some t → pc ≤ t ∧ t ≤ pc + c.size
  have cons {i P} (hi : ∀ t, i.target = some t → pc ≤ t ∧ t ≤ pc + c.size) (hP : Inside P) : Inside (.cons i P) := by
    rintro (_ | j) _ t h
    exacts [Option.some.inj h ▸ hi t, hP j _ t h]
  have jump {t} (le : pc ≤ t ∧ t ≤ pc + c.size) (t') (e : some t = some t') := Option.some.inj e ▸ le
  have test (u : Test) {t P} (le : pc ≤ t ∧ t ≤ pc + c.size) (hP : Inside P) : Inside (u.emit t P) := by
    cases u <;> first | exact hP | exact cons (jump le) hP
  suffices ∀ (d : Code Ω Ξ) q rest, pc ≤ q → q + d.size ≤ pc + c.size → Inside rest → Inside (d.emit q rest) from
    this c pc .nil le_rfl le_rfl nofun j i t h e
  intro d q rest low high hr
  induction d using stmt_induction generalizing q rest <;> simp only [size] at high
  case skip => exact hr
  case seq ih₁ ih₂ => exact ih₁ _ _ low (by omega) (ih₂ _ _ (by omega) (by omega) hr)
  case ite ih₁ ih₂ =>
    exact test _ (by omega) (ih₂ _ _ (by omega) (by omega)
      (cons (jump (by omega)) (ih₁ _ _ (by omega) (by omega) hr)))
  case loop ih => exact test _ (by omega) (ih _ _ (by omega) (by omega) (test _ (by omega) hr))
  case atom u => exact cons (by cases u <;> exact nofun) hr
  all_goals exact cons nofun hr

/-- The prologue, run backward: `J pc D n` speaks of the run from `pc` and `D`, `n` steps before the code. -/
public theorem Code.prologue_induction {p : Pool} {c : Code Ω Ξ} {J : ℕ → Prog.Store → ℕ → Prop} {D : Prog.Store}
    (code : J p.length (execAtoms p.load D).1 0)
    (load : ∀ pc u E n, u ∈ p.load → (c.assembleWith p rest).at? pc = some (.atom u) → J (pc + 1) (u.act E) n →
      J pc E (u.cost E + n)) : J 0 D (execAtoms p.load D).2 := by
  suffices ∀ l ⊆ p.load, ∀ pc E,
      (c.assembleWith p rest).drop pc = l.foldr (fun u => .cons (.atom u)) (c.emit p.length rest) →
      J (pc + l.length) (execAtoms l E).1 0 → J pc E (execAtoms l E).2 from
    this _ (fun _ => id) 0 D rfl (by rwa [Nat.zero_add, p.length_load])
  intro l sub
  induction l with
  | nil => exact fun _ _ _ => id
  | cons u l ih =>
    exact fun pc E hP h => load pc u E _ (sub (.head _)) (Prog.at?_of_drop hP) (ih (fun _ e => sub (.tail _ e)) _ _
      ((Prog.drop_add _ _ 1).trans (congrArg (·.drop 1) hP)) (Nat.add_right_comm .. ▸ h))

end Crypto.Asm
