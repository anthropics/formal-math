/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clocked
public import QL.Machine.Recorded.Silence
public import QL.Machine.Text.Withheld
import QL.Machine.Text.Respells
import Crypto.Machine.Paths

/-! # The calls of the recorder are read off the silent program -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω Ξ α : Type}

private theorem silence_voiced (u : Atom) (P : Prog (Adjoin Ω) Ξ) :
    silence (.cons (voiced u) P) = .cons (.atom u) (silence P) := by
  cases u <;> simp only [voiced, renameCalls, respell]
  split
  · obtain ⟨rfl, rfl, rfl⟩ := ‹_ ∧ _›
    simp only [renameCalls, id, Option.elim]
  · simp only [renameCalls, respell, ite_eq_right ‹_›]

private theorem voiced_respell (u : Atom) : (voiced (respell u) : Instr (Adjoin Ω) Ξ) = .atom (respell u) := by
  cases u <;> try rfl
  simp only [voiced, respell]
  split <;> simp [*]

theorem silence_louder (P : Prog Ω Ξ) : silence (louder P) = P := by
  refine (Respells.louder.comp (.renameCalls id)).ext .id (fun _ _ => ⟨nofun, rfl⟩) ?_ P P.withholds_bot
  rintro (u | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _) flat
  case atom => exact silence_voiced u .nil
  case call.text => cases flat
  all_goals rfl

instance (P : Prog Ω Ξ) : Withheld none (louder P) :=
  ⟨Respells.louder.withholds (n := ⊥) (by rintro _ _ ⟨⟩ ⟨⟩) P (by convert P.withholds_bot; simp) P.withholds_bot⟩

theorem length_louder (P : Prog Ω Ξ) : (louder P).length = P.length := by rw [← length_silence, silence_louder]

theorem classical_louder {P : Prog Ω Ξ} (h : P.Classical) : (louder P).Classical :=
  classical_silence.1 ((silence_louder P).symm ▸ h)

/-- Only the spelling of `d := d and d` is lost. -/
private theorem louder_silence {P : Prog (Adjoin Ω) Ξ} (own : Withheld none P) :
    louder (silence P) = silence (P.mapNames some id) := by
  refine ((Respells.renameCalls id).comp .louder).ext ((Respells.mapNames some).comp (.renameCalls id))
    (fun | none, out => (out rfl).elim | some _, _ => ⟨nofun, rfl⟩) ?_ P own.withholds
  rintro (u | _ | ⟨(_ | _) | _, _⟩ | _ | _ | _ | _ | _) flat
  case atom => exact congrArg (Prog.cons · .nil) (voiced_respell u)
  case call.text => cases flat
  case call.name.none => simp [louder, renameCalls, voiced, Prog.mapNames, Instr.mapNames, Callee.mapNames]
  all_goals rfl

section
variable {ar : Arity Ω Ξ} {w pc fuel : ℕ} {C : Store}

/-- What holds of all results without the records holds with them. -/
private theorem all_of_mute {t : Comp (recording ar).qsig α} {Φ : α → Prop} (h : (mute t).All fun _ => Φ) :
    t.All fun _ => Φ := by
  fun_induction mute t
  case case1 => exact .done h.result
  case case2 ih => exact .ask ⟨0⟩ fun r => Subsingleton.elim (α := BitVec 0) 0 r ▸ ih h
  case case10 => exact (not_all_abort _ h).elim
  all_goals
    rename_i ih
    exact .ask h.nonempty fun r => ih r (h.next r)

/-- The run with the calls of the recorder takes twice the steps at most. -/
theorem rel_tree_louder (A : Prog Ω Ξ) :
    Rel (fun l l' => l.1 = l'.1 ∧ l'.2.steps ≤ 2 * l.2.steps ∧ l'.2.space ≤ l.2.space)
      (A.tree ar.qsig w pc C fuel) (mute ((louder A).tree (recording ar).qsig w pc C fuel)) := by
  conv => enter [2]; rw [← silence_louder A]
  exact rel_tree_silence_twice fuel

theorem all_tree_louder {A : Prog Ω Ξ} {Φ : Store × Cost → Prop} (h : (A.tree ar.qsig w pc C fuel).All fun _ => Φ) :
    ((louder A).tree (recording ar).qsig w pc C fuel).All fun _ l' =>
      ∃ l, (l.1 = l'.1 ∧ l'.2.steps ≤ 2 * l.2.steps ∧ l'.2.space ≤ l.2.space) ∧ Φ l :=
  all_of_mute ((rel_tree_louder A).flip.all h)

/-- All programs that voice the same program run alike. -/
theorem rel_tree_louder_silence {P : Prog (Adjoin Ω) Ξ} (h : Withheld none P) : Rel (fun l l' => l.1 = l'.1)
    ((louder (silence P)).tree (recording ar).qsig w pc C fuel) (P.tree (recording ar).qsig w pc C fuel) := by
  let φ : (recording ar).qsig.Hom (recording (recording ar)).qsig := (recording ar).toAdjoin _
  have rel := rel_tree_silence (ar := recording ar) (P := P.mapNames φ.call φ.qcall) (w := w) (pc := pc) (C := C) fuel
  rw [tree_mapNames φ, mute_mapNames φ rfl] at rel
  exact louder_silence h ▸ rel.mono fun _ _ => And.left

/-- The records of a program are those of every text that voices it. -/
theorem output_louder_silence {P : Prog (Adjoin Ω) Ξ} (own : Withheld none P) {ps N input m} :
    (louder (silence P)).output (recording ar).qsig ps 0 N input m = P.output (recording ar).qsig ps 0 N input m :=
  Rel.map_eq ((rel_tree_louder_silence own).mono fun _ _ e => e ▸ rfl)

end

end QL.Machine
