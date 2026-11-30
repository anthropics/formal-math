/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Recorded.Silenced
public import QL.Machine.Runs.Cut
public import QL.Machine.Runs.Means
public import Crypto.Machine.Computes
import QL.Machine.Runs.Reports

/-! # A program without the calls of the recorder runs as the program with them, but for these calls -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog Tape
open scoped ENNReal

variable {Ω Ξ α : Type} {ar : Arity Ω Ξ}

variable {P : Prog (Adjoin Ω) Ξ} {w pc : ℕ} {C : Store} {ps : List ℕ} {input : List Word}

/-- The run of the silent program is that of the program, at no higher cost. -/
theorem rel_tree_silence (fuel : ℕ) : Rel (fun l l' => l.1 = l'.1 ∧ l.2 ≤ l'.2)
    ((silence P).tree ar.qsig w pc C fuel) (mute (P.tree (recording ar).qsig w pc C fuel)) :=
  ((Silenced.root P pc id w C).tree w fuel).mono fun _ _ h => ⟨h.1, h.2.1⟩

/-- The calls of the recorder double the steps at most, and take no space. -/
theorem rel_tree_silence_twice (fuel : ℕ) :
    Rel (fun l l' => l.1 = l'.1 ∧ l'.2.steps ≤ 2 * l.2.steps ∧ l'.2.space ≤ l.2.space)
      ((silence P).tree ar.qsig w pc C fuel) (mute (P.tree (recording ar).qsig w pc C fuel)) :=
  ((Silenced.root P pc id w C).tree w fuel).mono fun _ _ h => ⟨h.1, h.2.2⟩

theorem runs_silence {t : Comp (recording ar).qsig α} {R : α → Store → Cost → Prop}
    (h : P.Runs (recording ar).qsig w pc C t R) : (silence P).Runs ar.qsig w pc C (mute t) R :=
  (h.along (φ := mute) (total_mute h.total) rel_mute rel_tree_silence).of_path
    fun _ _ _ _ _ ⟨_, κ, ⟨same, le⟩, le', r⟩ => ⟨κ, le.trans le', by obtain rfl : _ = _ := same; exact r⟩

theorem output_silence (T m : ℕ) :
    (silence P).output ar.qsig ps w T input m = mute (P.output (recording ar).qsig ps w T input m) := by
  rw [output, output, mute_map]
  exact ((rel_tree_silence T).mono fun _ _ h => h.1 ▸ rfl).map_eq

theorem outputWords_silence (T m : ℕ) :
    (silence P).outputWords ar.qsig ps w T m input = mute (P.outputWords (recording ar).qsig ps w T m input) := by
  rw [outputWords, outputWords, mute_map]
  exact ((rel_tree_silence T).mono fun _ _ h => h.1 ▸ rfl).map_eq

theorem _root_.QL.Tape.Priced.silence {ω} {V : FnT (effSig ar.qsig) ω} {M τ F μ B} (hV : V.Good ⊤)
    (h : Priced P ps input M (deaf V) τ F μ B w) : Priced (silence P) ps input M V τ F μ B w := fun n => by
  refine le_trans ?_ (h n)
  rw [ptree, ptree, val_map, val_map, ← val_mute]
  refine val_le_of_rel hV (((Silenced.root P 0 id w _).cut w n).mono ?_) μ
  rintro ⟨_, κ⟩ ⟨_, κ'⟩ ⟨later, ⟨steps, space⟩, -⟩ μ
  simp only [seenOf, later.final, later.measures]
  exact le_iInf fun room => iInf_le_of_le ((Nat.cast_le.2 space).trans room) (by gcongr)

variable [DecidableEq Ω] {ar : Arity Ω Empty} {P : Prog (Adjoin Ω) Empty} {N s : ℕ}

theorem stops_silence (h : Ceases (recording ar) P ps N input) : Ceases ar (silence P) ps N input := by
  have all := ceases_iff.1 h
  have rel := rel_tree_silence (ar := ar) (P := P) (w := 0) (pc := 0) (C := .start ps input) N
  refine ceases_iff.2 ((rel.total (total_mute all.total)).of_path fun es l p => ?_)
  obtain ⟨l', p', -, steps, -⟩ := rel.path p
  obtain ⟨es', p'', le⟩ := path_of_mute p'
  replace le := le (Eff.charge ar.prices) (Eff.charge (recording ar).prices) fun e => by cases e <;> rfl
  exact le_trans (by rw [length_silence]; omega) (all.path p'')

theorem qubitsWith_silence (h : QubitsWith (recording ar) P ps input s) : QubitsWith ar (silence P) ps input s :=
  qubitsWith_iff.2 fun T => (rel_tree_silence T).qubitsWithin (qubitsWithin_mute (qubitsWith_iff.1 h T))

end QL.Machine
