/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Flat.Simulation
public import CryptoConsistency.Simulation.Flat.Space
import Crypto.Machine.Paths

/-! # A path of a program is a run of the flat machine (`runs_flatten`) -/

namespace Crypto.Complexity.Flat

open ITree Crypto.Comp Prog Requests

/-- A bound on the registers that a program writes. -/
@[expose] public def Program.mentioned (F : Program) : ℕ :=
  (Finset.univ.sup fun x => (F.instr x).elim 0 Instruction.registerBound) + 2

variable {P : Prog Empty Empty} {S n : ℕ} {c : Control Empty Empty Unit} {s : State}

theorem registerBound_le {F : Program} {x ι} (h : F.instr x = some ι) : ι.registerBound ≤ F.mentioned :=
  le_add_right (Finset.le_sup_of_le (Finset.mem_univ x) (h ▸ le_rfl))

/-- The window names distinct qubits of the bank, so it is no wider. -/
theorem Spell.inside {k} (h : Spell P k s c) (formed : c.WellFormed True 0 s.width) :
    (∀ j < s.win.w, s.win.pos j < s.width) ∧ s.win.w ≤ s.width := by
  obtain ⟨lt, inj⟩ : (∀ j < s.win.w, s.win.pos j < s.width) ∧ Set.InjOn s.win.pos (Finset.range s.win.w) := by
    cases h
    exact ⟨(formed.within trivial).lt, fun i hi j hj =>
      (formed.within trivial).inj i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)⟩
  exact ⟨lt, by simpa using Finset.card_le_card_of_injOn (t := .range s.width) _ (by simpa [Set.MapsTo]) inj⟩

/-- The request of an instruction fits, if the window lies in the bank. -/
theorem Instruction.fits (ι : Instruction) (inside : ∀ j < s.win.w, s.win.pos j < s.width) :
    (ι.request s).Fits s.width := by
  cases ι <;> simp only [request]
  case qgate => split; exacts [⟨‹s.Holds _›.2, fun j => inside _ (‹s.Holds _›.1 j)⟩, trivial]
  case measure => split; exacts [inside _ (‹s.Holds _›.1 0), trivial]
  all_goals trivial

variable (P S n c) in
/-- From every place and state that spell `c`, the flat program follows the path with events `es` and result `l`. -/
def Followed (es : Trace noOracle) (l : Store × Cost) : Prop :=
  l.2.space ≤ S → ∀ x s, Spell P (numbering P x) s c → c.WellFormed True 0 s.width →
    s.WithinSpace n (flatten P).mentioned S → s.talk = ⟨s.width, es, True⟩ →
      ∃ k ≤ 2 * l.2.steps + c.owed, ∃ s', (flatten P).Runs (·.WithinSpace n (flatten P).mentioned S) x s k s' ∧
        s'.store 0 = l.1 ∧ s'.talk.Ended

theorem followed_of_path {f es l} (path : (c.tree noOracle 0 f).Path es l) : Followed P S n c es l := by
  refine Control.path_tree_induction (motive := fun _ => Followed P S n) (fun _ c final _ x s spell _ small known => ?_)
    (fun _ c es r es' l live first rest ih space x s spell formed small known => ?_) path
  · exact ⟨0, Nat.zero_le _, s, .halt (spell.final final).1 small, (spell.final final).2.symm, known ▸ ⟨rfl, trivial⟩⟩
  obtain ⟨ι, instr, rel⟩ := spell.step (formed.within trivial) live
  obtain ⟨m, asked, step⟩ := rel.path first
  obtain ⟨rfl, known⟩ := known ▸ Dialogue.ask_of_path (ι.fits (spell.inside formed).1) asked es'
  have next : Spell P (numbering P ((flatten P).next x (ι.taken s))) (ι.run s) r.1 := by
    simpa only [flatten, Equiv.apply_symm_apply] using! step.spell.talk _
  have formed' : r.1.WellFormed True 0 (ι.run s).width := next.width ▸ Nat.zero_add r.1.qubits ▸ formed.of_path first
  have fp := (Control.fp_le_space rest).1.trans (le_of_max_le_right space)
  have width : (ι.run s).width ≤ S := next.width ▸ r.1.qubits_le_fp.trans fp
  have ⟨inside, narrow⟩ := next.inside formed'
  obtain ⟨k, hk, s', run, ends⟩ := ih (le_of_max_le_right space) _ _ next formed'
    (small.run (registerBound_le instr) (fun u => (step.writes u).elim (· ▸ small.fp u) (· ▸ r.1.fp_C_le.trans fp))
      width ⟨narrow.trans width, fun j hj => (inside j hj).trans_le width⟩) (ι.widthAfter_request s ▸ known)
  refine ⟨_, ?_, s', .step instr small run, ends⟩
  have := step.paid; have := ((Control.steps_next live).path first).1
  simp only [Cost.add_steps]; omega

/-- A path of `P` in space `S` is a run of the flat program through states within this space. It requests the events of
the path, and it ends with the same store. -/
public theorem runs_flatten {x : List Word} {f es l} (path : (P.tree noOracle 0 0 (.start [n] x) f).Path es l)
    (space : l.2.space ≤ S) (len : x.length ≤ n) : ∃ k ≤ 2 * l.2.steps, ∃ s',
      (flatten P).Runs (·.WithinSpace n (flatten P).mentioned S) (flatten P).first (.start [n] x es) k s' ∧
        s'.store 0 = l.1 ∧ s'.talk.Ended :=
  have fp : (Store.start [n] x).fp ≤ S :=
    (Control.root P 0 id 0 _).fp_C_le.trans ((Control.fp_le_space path).1.trans space)
  followed_of_path path space _ _ (.start [n] x _) (Control.wellFormed_root fun _ => ⟨nofun, nofun⟩)
    (.start len (Nat.le_add_left 2 _) fp) rfl

end Crypto.Complexity.Flat
