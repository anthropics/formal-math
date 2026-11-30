/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Branches.Seen
public import QL.Quantum.Texts.Jobs.Closing

/-! # A quantum program executes its text -/

public section

namespace QL.Machine

open Crypto

/-- The device for circuits shows its runs, for all sizes of the program, which makes `n` rounds on one wire; a call
takes `400 n + 400` rows of the heap. -/
theorem shownBy_jobView {L M n T K B : ℕ} (hB : B ≤ n) :
    (jobView B).ShownBy (gateNoting.served L M n T K) ((), (), (), (), ()) 0 (400 * n + 400) :=
  View.shownBy_echo (Q := Job) (B := Job.behavior) (k' := hostRows n) Job.raw_injective
    (fun _ _ => enc_bits _) rfl (by unfold hostRows; omega) den_host
    (fun _ _ _ _ _ fits good points room => Job.echoed (fits.mono hB) good points room _) fun J _ s shown =>
      ⟨shown.elim (nomatch ·.2) fun ⟨_, run, same⟩ => ⟨_, rfl, same s rfl ▸ run.1⟩, Behavior.to_framed shown⟩

namespace FollowsCirc

variable {c : BinaryTree} {a : ℕ × ℕ} {input : List Word} {L E N m : ℕ} {P : Prog Empty Empty} {ps : List ℕ}
  {t : Alg circSig (List Bool)} (h : FollowsCirc c a input L E t)
  (hP : PlaysAll P ps (hosted c) L (roundsAt a L) N)
  (wf : t.Asks circLaws.ans fun J => ∀ g ∈ J.gates, g.WF)
include h hP wf

private theorem played : ∃ n, roundsAt a L + L ≤ n ∧ t.Asks circLaws.ans (Job.Fits (roundsAt a L)) ∧
    (jobView (roundsAt a L)).Played P ps input n (start L input) (hosted c ⫶ .nil) :=
  have ⟨n, hn, plays⟩ := hP
  ⟨n, hn, fun J o => (Job.fits_size (wf J o)).mono (h.2 J o),
    (plays input).2.played fun _ _ _ => shownBy_jobView (by omega)⟩

/-- The program executes the text, which makes at most `E` calls and rounds in every execution. -/
theorem executes (hm : m ≤ 64 * L) (events : t.events (.on circLaws.ans) ≤ E) :
    Executes .empty ⊤ ps input P (t.Shown jobDisplay) fun (r : BitVec m) y =>
      r = word m y ∧ t.Out circLaws.ans y :=
  have ⟨_, _, fits, run⟩ := h.played hP wf
  h.1.executes (V := jobView _) run (by omega) closed_jobCall fits (by omega) events

end FollowsCirc

end QL.Machine
