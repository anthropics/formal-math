/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Device
import QL.Quantum.Texts.Jobs.Closing
public import QL.Host.Device.Carries
public import QL.Machine.Recorded.Silence
import QL.Poly.Tactic.Reuse.Unpack

/-! # Programs that carry out algorithms with long circuits -/

public section

namespace QL.Long

open QL.BinaryTree Machine
open scoped ENNReal

/-! ## The device answers a stream by its law -/

section Device

open Crypto Crypto.Lang ITree

/-- The streams with the bound `B`, of `M` orders on `W` cells, are run. -/
noncomputable abbrev service (B M W : ℕ) : Service Arity.empty runSig := sampling runLaws runAns (Stream.Fits B M W)

variable {M R T K : ℕ} {m : Mem.Val M} {g : Heap}

/-- The words that `sample` leaves spell an answer with the law of the stream. -/
theorem acts_sample {J : Stream} (fits : J.Fits (R + 1) T K) (h : Good m g) {c : Fin M → Word}
    (hc : g.Pts c J.code) (room : g.top + 15 * (R + 1) + 3 ≤ M) :
    ∃ (ι : Type) (_ : Fintype ι) (amp : ι → ℂ)
      (w : ι → Ctx.Val [.vec (R + 1), .vec (R + 1), .vec ((R + 1) * 3)]),
      Comp.Acts 0 (Comp.close nofun (⟦sample M (R + 1) T (K + 1) (coreOf M R T K)⟧
        ((), (), (), (), c, m.top, m.A, m.B, fun _ => (1 : Word), ())
        (spelt (R + 1) J.state, mask (R + 1) J.state.length, fun _ => (0 : Word), ()))) (fun i => amp i • 1) w ∧
      ∀ f : List Bool → ℝ≥0∞, ∑' o, J.law o * f o = ∑ i, .ofReal (‖amp i‖ ^ 2) * f (answerOf J.reports J.b (w i)) := by
  obtain ⟨t, grows, tidy, law⟩ := fits.exists_plot
  have hb := fits.1
  obtain ⟨low, wide, near, den⟩ :=
    den_sample_of_grows (Θ := noOracle) (n := R + 1) (K := K + 1) R.succ_pos K.succ_pos h hc room
    hb grows (tidy.mono (by gcongr; omega))
  obtain ⟨ι, _, amp, s, y, acts, means⟩ := Plot.acts_run (Θ := noOracle) (F := nofun) (by omega) wide near
    (r := fun s => (spelt (R + 1) s, mask (R + 1) s.length, fun _ : Fin ((R + 1) * 3) => (0 : Word), ()))
    (f := fun a l => (a.1, a.2.1, fun i : Fin ((R + 1) * 3) => bitW (l.getD i false), ())) fun _ => mem_finalReads
  refine ⟨ι, _, amp, _, by rw [den]; exact acts, fun f => ?_⟩
  have near (y : ℕ → Bool) (s) {y'} (same : ∀ k < J.b, y' (false, 3 * k) = y (3 * k)) : J.answer s y' =
      J.answer s fun w => decide (w.2 < limit (R + 1) ((R + 1) * 3) (K + 1)) && y w.2 := by
    refine congrArg (bif J.reports then _ else ·) (List.map_congr_left fun w hw => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    have := List.mem_range.1 hk
    simp [same k this, show 3 * k < limit (R + 1) ((R + 1) * 3) (K + 1) by omega]
  rw [← law, funext₂ fun s y => congrArg f (near (fun q => y (false, q)) s fun _ _ => rfl),
    ← means fun s y => f (J.answer s fun w => y w.2)]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (congrArg f ?_)
  rw [answerOf_eq hb (y := fun w => y i w.2) _ _ _ fun k hk => getD_finalReads (by omega)]
  exact (near (y i) _ (y' := fun w => y i w.2) fun _ _ => rfl).symm

private theorem renderedBy_host {L B : ℕ} (hB : B ≤ R) :
    (service B T K).RenderedBy (host L M R T K) ((), (), (), (), ()) 0 (400 * R + 400) := by
  refine sampling_renderedBy
    (d := fun s => ⟦hostWith M (R + 1) T (K + 1) (coreOf M R T K)⟧ ((), (), (), (), s, ()))
    (fun w => ?_) (fun J s out m g h hs room _ y path => ?_) fun J s out m g fits h hs room => ?_
  · unpack w
    run_proc [coreOf, host, hostOf]
  all_goals obtain ⟨c, φ, code, den, stored⟩ := den_hostWith (S := coreOf M R T K) h hs (by omega) out
  · obtain ⟨y, -, rfl⟩ := path_map.1 (den ▸ path :)
    obtain ⟨g', h', ext, answer⟩ := stored y
    exact ⟨_, g', (length_answerOf _).trans_le ((min_le_left ..).trans (un_ofUnary _).le), h', ext.mono (by omega),
      enc_bits _ ▸ answer⟩
  · rw [den]
    simp only [InterfaceCode.q, Stream.raw, hd_cons, tl_cons, unbits_bits, un_bits, un_ofUnary,
      raised_enc] at stored code ⊢
    obtain ⟨ι, _, amp, w, sampled, law⟩ := acts_sample (fits.mono (hB.trans R.le_succ) le_rfl le_rfl) h code (by omega)
    refine ⟨ι, _, amp, fun i => φ (w i), fun i => answerOf J.reports J.b (w i), J.law, rfl, ?_, fun i => ?_,
      fun f => (law f).ge⟩
    · rw [Comp.close_map]
      exact (sampled.map φ :)
    · obtain ⟨g', h', ext, answer⟩ := stored (w i)
      exact ⟨g', h', ext.mono (by omega), enc_bits _ ▸ answer⟩

/-- The program at a level that packs four numbers, without its marks. -/
theorem obeys_program (c : BinaryTree) {a b j L : ℕ} (h : Packs a b j L) (hc : 3 * textSize c + 5 ≤ 2 ^ j)
    {μ : ℕ → Word} {l : List Word} (hμ : ∀ i < L, μ i = l.getD i 0) :
    Obeys (service (2 ^ j) (2 ^ a) (2 ^ b)) 0 (2 ^ 78 * ((2 ^ j) ^ 6 * 2 ^ b)) (mid.eval (packed a b j L)) (start L l)
      (c ⫶ nil) (mute (ar := .empty) (noting.den c (packed a b j L) μ)) := by
  obtain ⟨acts, cells, rounds, words⟩ := h.eval
  have obeys := Device.obeys_mute (D := device) (c := c) (μ := μ) (l := l) (renderedBy_host (B := 2 ^ j) (by omega))
    (Device.ancillas_handler (D := noting) h) (by omega) (words.symm ▸ hμ)
  rwa [acts, cells, words] at obeys

end Device

/-! ## Algorithms -/

open Crypto (Prog Word)

/-- The program carries out the algorithm `t` within `N` steps and on `s` qubits, and writes `O` words. -/
abbrev Carries (P : Prog Empty Empty) (ps : List ℕ) (input : List Word) (O E N s : ℕ) (t : Alg runSig (List Bool)) :
    Prop := Machine.Carries runLaws runAns runLaws.ans P ps input O E N s t

end QL.Long
