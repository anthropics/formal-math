/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Host.Rounds.Trace
import Batteries.Data.BitVec.Lemmas
import QL.Machine.Runs.Halting
import QL.Data.Index.Words
import QL.Machine.Runs.Priced
public import QL.Host.Rounds.Again
public import QL.Host.Device.Views
public import QLStatement.Base.Tie.Run.Strays

/-! # A loop of a text is run to its end by a program that resumes -/

public section

open scoped ENNReal Topology

namespace QL.Machine

open Crypto Crypto.Comp Crypto.Quantum ITree Tape Alg

/-! ## The rounds of a loop of a text -/

section
variable {σ : Type} [Enc σ]

/-- A state is written behind a zero word, without the one with which its string begins, so that `none` is zero; an
output is written behind the word one. -/
@[expose] def roundBits : Option σ ⊕ List Bool → List Bool
  | .inl s => .replicate 64 false ++ (enc s).prefixCode.tail
  | .inr l => true :: .replicate 63 false ++ l

/-- The result of a round, in `b` words. -/
@[expose] def written (b : ℕ) (o : Option σ ⊕ List Bool) : BitVec (64 * b) := word (64 * b) (roundBits o)

variable {b : ℕ}

private theorem nextOf_state (s : Option σ) : nextOf (written b (.inl s)) = .inl (written b (.inl s)) :=
  ite_eq_left (BitVec.eq_of_getLsbD_eq fun i hi => by
    simp [written, getLsbD_word, roundBits, List.getElem?_append_left, hi, -List.reduceReplicate])

private theorem nextOf_output (pos : 0 < b) (o : List Bool) :
    nextOf (written (σ := σ) b (.inr o)) = .inr (bitList (word (64 * b - 64) o)) := by
  rw [nextOf, ite_eq_right fun e => by simpa [written, word, roundBits, pos] using congrArg (·.getLsbD 0) e]
  refine congrArg _ (List.ext_getElem (by simp [bitList]) fun i hi _ => ?_)
  simp [bitList, written, word, roundBits, Nat.add_comm 64]

private theorem Agrees.eq_word {m : ℕ} {o : List Bool} {r : BitVec m} (h : Agrees (bitList (word (64 * b - 64) o)) r)
    (hm : m + 64 ≤ 64 * b) : r = word m o :=
  BitVec.eq_of_getLsbD_eq fun j hj => by
    have within : j < 64 * b - 64 := by omega
    simpa [bitList, word, hj, within] using h j hj (by simpa [bitList])

private theorem written_none : written (σ := σ) b (.inl none) = 0 :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    have zeros : roundBits (σ := σ) (.inl none) = .replicate 66 false := rfl
    rw [written, getLsbD_word, zeros, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> simp

end

/-- Rounds of a loop none of which is interrupted: the loop has returned `a` if the result is `some a`. -/
inductive _root_.QL.Behavior.Whole {E σ α : Type} (B : σ → Behavior E (σ ⊕ α)) : σ → Behavior E α
  | start {s} : Whole B s [] none
  | last {s es a} : B s es (some (.inr a)) → Whole B s es (some a)
  | more {s es s' es' o} : B s es (some (.inl s')) → Whole B s' es' o → Whole B s (es ++ es') o

/-- The body `step` of a loop that starts from `none` keeps the states `live`, if the answers lie in `ans`. -/
structure Looping {S : Interface} {σ : Type} (ans : AllowedAnswers S) (step : Option σ → Alg S (Option σ ⊕ List Bool))
    (live : Option σ → Prop) : Prop where
  start : live none
  keeps : ∀ s, live s → (step s).Sure ans fun o => ∀ s', o = .inl s' → live s'

section
variable {σ : Type} [Enc σ] {S : Interface} {ans : AllowedAnswers S} {law : Laws S}
  {step : Option σ → Alg S (Option σ ⊕ List Bool)} {live : Option σ → Prop} {b : ℕ}

/-- In the mean over the measurements, the computation `g` on a written state is worth at most what the body of the loop
is worth. -/
@[expose] def Means (g : BitVec (64 * b) → Comp noOracle (BitVec (64 * b))) (law : Laws S)
    (step : Option σ → Alg S (Option σ ⊕ List Bool)) (live : Option σ → Prop) : Prop :=
  ∀ s, live s → ∀ (f : BitVec (64 * b) → ℝ≥0∞) x,
    worth emptyLaw (g (written b (.inl s))) (fun r _ => f r) x (Ket.zero 0) ≤
      (step s).wp (law.fn 0) 0 fun o => f (written b o)

/-- The rounds are worth at most what the loop is worth. -/
private theorem T_le_loop {g} (h : Looping ans step live) (pos : 0 < b) (scope : ∀ s, (g s).Scoped 0)
    (lawful : (law.fn 0).Good ans) (mean : Means g law step live) {τ : ℝ≥0∞} {F G : List Bool → ℝ≥0∞}
    (out : ∀ o, F (bitList (word (64 * b - 64) o)) ≤ G o) (n : ℕ) {s : Option σ} (hs : live s) (x ψ) :
    Sys.T ⟨fun r => (g r).map nextOf, ⊤, 1⟩ (drawn emptyLaw) τ (fun o _ => F o) n (written b (.inl s)) (x, ⟨0, ψ⟩) ≤
      (loop step s).wp (law.fn 0) τ G := by
  induction n generalizing s x ψ with
  | zero => exact zero_le
  | succ n ih =>
    let value : Option σ ⊕ List Bool → ℝ≥0∞ := Sum.elim (fun s => (loop step s).wp (law.fn 0) τ G) G
    let bound (r : BitVec (64 * b)) : ℝ≥0∞ := ⨅ (o) (_ : written b o = r ∧ ∀ s', o = .inl s' → live s'), value o
    refine (iInf_le _ trivial).trans (le_trans ?_ (le_wp_loop lawful step G s))
    simp only [Pi.one_apply, Nat.cast_one, mul_one, val_map]
    refine add_le_add_right ((averages_drawn.level.val_le (c := 0) (g := fun r _ => bound r) (scope _) ?_).trans
      ((zero_add _).trans_le (((congrArg (worth emptyLaw · _ x ψ) (fresh_zero _)).symm.trans
        (worth_fresh (scope _))).le.trans ((mean s hs bound x).trans ?_)))) _
    · rintro _ r - ⟨x, top, ψ⟩ (rfl : top = 0)
      refine le_add_left (le_iInf₂ ?_)
      rintro (s' | o) ⟨rfl, next⟩
      · rw [nextOf_state]
        exact ih (next s' rfl) ..
      · rw [nextOf_output pos]
        exact out o
    · exact (wp_mono lawful fun o ho => iInf₂_le o ⟨rfl, h.keeps s hs o ho⟩).trans
        (wp_mono_fn lawful zero_le fun _ _ _ => le_rfl)

end

/-! ## The program -/

namespace Resumes

variable {Ω σ : Type} [DecidableEq Ω] [Enc σ] {ar : Arity Ω Empty} {S : Interface} {ans : AllowedAnswers S}
  {step : Option σ → Alg S (Option σ ⊕ List Bool)} {live : Option σ → Prop} {Q : Prog Ω Empty} {ps : List ℕ}
  {l : List Word} {b N m : ℕ} {g : BitVec (64 * b) → Comp ar.qsig (BitVec (64 * b))} {law : Laws S}

omit [DecidableEq Ω] in
/-- The calls of the recorder are left out. -/
theorem silence {Q : Prog (Adjoin Ω) Empty} {g : BitVec (64 * b) → Comp (recording ar).qsig (BitVec (64 * b))}
    (h : Resumes (recording ar) Q ps l N g) : Resumes ar (silence Q) ps l N fun s => mute (g s) := by
  obtain ⟨c, hc, priced⟩ := h.priced
  exact ⟨h.pos, fun s => scoped_mute (h.scope s), fun s => total_mute (h.total s), c, length_silence ▸ hc,
    fun hV bound => (priced (good_deaf hV) fun n => by simpa only [T_mute, mute_map] using bound n).silence hV⟩

omit [DecidableEq Ω] in
/-- The program needs the qubits of one round. -/
theorem qubitsWithin (h : Resumes ar Q ps l N g) {q : ℕ} (fits : ∀ s, QubitsWithin q 0 (g s)) (n : ℕ) :
    QubitsWithin q 0 (Q.tree ar.qsig 0 0 (.start ps l) n) := by
  obtain ⟨c, -, priced⟩ := h.priced
  have zero := priced (V := tall _ q) (τ := 0) (B := 0) (F := fun _ _ => 0) (μ := 0) level_tall.good fun n =>
    Sys.T_le_of_round _ (P := (· = 0)) (fun s top next e hnext => ⟨trivial, by
      subst e
      have round := val_tall_eq_zero (top := 0) (h.total s) (fits s)
      rw [zero_mul, zero_mul, zero_add, val_map]
      refine (level_tall.val_le (c := 0) (g := fun _ _ => 0) (h.scope s) fun _ r _ μ hμ => ?_).trans_eq
        ((zero_add _).trans round)
      cases nextOf r
      exacts [(hnext _ μ hμ).trans zero_le, zero_le]⟩) n 0 0 rfl
  have cut := qubitsWithin_of_val_tall zero_le ((zero n).trans_lt (by simp))
  rw [Prog.tree, tree_eq_ptree]
  exact cut.bind_leaf fun ⟨o, _⟩ _ le => by cases o; exacts [⟨le, nofun⟩, le]

/-- A program whose rounds show the body of a loop executes the loop. -/
theorem executes {P : Prog (Adjoin Ω) Empty} [Withheld none P] {g : BitVec (64 * b) → Comp (Rec ar) (BitVec (64 * b))}
    {fair} {D : Display S (Sight ar)} (h : Resumes (recording ar) P ps l N g) (hm : m + 64 ≤ 64 * b) (hD : D.Absorbs)
    (start : live none) (traced : ∀ s, live s → Traced fair 0 (g (written b (.inl s))) fun l r =>
      ∃ o, ((step s).Shown D).loose l (some o) ∧ r = written b o ∧ ∀ s', o = .inl s' → live s') :
    Executes ar fair ps l (QL.silence P) ((loop step none).Shown D) fun (r : BitVec m) o => r = word m o := by
  classical
  obtain ⟨c, -, priced⟩ := h.priced
  let turn s := (g s).map nextOf
  refine executes_of_turns (turn := turn) (R := fun r s => r = written b (.inl s) ∧ live s) (s := 0) (M := ⊤)
    (fun s => scopedFrom_map.2 (h.scope s)) (fun _ => hD.shown _) ?_ ⟨written_none.symm, start⟩ ?_
  · rintro _ s ⟨rfl, hs⟩
    have once := traced s hs 0 id (isPlacement_id 0)
    rw [rename_id] at once
    refine (Exhibits.map (once.mono ?_)).anti fun _ _ => path_map.1
    rintro l _ ⟨s' | o, run, rfl, next⟩
    · exact ⟨_, run, nextOf_state s' ▸ .inl ⟨rfl, next s' rfl⟩⟩
    · exact ⟨_, run, nextOf_output (σ := σ) h.pos o ▸ .inr fun _ agrees => agrees.eq_word hm⟩
  · exact priced good_logging T_logging

section
variable {Q : Prog Empty Empty} {g : BitVec (64 * b) → Comp noOracle (BitVec (64 * b))} (h : Resumes .empty Q ps l N g)
  (loops : Looping ans step live) (lawful : (law.fn 0).Good ans) (mean : Means g law step live)
include h loops lawful mean

/-- The run is worth at most what the loop is worth, a round costing `c` steps. -/
private theorem priced_loop : ∃ c : ℕ, Q.length + c + (ps.map Prog.wt).sum ≤ N ∧
    ∀ {τ B : ℝ≥0∞} {F G : List Bool → ℝ≥0∞}, (∀ o, F (bitList (word (64 * b - 64) o)) ≤ G o) →
      (loop step none).wp (law.fn 0) (τ * c) G ≤ B →
        Priced Q ps l ⊤ (drawn emptyLaw) τ (fun o _ => F o) (Seen.start .empty 0) B 0 :=
  h.priced.imp fun _ ⟨short, priced⟩ => ⟨short, fun out worth => priced good_drawn fun n =>
    written_none (σ := σ) ▸ (T_le_loop loops h.pos h.scope lawful mean out n loops.start ..).trans worth⟩

/-- The program halts with probability one, after as many rounds on average as the loop makes. -/
private theorem avg_vegas {B : ℕ} (rounds : (loop step none).wp (law.fn 0) 1 0 ≤ B) :
    Filter.Tendsto (fun n => emptyLaw.avg (m := m) Q ps n l fun _ => 1) .atTop (𝓝 1) ∧
      ∀ n, (emptyLaw.avg (m := m) Q ps n l fun r => r.cost) ≤ ((B + 10) * N : ℕ) := by
  obtain ⟨c, short, priced⟩ := h.priced_loop loops lawful mean
  have scaled : (loop step none).wp (law.fn 0) (1 * c) 0 ≤ c * B := by
    simpa using (wp_smul_le (t := loop step none) (L := law) (c := c) (p := 0) (τ := 1) (f := 0)).trans
      (mul_le_mul_right rounds _)
  have run := priced (τ := 1) (F := 0) (fun _ => le_rfl) scaled
  refine ⟨run.tendsto_avg_halts (p := 0) nofun (by finiteness), fun n => (run.avg_cost_le (p := 0) nofun n).trans ?_⟩
  have round : c * B ≤ B * N := (Nat.mul_comm ..).trans_le (Nat.mul_le_mul_left _ (by omega))
  norm_cast
  nlinarith

open Classical in
/-- An output that the loop does not return does not occur. -/
private theorem avg_eq_zero (hm : m + 64 ≤ 64 * b) {bad : BitVec m → Prop}
    (sure : (loop step none).Sure ans fun o => ¬bad (word m o)) (n : ℕ) :
    (emptyLaw.avg Q ps n l fun r => if bad r.out then 1 else 0) = 0 := by
  obtain ⟨c, -, priced⟩ := h.priced_loop loops lawful mean
  have never : (loop step none).wp (law.fn 0) (0 * c) (fun o => if bad (word m o) then 1 else 0) ≤ 0 := by
    rw [zero_mul]
    exact (wp_mono (g := 0) lawful fun o ho => (ite_eq_right (sure o ho)).le).trans_eq wp_zero
  have shown (o) : (if ∃ r, Agrees (bitList (word (64 * b - 64) o)) r ∧ bad r then 1 else 0 : ℝ≥0∞) ≤
      if bad (word m o) then 1 else 0 := by
    split
    · obtain ⟨_, agrees, isBad⟩ := ‹∃ _, _›
      rw [ite_eq_left (agrees.eq_word hm ▸ isBad)]
    · exact zero_le
  have zero := priced (τ := 0) (F := fun o => if ∃ r, Agrees o r ∧ bad r then 1 else 0) shown never
  refine le_zero_iff.1 ((zero.avg_le_add (p := 0) (τ := 0) (τ' := 0) nofun (by simp) (fun r o _ agrees => ?_) n).trans
    (by simp))
  rw [zero_mul, zero_add]
  split
  exacts [(ite_eq_left ⟨r.out, agrees, ‹_›⟩).ge, zero_le]

end

/-- A program without names that makes the rounds of a loop. -/
theorem lasVegasOn {B q : ℕ} {good : BitVec m → Prop} (loops : Looping ans step live) (lawful : (law.fn 0).Good ans)
    (rounds : (loop step none).wp (law.fn 0) 1 0 ≤ B) (sure : (loop step none).Sure ans fun o => good (word m o))
    (hm : m + 64 ≤ 64 * b) {Q : Prog Empty Empty} {g : BitVec (64 * b) → Comp noOracle (BitVec (64 * b))}
    (h : Resumes .empty Q ps l N g) (fits : ∀ s, QubitsWithin q 0 (g s)) (mean : Means g law step live) :
    LasVegasOn Q ps l ((B + 10) * N : ℕ) q good := by
  classical
  obtain ⟨halts, steps⟩ := h.avg_vegas (m := m) loops lawful mean rounds
  refine ⟨?_, fun T r hr hw => not_not.1 ((outputWeight_le_zero_iff (bad := (¬good ·))).1 ?_ r hr hw), fun T => ?_,
    qubitsOn_iff.2 (h.qubitsWithin fits)⟩
  · have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp halts
    refine this.congr fun T => ?_
    rw [Function.comp, ← ENNReal.toReal_ofReal (outputWeight_nonneg _), ← emptyLaw_avg_ite]
    simp
  · rw [← ENNReal.ofReal_eq_zero, ← emptyLaw_avg_ite]
    exact h.avg_eq_zero (bad := (¬good ·)) loops lawful mean hm (sure.mono fun _ => not_not_intro) T
  · replace steps := steps T
    simp only [← ENNReal.ofReal_natCast] at steps
    rw [emptyLaw_avg fun _ => Nat.cast_nonneg _, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at steps
    simpa using steps

end Resumes

end QL.Machine
