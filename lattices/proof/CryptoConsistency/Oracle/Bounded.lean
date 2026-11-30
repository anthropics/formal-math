/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Classes
import CryptoConsistency.BoundedError.Clock
import CryptoConsistency.BoundedError.Vote
import CryptoConsistency.Hosting.Servers
import CryptoConsistency.Languages.Inclusions
import CryptoConsistency.Oracle.Coherent
import Crypto.Asm.Lift
import Crypto.Words.Memory

/-! # An oracle is replaced by a decider whose error is small

The host hands the coin on, answers a classical query by a call of the decider and a coherent one by its circuit.
The errors add up over the calls. A classical guest asks no coherent query, so its host is classical all the same.
Deciders that never err are linked without circuits (`Oracle/Sure`). -/

namespace Crypto.Complexity

open ITree Crypto.Comp Asm Lang Quantum
open Prog hiding Runs
open Hosting
open scoped PolyBd

namespace Oracles

variable {K L : Language Bool} {d n w : ℕ}

/-! ## The answers, against the oracle -/

/-- The coin is handed on; `a` answers classical queries, `u` coherent ones. -/
abbrev standIn (a : BitVec w → Comp coinArity.qsig (BitVec 1)) (u : Comp noOracle Unit) :
    Handler (guestArity w).qsig coinArity.qsig Unit where
  call
    | none, q, _ => .ask (.call none) q fun y => .done (y, ())
    | some _, q, _ => (a q).map (·, ())
  qcall _ _ := nameless _ u

variable {a : BitVec w → Comp coinArity.qsig (BitVec 1)} {u : Comp noOracle Unit} {ε : ℝ}
  (ha : ∀ q, Scoped 0 (a q)) (hu : Scoped (w + 1) u)

section
include ha hu

theorem scoped_standIn : (standIn a u).Scoped :=
  ⟨fun | none, _, _ => fun _ => rfl | some _, _, _ => scopedFrom_map.2 (ha _), fun _ _ => hu.mapNames _,
    fun _ _ => rfl⟩

variable (hε : 0 ≤ ε) (good : ∀ q, 1 - ε ≤ chance (a q) (verdictBit L (spelled q))) {F : noOracle.QOracle}
  (near : Approx ε (w + 1) (fun _ _ => True) (close F u) (query fun q : BitVec w => verdictBit L (spelled q)))
include hε good near

theorem near_standIn : Handler.Approx ε (fun _ _ => True) ((standIn a u).comp coins) (Oracle.withCoin (member L)) where
  own := rfl
  call
    | none, q, s, _, _ => by
      simp only [Handler.comp, simulate, Oracle.withCoin, place, rename_map, rename_sample, bind_map,
        bind_done_comp, ITree.map_map]
      exact (Coupled.approx (.map (.sample fun f g h => Ex_mono _ fun a => h a a ⟨rfl, trivial⟩))).mono
        (fun _ _ => id) hε
    | some (), q, ⟨(), s⟩, _, _ => by
      obtain rfl : s = [] := by cases s with | nil => rfl | cons e => exact e.name.elim
      refine Approx.of_chance (((scoped_standIn ha hu).comp scoped_coins).call (some ()) q _)
        (·.1 = verdictBit L (spelled q)) (fun _ h => ⟨h, trivial⟩) ((good q).trans_eq ?_)
      simp only [Handler.comp, simulate_map, ITree.map_map, meanUnder]
  qcall _ s t _ := by
    simp only [Handler.comp, Oracle.withCoin, exchange_zero, rename_id, nameless, simulate_mapNames]
    rw [simulate_eq_close F rfl]
    exact .map near

/-- Under answers near the oracle's, the success drops by at most `ε` a call. -/
theorem meanUnder_sub_le_chance {t : Comp (guestArity w).qsig (BitVec 1)} (ht : Scoped 0 t) {T : ℕ}
    (calls : t.CallsWithin (fun _ => 1) T) (b : BitVec 1) :
    meanUnder (Oracle.withCoin (member L)) [] t (fun y => if y = b then 1 else 0) - T * ε ≤
      chance ((simulate (standIn a u) 0 t ()).map (·.1)) b := by
  let pay (y : BitVec 1) : ℝ := if y = b then 1 else 0
  have range y : 0 ≤ pay y ∧ pay y ≤ 1 := by unfold pay; split <;> simp
  have drift := (Approx.simulate (near_standIn ha hu hε good near) hε ht calls (s := ((), [])) (u := [])
    trivial).abs_val_sub_le (f := fun r => pay r.1) (g := fun r => pay r.1) (fun _ => range _) (fun _ => range _)
    (fun _ _ h => by rw [h.1]) (Ket.zero 0)
  replace drift := drift.trans_eq ((congrArg _ (nsq_pi_single ..)).trans (mul_one _))
  rw [chance, mean, meanUnder_simulate _ _ rfl (scoped_standIn ha hu) ht]
  exact sub_le_iff_le_add.2 (neg_le_sub_iff_le_add.1 (abs_le.1 drift).1)

end

/-! ## The linked program -/

/-- A decider of the strings of length `m` answers shorter queries. -/
theorem le_chance_spellings {A : Prog (Adjoin Empty) Empty} {T : ℕ → ℕ} {p : ℕ → ℝ}
    (h : ∀ y : List Bool, p y.length ≤
      chance (A.timed coinArity [y.length] 0 (T y.length) (inputWords y) 1) (verdictBit (spellings L) y))
    {w m : ℕ} (wide : w ≤ m) (q : BitVec w) :
    p m ≤ chance (A.timed coinArity [m] 0 (T m) (toWords q) 1) (verdictBit L (spelled q)) := by
  obtain ⟨z, rfl, same⟩ := exists_padded q wide
  rw [spelled, ← same, timed, Store.start_congr (l' := inputWords z)
    (by simp only [inputWords, wordsNum_toWords, same])]
  exact h z

/-- The lengths of the host: queries are decided above their width. -/
abbrev lengths (d : ℕ) : Lengths := { width := .poly d, server := aboveWidth d }

/-- The linked program: `G` is the guest, `A` the decider, `c` the code of its circuit, which overwrites the registers
of the host, so that they are loaded again. -/
abbrev linked (d : ℕ) (G : Prog (Adjoin Unit) Unit) (A : Prog (Adjoin Empty) Empty) (c : Code Empty Empty) :
    Code (Adjoin Empty) Empty :=
  host (lengths d).load point Option.isNone (fun _ => some ())
    (fun | none => .same none | some _ => answerBy coinArity.emb A) (fun _ => .code (c.seq (lengths d).load).lift) G

/-- It is of the model of guest and decider. -/
theorem admits_linked {k : Model} {G A c} (hG : k.Admits G) (hA : k.Admits A) : k.Admits (linked d G A c).assemble :=
  Model.admits_iff.2 fun e => classical_host (Lengths.classical_load _) (Model.admits_iff.1 hG e)
    (fun | none => id | some _ => classical_answerBy (Model.admits_iff.1 hA e)) trivial

/-- It follows the timed run of the guest under the answers, in polynomially many steps. -/
theorem delivers_linked (G A c) {S T B : ℕ → ℕ} (hS : PolyBd S) (hT : PolyBd T) (hB : PolyBd B) : ∃ B', PolyBd B' ∧
    ∀ (x : List Bool) u, let n := x.length; AnswersAs c n (poly d n) (B n) u →
      let H := standIn (fun q => A.timed coinArity [poly d n + n] 0 (T n) (toWords q) 1) u
      (linked d G A c).assemble.Delivers .steps coinArity.qsig n (inputWords x)
        ((simulate H 0 (G.timed (guestArity (poly d n)) [n] 0 (S n) (inputWords x) 1) ()).map (·.1)) (B' n) := by
  let answer n := callBound 1 ((lengths d).size n) (T n) 0 + (lengths d).size n + 1 + (B n + (lengths d).loadCost n)
  have := (lengths d).polyBd_loadCost; have := (lengths d).polyBd_size
  refine ⟨_, polyBd_hostBound (linked d G A c) 2 .var (lengths d).polyBd_loadCost hS (Bh := answer)
    (by simp only [answer, callBound]; poly_bd), fun x u hu => ?_⟩
  refine Tracks.delivers (tracks_host (ar := guestArity (poly d x.length)) (prepares_load (lengths d) _ _) shaped_guest
    rfl concludes_point (fun _ e => e ▸ delivers_input delivers_timed) rfl nofun fun D _ r =>
      ⟨fun _ => (lengths d).Loaded x.length, r, fun _ _ h => h.toEnding, ?_, fun _ _ D r => .qcode ?_ rfl ⟨r, rfl⟩⟩)
  · rintro (_ | _) q _ D r
    · exact .same ⟨rfl, rfl, rfl⟩ ⟨r, fun _ => Nat.zero_le _⟩
    · exact serves_answerBy shaped_coin rfl le_rfl (show words 1 = 1 by decide) r
        (fun _ e => ⟨_, by rw [e rfl]; exact delivers_timed, rfl⟩) (Nat.le_add_right ..)
  · refine .lift (p₀ := 0) (.partly (.seq_done ((hu D r.host).mono fun _ _ _ ⟨level, hj⟩ =>
      ((lengths d).runs_load level le_top).mono ?_)))
    exact fun _ _ _ ⟨⟨loaded, _⟩, hi⟩ => ⟨loaded, fun _ => by simp only [answer]; omega⟩

end Oracles

open Oracles

variable {k : Model} {K L : Language Bool} {d : ℕ}

/-! ## The success -/

/-- Linking with a decider of error `η ^ 2`: the success drops by `4 η` a step. -/
theorem WonBy.linkAt {p : ℝ} {η : ℕ → ℝ} (pos : ∀ m, 0 ≤ η m) (le : ∀ m, η m ≤ 1) {G : Prog (Adjoin Unit) Unit} {c : ℕ}
    (hG : k.Admits G) (wins : ∀ n x, p ≤ (decisionWith L d K n).successProb G [n] (poly c n) x)
    (sharp : WonBy k (fun m => 1 - η m ^ 2) (decision (spellings L))) :
    WonBy k (fun n => p - poly c n * (4 * η (poly d n + n))) (decision K) := by
  obtain ⟨code, B, hB, coherent⟩ := sharp.answersCoherently d pos
  obtain ⟨A, a, hA, decides⟩ := wonBy_decision.1 (sharp.mono (p' := fun m => 1 - 4 * η m) fun m => by
    nlinarith [pos m, le m])
  obtain ⟨B', hB', yields⟩ := delivers_linked (d := d) G A code (.poly c)
    ((PolyBd.poly a).comp (aboveWidth d).polyBd) hB
  refine wonBy_of_delivers (admits_linked (d := d) (c := code) hG hA) hB' fun x => ?_
  obtain ⟨u, runs, scope, near⟩ := coherent x.length
  have answers := le_chance_spellings (p := fun m => 1 - 4 * η m) (T := poly a) decides
    (Nat.le_add_right (poly d x.length) x.length)
  have withOracle := (wins _ ⟨x, rfl⟩).trans_eq (successProb_decisionWith ..)
  exact ⟨_, yields x u runs, (sub_le_sub_right withOracle _).trans (meanUnder_sub_le_chance (fun _ => A.scoped_timed ..)
    scope (mul_nonneg (by norm_num) (pos _)) answers near (G.scoped_timed ..) (G.within_timed ..) _)⟩

variable {p : ℝ}

/-! For a guest of `T` steps take the error `η ^ 2` with `η ≤ 1 / (60 (T + 1))`: an answer is off by `4 η`, all of them
by `4 η T ≤ 1 / 15`. As `η` is a function of the decider's level `m ≥ n`, the guest's time bound is read at `m`. -/

/-- Deciders with an error below any inverse polynomial replace the oracle at the loss 1/15. -/
theorem WonBy.link (h : WonBy k (fun _ => p) (decisionWith L d K))
    (sharp : ∀ e, WonBy k (fun n => 1 - 1 / (poly e n : ℕ)) (decision (spellings L))) :
    WonBy k (fun _ => p - 1 / 15) (decision K) := by
  obtain ⟨G, c, hG, wins⟩ := h
  obtain ⟨e, he⟩ : ∃ e, ∀ m, (60 * (poly c m + 1)) ^ 2 ≤ poly e m := PolyBd.le_poly (by poly_bd)
  let η m : ℝ := 1 / (60 * (poly c m + 1) : ℕ)
  have le m : η m ≤ 1 := (div_le_one (by positivity)).2 (Nat.one_le_cast.2 (by omega))
  have fine : WonBy k (fun m => 1 - η m ^ 2) (decision (spellings L)) := (sharp e).mono fun m => by
    rw [one_div_pow]
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he m)) 1
  refine (linkAt (fun m => by positivity) le hG wins fine).mono fun n => sub_le_sub_left ?_ p
  have : (poly c n : ℝ) ≤ poly c (poly d n + n) := Nat.cast_le.2 (poly_mono c (Nat.le_add_left ..))
  rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast at *; linarith

/-- Amplify the decider, link it (success ⅔ - 1/15 = ⅗) and amplify the result. -/
public theorem onTrueAnswers_subset_of_bounded (hL : L ∈ PolyTime k (2 / 3)) :
    PolyTime k (2 / 3) (.onTrueAnswers L) ⊆ PolyTime k (2 / 3) := fun _ ⟨_, h⟩ =>
  (h.link (hL.won.onSpelled.clock.vote_const (by norm_num))).amplify (by norm_num) (by norm_num)

end Crypto.Complexity
