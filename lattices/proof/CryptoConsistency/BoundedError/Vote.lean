/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Deciding
import CryptoConsistency.Hosting.Servers
import CryptoConsistency.Languages.Inclusions
import Crypto.Lang.Lib.Vec
import Crypto.Lang.Program.Surface
import Crypto.Probability.Majority

/-! # The majority of repeated runs makes the error small

The voter asks an oracle many times about its input; linking puts the decider in the place of the oracle. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Lang Quantum Hosting
open scoped PolyBd

namespace Voting

/-! ## The voter -/

/-- Ask about `x`, and count the answer 1; the count is capped at `r` to fit its type. -/
proc trial {n r : ℕ} (size (words n) r) (in x : bits n) (var count : idx (r + 1)) (var z : vec (words n) × vec 1)
    using (askArity n).qsig :=
  copy x z.1
  ask () z
  if z.2[0] ≠ 0 then count := count + 1 - (count + 1 - r)

/-- The majority of `r` answers. -/
proc vote {n r : ℕ} (size (words n) r) (in x : bits n) (var z : vec (words n) × vec 1)
    using (askArity n).qsig :=
  var count : idx (r + 1) := 0
  for _i in range r do (trial (n := n) (r := r)) x count z
  if r < 2 * count then z.2[0] := 1 else z.2[0] := 0

/-- The program that takes the majority of `r` answers about its input. -/
def voter (r : LenExpr) : PolyProgram (fun n => (askArity n).qsig) (fun _ => []) fun _ => 1 where
  main n := main% (size (words n) (r.eval n)) (in x : bits n) (var z : vec (words n) × vec 1) =>
    (vote (n := n) (r := r.eval n)) x z
    return z.2
  poly := by have := r.polyBd; poly_stmt
  sizes := by have := r.polyBd; poly_static

/-! ## Its result when a computation answers -/

variable {n r : ℕ}

/-- The trials are made by `t`. -/
abbrev triedBy (t : BitVec n → Comp coinArity.qsig (BitVec 1)) :
    Handler (askArity n).qsig coinArity.qsig Unit :=
  answeredBy fun _ => t

/-- A loop whose turns add one to a count, bounded by `N`, with probability `p`. -/
theorem mean_forM {σ : Type} {f : Fin r → σ → Comp coinArity.qsig σ} (scope : ∀ i s, Scoped 0 (f i s)) {count : σ → ℕ}
    {N : ℕ} {p : ℝ} (le : ∀ s, count s ≤ N) (turn : ∀ i s (g : ℕ → ℝ),
      (mean (f i s) fun s' => g (count s')) = p * g (min (count s + 1) N) + (1 - p) * g (count s)) (s : σ) (g : ℕ → ℝ) :
    (mean (forM f s) fun s' => g (count s')) = binomialMean p r fun k => g (min (count s + k) N) := by
  induction r generalizing s with
  | zero => simp [binomialMean, le]
  | succ r ih =>
    simp only [forM_succ, mean_bind (scope 0 s), ih (fun i => scope i.succ) fun i => turn i.succ]
    rw [turn 0 s fun c => binomialMean p r fun k => g (min (c + k) N), binomialMean]
    congr 3; funext k; congr 1; omega

variable {t : BitVec n → Comp coinArity.qsig (BitVec 1)} {x : BitVec n}

theorem mean_trial (tot : (t x).Total) (count z) (g : ℕ → ℝ) :
    (mean (simulate (triedBy t) 0 (⟦trial (r := r)⟧ { x := wordsOfBits _ x } { count, z }) ()) fun s => g s.1.1.1) =
      chance (t x) 1 * g (min (count + 1) r) + (1 - chance (t x) 1) * g count := by
  run_proc [trial, bitsOfWords_words]
  simp only [simulate, Nat.add_zero, place_zero, bind_done_comp, meanUnder_map]
  refine (mean_bit tot _).trans ?_
  rw [ite_eq_left (by simp only [wordsOfBits]; decide), ite_eq_right (by simp [wordsOfBits])]
  congr 3; dsimp only; omega

theorem mean_vote (tot : (t x).Total) (scope : ∀ q, Scoped 0 (t q)) (hr : 0 < r) (z) (g : BitVec 1 → ℝ) :
    (mean (simulate (triedBy t) 0 (⟦vote (r := r)⟧ { x := wordsOfBits _ x } { z }) ())
      fun s => g (bitsOfWords 1 s.1.1.2)) =
      binomialMean (chance (t x) 1) r fun k => g (if r < 2 * k then 1 else 0) := by
  have answers : (triedBy t).Scoped := ⟨fun _ q _ => scopedFrom_map.2 (scope q), fun _ _ => rfl, fun _ _ => rfl⟩
  run_proc [vote]
  rw [simulate_map, simulate_forM (w := 0) _ fun _ _ => scopedFrom_map.2 (Stmt.isScoped (Q := []) ..), mean,
    meanUnder_map]
  refine .trans (congrArg _ (funext fun s => ?_)) ((mean_forM (N := r) (count := fun s => s.1.1.1)
    (p := chance (t x) 1) (fun _ _ => ?_) (fun s => Nat.le_of_lt_succ s.1.1.2) (fun _ s g => ?_) _
    fun k => g (if r < 2 * k then 1 else 0)).trans (congrArg _ (funext fun k => ?_)))
  · split <;> simp [bitsOfWords] <;> rfl
  · exact Scoped.simulate answers (scopedFrom_map.2 (Stmt.isScoped (Q := []) ..)) _
  · rw [simulate_map, mean, meanUnder_map]
    exact mean_trial tot ..
  · exact congrArg g (if_congr (by dsimp only; omega) rfl rfl)

/-- The majority is right if each answer is with probability `1 / 2 + δ`. -/
theorem le_mean_vote (tot : (t x).Total) (scope : ∀ q, Scoped 0 (t q)) (hr : 0 < r) (z) {b : BitVec 1} {δ : ℝ}
    (gap : 0 < δ) (each : 1 / 2 + δ ≤ chance (t x) b) : 1 - 1 / (4 * δ ^ 2 * r) ≤
      mean (simulate (triedBy t) 0 (⟦vote (r := r)⟧ { x := wordsOfBits _ x } { z }) ())
        fun s => if bitsOfWords 1 s.1.1.2 = b then 1 else 0 := by
  rw [mean_vote tot scope hr z fun y => if y = b then 1 else 0]
  refine (le_binomialMean_majority (b := b = 1) hr (chance_mem ..) gap
    ((each.trans_eq (mean_bit tot _)).trans_eq ?_)).trans_eq
    (congrArg _ (funext fun k => ?_))
  all_goals rcases b.eq_zero_or_eq_one with rfl | rfl <;> simp

/-! ## The decider in the place of the oracle -/

theorem timed_voter (r : LenExpr) : ∃ c, ∀ x : List Bool, ∃ z,
    (voter r).program.prog.timed (askArity x.length) [x.length] 0 (poly c x.length) (inputWords x) 1 =
      (⟦vote (r := r.eval x.length)⟧ { x := wordsOfBits _ (.ofBoolListLE x) } { z }).map
        fun s => bitsOfWords 1 s.1.2 := by
  obtain ⟨c, timed⟩ := (voter r).exists_timed (ar := askArity) (fun _ => rfl) fun _ => prices_ask
  refine ⟨c, fun x => ?_⟩
  rw [poly, (timed _).2 _ _ le_rfl]
  run_proc [voter, PolyProgram.program, Main.den]
  refine ⟨_, congrArg (fun y => map _ (⟦vote⟧ ((), (), y, ()) _)) ?_⟩
  exact .trans (by simp [inputWords]) (read_memOf_words _)

/-- An inverse polynomial lies below a positive constant. -/
public theorem exists_one_div_poly_le {ε : ℝ} (pos : 0 < ε) : ∃ e, ∀ n, 1 / (poly e n : ℕ) ≤ ε :=
  have ⟨e, small⟩ := exists_nat_one_div_lt pos
  ⟨e + 1, fun _ => .trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_add_left ..)) small.le⟩

end Voting

open Voting

variable {k : Model} {K : Language Bool}

/-- An inverse polynomial advantage over guessing gives an error below any inverse polynomial. -/
public theorem SolvedBy.vote {g : ℕ} (h : SolvedBy k (fun n => 1 / 2 + 1 / (poly g n : ℕ)) (decision K)) (e : ℕ) :
    WonBy k (fun n => 1 - 1 / (poly e n : ℕ)) (decision K) := by
  obtain ⟨A, a, kind, within, good⟩ := solvedBy_decision.1 h
  let r : LenExpr := .mul (.pow (.poly g) 2) (.poly e)
  obtain ⟨c, timed⟩ := timed_voter r
  let X : Lengths := { width := .var, server := .var }
  obtain ⟨B, hB, linked⟩ := tracks_served X (fun _ : Unit => false) (fun _ : Unit => ()) (voter r).program.prog
    coinArity.emb (fun _ => A) (.poly c) (.poly a)
  refine wonBy_of_delivers
    (P := (served X (fun _ => false) (fun _ => ()) (voter r).program.prog coinArity.emb fun _ => A).assemble)
    (kind.imp fun cl => classical_served ((voter r).program.classical rfl) fun _ => cl) hB fun x => ?_
  let n := x.length
  let t (q : BitVec n) := A.timed coinArity [n] 0 (poly a n) (toWords q) 1
  have run := linked (b := 1) (ar' := askArity n) (a := fun _ => t) rfl rfl shaped_coin shaped_ask rfl
    (delivers_input (x := x) delivers_timed) fun _ _ _ e => by rw [e rfl]; exact delivers_timed
  refine ⟨_, run.delivers, ?_⟩
  obtain ⟨z, vote⟩ := timed x
  have pos := poly_pos e n
  have gap := poly_pos g n
  rw [chance, mean, meanUnder_map, vote, simulate_map, meanUnder_map]
  refine .trans (sub_le_sub_left ?_ 1) (le_mean_vote (t := t) (r := poly g n ^ 2 * poly e n)
    ((within n).total_timed trivial 1) (fun _ => A.scoped_timed ..) (by positivity) z (by positivity) (good x))
  rw [Nat.cast_mul, Nat.cast_pow, show 4 * (1 / (poly g n : ℝ)) ^ 2 * (poly g n ^ 2 * poly e n) = 4 * poly e n by
    field_simp]
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- So does a constant advantage. -/
public theorem SolvedBy.vote_const {p : ℝ} (hp : 1 / 2 < p) (h : SolvedBy k (fun _ => p) (decision K)) (e : ℕ) :
    WonBy k (fun n => 1 - 1 / (poly e n : ℕ)) (decision K) :=
  have ⟨g, small⟩ := exists_one_div_poly_le (sub_pos.2 hp)
  vote (g := g) (h.mono fun n => by linarith [small n]) e

end Crypto.Complexity
