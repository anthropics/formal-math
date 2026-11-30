/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Runs.Reports
import Crypto.Machine.Paths
public import QL.Text.Alg.Semantics.Prob
public import QL.Machine.Value.Replay

/-! # The mean over the branches is the worth of the computation -/

public section

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Quantum ITree
open Prog (Store Control)
open scoped ENNReal

variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {K : OracleLaw ar} {P : Prog Ω Empty} {ps : List ℕ}
  {T m : ℕ} {input : List Word}

/-- The sum over the branches against one oracle. -/
private theorem sum_runsWith (O : Oracle ar) (f : BitVec m → ℕ → ℕ → Transcript ar → ℝ≥0∞) :
    ((runsWith P ps T input O m).map fun r => .ofReal r.weight * f r.out r.cost r.space r.side).sum =
      worth (surely O) (P.tree ar.qsig 0 0 (.start ps input) T)
        (fun l x => if startCost(P, ps) + l.2.steps + price x ≤ T then
          f (l.1.result m) (startCost(P, ps) + l.2.steps + price x) (P.length + l.2.space) x else 0)
        [] (Ket.zero 0) := by
  have R : QOracle ar := nofun
  have all := reports_runsWith (P := P) (ps := ps) (T := T) (input := input) (m := m) O R
  rw [← sum_branches_eq_worth O R (Prog.scoped_tree T), Prog.tree, tree_eq_ptree, branches_bind]
  generalize runsWith P ps T input O m = runs, branches O R (ptree ar.qsig 0 T _) _ [] = leaves at all
  induction all with
  | nil => rfl
  | @cons r b _ _ h _ ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons, List.map_append, List.sum_append, h.weight]
    obtain ⟨⟨_ | D, κ⟩, B, x⟩ := b
    · simp [show branches O R abort B x = [] from rfl, h.halted]
    by_cases time : r.cost ≤ T
    · have halted := h.halted.2 ⟨rfl, time⟩
      simp [branches, ← h.cost, time, halted, h.out halted D rfl, h.space, h.side]
    · simp [branches, ← h.cost, time, h.halted]

/-- The mean of a function of output, steps, space and exchanges is the worth of the program's computation, on
the paths that are in time. -/
theorem avg_eq_timely (f : BitVec m → ℕ → ℕ → Transcript ar → ℝ≥0∞) :
    (K.avg P ps T input fun r => f r.out r.cost r.space r.side) =
      worth K (P.tree ar.qsig 0 0 (.start ps input) T)
        (fun l x => if startCost(P, ps) + l.2.steps + price x ≤ T then
          f (l.1.result m) (startCost(P, ps) + l.2.steps + price x) (P.length + l.2.space) x else 0)
        [] (Ket.zero 0) := by
  classical
  rw [← tsum_chance_mul_iSup]
  refine tsum_congr fun y => congrArg _ (iSup_congr fun O => ?_)
  have one := sum_runsWith (P := P) (ps := ps) (T := T) (input := input) O fun r k s x =>
    if x = y then f r k s x else 0
  simp only [mul_ite, mul_zero] at one
  refine one.trans (congrArg (worth _ _ · _ _) (funext₂ fun l x => ?_))
  by_cases x = y <;> simp [only, *]

open Classical in
/-- CONSISTENCY of `coinProb`: words drawn in advance give the probability that a fresh uniform word at each toss
gives. -/
theorem ofReal_coinProb {P : CoinProgram} (A : BitVec m → ℕ → ℕ → Prop) :
    .ofReal (coinProb P ps T input fun r => A r.out r.cost r.space) =
      fairCoin.prob P ps T input fun r => A r.out r.cost r.space := by
  by_cases hP : P.classical
  · rw [coinProb, PMF.ofReal_pr, PMF.toOuterMeasure_apply, OracleLaw.prob, OracleLaw.mean_eq_avg hP,
      avg_eq_timely fun r k s _ => if A r k s then 1 else 0,
      worth_fairCoin_eq_tsum Prog.within_tree (Nat.zero_add T).le]
    refine tsum_congr fun c => ?_
    obtain ⟨r, only, weight⟩ := runsWith_classical hP ps T input (coinTape c) m
    rw [← sum_runsWith _ fun r k s _ => if A r k s then 1 else 0, Set.indicator_apply]
    generalize uniformLaw (Fin T → Word) c = u
    by_cases r.halted <;> by_cases A r.out r.cost r.space <;> simp [*]
  · simp [coinProb, OracleLaw.prob, OracleLaw.mean_eq_zero hP, hP]

/-- Without regard to the time it is at most that worth. -/
theorem avg_le_worth (f : BitVec m → ℕ → ℕ → Transcript ar → ℝ≥0∞) :
    (K.avg P ps T input fun r => f r.out r.cost r.space r.side) ≤
      worth K (P.tree ar.qsig 0 0 (.start ps input) T)
        (fun l x => f (l.1.result m) (startCost(P, ps) + l.2.steps + price x)
          (P.length + l.2.space) x) [] (Ket.zero 0) :=
  (avg_eq_timely f).trans_le (val_drawn_mono_of_price fun _ _ _ _ _ => by dsimp only; split <;> simp)

/-- If every path is in time, it is that worth. -/
theorem avg_eq_worth (h : EndsInTime ar P ps T input)
    (f : BitVec m → ℕ → ℕ → Transcript ar → ℝ≥0∞) :
    (K.avg P ps T input fun r => f r.out r.cost r.space r.side) =
      worth K (P.tree ar.qsig 0 0 (.start ps input) T)
        (fun l x => f (l.1.result m) (startCost(P, ps) + l.2.steps + price x)
          (P.length + l.2.space) x) [] (Ket.zero 0) :=
  (avg_le_worth f).antisymm ((val_drawn_mono_of_price fun es l p ν e =>
    (ite_eq_left (by simpa [e] using h es l p)).ge).trans_eq (avg_eq_timely f).symm)

/-- The same for a function of the output and the exchanges. -/
theorem avg_output (h : EndsInTime ar P ps T input)
    (f : BitVec m → Transcript ar → ℝ≥0∞) :
    (K.avg P ps T input fun r => f r.out r.side) = worth K (P.output ar.qsig ps 0 T input m) f [] (Ket.zero 0) :=
  (avg_eq_worth h fun r _ _ => f r).trans (worth_map ..).symm

/-! The same for the trusted mean -/

theorem mean_output (hP : P.classical)
    (h : EndsInTime ar P ps T input)
    (f : BitVec m → Transcript ar → ℝ≥0∞) :
    (K.mean P ps T input fun r => f r.out r.side) = worth K (P.output ar.qsig ps 0 T input m) f [] (Ket.zero 0) :=
  (OracleLaw.mean_eq_avg hP).trans (avg_output h f)

theorem mean_le_output (f : BitVec m → Transcript ar → ℝ≥0∞) :
    (K.mean P ps T input fun r => f r.out r.side) ≤ worth K (P.output ar.qsig ps 0 T input m) f [] (Ket.zero 0) :=
  OracleLaw.mean_le_avg.trans ((avg_le_worth fun r _ _ => f r).trans_eq (worth_map ..).symm)

open Classical in
theorem prob_eq_worth (hP : P.classical) (h : EndsInTime ar P ps T input)
    (A : BitVec m → Transcript ar → Prop) :
    (K.prob P ps T input fun r => A r.out r.side) =
    worth K (P.tree ar.qsig 0 0 (.start ps input) T) (fun l x => if A (l.1.result m) x then 1 else 0) [] (Ket.zero 0) :=
  (OracleLaw.mean_eq_avg hP).trans (avg_eq_worth h fun r _ _ x => if A r x then 1 else 0)

theorem avg_le {f : RunOutcome ar m → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ r, f r ≤ c) : K.avg P ps T input f ≤ c :=
  (OracleLaw.avg_mono h).trans ((avg_le_worth fun _ _ _ _ => c).trans (worth_le fun _ _ _ _ => le_rfl))

theorem mean_le {f : RunOutcome ar m → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ r, f r ≤ c) : K.mean P ps T input f ≤ c :=
  OracleLaw.mean_le_avg.trans (avg_le h)

theorem prob_le_one {A : RunOutcome ar m → Prop} : K.prob P ps T input A ≤ 1 := mean_le fun _ => by split <;> simp

/-- CONSISTENCY of `coinProb`, in real numbers: it is the probability with a fresh uniform word at each toss. -/
theorem coinProb_eq {P : CoinProgram} (A : BitVec m → ℕ → ℕ → Prop) :
    (coinProb P ps T input fun r => A r.out r.cost r.space) =
      (fairCoin.prob P ps T input fun r => A r.out r.cost r.space).toReal := by
  rw [← ofReal_coinProb]
  exact (ENNReal.toReal_ofReal (PMF.pr_nonneg ..)).symm

/-- The same as time goes on. -/
theorem ofReal_iSup_coinProb {P : CoinProgram} (A : ∀ m, BitVec m → ℕ → ℕ → Prop) :
    .ofReal (⨆ N, coinProb (m := N) P ps N input fun r => A N r.out r.cost r.space) =
      ⨆ N, fairCoin.prob (m := N) P ps N input fun r => A N r.out r.cost r.space := by
  simp only [coinProb_eq (A _), ← ENNReal.toReal_iSup fun _ => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one]
  exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (iSup_le fun _ => prob_le_one))

/-- What follows from an almost sure event is almost sure. -/
theorem prob_eq_one_of_imp {A B : RunOutcome ar m → Prop} (h : K.prob P ps T input A = 1) (imp : ∀ r, A r → B r) :
    K.prob P ps T input B = 1 := prob_le_one.antisymm (h.ge.trans (OracleLaw.prob_mono imp))

/-- A program that halts has total weight one. -/
theorem avg_const (h : Ceases ar P ps T input) (c : ℝ≥0∞) : (K.avg (m := m) P ps T input fun _ => c) = c :=
  (avg_eq_worth h.timely fun _ _ _ _ => c).trans (worth_const (ceases_iff.1 h).total c)

theorem mean_const (h : HaltsWith ar P ps T input) (c : ℝ≥0∞) : (K.mean (m := m) P ps T input fun _ => c) = c :=
  (OracleLaw.mean_eq_avg h.1).trans (avg_const h.2 c)

omit [DecidableEq Ω] in
/-- The paths that count are paths on the fuel `n'`, if it is larger or covers their steps. -/
theorem val_tree_le_of_fuel {w n n' : ℕ} {c : Control Ω Empty Unit} {f : Store × Cost → Seen ar → ℝ≥0∞}
    (h : n ≤ n' ∨ ∀ l μ, n' < l.2.steps → f l μ = 0) (μ) :
    val (drawn K) (c.tree ar.qsig w n) f μ ≤ val (drawn K) (c.tree ar.qsig w n') f μ :=
  val_le_of_paths fun _ l path ν pos =>
    ⟨l, Control.path_tree_of_le path (h.imp_right fun late => not_lt.1 (mt (late l ν) pos)), fun _ => le_rfl⟩

/-- More time lets more branches halt. -/
theorem avg_mono_time {T' : ℕ} (h : T ≤ T') (f : BitVec m → ℕ → Transcript ar → ℝ≥0∞) :
    (K.avg P ps T input fun r => f r.out r.cost r.side) ≤ K.avg P ps T' input fun r => f r.out r.cost r.side := by
  rw [avg_eq_timely fun r k _ => f r k, avg_eq_timely fun r k _ => f r k]
  refine (val_tree_le_of_fuel (.inl h) _).trans (val_mono good_drawn (fun _ _ _ _ => ?_) _)
  dsimp only
  split
  exacts [(ite_eq_left (le_trans ‹_› h)).ge, zero_le]

/-! ## The run that is cut off -/

variable {n p : ℕ}

theorem avg_eq_val_cutRun (f : BitVec m → ℕ → ℕ → Transcript ar → ℝ≥0∞) :
    (K.avg P ps n input fun r => f r.out r.cost r.space r.side) =
      val (drawn K) (cutRun ar P ps 0 n input) (fun l μ => l.1.elim 0 fun D =>
        if startCost(P, ps) + l.2.steps + price μ.1 ≤ n then
          f (D.result m) (startCost(P, ps) + l.2.steps + price μ.1) (P.length + l.2.space) μ.1
        else 0) (Seen.start ar 0) := by
  rw [avg_eq_timely, worth, Prog.tree, tree_eq_ptree, val_bind]
  congr 1; funext ⟨o, κ⟩ μ
  cases o <;> rfl

/-- The mean of a function of output, steps and exchanges is at most the value of a bound `g` at the leaves. -/
theorem avg_le_val (hp : ∀ o, ar.price o ≤ p) {f : BitVec m → ℕ → Transcript ar → ℝ≥0∞}
    {g : Option Store × Cost → Seen ar → ℝ≥0∞} (h : ∀ es D κ k μ, (cutRun ar P ps 0 n input).Path es (some D, κ) →
      k ≤ startCost(P, ps) + (p + 1) * κ.steps → f (D.result m) k μ.1 ≤ g (some D, κ) μ) :
    (K.avg P ps n input fun r => f r.out r.cost r.side) ≤
      val (drawn K) (cutRun ar P ps 0 n input) g (Seen.start ar 0) := by
  rw [avg_eq_val_cutRun fun r k _ => f r k]
  refine val_drawn_mono_of_price fun es ⟨o, κ⟩ path μ paid => ?_
  obtain _ | D := o
  · exact zero_le
  have calls := (weight_le_steps hp _ n).path path
  refine le_trans (by dsimp only [Option.elim]; split <;> simp)
    (h es D κ (startCost(P, ps) + κ.steps + price μ.1) μ path ?_)
  rw [paid, Nat.add_mul]
  simp only [price_nil] at *; omega

end QL.Tape
