/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Arities
public import Crypto.Spec.Solves
public import Crypto.World.Close
public import Crypto.World.Mean
public import Crypto.World.Payoff

/-! # The probability of a verdict

The statements have `Problem.successProb` and `Machine.outProb`. The proofs use one notion, the mean of a function at
the result of a computation whose names are answered by a handler (`meanUnder`). -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog Quantum

variable {K : Language Bool}

/-! ## Verdicts -/

open Classical in
/-- The verdict is the truth value of membership. -/
public theorem verdictBit_eq (x : List Bool) : verdictBit K x = .ofBool (decide (x ∈ K)) := by
  by_cases x ∈ K <;> simp [verdictBit, *]

open Classical in
/-- The verdict as a string. -/
public theorem bitList_verdictBit (x : List Bool) : bitList (verdictBit K x) = [decide (x ∈ K)] := by
  by_cases x ∈ K <;> simp [bitList, verdictBit, *]

/-- A language is determined by its verdicts. -/
public theorem eq_of_verdictBit_eq {L : Language Bool} (h : ∀ x, verdictBit K x = verdictBit L x) : K = L :=
  Set.ext fun x => by simpa only [verdictBit_eq, BitVec.ofBool_eq_iff_eq, decide_eq_decide] using! h x

/-- Every function to one bit is the verdict of a language. -/
public theorem verdictBit_setOf (g : List Bool → BitVec 1) (x : List Bool) : verdictBit {x | g x = 1} x = g x := by
  unfold verdictBit; split
  · next h => exact Eq.symm h
  · next h => exact ((g x).eq_zero_or_eq_one.resolve_right h).symm

/-! ## Programs without oracles -/

/-- There is nothing to answer. -/
public noncomputable abbrev noAnswers : Handler noOracle world (Transcript Arity.empty) :=
  Oracle.handler (ar := .empty) nofun nofun

section
variable {P : Prog Empty Empty} {T m : ℕ} {x : List Bool}

/-- Without names the mean is a value of the computation itself. -/
public theorem meanUnder_noAnswers {α : Type} (F) (t : Comp noOracle α) (f : α → ℝ) :
    meanUnder noAnswers [] t f = val ((close F t).map f) (Ket.zero 0) := by
  rw [meanUnder, simulate_eq_close F rfl, map_map]

/-- The probability of a result as a mean. -/
public theorem outProb_eq_mean (y : BitVec m) : Machine.outProb P T x y =
    meanUnder noAnswers [] (P.timed .empty [x.length] 0 T (inputWords x) m) fun r => if r = y then 1 else 0 :=
  haltedPayoff_run_eq (pay := fun r => if r.1 = y then 1 else 0) ..

/-- If the program halts in time, weights of total 1 that bound the probabilities of its results are these. -/
public theorem outProb_eq_of_le (h : P.Within .empty [x.length] 0 T) {μ : BitVec m → ℝ} (one : ∑ y, μ y = 1)
    (le : ∀ y, Machine.outProb P T x y ≤ μ y) (y : BitVec m) : Machine.outProb P T x y = μ y := by
  refine (Finset.sum_eq_sum_iff_of_le fun y _ => le y).1 ?_ y (Finset.mem_univ y)
  rw [one, ← meanUnder_one (H := noAnswers) [] nofun nofun (h.total_timed (input := inputWords x) trivial m)]
  simpa [outProb_eq_mean, meanUnder] using (val_map_sum (fun _ => 1)
    (simulate noAnswers 0 (P.timed .empty [x.length] 0 T (inputWords x) m) [])
    (fun y r => if r.1 = y then 1 else 0) (Ket.zero 0)).symm

end

/-! ## Computations with the coin -/

/-- The coin, drawn afresh. -/
public noncomputable abbrev coins : Handler coinArity.qsig world (Transcript Arity.empty) :=
  Oracle.withCoin (ar := .empty) nofun

/-- The mean over the coins. -/
public noncomputable abbrev mean {α : Type} (t : Comp coinArity.qsig α) (f : α → ℝ) : ℝ := meanUnder coins [] t f

/-- The probability of the result `b`. -/
public noncomputable abbrev chance {m : ℕ} (t : Comp coinArity.qsig (BitVec m)) (b : BitVec m) : ℝ :=
  mean t fun y => if y = b then 1 else 0

section
variable {α β : Type} {t : Comp coinArity.qsig α}

/-- The coin touches no qubit. -/
public theorem scoped_coins : coins.Scoped := ⟨fun | none, _, _ => fun _ => rfl, nofun, nofun⟩

/-- Whatever else a handler does, if it draws the coin afresh it gives the same mean. -/
public theorem meanUnder_coin {σ : Type} {H : Handler coinArity.qsig world σ} (own : H.own = 0)
    (coin : ∀ q s, H.call none q s = (sample (uniform Word)).map (·, s)) (s : σ) (f : α → ℝ) :
    meanUnder H s t f = mean t f := by
  suffices ∀ top, simulate H top t s = (simulate coins top t []).map fun r => (r.1, s) by
    rw [meanUnder, this, map_map]; rfl
  induction t with
  | done => exact fun _ => rfl
  | ask e q k ih =>
    intro top
    cases e
    case call o =>
      obtain _ | ⟨⟨⟩⟩ := o
      simp only [simulate, coin, own, Oracle.withCoin, place, rename_map, bind_map, map_bind, ih]
    case qcall o | idle o => exact o.elim
    case abort => exact (ask_abort ..).symm
    all_goals simp only [simulate, own, Oracle.withCoin, map_ask, ih]

/-- The coin is a uniform word. -/
public theorem mean_coin (q) (k : Word → Comp coinArity.qsig α) (f : α → ℝ) :
    mean (.ask (.call none) q k) f = Ex (uniform Word) fun w => mean (k w) f := by
  simp only [meanUnder, simulate, Oracle.withCoin, place, rename_map, rename_sample, bind_map, map_bind, val_sample]

/-- What follows a computation that returns its qubits is independent of it. -/
public theorem mean_bind (ht : Scoped 0 t) (k : α → Comp coinArity.qsig β) (f : β → ℝ) :
    mean (t.bind k) f = mean t fun a => mean (k a) f := by
  rw [mean, meanUnder, simulate_bind ht, map_bind, ← rename_id (simulate ..),
    (ht.simulate scoped_coins _).val_bind_zero (isPlacement_id 0)]
  exact congrArg (val · _) (congrArg (map · _) (funext fun r => meanUnder_coin rfl (fun _ _ => rfl) r.2 f))

end

section
variable {t : Comp coinArity.qsig (BitVec 1)}

/-- A chance lies between 0 and 1. -/
public theorem chance_mem (t : Comp coinArity.qsig (BitVec 1)) (b : BitVec 1) : 0 ≤ chance t b ∧ chance t b ≤ 1 :=
  ⟨val_map_nonneg (fun _ _ _ => by positivity) _,
    (val_map_le zero_le_one (fun _ _ _ => by beta_reduce; split <;> norm_num) _).trans_eq
      (by rw [one_mul, nsq_pi_single])⟩

/-- The mean of `g` at the result of a total computation, from the chance of 1. -/
public theorem mean_bit (tot : t.Total) (g : BitVec 1 → ℝ) :
    mean t g = chance t 1 * g 1 + (1 - chance t 1) * g 0 := by
  have one := meanUnder_one (H := coins) [] (fun | none, _, _ => by simp [Oracle.withCoin]) nofun tot
  have split (b) : g b = g 0 * 1 + (g 1 - g 0) * if b = 1 then 1 else 0 := by
    rcases b.eq_zero_or_eq_one with rfl | rfl <;> simp
  unfold chance mean meanUnder at *
  rw [funext fun r : _ × _ => split r.1, val_map_add, val_map_const_mul, val_map_const_mul, one]
  ring

end

/-! ## Conversions -/

/-- The probability of computing a function is the chance of its value. -/
public theorem successProb_eq_chance {α : Type} {m : ℕ} {enc : α → List Word} {f : α → BitVec m}
    (P : Prog (Adjoin Empty) Empty) (ps : List ℕ) (T : ℕ) (x : α) :
    (Problem.compute enc f).successProb P ps T x = chance (P.timed coinArity ps 0 T (enc x) m) (f x) := by
  rw [Problem.successProb_eq, Problem.prob]
  simp only [winScore_eq_one]
  exact meanUnder_coin rfl (fun _ _ => rfl) [] fun y => if y = f x then 1 else 0

/-- The probability of deciding a language is the chance of the verdict. -/
public theorem successProb_decision (P : Prog (Adjoin Empty) Empty) (T : ℕ) (x : List Bool) :
    (decision K x.length).successProb P [x.length] T ⟨x, rfl⟩ =
      chance (P.timed coinArity [x.length] 0 T (inputWords x) 1) (verdictBit K x) :=
  successProb_eq_chance ..

/-- With an oracle it is a mean under the coin and the true answers. -/
public theorem successProb_decisionWith {L : Language Bool} {d : ℕ} (P : Prog (Adjoin Unit) Unit) (T : ℕ)
    (x : List Bool) : (decisionWith L d K x.length).successProb P [x.length] T ⟨x, rfl⟩ =
      meanUnder (Oracle.withCoin (member L)) [] (P.timed (guestArity (poly d x.length)) [x.length] 0 T (inputWords x) 1)
        fun y => if y = verdictBit K x then 1 else 0 := by
  simp only [Problem.successProb_eq, Problem.prob, winScore_eq_one, meanUnder]

/-- For a program that does not use the coin it is the probability of halting with the verdict. -/
public theorem successProb_withCoin (P : Prog Empty Empty) (T : ℕ) (x : List Bool) :
    (decision K x.length).successProb P.withCoin [x.length] T ⟨x, rfl⟩ = Machine.outProb P T x (verdictBit K x) := by
  rw [successProb_decision, outProb_eq_mean, timed_withCoin, chance, mean, meanUnder, simulate_mapNames, meanUnder]
  congr 3
  exact congr(Handler.mk 0 $(funext nofun) $(funext nofun) $(funext nofun))

open Classical in
/-- That two verdicts agree on a random string, as a mean and as a probability. -/
public theorem Ex_verdictBit {L : Language Bool} {N : ℕ} (x : List Bool) :
    (Ex (uniform (Fin N → Bool)) fun r => if verdictBit K (x ++ .ofFn r) = verdictBit L x then (1 : ℝ) else 0) =
      (Pr (uniform (Fin N → Bool)) fun r => x ++ List.ofFn r ∈ K ↔ x ∈ L : ℚ) := by
  simp only [verdictBit_eq, BitVec.ofBool_eq_iff_eq, decide_eq_decide, Ex_indicator]

end Crypto.Complexity
