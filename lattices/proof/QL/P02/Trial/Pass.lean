/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Logs.Basic
import QL.P02.Cut.Proof
public import QL.P02.Trial.Phase
import QL.Num.Special.Exp
public import QL.P02.Cut.Dilation
public import QL.P02.Cut.Alg
import QL.Text.Alg.Cost.Union
import QL.Run.Short.Lists
public import QLStatement.P02.Lemmas.Trials
import QL.Comb.List.Basic
import QL.Comb.List.Fold
import QL.Lattice.Smoothing.Bounds
public import QL.Text.Alg.Loops.Counter

/-! # Paper 2, Section 6.2: IterateTrials (Algorithm 6.4, Proposition 6.5, Theorem 6.6) -/

public section

open scoped ENNReal

namespace QL.P02

open Euclid Real Submodule Matrix Alg

attribute [local instance] Ties.upward

variable {n : ℕ}

/-! ## One round -/

theorem trace_matR (R : QMat n) : (matR R).trace = (R.trace : ℚ) := by simp [trace]

theorem out_runTrials {ans : AllowedAnswers (trialSig n)} {J B s o} (h : (runTrials J B s).Out ans o) :
    ∀ x ∈ o, ans (B, s) x := by
  have each : (runTrials J B s).Sure ans fun o => o.length = J ∧ ∀ i (hi : i < o.length), ans (B, s) o[i] :=
    Sure.collect (P := fun _ x => ans (B, s) x) fun _ _ _ h => h
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact (each o h).2 i hi

theorem asks_runTrials {ans : AllowedAnswers (trialSig n)} {J B s} : (runTrials J B s).Asks ans (· = (B, s)) :=
  Asks.collect fun _ _ => .ask rfl

theorem asks_passRound {ans : AllowedAnswers (trialSig n)} {J κ s₀ x} :
    (passRound J κ s₀ x).Asks ans (· = (x.1, 2 ^ x.2 * s₀)) := .step_bind (asks_runTrials.bind fun _ _ => .none)

theorem listQ_form {b s : ℚ} {B : List (QVec n)} {o : List (QOut n)} (form : ∀ x ∈ o, trialAns b (B, s) x) :
    ∀ u ∈ listQ o, toSpace u ∈ latL B ∧ ‖toSpace u‖ ≤ b * s := fun u hu =>
  have ⟨x, hx, e⟩ := mem_listQ.1 hu; form x hx u e

theorem mem_spanL_of_mem_latL {B : List (QVec n)} {v} (h : v ∈ latL B) : v ∈ spanL B := sp_latL B ▸ subset_span h

/-- `maxCol R` is a column whose diagonal entry is maximal. -/
private theorem exists_maxCol_eq (hn : 0 < n) (R : QMat n) : ∃ j, (∀ l, R l l ≤ R j j) ∧ maxCol R = R.col j := by
  have ne : List.finRange n ≠ [] := List.ne_nil_of_mem (List.mem_finRange ⟨0, hn⟩)
  obtain ⟨j, -, hj, max⟩ := List.exists_argmax (fun j => R j j) ne
  exact ⟨j, fun l => max l (List.mem_finRange l), by simp only [maxCol, hj, Option.elim_some]⟩

theorem passCase {κ : ℚ} {B : List (QVec n)} {i : ℕ} {o : List (QOut n)} {y} (hn : 0 < n)
    (e : (passNext κ B i o).Out ⊤ y) : PassCase κ B i o y := by
  simp only [passNext, bind_eq, out_bind, out_step, exists_eq_left] at e
  split at e
  · obtain ⟨j, max, col⟩ := exists_maxCol_eq hn (meanQ o)
    exact out_step.1 e ▸ col ▸ .column ‹_› max
  have small : (meanQ o).trace < κ / 4 := not_le.1 ‹_›
  split at e
  · rename_i u found
    exact out_step.1 e ▸ .outside small (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found)
  · rename_i none
    have all : ∀ u ∈ B, u ∈ listSpan ℚ (listQ o) := by simpa using none
    split at e
    · exact out_step.1 e ▸ .list small all ‹_›
    · obtain ⟨_, ⟨_, basis, reduced⟩, rfl⟩ := e
      obtain ⟨indep, sub, span_eq⟩ := pickBasis_spec (listQ o)
      exact sure_lllList _ reduced ▸ out_step.1 basis ▸ .next small all ‹_› indep sub.subset
        (span_eq ▸ indep.finrank_spanL.symm)

section
variable {b s : ℚ} {B : List (QVec n)} {o : List (QOut n)} (form : ∀ x ∈ o, trialAns b (B, s) x)
include form

theorem spanL_listQ_le : spanL (listQ o) ≤ spanL B :=
  spanL_le.2 fun u hu => mem_spanL_of_mem_latL (listQ_form form u hu).1

/-- The hypotheses of Fact 2.1 (b) in the last case of step 2. -/
theorem pickBasis_listQ (h : Indep B) (all : ∀ u ∈ B, u ∈ listSpan ℚ (listQ o)) :
    spanL (listQ o) = spanL B ∧ (pickBasis (listQ o)).length = B.length ∧
      ∀ u ∈ pickBasis (listQ o), u ∈ listSpan ℤ B ∧ ‖toSpace u‖ ≤ b * s := by
  have same : spanL (listQ o) = spanL B :=
    le_antisymm (spanL_listQ_le form) (spanL_le.2 fun u hu => mem_spanQ.1 (all u hu))
  obtain ⟨indep, sub, span_eq⟩ := pickBasis_spec (listQ o)
  refine ⟨same, ?_, fun u hu => (listQ_form form u (sub.subset hu)).imp_left mem_spanZ.2⟩
  rw [← indep.finrank_spanL, span_eq, same, h.finrank_spanL]

end

/-- The computation after the runs ends. -/
theorem exists_out_passNext {b s : ℚ} {B : List (QVec n)} {o : List (QOut n)} (h : Indep B)
    (form : ∀ x ∈ o, trialAns b (B, s) x) (κ i) : ∃ y, (passNext κ B i o).Out ⊤ y := by
  simp only [passNext, bind_eq, out_bind, out_step, exists_eq_left]
  split
  · exact ⟨_, out_step.2 rfl⟩
  split
  · exact ⟨_, out_step.2 rfl⟩
  rename_i none
  split
  · exact ⟨_, out_step.2 rfl⟩
  obtain ⟨-, len, mem⟩ := pickBasis_listQ form h (by simpa using none)
  exact ⟨_, _, ⟨_, out_step.2 rfl, (h.basisFrom (pickBasis_spec _).1 len fun u hu => (mem u hu).1).1.out_lllList⟩, rfl⟩

/-- Proof of Proposition 6.5: a new basis satisfies `‖B̃‖ ≤ b s` for the width `s`, twice the next width. -/
theorem passNext_inl {b κ s₀ : ℚ} {B B' : List (QVec n)} {i i' : ℕ} {o : List (QOut n)} (hb : 0 < b)
    (h : TrialPair b B (2 ^ i * s₀)) (form : ∀ x ∈ o, trialAns b (B, 2 ^ i * s₀) x)
    (e : PassCase κ B i o (.inl (B', i'))) :
    TrialPair b B' (2 ^ i' * s₀) ∧ latL B' = latL B ∧ i = i' + 1 ∧ IsSiegelReduced (fam B') := by
  obtain - | - | - | @⟨U, -, all, hi, hU, sub, len⟩ := e
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [(pickBasis_listQ form h.indep all).1, h.indep.finrank_spanL] at len
  have mem u (hu : u ∈ U) := listQ_form form u (sub hu)
  obtain ⟨indep, lat, length, -, gs_le, -⟩ := h.indep.basisFrom hU len fun u hu => mem_spanZ.2 (mem u hu).1
  obtain ⟨indep', lat', length', red, gs_le'⟩ := indep.lll
  have ne : lll (basisFrom B U) ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length', length]; exact List.length_pos_iff.2 h.ne)
  refine ⟨⟨ne, indep', ?_⟩, lat'.trans lat, rfl, red⟩
  rw [div_le_iff₀ (by positivity)]
  calc maxGramSchmidtNorm (fam (lll (basisFrom B U))) ≤ maxGramSchmidtNorm (fam U) := gs_le'.trans gs_le
    _ ≤ b * (2 ^ (i + 1) * s₀ : ℚ) :=
        maxGramSchmidtNorm_le (h.nonneg hb) fun j => (norm_gramSchmidtVector_le _ j).trans
          (mem _ (List.getElem_mem _)).2
    _ = _ := by
      simp only [Nat.succ_sub_one]
      push_cast
      ring

/-- The states of a run of IterateTrials on a basis of `M`. -/
structure PassInv (b s₀ : ℚ) (M : Submodule ℤ (Vec (Fin n))) (x : List (QVec n) × ℕ) : Prop where
  pair : TrialPair b x.1 (2 ^ x.2 * s₀)
  lat : latL x.1 = M
  lt : x.2 < n
  red : IsSiegelReduced (fam x.1)

section
variable {b κ s₀ : ℚ} {M : Submodule ℤ (Vec (Fin n))} {x x' : List (QVec n) × ℕ} (hb : 0 < b) (h : PassInv b s₀ M x)
include hb h

theorem PassInv.next {o : List (QOut n)} (form : ∀ y ∈ o, trialAns b (x.1, 2 ^ x.2 * s₀) y)
    (e : PassCase κ x.1 x.2 o (.inl x')) : PassInv b s₀ M x' ∧ x'.2 < x.2 := by
  obtain ⟨pair, lat, succ, red⟩ := passNext_inl hb h.pair form e
  have lt : x'.2 < x.2 := by omega
  exact ⟨⟨pair, lat.trans h.lat, lt.trans h.lt, red⟩, lt⟩

theorem PassInv.round {J} {ans : AllowedAnswers (trialSig n)}
    (form : ∀ y, ans (x.1, 2 ^ x.2 * s₀) y → trialAns b (x.1, 2 ^ x.2 * s₀) y)
    (o : (passRound J κ s₀ x).Out ans (.inl x')) : PassInv b s₀ M x' ∧ x'.2 < x.2 := by
  obtain ⟨_, state, _, runs, e⟩ := o
  obtain rfl := out_step.1 state
  exact PassInv.next hb h (fun y hy => form y (out_runTrials runs y hy)) (passCase h.lt.pos (out_compute.1 e))

end

/-! ## The numbers `l` and `J` -/

/-- Proof of Theorem 6.6: `9 n⁵ e^(-l) ≤ 2^(-n-2)`. -/
theorem trialL_spec (n : ℕ) : 9 * n ^ 5 * exp (-trialL n) ≤ 2⁻¹ ^ (n + 2) := by
  grw [exp_neg_le_half_pow le_rfl]
  exact mul_half_pow_le (mod_cast Nat.le_pow_clog one_lt_two (9 * n ^ 5)) (add_comm ..).le

/-- Proof of Theorem 6.6: `l ≤ C n`. -/
theorem trialL_le (hn : 1 ≤ n) : trialL n ≤ 13 * n := by
  have clog_le : Nat.clog 2 (9 * n ^ 5) ≤ 5 + n * 5 := by logs
  unfold trialL
  omega

/-- Proof of Theorem 6.6: `J` is polynomially bounded. -/
theorem trialJ_le {κ K : ℚ} (hn : 1 ≤ n) (hκ : 0 < κ) (hK : 0 ≤ K) :
    trialJ n κ K ≤ 14 * phaseC * n ^ 6 * ⌈K⌉₊ ^ 2 * ⌈κ⁻¹⌉₊ ^ 2 := by
  have hl : (trialL n : ℚ) ≤ 13 * n := by exact_mod_cast trialL_le hn
  refine Nat.ceil_le.2 ?_
  rw [div_eq_mul_inv, ← inv_pow]
  push_cast
  calc _ ≤ phaseC * n ^ 5 * (n + 13 * n) * (⌈K⌉₊ : ℚ) ^ 2 * (⌈κ⁻¹⌉₊ : ℚ) ^ 2 := by gcongr <;> exact Nat.le_ceil _
    _ = _ := by ring

theorem one_le_trialL (n : ℕ) : (1 : ℝ) ≤ trialL n := by exact_mod_cast (by unfold trialL; omega : 1 ≤ trialL n)

theorem le_trialJ (n : ℕ) (κ K : ℚ) : phaseC * n ^ 5 * (n + (trialL n : ℝ)) * K ^ 2 / κ ^ 2 ≤ trialJ n κ K := by
  have le := (Rat.cast_le (K := ℝ)).2 (Nat.le_ceil (phaseC * n ^ 5 * (n + trialL n) * K ^ 2 / κ ^ 2 : ℚ))
  push_cast at le
  exact le

/-! ## IterateTrials -/

/-- The outputs of a trial have the form that Theorem 6.6 asks of arbitrary procedures. -/
theorem TrialWith.trialAns {c κ' ε κ K : ℝ} {b P s : ℚ} {B : List (QVec n)} {μ : PMF (QOut n)}
    (h : TrialWith c κ' ε b P κ K B s (realLaw μ)) {x} (hx : μ x ≠ 0) : trialAns b (B, s) x := of_ae_realLaw h.vec hx

variable {ε : ℝ} {b P κ K η d : ℚ} {B : List (QVec n)} {J N : ℕ} {X : QMat n}

/-- Executions of step 2 on a pair `(B, s)`; the answer is the list of the outputs of the runs. -/
@[expose, reducible] def phaseSig (n : ℕ) : Interface := ⟨List (QVec n) × ℚ, fun _ => List (QOut n)⟩

/-- A round of IterateTrials, with one call for the runs of the trial. -/
@[expose]
noncomputable def roundOver (κ s₀ : ℚ) (x : List (QVec n) × ℕ) : Alg (phaseSig n) ((List (QVec n) × ℕ) ⊕ Answer n) :=
  (Alg.step [6, 4, 0] x).bind fun x => (ask (S := phaseSig n) (x.1, 2 ^ x.2 * s₀)).bind fun o =>
    compute (passNext κ x.1 x.2 o)

theorem out_roundOver {ans : AllowedAnswers (phaseSig n)} {s₀ : ℚ} {x y} (o : (roundOver κ s₀ x).Out ans y) :
    ∃ o, ans (x.1, 2 ^ x.2 * s₀) o ∧ (passNext κ x.1 x.2 o).Out ⊤ y := by
  obtain ⟨_, state, o, answer, next⟩ := o
  obtain rfl := out_step.1 state
  exact ⟨o, answer, out_compute.1 next⟩

/-- IterateTrials, with a call for each execution of step 2. -/
@[expose] noncomputable def passOver (b P κ η : ℚ) (B : List (QVec n)) (d : ℚ) : Alg (phaseSig n) (Answer n) :=
  .loop (roundOver κ (P * η * d)) (B, startIdx B (b * (P * η * d)))

/-- After step 1, Algorithm 6.4 is `passOver` with the runs of the trial in the place of the calls. -/
theorem pass_eq : pass J b P κ η B d = (Alg.step [6, 4, 1, 1] (P * η * d)).bind fun s₀ =>
    (Alg.step [6, 4, 1, 2] (startIdx B (b * s₀))).bind fun i =>
      (Alg.loop (roundOver κ s₀) (B, i)).subst (S := phaseSig n) fun q => runTrials J q.1 q.2 := by
  simp only [roundOver, subst, subst_compute]
  rfl

/-- The marks of step 1 do not change probabilities. -/
theorem prob_pass {L R} : (pass J b P κ η B d).prob L R =
    ((passOver b P κ η B d).subst (S := phaseSig n) fun q => runTrials J q.1 q.2).prob L R := pass_eq ▸ rfl

/-- PAPER. P02 Algorithm 6.4, step 1: the least integer `i ≥ 0` with `2^(i+1) r ≥ ‖B̃‖`, for `r = b s₀`. -/
theorem isLeast_startIdx (h : Indep B) {r : ℚ} (hr : 0 < r) :
    IsLeast {i : ℕ | maxGramSchmidtNorm (fam B) ≤ 2 ^ (i + 1) * r} (startIdx B r) := by
  have key (i : ℕ) : maxGramSchmidtNorm (fam B) ≤ 2 ^ (i + 1) * r ↔ startIdx B r ≤ i := by
    rw [startIdx, Nat.sub_le_iff_le_add, Nat.clog_le_iff_le_pow (by norm_num), Nat.ceil_le,
      div_le_iff₀ (by positivity), ← Rat.cast_le (K := ℝ), h.gsMaxSq_eq, ← sq_le_sq₀ (maxGramSchmidtNorm_nonneg _)
        (by positivity),
      mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]
    norm_num
  exact ⟨(key _).2 le_rfl, fun i hi => (key i).1 hi⟩

/-- The vectors that the runs return are as in Definition 6.1. -/
@[expose] def phaseAns (b : ℚ) : AllowedAnswers (phaseSig n) := fun q o => ∀ x ∈ o, trialAns b q x

theorem TrialParams.lt_one {κ K : ℝ} (hp : TrialParams n ε b P κ K) : ε < 1 := hp.eps_le.trans_lt (by norm_num)

/-- A list is returned only at the width `s₀`. -/
theorem passOver_list (hn : 0 < n) {ans : AllowedAnswers (phaseSig n)} :
    (passOver b P κ η B d).Sure ans fun a => ∀ S, a = some (.inl S) → ∃ B' o,
      ans (B', 2 ^ 0 * (P * η * d)) o ∧ (meanQ o).trace < κ / 4 ∧ S = listQ o := by
  rintro _ ⟨x, -, round⟩ S rfl
  obtain ⟨o, ho, e⟩ := out_roundOver round
  obtain - | - | ⟨small, -, last⟩ := passCase hn e
  exact ⟨x.1, o, last ▸ ho, small, rfl⟩

/-- The conclusions of Proposition 6.3 for the outputs `o` of the runs on the pair `q`. -/
@[expose] def phaseGood (ε : ℝ) (P κ : ℚ) : AllowedAnswers (phaseSig n) := fun q o =>
  PhaseGood ε P κ q.1 q.2 (matR (meanQ o)) (Set.range (fam (listQ o)))

/-- The conclusions of Proposition 6.5. -/
structure PassSpec (ε : ℝ) (b P κ η : ℚ) (B : List (QVec n)) (d : ℚ) : Prop where
  calls : (passOver b P κ η B d).wp ((Laws.on (phaseAns b)).fn 1) 0 0 ≤ n
  asks : (passOver b P κ η B d).Asks (phaseAns b) fun q =>
    TrialPair b q.1 q.2 ∧ latL q.1 = latL B ∧ ∃ i : ℕ, q.2 = 2 ^ i * (P * η * d)
  right : (passOver b P κ η B d).Sure (fun q o => phaseAns b q o ∧ phaseGood ε P κ q o) (Correct ε (2 * b * P) B d)

/-- At most `N` runs of the trial, each on a pair as in Definition 6.1 whose lattice has `cls`; for trials without
state the output has a distribution. -/
structure TrialCalls {α : Type} (b : ℚ) (cls : Submodule ℤ (Vec (Fin n)) → Prop) (N : ℕ) (t : Alg (trialSig n) α) :
    Prop where
  asks : t.Asks (trialAns b) fun q => TrialPair b q.1 q.2 ∧ cls (latL q.1)
  runs : t.wp ((Laws.on (trialAns b)).fn 1) 0 0 ≤ N
  ends : ∀ T, (∀ q, TrialPair b q.1 q.2 → cls (latL q.1) → ∀ x, T q x ≠ 0 → trialAns b q x) → Lawful (.one T) t

/-- The distributions of trials with the parameters `(κ, K)`, with (Differences) if `diff`. -/
@[expose] def trialLaws (n : ℕ) (ε : ℝ) (b P κ K : ℚ) (diff : Prop) : Laws (trialSig n) := fun x =>
  {ν | IsTrial ε b P κ K x.1 x.2 (realLaw ν) ∧ (diff → Spread ε P κ x.1 x.2 (realLaw ν))}

/-- The conclusions of Theorems 6.6 and 8.3 for an algorithm `t` that runs trials on pairs with `ok`: what holds for
arbitrary procedures, the success probability (`finds`), and its form in Remark 8.6 (`stateful`). -/
structure FromTrials {α : Type} (ε : ℝ) (b P κ K η : ℚ) (ok : (trialSig n).Query → Prop) (diff : Prop) (J : ℕ)
    (t : Alg (trialSig n) α) (form good : α → Prop) : Prop where
  asks : t.Asks (trialAns b) ok
  runs : t.wp ((Laws.on (trialAns b)).fn 1) 0 0 ≤ (9 * n ^ 5 * J : ℕ)
  form : t.Sure ⊤ form
  finds : η ≤ 2 * integerSmoothing ε → ∀ T, (∀ x, ok x → T x ∈ trialLaws n ε b P κ K diff x) →
    ∃ μ, t.Dist (.one T) μ ∧ 1 - 2⁻¹ ^ (n + 2) ≤ μ.prob {a | good a}
  stateful : η ≤ 2 * integerSmoothing ε → ∀ L : Laws (trialSig n), (∀ x, ok x → L x ⊆ trialLaws n ε b P κ K diff x) →
    t.prob L (¬good ·) ≤ .ofReal (2⁻¹ ^ (n + 2))

/-- The output is read in another form. -/
theorem FromTrials.map {α β : Type} {ok diff} {t : Alg (trialSig n) α} {form good} {form' good' : β → Prop}
    (h : FromTrials ε b P κ K η ok diff J t form good) (g : α → β) (hf : ∀ a, form a → form' (g a))
    (hg : ∀ a, good a → good' (g a)) : FromTrials ε b P κ K η ok diff J (t.bind fun a => .pure (g a)) form' good' where
  asks := h.asks.bind fun _ _ => .pure
  runs := h.runs
  form := h.form.bind fun a ha => .pure (hf a ha)
  finds hη T hT :=
    have ⟨μ, dist, likely⟩ := h.finds hη T hT
    ⟨_, dist.map g, likely.trans ((μ.pr_mono hg).trans_eq (PMF.pr_map ..).symm)⟩
  stateful hη L hL := (prob_mono (t := t) fun a _ bad good => bad (hg a good)).trans (h.stateful hη L hL)

/-- The second case of step 2: the component of `u` that is orthogonal to the list. -/
private theorem perp_spec {S : List (QVec n)} {u : QVec n} {V W : Submodule ℝ (Vec (Fin n))} (hu : toSpace u ∈ V)
    (out : u ∉ listSpan ℚ S) (le : spanL S ≤ V) (hW : W ≤ spanL S) :
    u - projL S *ᵥ u ≠ 0 ∧ toSpace (u - projL S *ᵥ u) ∈ V ∧ NearOrth (toSpace (u - projL S *ᵥ u)) W := by
  have e : toSpace (u - projL S *ᵥ u) = (spanL S)ᗮ.starProjection (toSpace u) := by
    rw [map_sub toSpace, vecR_mulVec, act_projL, starProjection_orthogonal_val]
  refine ⟨fun eq_zero => out (mem_spanQ.2 ?_), ?_, fun y hy => ?_⟩
  · rw [eq_zero, map_zero toSpace, starProjection_orthogonal_val, eq_comm, sub_eq_zero] at e
    exact e ▸ starProjection_apply_mem ..
  · rw [e, starProjection_orthogonal_val]
    exact sub_mem hu (le (starProjection_apply_mem ..))
  · rw [e, inner_left_of_mem_orthogonal (hW hy) (starProjection_apply_mem ..), abs_zero]
    positivity

variable (hp : TrialParams n ε b P κ K) (hη : integerSmoothing ε ≤ η)
include hp hη

/-- Proof of Proposition 6.5: `b s₀ ≥ d`, because `b P ≥ 1` and `η̂ ≥ η_ε(ℤ) ≥ 1`. -/
theorem le_mul_start (hd : 0 < d) : d ≤ b * (P * η * d) := by
  have one_le_η : 1 ≤ η := mod_cast (one_le_etaZ hp.eps_pos hp.eps_le).trans hη
  calc d = 1 * 1 * d := by ring
    _ ≤ b * P * η * d := by gcongr; exact hp.one_le
    _ = _ := by ring

section
variable (hB : Bounded B d)
include hB

/-- Proof of Proposition 6.5: `i ≤ (n - 1) / 2` at the start of the run. -/
theorem startIdx_le : startIdx B (b * (P * η * d)) ≤ (n - 1) / 2 := by
  have hd : 0 < d := hB.pos
  have le : d ≤ b * (P * η * d) := le_mul_start hp hη hd
  refine (isLeast_startIdx hB.indep (hd.trans_le le)).2 ?_
  calc maxGramSchmidtNorm (fam B) ≤ √2 ^ (n - 1) * d := hB.le
    _ ≤ √2 ^ (2 * ((n - 1) / 2 + 1)) * (b * (P * η * d) : ℚ) := by
        gcongr
        exacts [one_le_sqrt.2 one_le_two, by omega]
    _ = _ := by rw [pow_mul, sq_sqrt zero_le_two]

/-- The first pair. -/
theorem passInv_start : PassInv b (P * η * d) (latL B) (B, startIdx B (b * (P * η * d))) := by
  have pos : 0 < b * (P * η * d) := hB.pos.trans_le (le_mul_start hp hη hB.pos)
  have lt : (n - 1) / 2 < n := by have := hp.two_le; omega
  refine ⟨⟨hB.ne, hB.indep, ?_⟩, rfl, (startIdx_le hp hη hB).trans_lt lt, hB.red⟩
  rw [div_le_iff₀ (by positivity)]
  exact (isLeast_startIdx hB.indep pos).1.trans_eq (by push_cast; ring)

/-- P02 Proposition 6.5: at most `n J` runs of the trial, for arbitrary procedures. -/
theorem wp_pass : (pass J b P κ η B d).wp ((Laws.on (trialAns b)).fn 1) 0 0 ≤ n * J := by
  have start := passInv_start hp hη hB
  refine (wp_loop_measure (b := passRound J κ _) (r := J * (1 + 0) + 0 + 0) (good_on _ 1) _ (·.2) start
    (fun x x' h => h.round hp.b_pos fun _ => id) fun x _ => ?_).trans ?_
  · exact wp_bind_le (t := runTrials J x.1 _) (good_on _ 1) (wp_collect_le fun _ _ => wp_ask_le (S := trialSig n) ..)
      fun _ _ => wp_compute_zero.le
  simp only [zero_add, add_zero, mul_one]
  gcongr
  exact_mod_cast start.lt

/-- The run ends. -/
theorem lawful_pass {T : ∀ q, PMF ((trialSig n).Answer q)}
    (form : ∀ q, TrialPair b q.1 q.2 → latL q.1 = latL B → ∀ x, T q x ≠ 0 → trialAns b q x) :
    Lawful (.one T) (pass J b P κ η B d) := by
  have answers {x} (h : PassInv b (P * η * d) (latL B) x) (y)
      (hy : (Laws.one T).ans (x.1, 2 ^ x.2 * (P * η * d)) y) : trialAns b (x.1, 2 ^ x.2 * (P * η * d)) y := by
    obtain ⟨_, rfl, ne⟩ := hy
    exact form (x.1, _) h.pair h.lat y ne
  refine .step_bind (.step_bind (.loop _ (·.2) (passInv_start hp hη hB) (fun x x' h => h.round hp.b_pos (answers h))
    fun x h => ?_))
  have runs : Lawful (.one T) (runTrials J x.1 (2 ^ x.2 * (P * η * d))) := ⟨_, .collect fun _ _ => .ask rfl⟩
  refine .step_bind (runs.bind fun o runs => ?_)
  exact (exists_out_passNext h.pair.indep (fun y hy => answers h y (out_runTrials runs y hy)) ..).elim
    fun _ out => ⟨_, out.computed.dist _⟩

/-- P02 Proposition 6.5: each time with a pair as in Definition 6.1, for the same lattice. -/
theorem pass_asks : (pass J b P κ η B d).Asks (trialAns b) fun q => TrialPair b q.1 q.2 ∧ latL q.1 = latL B := by
  refine .step_bind (.step_bind (.loop _ (passInv_start hp hη hB)
    (fun _ _ h o => (h.round hp.b_pos (fun _ => id) o).1) fun x h => ?_))
  exact asks_passRound.mono fun _ e => e ▸ ⟨h.pair, h.lat⟩

variable (hη' : η ≤ 2 * integerSmoothing ε)
include hη'

/-- P02 Proposition 6.5: an answer after a round with the conclusions of 6.3 is correct. -/
theorem passNext_correct {B' : List (QVec n)} {i : ℕ} {o : List (QOut n)} (h : TrialPair b B' (2 ^ i * (P * η * d)))
    (e : latL B' = latL B) (form : ∀ x ∈ o, trialAns b (B', 2 ^ i * (P * η * d)) x)
    (good : phaseGood ε P κ (B', 2 ^ i * (P * η * d)) o) {a} (ha : PassCase κ B' i o (.inr a)) :
    Correct ε (2 * b * P) B d a := by
  have span_eq : spanL B' = spanL B := by rw [← sp_latL, ← sp_latL, e]
  have hd : (0 : ℝ) < d := mod_cast hB.pos
  have hP : (0 : ℝ) < P := mod_cast hp.P_pos
  have η_pos : 0 < integerSmoothing ε := etaZ_pos hp.eps_pos
  have scale_le : integerSmoothing ε * d ≤ (2 ^ i * (P * η * d) : ℚ) / P := by
    rw [le_div_iff₀' hP]
    push_cast
    calc P * (integerSmoothing ε * d) ≤ P * η * d := by rw [← mul_assoc]; gcongr
      _ ≤ 2 ^ i * (P * η * d) := le_mul_of_one_le_left (by positivity [η_pos.trans_le hη]) (one_le_pow₀ one_le_two)
  have term_le :
      linearSpan (smoothTerm ε (latL B) (integerSmoothing ε * d)) ≤
        linearSpan (smoothTerm ε (latL B') ((2 ^ i * (P * η * d) : ℚ) / P)) :=
    e ▸ span_mono (smoothTerm_mono hp.eps_pos h.indep.isBasis.isLat (by positivity) scale_le)
  cases ha with
  | @column j large max =>
    have col : toSpace ((meanQ o).col j) = WithLp.toLp 2 ((matR (meanQ o)).col j) := rfl
    obtain ⟨ne, mem, orth⟩ := good.dir (by rw [trace_matR]; exact_mod_cast large) j fun l => by simpa using max l
    rw [← col] at ne mem orth
    exact ⟨fun eq_zero => ne (by rw [eq_zero, map_zero toSpace]), span_eq ▸ mem, orth.mono term_le⟩
  | outside small hu out =>
    have covered := span_le.2 (good.span (by rw [trace_matR]; exact_mod_cast small))
    obtain ⟨ne, mem, orth⟩ := perp_spec (spanL_le.1 le_rfl _ hu) out (spanL_listQ_le form) (term_le.trans covered)
    exact ⟨ne, span_eq ▸ mem, orth⟩
  | list _ all last =>
    subst last
    have short : (b : ℝ) * (2 ^ 0 * (P * η * d) : ℚ) ≤ 2 * b * P * (integerSmoothing ε * d) :=
      calc _ = b * (P * η * d : ℝ) := by push_cast; ring
        _ ≤ b * (P * (2 * integerSmoothing ε) * d) := by gcongr
        _ = _ := by ring
    refine ⟨fun u hu => ?_, (pickBasis_listQ form h.indep all).1.trans span_eq⟩
    obtain ⟨mem, norm⟩ := listQ_form form u hu
    exact ⟨e ▸ mem, norm.trans short⟩

/-- P02 Proposition 6.5, for a run on an admissible or `𝒪`-admissible pair. -/
theorem passOver_spec : PassSpec ε b P κ η B d := by
  have start := passInv_start hp hη hB
  have step (x x') (hx : PassInv b (P * η * d) (latL B) x)
      (o : (roundOver κ (P * η * d) x).Out (phaseAns b) (.inl x')) : PassInv b (P * η * d) (latL B) x' ∧ x'.2 < x.2 :=
    have ⟨_, hy, e⟩ := out_roundOver o
    hx.next hp.b_pos hy (passCase hx.lt.pos e)
  refine ⟨?_, ?_, ?_⟩
  · refine (wp_loop_measure (r := 1 + 0) (good_on ..) _ (·.2) start step fun x _ => ?_).trans ?_
    · exact wp_bind_le (t := ask (S := phaseSig n) (x.1, _)) (good_on _ 1) (wp_ask_le (S := phaseSig n) ..)
        fun _ _ => wp_compute_zero.le
    rw [zero_add, add_zero, mul_one]
    exact_mod_cast start.lt
  · exact .loop _ start (fun x x' hx o => (step x x' hx o).1) fun x hx =>
      .step_bind (.bind (.ask ⟨hx.pair, hx.lat, _, rfl⟩) fun _ _ => .none)
  · rintro a ⟨x, reach, round⟩
    obtain ⟨o, ⟨form, good⟩, e⟩ := out_roundOver round
    have hx : PassInv b (P * η * d) (latL B) x :=
      Reach.inv reach start fun x x' hx o => (step x x' hx (o.mono fun _ _ => And.left)).1
    exact passNext_correct hp hη hB hη' hx.pair hx.lat form good (passCase hx.lt.pos e)

/-- The union bound over the executions of step 2; `G` is a further property of the list that is returned. -/
theorem pass_prob_of {L : Laws (trialSig n)} {r : ℝ≥0∞} {G : List (QVec n) → Prop}
    (form : ∀ q, TrialPair b q.1 q.2 → latL q.1 = latL B → ∀ x, L.ans q x → trialAns b q x)
    (h : ∀ B' i, TrialPair b B' (2 ^ i * (P * η * d)) → latL B' = latL B →
      (runTrials J B' (2 ^ i * (P * η * d))).prob L (fun o => ¬(phaseGood ε P κ (B', 2 ^ i * (P * η * d)) o ∧
        (i = 0 → (matR (meanQ o)).trace < κ / 4 → G (listQ o)))) ≤ r) :
    (pass J b P κ η B d).prob L (fun a => ¬(Correct ε (2 * b * P) B d a ∧ ∀ S, a = some (.inl S) → G S)) ≤ n * r := by
  have spec := passOver_spec hp hη hB hη'
  let good : AllowedAnswers (phaseSig n) := fun q o => (phaseAns b q o ∧ phaseGood ε P κ q o) ∧
    (q.2 = 2 ^ 0 * (P * η * d) → (matR (meanQ o)).trace < κ / 4 → G (listQ o))
  have calls : (passOver b P κ η B d).wp ((Laws.on good).fn 1) 0 0 ≤ n :=
    (wp_mono_laws (L' := .on (phaseAns b)) (fun _ _ h a ha => (h a ha).1.1) (fun _ => le_rfl) le_rfl).trans spec.calls
  have right : (passOver b P κ η B d).Sure good fun a =>
      Correct ε (2 * b * P) B d a ∧ ∀ S, a = some (.inl S) → G S := by
    refine fun a o => ⟨spec.right a (o.mono fun _ _ h => h.1), fun S e => ?_⟩
    obtain ⟨B', o', last, small, rfl⟩ := passOver_list (two_pos.trans_le hp.two_le) a o S e
    exact last.2 rfl (by rw [trace_matR]; exact_mod_cast small)
  have width_ne : P * η * d ≠ 0 := fun eq_zero => (le_mul_start hp hη hB.pos).not_gt (by simpa [eq_zero] using hB.pos)
  rw [prob_pass]
  refine prob_subst_le_of_good ?_ (fun q o => spec.asks q (o.mono fun _ _ h => h.1.1)) calls right
  rintro ⟨B', _⟩ ⟨pair, lat, i, rfl⟩
  refine le_trans (prob_mono fun o runs bad ⟨phase, last⟩ => bad ⟨⟨?_, phase⟩, fun e => last ?_⟩) (h B' i pair lat)
  · exact fun y hy => form _ pair lat y (out_runTrials runs y hy)
  · exact pow_right_injective₀ two_pos (by norm_num) (mul_right_cancel₀ width_ne e)

/-- Propositions 6.5 and 6.3: the answer is correct, except with probability `n e^(-l)`. -/
theorem pass_prob {L : Laws (trialSig n)} {l : ℝ}
    (form : ∀ q, TrialPair b q.1 q.2 → latL q.1 = latL B → ∀ x, L.ans q x → trialAns b q x)
    (h : ∀ B' s, TrialPair b B' s → latL B' = latL B → PhaseBound ε P κ l J L B' s) :
    (pass J b P κ η B d).prob L (fun a => ¬Correct ε (2 * b * P) B d a) ≤ .ofReal (n * exp (-l)) := by
  have bound := pass_prob_of (J := J) hp hη hB hη' (G := ⊤) (r := .ofReal (exp (-l))) form fun B' i pair lat => by
    simpa [PhaseBound, phaseGood] using h B' _ pair lat
  simpa [ENNReal.ofReal_mul] using bound

end

/-! ## Theorem 6.6 -/

omit hp hη in
/-- The record of `J` does not change the probabilities. -/
theorem prob_viaTrials {α : Type} {t : Alg (subSig n) α} {L R} : (viaTrials J b P κ η t).prob L R =
    (t.subst (S := subSig n) fun q => pass J b P κ η q.1 q.2).prob L R := rfl

/-- Theorems 6.6 and 8.3 for arbitrary procedures: the pairs, the number of runs, termination. -/
theorem viaTrials_any {α : Type} {ok : List (QVec n) → ℚ → Prop} {cls : Submodule ℤ (Vec (Fin n)) → Prop}
    {t : Alg (subSig n) α} {Q : ℕ} (ht : SubCalls ok Q t) (hok : ∀ B d, ok B d → Bounded B d ∧ cls (latL B)) :
    TrialCalls b cls (Q * (n * J)) (viaTrials J b P κ η t) where
  asks := .step_bind <| .subst (fun _ _ _ => trivial) ht.asks fun _ ⟨o, _⟩ =>
    (pass_asks hp hη (hok _ _ o).1).mono fun _ ⟨pair, lat⟩ => ⟨pair, lat ▸ (hok _ _ o).2⟩
  runs := by
    simpa [viaTrials] using wp_subst_le_mul ht.asks ht.calls (fun _ _ _ _ => trivial) fun _ o =>
      wp_pass (J := J) hp hη (hok _ _ o.1).1
  ends _ form := .step_bind <| .subst ht.ends.lawful fun q o =>
    have ⟨bounded, c⟩ := hok _ _ (ht.asks q o).1
    lawful_pass hp hη bounded fun q pair lat => form q pair (lat ▸ c)

omit hη in
/-- Proposition 6.3 and Lemma 8.2 are applied to independent runs, and in the form of Remark 8.6 to runs whose laws
depend on what precedes. -/
theorem TrialCalls.fromTrials {α : Type} {cls ok} {diff : Prop} {t : Alg (trialSig n) α} {form good : α → Prop}
    (calls : TrialCalls b cls N t) (hN : N ≤ 9 * n ^ 5 * J) (sure : t.Sure ⊤ form)
    (hJ : phaseC * n ^ 5 * (n + (trialL n : ℝ)) * K ^ 2 / κ ^ 2 ≤ J)
    (hok : ∀ q, TrialPair b q.1 q.2 → cls (latL q.1) → ok q)
    (bound : η ≤ 2 * integerSmoothing ε → ∀ L : Laws (trialSig n),
      (∀ q, TrialPair b q.1 q.2 → cls (latL q.1) → ∀ x, L.ans q x → trialAns b q x) →
      (∀ B s, TrialPair b B s → cls (latL B) →
        PhaseBound ε P κ (trialL n) J L B s ∧ (diff → StepBound ε b P κ (trialL n) J L B s)) →
      t.prob L (¬good ·) ≤ .ofReal (2⁻¹ ^ (n + 2))) : FromTrials ε b P κ K η ok diff J t form good where
  asks := calls.asks.mono fun q h => hok q h.1 h.2
  runs := calls.runs.trans (Nat.cast_le.2 hN)
  form := sure
  finds hη' T h := by
    refine (calls.ends T fun q pair c _ => (h q (hok q pair c)).1.trialAns).exists_le_pr (by positivity)
      (bound hη' _ ?_ fun B s pair c => ?_)
    · rintro q pair c _ ⟨_, rfl, hx⟩
      exact (h q (hok q pair c)).1.trialAns hx
    · obtain ⟨trial, spread⟩ := h (B, s) (hok _ pair c)
      exact ⟨phaseBound_one hp (one_le_trialL n) hJ trial,
        fun d => stepBound_one hp (one_le_trialL n) hJ pair trial (spread d)⟩
  stateful hη' L h := bound hη' L (fun q pair c _ ⟨_, hμ, hx⟩ => (h q (hok q pair c) hμ).1.trialAns hx)
    fun B s pair c => have law μ hμ := h (B, s) (hok _ pair c) (a := μ) hμ
      ⟨phaseBound hp (one_le_trialL n) hJ fun μ hμ => (law μ hμ).1,
        fun d => stepBound hp (one_le_trialL n) hJ pair fun μ hμ => (law μ hμ).imp_right (· d)⟩

variable {diff : Prop}

/-- Proof of Theorem 6.6, where `t` has the properties of Corollary 4.6: at most `9 n⁵` applications of
Proposition 6.3. -/
private theorem ScalesSpec.fromTrials {ok ok'} {cls : Submodule ℤ (Vec (Fin n)) → Prop}
    {t : Alg (subSig n) (List (QVec n))} (scales : ScalesSpec ε ok B t)
    (hok : ∀ B d, ok B d → Bounded B d ∧ cls (latL B)) (hok' : ∀ q, TrialPair b q.1 q.2 → cls (latL q.1) → ok' q) :
    FromTrials ε b P κ K η ok' diff (trialJ n κ K) (viaTrials (trialJ n κ K) b P κ η t)
      (fun v => IsFull (latL B) (fam v)) fun v => ApproxSmooth ε (latL B) (8 * b * P) (fam v) := by
  refine (viaTrials_any hp hη scales.toSubCalls hok).fromTrials hp (le_of_eq (by ring))
    (.step_bind (.subst (fun _ _ _ => trivial) scales.full)) (le_trialJ ..) hok' fun hη' L form phase => ?_
  have answers (q : (subSig n).Query) (hq : ok q.1 q.2 ∧ 0 < q.2) : (pass (trialJ n κ K) b P κ η q.1 q.2).prob L
      (¬correctAns ε (2 * b * P) q ·) ≤ .ofReal (n * exp (-trialL n)) := by
    obtain ⟨bounded, c⟩ := hok _ _ hq.1
    exact pass_prob hp hη bounded hη' (fun _ pair lat => form _ pair (lat ▸ c))
      fun _ _ pair lat => (phase _ _ pair (lat ▸ c)).1
  have right : t.Sure (correctAns ε (2 * b * P)) fun v => ApproxSmooth ε (latL B) (8 * b * P) (fam v) := by
    rw [show (8 * b * P : ℝ) = 4 * (2 * b * P) by ring]
    exact scales.right _
  calc _ ≤ (9 * n ^ 4 : ℕ) * ENNReal.ofReal (n * exp (-trialL n)) :=
        prob_subst_le_of_good answers scales.asks.of_top (wp_on_le_top.trans scales.calls) right
    _ = .ofReal (9 * n ^ 5 * exp (-trialL n)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (trialL_spec n)

variable (hB : Indep B)
include hB

/-- P02 Theorem 6.6, also in the form of P02 Remark 8.6. -/
theorem fromTrials_spec : FromTrials ε b P κ K η (fun q => TrialPair b q.1 q.2) diff (trialJ n κ K)
    (fromTrials b P κ K η B) (fun v => IsFull (latL B) (fam v)) fun v => ApproxSmooth ε (latL B) (8 * b * P) (fam v) :=
  (scales_spec hp.two_le hp.eps_pos hp.lt_one hB).fromTrials hp hη (variant_dil hp.two_le).bounded fun _ pair _ => pair

/-- P02 Theorem 6.6 for module lattices (proof of Theorem 10.2). -/
theorem fromTrialsO_spec (hX : IsRoot N X) (hm : IsMod X (latL B)) :
    FromTrials ε b P κ K η (fun q => TrialPair b q.1 q.2 ∧ IsMod X (latL q.1)) diff (trialJ n κ K)
      (fromTrialsO N X b P κ K η B) (fun v => IsFull (latL B) (fam v))
      fun v => ApproxSmooth ε (latL B) (8 * b * P) (fam v) :=
  (scalesO_spec hp.two_le hp.eps_pos hp.lt_one hX hB hm).fromTrials hp hη (variant_dilO hp.two_le hX).bounded
    fun _ => .intro

end QL.P02
