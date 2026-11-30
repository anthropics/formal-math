/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Claims.Programs.Stopped
import QL.Text.Alg.Runs.Attained
import QL.Text.Alg.Law.Chance
import QL.P01.Claims.Programs.WithOracle
import QL.Text.Alg.Law.Weights

/-! # Corollary 9.11 for any text with a filtration oracle -/

namespace QL.ModuleLattices

open Alg
open scoped ENNReal

section
variable {S : Interface} {α : Type} {t : Alg S α} {f : ∀ q, S.Answer q}

private theorem fn_pure (p) : Laws.fn (fun q => {.pure (f q)}) p = (Laws.on (graph f)).fn p := by
  rw [Laws.fn_graph]
  funext q g
  simp [Laws.fn, Fn.det]

/-- At most `N` calls are made, each of price at most `c`. -/
private theorem price_le {ok : S.Query → Prop} {N c : ℕ} {p : S.Query → ℝ≥0∞} (le : ∀ q, ok q → p q ≤ c)
    (runs : ∀ n, ∀ r ∈ (t.run (.fresh (.pure <| f ·)) n [] 0).support, r.history.length ≤ N ∧ ∀ e ∈ r.history, ok e.1) :
    t.wp ((Laws.on (graph f)).fn p) 0 0 ≤ N * c := by
  let L : Laws S := fun q => {.pure (f q)}
  suffices bound : t.wp (L.fn p) 0 0 ≤ N * c from fn_pure (f := f) p ▸ bound
  refine Alg.wp_le_of_run (T := N * c) (fun _ => Set.singleton_nonempty _) fun O laws n => ?_
  obtain rfl : O = .fresh fun q => .pure (f q) := funext₂ laws
  refine PMF.tsum_mul_le fun r occurs => ?_
  obtain ⟨few, valid⟩ := runs n r occurs
  have paid := List.sum_le_length_nsmul (r.history.map fun e => p e.1) c
    (List.forall_mem_map.2 fun e he => le _ (valid e he))
  have cost : r.cost p 0 0 = (r.history.map fun e => p e.1).sum := by
    obtain ⟨_ | _, _, _⟩ := r <;> simp [Run.cost]
  rw [List.length_map, nsmul_eq_mul] at paid
  exact cost.trans_le (paid.trans (by gcongr))

private theorem events_eq : t.events (.on (graph f)) = t.expected (fun q => {.pure (f q)}) 0 := by
  rw [expected_eq_wp, events, ← fn_pure]
  congr 1
  funext q g
  simp [Fn.restrict]

end

open Classical in
private theorem ReturnsAsking.asking {α : Type} {t : Alg filtSig α} {q₀ : ℕ} {y : α} (h : ReturnsAsking t q₀ y)
    (pos : 1 ≤ q₀) : Asking t q₀ ∧ t.events (.on filtAns) ≠ ⊤ ∧ t.Out filtAns y := by
  obtain ⟨halts, out, runs⟩ := h (fun x => filtrationOf x.q.G) fun _ hx => (sol_iff hx.1).2 rfl
  have count := (price_le (p := 1) (c := 1) (fun _ _ => by simp) runs).trans_eq (by simp : _ = (q₀ : ℝ≥0∞))
  refine ⟨⟨pos, count, fun x asked => by_contra fun bad => ?_⟩, events_eq.trans_ne halts, out⟩
  have free := asked.le_wp_on.trans (price_le (p := fun x => if filtrationProblem.IsInstance x then 0 else 1) (c := 0)
    (fun _ valid => by simp [valid]) runs)
  simp [show ¬filtrationProblem.IsInstance x from bad] at free

/-- The laws `L'` are among those of `L` where there are any. -/
private theorem wp_le_expected {S : Interface} {α : Type} {L L' : Laws S} {t : Alg S α} {E : ℕ}
    (sub : ∀ q, (L q).Nonempty → L' q ⊆ L q) (few : t.expected L 0 ≤ E) : t.wp (L'.fn 1) 1 0 ≤ E :=
  (wp_mono_fn ((L.good 1).restrict _) le_rfl fun q _ _ =>
    le_iInf fun some => add_le_add_right (biSup_mono fun _ h => sub q some h) _).trans (expected_eq_wp L t 0 ▸ few)

/-- Corollary 9.9 for the text of the algorithm, as Corollary 9.11 uses it. -/
public theorem findHasZeroError [Sampler.Supplier] (T : Stopping) : @FindHasZeroError _ (settings T) := by
  let L : Laws Sampler.Supplier.S := Sampler.answerLaws T.run
  let L' : Laws Sampler.Supplier.S := fun q => {μ | (L q).Nonempty → μ ∈ L q}
  have few x valid rank := wp_le_expected (L' := L') (fun _ some _ h => h some) (T.expected_le x valid rank)
  refine ⟨fun x K valid rank lawful => Alg.chance_le_one.antisymm ?_, fun O runs past x ⟨valid, rank⟩ => ?_⟩
  · exact (sub_zero _).ge.trans (le_chance (L := L') lawful (rounds_remembering (few x valid rank)) le_rfl
      ((prob_eq_zero fun _ _ => not_not.2 trivial).trans_le zero_le))
  obtain ⟨K, lawful, law⟩ := runs past x valid rank
  let find := Sampler.stopped (x.find Approx.approxN) (2 * T.bound x)
  have below o : O past x o ≤ find.prob L' (· ∈ ({o} : Set _)) :=
    ((PMF.ofReal_real (O past x) o).symm.trans (congrArg _ (law o).symm)).trans_le
      (ofReal_chance_le lawful)
  refine ⟨(below none).trans (prob_remembering_of_hosted (few x valid rank) le_rfl),
    fun r occurs => by_contra fun rejected => occurs (le_zero_iff.1 ((below _).trans_eq (prob_eq_zero ?_)))⟩
  rintro _ out rfl
  have found := sure_remembering (P := ⊤) (Sampler.Texts.asks_quantum fun _ _ _ => trivial) _ out r rfl
  exact rejected (Answered.Passes.accepted
    ⟨valid, rank, (valid.find_sure rank _ r ((out_subst.1 found).mono fun _ _ _ => trivial)).2⟩)

open Classical in
/-- CONSISTENCY of `AnswersByRuns` (a witness): there are oracles whose calls are executions of this algorithm. -/
public theorem exists_answeredByFind [Sampler.Supplier] (T : Stopping)
    (some : ∀ q, Nonempty (Sampler.Supplier.S.Answer q)) :
    ∃ O : certSig.Oracle, ∀ past (x : FiltQuery), x.Valid → 1 ≤ x.k → ∃ K, @AnswersByRuns _ (settings T) K ∧
      (Sampler.stopped (x.find Approx.approxN) (2 * T.bound x)).Distributed K (O past x) := by
  let L : Laws Sampler.Supplier.S := Sampler.answerLaws T.run
  let K q := if h : (L q).Nonempty then h.some else .pure (some q).some
  have lawful q (h : (L q).Nonempty) : K q ∈ L q := by simpa only [K, dite_eq_left h] using h.some_mem
  have law (x : FiltQuery) : ∃ μ : PMF (certSig.Answer x), x.Valid → 1 ≤ x.k →
      (Sampler.stopped (x.find Approx.approxN) (2 * T.bound x)).Distributed (.fresh K) μ := by
    by_cases proper : x.Valid ∧ 1 ≤ x.k
    · have halts := rounds_remembering (T := 2 * T.bound x)
        (wp_le_expected (L' := .one K) (fun q h _ e => e ▸ lawful q h) (T.expected_le x proper.1 proper.2))
      exact (exists_dist halts).imp fun _ dist _ _ => dist.distributed
    · exact ⟨.pure none, fun h rank => (proper ⟨h, rank⟩).elim⟩
  choose μ hμ using law
  exact ⟨fun _ => μ, fun _ x h rank => ⟨.fresh K, fun _ => lawful, hμ x h rank⟩⟩

/-- Corollary 9.11, for any text. -/
public theorem anyAlgorithm [Sampler.Supplier] (T : Stopping) : @AnyAlgorithm _ (settings T) := by
  intro α t q₀ y O pos returns zero u
  obtain ⟨asking, halts, out⟩ := returns.asking pos
  let L : Laws certSig := fun x => Set.range (O · x)
  have laws h x : O h x ∈ L x := ⟨h, rfl⟩
  have answers : Vouches L fun x => .ask (S := certSig) x := by
    refine ⟨?_, fun x valid rank => ?_⟩
    · rintro x valid rank _ ⟨_, ⟨h, rfl⟩, occurs⟩ r rfl
      have passes : Answered.Passes ⟨x, r⟩ := (accepted_iff ⟨valid, rank⟩).1 ((zero h x ⟨valid, rank⟩).2 r occurs)
      exact ⟨passes.eq, passes.2.2⟩
    · refine (Laws.fn_le (L := L) (p := 0) (x := 1 / 2) ?_).trans_eq (zero_add _)
      rintro _ ⟨h, rfl⟩
      simpa using (zero h x ⟨valid, rank⟩).1
  have sound (z : α × List Answered) checked : z.1 = y := Out.det (asking.out_of_check (y := z) checked) out
  have rounds := asking.rounds_queried answers (T := 0) (fun x => (wp_ask_le ..).trans_eq (by simp)) halts
  refine ⟨chance_le laws (by norm_num) ((asking.prob_queried answers).trans_eq (by simp)),
    Alg.chance_le_one.antisymm ?_, sound⟩
  have never : u.prob L (· ∉ {o | ∀ z ∈ o, z.1 = y ∧ (check (S := noInterface) verifying t z).Out ⊤ true}) ≤
      .ofReal 0 :=
    (prob_eq_zero fun o occurs => not_not.2 fun z hz =>
      have checked := (asking.checked_queried answers o occurs z hz).printed
      ⟨sound z checked, checked⟩).trans_le zero_le
  exact (sub_zero _).ge.trans (le_chance laws rounds le_rfl never)

end QL.ModuleLattices
