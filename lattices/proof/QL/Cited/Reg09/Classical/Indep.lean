/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Classical.Basic
public import QLStatement.Cited.Reaches
import QL.Cited.Reg09.Classical.Routines
import QL.Algo.Lattice.Basis.Babai
import QL.Algo.Lattice.Basis.Lists
import QL.Text.Party.Laws
import QL.Num.Field.Grid
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Subspace
import QL.Prob.Tail.Span

/-! # Reg09, Section 3.3: independent vectors from discrete Gaussian samples (Lemma 3.15, Corollary 3.16, Lemma 3.17) -/

public section

namespace QL.Reg09

open Common Cryptography Process Matrix Real Euclid
open P02 (maxNormSq)

variable {n : ℕ} {B : RatMatrix n n} {r ε δ φ : ℝ}

/-- Reg09 Lemma 3.15 (`outside_subspace`) in coefficient vectors. -/
theorem pr_notMem_ge (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hr : √2 * smoothingParameter ε (latticeOf B) ≤ r) (hr' : 0 < r) {H : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
      (hH : H ≠ ⊤) :
    1 / 10 ≤ (gauss B r).prob {a | toSpace (point B a) ∉ H} := by
  have same_law := congrArg (·.prob {y | y ∉ H}) (gauss_map_point h hr')
  simp only [PMF.pr_map] at same_law
  refine (outside_subspace (isLat_latP B) hε hε' hr fun le => hH ?_).trans_eq same_law.symm
  exact top_unique (h.span_latP_eq_top.ge.trans le)

/-- Reg09 Corollary 3.16 -/
theorem pr_span_ne_top_le (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hr : √2 * smoothingParameter ε (latticeOf B) ≤ r) (hr' : 0 < r) :
    ((gauss B r).samples (n ^ 2)).prob {l | P02.spanL (l.map (point B)) ≠ ⊤} ≤ n * (9 / 10) ^ n := by
  have inside (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : W ≠ ⊤) :
    (gauss B r).prob {a | toSpace (point B a) ∈ W} ≤
      9 / 10 := by
    have total := (gauss B r).pr_add_pr_compl {a | toSpace (point B a) ∈ W}
    change _ + (gauss B r).prob {a | toSpace (point B a) ∉ W} = 1 at total
    linarith [pr_notMem_ge h hε hε' hr hr' hW]
  have blocks := PMF.pr_pi_span_ne_top_le (K := ℝ) (v := fun a => toSpace (point B a)) (t := n)
    (fun _ : Fin (n ^ 2) => gauss B r) (by norm_num) (fun _ => inside) (by simp [sq])
  rw [finrank_euclideanSpace_fin] at blocks
  rw [PMF.samples, PMF.pr_map]
  refine le_of_eq_of_le (congrArg _ (Set.ext fun x => ?_)) blocks
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, P02.spanL, P02.range_fam]
  congr! 2
  ext y
  simp [List.mem_ofFn']

theorem maxNormSq_pos {B : RatMatrix n n} (hn : 1 ≤ n) (h : HasIndependentColumns B) : 0 < maxNormSq (reduced B) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := h.isBasis_lllOf.posDef.diag_pos (i := 0)
  rw [maxNormSq, reduced, P02.cols, List.ofFn_succ]
  exact lt_max_of_lt_left this

/-- The reduction of Lemma 3.17, as a party. -/
noncomputable abbrev givp (B : RatMatrix n n) : Process (dgsSig n) (Fin n → RatVector n) := (givpText B).party

private theorem givp_eq (h : HasIndependentColumns B) : givp B =
    ((List.range (2 * n + 1)).mapM fun i => times (n ^ 2) (query (S := dgsSig n) (maxNormSq (reduced B) / 4 ^ i))).bind
      fun l => ret fun i : Fin n =>
        (shortestSet (reduced B) (l.map fun Si => pickBasis (Si.map (point B)))).getD i 0 := by
  simp only [givp, givpText, bind_eq, party_bind, party_mapM, party_times, party_step, ret_bind,
    (meets_basisText h).party_unfold, mapM_map, bind_assoc']
  rfl

private theorem sqrt_max_le {S : List (RatVector n)} (hr : 0 ≤ r) :
    √(maxNormSq S) ≤ r ↔ ∀ v ∈ S, ‖toSpace v‖ ≤ r := by
  unfold maxNormSq
  induction S with
  | nil => simpa
  | cons a S ih =>
    rw [List.forall_mem_cons, ← ih]
    simp only [List.map_cons, List.foldr_cons, Rat.cast_max, sqrt_le_left hr, max_le_iff, norm_pt_two, P02.normSq]

theorem shortestSet_spec (S : List (RatVector n)) (l) :
    (shortestSet S l = S ∨ shortestSet S l ∈ l ∧ (shortestSet S l).length = n) ∧
    maxNormSq (shortestSet S l) ≤ maxNormSq S ∧ ∀ U ∈ l, U.length = n → maxNormSq (shortestSet S l) ≤ maxNormSq U := by
  unfold shortestSet
  induction l generalizing S with
  | nil => simp
  | cons U l ih => have := ih (if U.length = n ∧ maxNormSq U < maxNormSq S then U else S); grind

private theorem isFull_getD {T : List (RatVector n)} (hT : P02.Indep T) (len : T.length = n)
    (mem : ∀ v ∈ T, toSpace v ∈ latticeOf B) :
    AreIndependentLatticeVectors B fun i => T.getD i 0 := by
  have e (i : Fin n) : T.getD i 0 = T[i.cast len.symm] := by simp [len]
  simp only [isFull_iff, e]
  exact ⟨fun i => mem _ (List.getElem_mem _), hT.comp _ (Fin.cast_injective len.symm)⟩

private theorem reduced_spec (h : HasIndependentColumns B) :
    P02.Indep (reduced B) ∧ (reduced B).length = n ∧ ∀ v ∈ reduced B, toSpace v ∈ latticeOf B :=
  ⟨P02.indep_cols.2 h.isBasis_lllOf, List.length_ofFn, List.forall_mem_ofFn_iff.2 h.isFull_lllOf.1⟩

theorem givp_asked (hB : HasIndependentColumns B) {ans w} (h : (givp B).Asked ans w) :
    ∃ i ≤ 2 * n, w = maxNormSq (reduced B) / 4 ^ i := by
  simp only [givp_eq hB, asked_bind, not_asked_ret, and_false, exists_false, or_false] at h
  obtain ⟨i, hi, h⟩ := asked_mapM h
  exact ⟨i, Nat.le_of_lt_succ (List.mem_range.1 hi), asked_query.1 (asked_times h)⟩

/-- Whatever the answers, the output consists of `n` linearly independent lattice vectors. -/
theorem givp_full (h : HasIndependentColumns B) {ans v} (hv : (givp B).CanReturn ans v) :
    AreIndependentLatticeVectors B v := by
  obtain ⟨l, -, rfl⟩ := out_bind.1 (givp_eq h ▸ hv)
  obtain e | ⟨mem, len⟩ := (shortestSet_spec (reduced B) (l.map fun Si => pickBasis (Si.map (point B)))).1
  · rw [e]; exact isFull_getD (reduced_spec h).1 (reduced_spec h).2.1 (reduced_spec h).2.2
  · obtain ⟨Si, -, e⟩ := List.mem_map.1 mem
    rw [← e] at len ⊢
    refine isFull_getD (P02.pickBasis_spec _).1 len fun v hv => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 ((P02.pickBasis_spec _).2.1.subset hv)
    exact point_mem B a

/-- Some `r_i` lies between `φ` and `2 φ`, by Claim 2.13. -/
private theorem exists_index (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hφ : √2 * smoothingParameter ε (latticeOf B) ≤ φ) (lt : φ < √(maxNormSq (reduced B))) :
    ∃ i ≤ 2 * n, φ < √(maxNormSq (reduced B) / 4 ^ i : ℚ) ∧ √(maxNormSq (reduced B) / 4 ^ i : ℚ) ≤ 2 * φ := by
  simp only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Real.sqrt_div_four_pow]
  have last : √(maxNormSq (reduced B)) / 2 ^ (2 * n + 1) ≤ φ := by
    have length_le : √(maxNormSq (reduced B)) ≤ √2 ^ n * successiveMinimum (latticeOf B) n :=
      (sqrt_max_le (by positivity)).2 fun v => norm_reduced_le h (v := v)
    have claim : √(log (1 / ε) / π) * (successiveMinimum (latticeOf B) n / n) ≤ smoothingParameter ε (latticeOf B) :=
      (le_eta h hn hε).2.trans (le_eta h hn hε).1
    have root_ge : 1 / 2 ≤ √(log (1 / ε) / π) := by logs [1 ≤ log (1 / ε)]
    have rank_le : √2 ^ n / 2 ^ (2 * n) ≤ 1 / n := by logs
    calc _ ≤ √2 ^ n * successiveMinimum (latticeOf B) n / 2 ^ (2 * n + 1) := by gcongr
      _ = 1 / 2 * (successiveMinimum (latticeOf B) n * (√2 ^ n / 2 ^ (2 * n))) := by ring
      _ ≤ √(log (1 / ε) / π) * (successiveMinimum (latticeOf B) n * (1 / n)) := by gcongr
      _ ≤ smoothingParameter ε (latticeOf B) := by rwa [mul_one_div]
      _ ≤ √2 * smoothingParameter ε (latticeOf B) := le_mul_of_one_le_left (Euclid.eta_nonneg ..) one_lt_sqrt_two.le
      _ ≤ φ := hφ
  exact exists_div_pow_mem_Ioc two_pos lt ((div_le_iff₀' (by positivity)).1 last)

/-- The set `S_i` does not span the space or contains a long vector. -/
private def Bad (B : RatMatrix n n) (R : ℝ) : Set (List (Coef n)) :=
  {l | P02.spanL (l.map (point B)) ≠ ⊤} ∪ {l | ∃ a ∈ l, R < ‖toSpace (point B a)‖}

variable {c τ : ℝ}

private theorem pr_bad_le (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hr : √2 * smoothingParameter ε (latticeOf B) ≤ r) (hr' : 0 < r)
    (tail : (gauss B r).prob {a | c * r < ‖toSpace (point B a)‖} ≤ τ) :
    ((gauss B r).samples (n ^ 2)).prob (Bad B (c * r)) ≤ n * (9 / 10) ^ n + n ^ 2 * τ := by
  refine (PMF.pr_union_le ..).trans (add_le_add (pr_span_ne_top_le h hε hε' hr hr') ?_)
  exact (PMF.pr_samples_exists_le _ _ {a | c * r < ‖toSpace (point B a)‖}).trans (by push_cast; gcongr)

private theorem fresh_good {l} (hl : l ∉ Bad B r) (hr : 0 ≤ r) :
    (pickBasis (l.map (point B))).length = n ∧ √(maxNormSq (pickBasis (l.map (point B)))) ≤ r := by
  simp only [Bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_exists, not_and, not_lt] at hl
  obtain ⟨ind, sub, sp⟩ := P02.pickBasis_spec (l.map (point B))
  refine ⟨?_, (sqrt_max_le hr).2 fun v hv => ?_⟩
  · have := finrank_span_eq_card ind
    rw [show Submodule.span ℝ _ = ⊤ from sp.trans hl.1] at this
    simpa using this.symm
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (sub.subset hv)
    exact hl.2 a ha

private theorem norm_getD_le (h : HasIndependentColumns B) {l U} (hU : U = reduced B ∨ U ∈ l ∧ U.length = n)
    (le : √(maxNormSq U) ≤ r) (i : Fin n) :
    ‖toSpace ((shortestSet (reduced B) l).getD i 0)‖ ≤ r := by
  obtain ⟨h₁, h₂, h₃⟩ := shortestSet_spec (reduced B) l
  have len := h₁.elim (fun e => (congrArg _ e).trans (reduced_spec h).2.1) And.right
  have := hU.elim (fun e => h₂.trans_eq (congrArg _ e.symm)) fun e => h₃ U e.1 e.2
  exact (sqrt_max_le ((sqrt_nonneg _).trans le)).1 ((sqrt_le_sqrt (Rat.cast_le.2 this)).trans le) _ (by simp [len])

private theorem pr_run_bad_le (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) {w : ℚ}
    (hr : √2 * smoothingParameter ε (latticeOf B) ≤ √w) (hr' : 0 < √w)
    (tail : (gauss B √w).prob {a | c * √w < ‖toSpace (point B a)‖} ≤ τ) {σ : Type}
    {O : ℚ → σ → PMF (Coef n × σ)} (hO : ∀ s, ((O w s).map Prod.fst).totalVariation (gauss B √w) ≤ δ) (s : σ) :
    ((times (n ^ 2) (query (S := dgsSig n) w)).run O s).prob {r | r.1 ∈ Bad B (c * √w)} ≤
      n ^ 2 * δ + n * (9 / 10) ^ n + n ^ 2 * τ := by
  have near := tv_run_call_le (K := fun _ => gauss B √w) (g := O)
    ((Costs.query (S := dgsSig n) (q := w) le_rfl).times (n ^ 2))
    ((PMF.tv_nonneg ..).trans (hO s)) (fun q s hq => by obtain rfl := asked_query.1 (asked_times hq); exact hO s) s
  have bad := (PMF.pr_le_add_tv _ _ (Bad B (c * √w))).trans (add_le_add_right near _)
  rw [PMF.pr_map, call_times, call_query] at bad
  refine bad.trans ?_
  push_cast
  linarith [pr_bad_le h hε hε' hr hr' tail]

/-- The proof of Lemma 3.17, for any bound `τ` for the probability of a vector longer than `c r`. -/
theorem givp_spec_of_tail (h : HasIndependentColumns B) (hn : 1 ≤ n) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hφ : √2 * smoothingParameter ε (latticeOf B) ≤ φ) (hc : 1 ≤ 2 * c)
    (tail : ∀ r, 0 < r → (gauss B r).prob {a | c * r < ‖toSpace (point B a)‖} ≤ τ) {σ : Type}
    {O : ℚ → σ → PMF (Coef n × σ)} (hO : ∀ w s, φ < √(w : ℚ) → ((O w s).map Prod.fst).totalVariation (gauss B √w) ≤ δ)
    (s : σ) :
    ((givp B).run O s).prob {v | ¬∀ i, ‖toSpace (v.1 i)‖ ≤ 2 * c * φ} ≤
      n ^ 2 * δ + n * (9 / 10) ^ n + n ^ 2 * τ := by
  have h0 : 0 ≤ φ := le_trans (mul_nonneg (sqrt_nonneg _) (Euclid.eta_nonneg ..)) hφ
  rw [givp_eq h]
  rw [pr_run_map _ _ _ _ fun v : Fin n → RatVector n => ¬∀ i, ‖toSpace (v i)‖ ≤ 2 * c * φ]
  rcases le_or_gt √(maxNormSq (reduced B)) φ with le | lt
  · obtain ⟨w, hw⟩ := exists_rat_gt (φ ^ 2)
    have hδ := (PMF.tv_nonneg ..).trans (hO w s (lt_sqrt_of_sq_lt hw))
    have hτ := (PMF.pr_nonneg ..).trans (tail 1 one_pos)
    refine le_trans (PMF.pr_mono _ (B := ∅) fun r hr => hr fun i => ?_) (by rw [PMF.pr_empty]; positivity)
    exact norm_getD_le h (.inl rfl) (le.trans (le_mul_of_one_le_left h0 hc)) i
  obtain ⟨i, hi, lt, le⟩ := exists_index h hn hε hε' hφ lt
  have hw := h0.trans_lt lt
  have c0 : 0 ≤ c := by linarith
  have all_bad := pr_run_mapM_le
    (f := fun i : ℕ => times (n ^ 2) (query (S := dgsSig n) (maxNormSq (reduced B) / 4 ^ i : ℚ)))
    (A := Bad B (c * √(maxNormSq (reduced B) / 4 ^ i : ℚ))) (List.mem_range.2 (Nat.lt_succ_of_le hi))
    (pr_run_bad_le h hε hε' (hφ.trans lt.le) hw (tail _ hw) fun s => hO _ s lt) s
  refine le_trans (PMF.pr_mono _ fun r hr => ?_) all_bad
  intro Si hS
  by_contra hA
  obtain ⟨len, le'⟩ := fresh_good hA (by positivity)
  refine hr fun j => norm_getD_le h (.inr ⟨List.mem_map_of_mem hS, len⟩) (le'.trans ?_) j
  rw [mul_comm 2, mul_assoc]
  gcongr

/-- Reg09 Lemma 3.17. The oracle may have a state; its answers at widths up to `φ` are arbitrary. -/
theorem givp_spec (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hφ : √2 * smoothingParameter ε (latticeOf B) ≤ φ) {σ : Type} {O : ℚ → σ → PMF (Coef n × σ)}
    (hO : ∀ w s, φ < √(w : ℚ) → ((O w s).map Prod.fst).totalVariation (gauss B √w) ≤ δ) (s : σ) :
    ((givp B).run O s).prob {v | ¬∀ i, ‖toSpace (v.1 i)‖ ≤ 2 * √n * φ} ≤ n ^ 2 * δ + n * (9 / 10) ^ n +
      n ^ 2 / 4 ^ n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h1 : (1 : ℝ) ≤ √n := one_le_sqrt.2 (mod_cast hn)
  exact (givp_spec_of_tail h hn hε hε' hφ (by linarith) (fun _ => pr_gauss_tail h) hO s).trans_eq (by rw [mul_one_div])

private theorem call_of_run {O : ℚ → PMF (Coef n)} (hO : ∀ w, φ < √(w : ℚ) → (O w).totalVariation (gauss B √w) ≤ δ)
    (w : ℚ) (u : Unit) (lt : φ < √w) : (((O w).map (·, u)).map Prod.fst).totalVariation (gauss B √w) ≤ δ := by
  rw [PMF.map_comp]
  exact (congrArg (PMF.totalVariation · _) (PMF.map_id _)).trans_le (hO w lt)

/-- The same for a stateless oracle. -/
theorem givp_call (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hφ : √2 * smoothingParameter ε (latticeOf B) ≤ φ) {O : ℚ → PMF (Coef n)}
    (hO : ∀ w, φ < √(w : ℚ) → (O w).totalVariation (gauss B √w) ≤ δ) :
    ((givp B).call O).prob {v | ¬∀ i, ‖toSpace (v i)‖ ≤ 2 * √n * φ} ≤
      n ^ 2 * δ + n * (9 / 10) ^ n + n ^ 2 / 4 ^ n := by
  rw [call_eq_run, PMF.pr_map]
  exact givp_spec h hε hε' hφ (call_of_run hO) ()

/-- `O` solves `DGS_(√(2 n) η_ε(L)/α)` within `δ`. -/
@[expose] def SamplesSmooth (α ε δ : ℝ) (O : RatMatrix n n × ℚ → PMF (Coef n)) : Prop :=
  ∀ B w, HasIndependentColumns B → √(2 * n) * smoothingParameter ε (latticeOf B) / α < √(w : ℚ) →
    (O (B, w)).totalVariation (gauss B √w) ≤ δ

theorem SamplesSmooth.nonneg {α O} (hO : SamplesSmooth (n := n) α ε δ O) (h : HasIndependentColumns B) : 0 ≤ δ :=
  have ⟨w, hw⟩ := exists_rat_gt ((√(2 * n) * smoothingParameter ε (latticeOf B) / α) ^ 2)
  (PMF.tv_nonneg ..).trans (hO B w h (lt_sqrt_of_sq_lt hw))

theorem givpErr_sub_add_le (hn : 1 ≤ n) {η : ℝ} (hη : 0 ≤ η) : givpErr n (δ - η) + η ≤ givpErr n δ := by
  logs [givpErr, η ≤ n ^ 2 * η]

/-- Reg09 Lemma 3.17 with the remark before it: `GIVP` within `2 √2 n η_ε(L)/α`. -/
theorem SamplesSmooth.givp_spec {α O} (hO : SamplesSmooth α ε δ O) (h : HasIndependentColumns B) (hn : 1 ≤ n)
    (h0 : 0 < α) (h1 : α ≤ 1) (hε : 0 < ε) (hε' : ε ≤ 1 / 10) :
    ((givp B).call fun w => O (B, w)).prob {v | ¬(GIVP n (2 * √2 * n / α) (smoothingParameter ε)).IsSolution B v} ≤
      givpErr n δ := by
  have smooth : √2 * smoothingParameter ε (latticeOf B) ≤ √(2 * n) * smoothingParameter ε (latticeOf B) / α := by logs
  refine le_trans ?_ (givp_call h hε hε' smooth fun w => hO B w h)
  refine PMF.pr_le_of_support fun v hv wrong short =>
    wrong ⟨givp_full h (mem_support_call.1 hv), fun i => (short i).trans_eq ?_⟩
  rw [sqrt_mul zero_le_two]
  linear_combination 2 * √2 * smoothingParameter ε (latticeOf B) / α * mul_self_sqrt n.cast_nonneg

/-! ### An oracle that answers by vectors -/

theorem givpVec_full (h : HasIndependentColumns B) {ans v} (hv : (givpVecText B).party.CanReturn ans v) :
    AreIndependentLatticeVectors B v :=
  givp_full h (out_of_subst (party_answered .. ▸ hv :))

/-- [Reg09, Lemma 3.17] for answers that are vectors. -/
theorem givpVec_spec (h : HasIndependentColumns B) (hε : 0 < ε) (hε' : ε ≤ 1 / 10)
    (hφ : √2 * smoothingParameter ε (latticeOf B) ≤ φ) {σ : Type} {O : ℚ → σ → PMF (RatVector n × σ)}
    (hO : ∀ w s, φ < √(w : ℚ) → ((O w s).map Prod.fst).totalVariation ((gauss B √w).map (point B)) ≤ δ) (s : σ) :
    ((givpVecText B).party.run O s).prob
      {v | ¬(AreIndependentLatticeVectors B v.1 ∧ ∀ i, ‖toSpace (v.1 i)‖ ≤ 2 * √n * φ)} ≤
      n ^ 2 * δ + n * (9 / 10) ^ n + n ^ 2 / 4 ^ n := by
  have reads_back : coefOf B ∘ point B = id := funext fun a => by simp [coefOf, latCoef_point h]
  refine le_trans (PMF.pr_le_of_support (B := {r | ¬∀ i, ‖toSpace (r.1 i)‖ ≤ 2 * √n * φ})
    fun r hr wrong short => wrong ⟨givpVec_full h (within_top.out hr), short⟩) ?_
  rw [givpVecText, party_answered, run_subst]
  refine givp_spec h hε hε' hφ (fun w s wide => ?_) s
  refine le_trans (le_of_eq ?_) ((PMF.tv_map_le _ _ (coefOf B)).trans (hO w s wide))
  rw [PMF.map_comp, PMF.map_comp, reads_back, PMF.map_id, party_bind, party_put, run_bind, run_query]
  exact congrArg (PMF.totalVariation · _) (PMF.map_comp (fun r : RatVector n × σ => (coefOf B r.1, r.2)) _ Prod.fst)

end QL.Reg09
