/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P02.Q.Draw
public import QLStatement.P02.Text.Three.Algorithms
public import QL.P02.Decoder.Algorithms
public import QL.Algo.Lattice.Basis.ListsPoly
public import QL.Quantum.Texts.Calls.Fast
public import QL.P02.Q.StepBase
import QL.P02.Q.Step
public import QL.Lattice.Euclid.Flag.Basic
import QL.Prob.Pmf.Bits

/-! # Paper 2, the procedure of Corollary 19.7; Algorithm 22.1 and the algorithms of Propositions 22.2 and 23.1 -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory Matrix Alg
open scoped Pointwise

section
variable {K : Type} [Field K] [LinearOrder K] {S : Interface} {n : ℕ} {E : Fn S} {ans : AllowedAnswers S}
  {t : Alg S (QVec n)}

theorem asks_keepShort {ok} (h : t.Asks ans ok) (b : K) (c N : ℕ) : (keepShort t b c N).Asks ans ok :=
  .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => h.bind fun _ _ => .step

theorem total_keepShort_le {p : S.Query → ℕ} {y : ℕ} (h : t.total ans p ≤ y) (b : K) (c N : ℕ) :
    (keepShort t b c N).total ans p ≤ (N * y : ℕ) :=
  le_trans (wp_forEach_le (T := y) (good_on ans _) (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => h) (by simp)

variable [Emb K]

theorem re_normSq (y : QVec n) : re (normSq y : K) = ‖toSpace y‖ ^ 2 := by rw [map_ratCast, norm_vecR_sq]

theorem sure_keepShort {P : QVec n → Prop} (h : t.Sure ans P) (b : K) (i N : ℕ) :
    (keepShort t b i N).Sure ans fun U => Indep U ∧ U.length ≤ i ∧ ∀ y ∈ U, P y ∧ ‖toSpace y‖ ^ 2 ≤ re b := by
  refine Sure.forEach (fun _ U => Indep U ∧ U.length ≤ i ∧ ∀ y ∈ U, P y ∧ ‖toSpace y‖ ^ 2 ≤ re b)
    ⟨indep_nil, i.zero_le, nofun⟩ fun _ _ _ U _ hU => h.bind fun y hy => .step ?_
  split_ifs with c
  · refine ⟨indep_concat.2 ⟨hU.1, c.2.2⟩, by simpa using c.1, List.forall_mem_append.2 ⟨hU.2.2, ?_⟩⟩
    simpa only [List.forall_mem_singleton, hy, ← re_normSq (K := K), re_le_re, true_and] using c.2.1
  · exact hU

variable (hE : Upper E ans) {i N : ℕ} {b : K} {e : ℝ}

include hE in
/-- If each run adds a vector with conditional probability at least `0.15`, then `i` vectors are kept, except with
probability `e`. -/
theorem pr_keepShort {μ : PMF (QVec n)} (h : Law E t μ) {V : Submodule ℝ (Vec (Fin n))}
    (mem : t.Sure ans (toSpace · ∈ V))
    (le : ∀ V' < V, 0.15 ≤ μ.prob {y | toSpace y ∉ V' ∧ ‖toSpace y‖ ^ 2 ≤ re b}) (hi : i ≤ finrank ℝ V) (he : 0 < e)
    (he' : e < 1) (hN : 54 * (i + log (1 / e)) ≤ N) :
    (pr E (keepShort t b i N) fun U => U.length < i) ≤ .ofReal e := by
  have hp : (0.15 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  refine (hE.pr_forEach_le_successes (I := fun U => spanL U ≤ V) (len := List.length) (isLowerSet_Iio i) hp
    (fun _ _ U hU => mem.bind fun y hy => .step ?_) (fun _ _ U hU (lt : _ < i) => ?_) (s := [])
    (spanL_le.2 nofun)).trans (ENNReal.ofReal_le_ofReal ?_)
  · split
    · exact ⟨spanL_le.2 (List.forall_mem_append.2 ⟨spanL_le.1 hU, by simpa using hy⟩), by simp⟩
    · exact ⟨hU, le_rfl⟩
  · have proper : spanL U < V := hU.lt_of_ne fun same => by
      have rank_le : finrank ℝ V ≤ U.length := by
        rw [← same]
        simpa [Set.finrank, spanL] using finrank_range_le_card (R := ℝ) (fam U)
      omega
    rw [(h.map_step _).pr, PMF.pr_map]
    refine ENNReal.ofReal_le_ofReal
      (le_trans (μ.pr_mono (B := {y | toSpace y ∉ spanL U ∧ ‖toSpace y‖ ^ 2 ≤ re b}ᶜ) fun y hy kept => hy ?_) ?_)
    · rw [Set.mem_ofPred_eq, ← mem_spanQ, ← re_normSq (K := K), re_le_re] at kept
      simp [lt, kept.1, kept.2]
    · linarith [μ.pr_compl {y | toSpace y ∉ spanL U ∧ ‖toSpace y‖ ^ 2 ≤ re b}, le _ proper]
  have log_pos : 0 < log (1 / e) := log_pos (one_lt_one_div he he')
  calc _ ≤ exp (i - N * 0.15 / 2) := by
        simpa [(PMF.real_bernoulliReal hp).1] using (PMF.bernoulliReal 0.15).pr_successes_lt N i
    _ ≤ exp (-log (1 / e)) := exp_le_exp.2 (by linarith [i.cast_nonneg (α := ℝ)])
    _ = e := by rw [one_div, log_inv, neg_neg, exp_log he]

include hE in
/-- P02 Corollary 19.7, second claim; P03 Corollary 2.7; also with finite precision. -/
theorem pr_keepShort_qsample {B : List (QVec n)} {n' l : ℕ} (hB : Indep B) (ne : 1 ≤ B.length) (hn : B.length ≤ n')
    (hn' : 16 ≤ n') (hl : 1 ≤ l) {Z : Type} [Fintype Z] [DecidableEq Z] (U : Decoder B.length l Z) {s : ℝ} (hs : 0 < s)
    (hf : 1 - U.success (fam B) s ≤ 0.003) (fine : Fine (fam B) l n' (√2 / s)) {t : Alg S (Coefficients B.length)} {μ}
    (h : Law E t μ) (near : U.NearQ (fam B) n' s (√2 / s) μ) (hb : re b = 2 * n' / s ^ 2) (hi : i ≤ B.length)
    (he : 0 < e) (he' : e < 1) (hN : 54 * (i + log (1 / e)) ≤ N) :
    (pr E (keepShort (t.bind fun y => .pure (xptQ B y)) b i N) fun V =>
      ¬(V.length = i ∧ Indep V ∧ ∀ v ∈ V, toSpace v ∈ latL B ∧ ‖toSpace v‖ ≤ √(2 * n') / s)) ≤ .ofReal e := by
  have mem : (t.bind fun y => .pure (xptQ B y)).Sure ans (toSpace · ∈ latL B) := by
    rintro _ ⟨y, -, rfl⟩
    exact xptQ_mem _ y
  have bound_eq : re b = (√(2 * n') / s) ^ 2 := by rw [div_pow, sq_sqrt (by positivity), hb]
  have new_short V' (hV : V' < linearSpan (latL B)) :
      0.15 ≤ (μ.map (xptQ B)).prob {y | toSpace y ∉ V' ∧ ‖toSpace y‖ ^ 2 ≤ re b} := by
    rw [PMF.pr_map]
    refine (U.le_pr_short hB.isBasis ne hn hn' hl hs hf fine near hV).trans (PMF.pr_mono _ fun y hy => ?_)
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, vecR_xptQ, bound_eq]
    exact ⟨hy.1, pow_le_pow_left₀ (norm_nonneg _) hy.2 2⟩
  have enough := pr_keepShort hE (h.map (xptQ B)) (V := linearSpan (latL B)) (mem.mono fun _ h => subset_span h)
    new_short
    (by rwa [sp_latL, hB.finrank_spanL]) he he' hN
  refine le_trans (prob_mono fun V hV wrong => not_le.1 fun le => wrong ?_) enough
  obtain ⟨indep, length_le, short⟩ := sure_keepShort mem _ _ _ V hV
  exact ⟨length_le.antisymm le, indep, fun v hv =>
    ⟨(short v hv).1, le_of_sq_le_sq (bound_eq ▸ (short v hv).2) (by positivity)⟩⟩

variable {Γ : Ctx} {n c N : Γ.ι → ℕ} {b : Γ.ι → ℚ}

@[poly] theorem brisk_keepShort {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (QVec (n i))} (ht : Brisk Γ ans t) (hb : Poly Γ b) (hc : Poly Γ c) (hN : PolyU Γ N) :
    Brisk Γ ans fun i => keepShort (t i) (b i) (c i) (N i) := by
  refine .forEach (fun i u U => U.length ≤ u.length ∧ ∀ y ∈ U, (t i).Out (ans i) y) (fun _ => by simp)
    (fun i u x v U _ h _ ⟨y, hy, e⟩ => ?_) ((ht.feas.small.list hN.bd).mono fun i U ⟨u, v, e, h⟩ => ⟨h.1.trans ?_, h.2⟩)
    (.list_replicate hN .unit) .nil (ht.weaken.bind (.step _ ?_))
  · obtain rfl := out_step.1 e
    split
    · exact ⟨by simpa using h.1, by simpa [or_imp, forall_and, hy] using h.2⟩
    · exact ⟨h.1.trans (by simp), h.2⟩
  · simpa using (congrArg List.length e).ge.trans' (by simp)
  · simp only [Rat.cast_id]
    poly

theorem hfast_keepShort [HMode] [Phase] {a o M d : Γ.ι → ℕ} {t : ∀ i, Alg holeSig (QVec (n i))} (ht : HFast Γ a o M d t)
    (hb : Poly Γ b) (hc : Poly Γ c) (hN : PolyU Γ N) :
    HFast Γ a o M (fun i => N i * d i) fun i => keepShort (t i) (b i) (c i) (N i) := by
  have timed := brisk_keepShort ht.brisk hb hc hN
  obtain ⟨_, bound, cost⟩ := ht.cost
  refine ⟨timed, fun i => asks_keepShort (ht.wf i) _ _ _,
    fun i => total_keepShort_le (ht.calls i) .., _, hN.bd.mul bound, fun i => ?_⟩
  exact (total_keepShort_le (cost i) ..).trans_eq (by rw [mul_left_comm])

end

/-! ## Algorithm 22.1 -/

variable {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K] {S : Interface} {n k m q p : ℕ}

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {r : ℕ} {b : Fin r → F} [NeZero q]

theorem isBasis_over (h : LinearIndependent ℝ b) : IsBasis (fun j => (q : ℝ)⁻¹ • b j) ((q : ℝ)⁻¹ • spannedLattice b) :=
  (isBasis_spannedLattice h).smul (inv_ne_zero (NeZero.ne _))

/-- The overlattice `Y = q⁻¹ X` with `𝖺(q⁻¹ B j) = j mod q`, by `lab_overQ` (after Definition 20.6). -/
@[expose] noncomputable def overQ [FiniteDimensional ℝ F] (h : LinearIndependent ℝ b) (hk : r ≤ k) :
    Over (spannedLattice b) k q where
  Y := (q : ℝ)⁻¹ • spannedLattice b
  k' := r
  lab := ((Int.castAddHom (ZMod q)).compLeft _).comp (isBasis_over h).point.symm.toAddMonoidHom
  isLat := (isBasis_over h).isLat
  le y hy := (mem_smul_iff (inv_ne_zero (NeZero.ne _))).2
    (by rw [inv_inv, Nat.cast_smul_eq_nsmul]; exact nsmul_mem hy q)
  le_sp y hy := (linearSpan_smul (inv_ne_zero (NeZero.ne (q : ℝ))) _).le (subset_span hy)
  k'_le := hk
  surj a := ⟨(isBasis_over h).point fun i => (a i).val, funext fun j => by simp⟩
  ker y := by
    obtain ⟨z, rfl⟩ := (isBasis_over h).point.surjective y
    have multiple := (isBasis_over (q := q) h).latPoint_mem_smul_iff q z
    rw [smul_inv_smul₀ (NeZero.ne _), ← (isBasis_over h).coe_point] at multiple
    simpa using! multiple.symm

/-- `𝖺(q⁻¹ B j) = j mod q` -/
theorem lab_overQ [FiniteDimensional ℝ F] (h : LinearIndependent ℝ b) (hk : r ≤ k) {j : Coefficients r}
    {y : (overQ h hk).Y} (hy : y = (q : ℝ)⁻¹ • latticePoint b j) : (overQ (q := q) h hk).lab y = Ket.residueOf q j := by
  have point : y = (isBasis_over h).point j := Subtype.ext (by rw [hy, IsBasis.coe_point, latPoint_smul])
  exact congrArg (Ket.residueOf q) ((LinearEquiv.symm_apply_eq _).2 point)

omit [NeZero q] in
/-- PAPER. P02 Definition 20.6; P03, after Definition 3.4: `Y = q⁻¹ X` with `𝖺(q⁻¹ B j) = j mod q` is an overlattice of
`X` for `ℤ_q^k`. -/
theorem exists_over {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {r k q : ℕ}
    [NeZero q] {b : Fin r → F} (h : LinearIndependent ℝ b) (hk : r ≤ k) :
    ∃ (O : Over (spannedLattice b) k q) (e : O.k' = r), O.Y = (q : ℝ)⁻¹ • spannedLattice b ∧
      ∀ (j : Coefficients r) (y : O.Y),
      y = (q : ℝ)⁻¹ • latticePoint b j → ∀ i, O.lab y i = (j (i.cast e) : ZMod q) :=
  ⟨overQ h hk, rfl, rfl, fun _ _ hy => congrFun (lab_overQ h hk hy)⟩

end

theorem labQ_eq [NeZero q] {B : List (QVec n)} (h : Indep B) (hk : B.length ≤ k) (z)
    (hz : toSpace z ∈ (overQ (q := q) h hk).Y) :
    labQ B q z = (overQ h hk).lab ⟨_, hz⟩ := by
  obtain ⟨a, e⟩ := (isBasis_over (q := q) h).mem_iff.1 hz
  rw [latPoint_smul] at e
  obtain rfl : (fun i => (a i : ℚ) / q) ᵥ* rowsOf B = z := toSpace_injective <| by
    simpa [vecR_vecMul, latticePoint_eq_sum_cast ℝ, Finset.smul_sum, smul_smul, div_eq_inv_mul] using e
  refine .trans (funext fun j => ?_) (lab_overQ h hk e.symm).symm
  simp [Ket.residueOf, labQ, h.coords_eq, mul_div_cancel₀ _ (NeZero.ne (q : ℚ))]

open Euclid Real in
theorem fine_iff {n d l : ℕ} {B : List (QVec d)} (h : Indep B) {r : ℚ} (hr : 0 ≤ r) :
    Fine (fam B) l n √r ↔ ∀ b ∈ dualL B, 16 * n * r * normSq b ≤ 4 ^ l := by
  obtain ⟨length_eq, fam_eq⟩ := h.dualL
  have squared (j : Fin (dualL B).length) : 4 * √n * √r * ‖dualFamily (fam B) (j.cast length_eq)‖ ≤ 2 ^ l ↔
      16 * n * r * normSq (dualL B)[j] ≤ 4 ^ l := by
    have vector : dualFamily (fam B) (j.cast length_eq) = toSpace (dualL B)[j] := (congrFun fam_eq j).symm
    have square : (4 * √n * √r * ‖toSpace (dualL B)[j]‖) ^ 2 = (16 * n * r * normSq (dualL B)[j] : ℚ) := by
      rw [mul_pow, mul_pow, mul_pow, norm_vecR_sq, sq_sqrt (by positivity), sq_sqrt (mod_cast hr)]
      push_cast
      norm_num
    rw [vector, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, square, ← four_pow_eq]
    norm_cast
  rw [List.forall_mem_iff_forall_getElem]
  exact ⟨fun fine i hi => (squared ⟨i, hi⟩).1 (fine _), fun le j => (squared (j.cast length_eq.symm)).2 (le _ _)⟩

variable [Minimal]

theorem Minimal.dual_short {B : List (QVec n)} (h : Indep B) (ne : B ≠ []) :
    toSpace (Minimal.dual B) ∈ Euclid.dual (latL B) ∧ Minimal.dual B ≠ 0 ∧
      ‖toSpace (Minimal.dual B)‖ ≤ successiveMinimum (Euclid.dual (latL B)) 1 := by
  have same : Common.latticeOf (rowsOf (dualL B))ᵀ = Euclid.dual (latL B) := h.latL_dualL.2
  obtain ⟨mem, nonzero, short⟩ := Minimal.dual_spec B ne h
  exact ⟨same ▸ mem, nonzero, same ▸ short.trans_eq (one_mul _)⟩

theorem exactMinima_spec {B : List (QVec n)} (h : Indep B) : IsFull (latL B) (fam (exactMinima B)) ∧
    ∀ i, ‖fam (exactMinima B) i‖ = successiveMinimum (latL B) (i + 1) := by
  obtain ⟨⟨mem, indep⟩, short⟩ := (Minimal.minima B.length n).spec (rowsOf B)ᵀ (indep_iff_rat.1 h)
  have full : IsFull (latL B) (fam (exactMinima B)) :=
    ⟨indep_ofFn.2 indep, fun i => fam_ofFn _ ▸ mem _, List.length_ofFn.trans h.rk_latL.symm⟩
  exact ⟨full, full.norm_eq_lam fun i => fam_ofFn _ ▸ (short _).trans_eq (one_mul _)⟩

/-- The algorithm of Proposition 22.2 ends if the procedures that it calls end. -/
theorem Iter.finitary_short {D : Draws S K k m q p} (hD : D.All Finitary) {I : Iter K n}
    {G : Gauss S K n k m q I.B.length} (hX : ∀ r, Finitary (G.onX r)) (hG : ∀ l s, Finitary (G.onG l s))
    (hQ : ∀ l ϱ ω U s r, Finitary (G.qs l ϱ ω U s r)) : Finitary (I.short D G) := by
  have samp U σ : Finitary (I.sampler G U σ) := by walk !
  walk ! [finitary_round hD (samp _), finitary_direction hD (samp _)]

end QL.P02
