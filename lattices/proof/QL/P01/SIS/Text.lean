/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.SIS.Lattice
public import QL.P01.Dense.Cvp
public import QL.P01.Zero.Told
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Lattice.Given.Sizes
import QL.P01.MLWE.Poly
import QL.P01.Decode.Lattice.VJ
import QL.Algebra.Negacyclic.Norm
import QL.Lattice.Filtration.NdMax

/-! # The algorithm of Theorem D (a), over the algorithms of Corollary 9.9 and Theorem B (d) -/

public section

namespace QL.SIS

section
open Alg Euclid Matrix Module MLWE
open scoped ENNReal

/-- The cost of an execution, if a call costs `T` and a round of a loop `1`: at most `2 + 12` calls are made. -/
theorem find_wp {n q d k : ℕ} [NeZero n] (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) (T : ℕ) :
    (find A).wp ((Laws.on (tryAns.add dgsAns)).fn fun _ => T) 1 0 ≤ (16 : ℕ) * (T + 1 : ℕ) := by
  have costs : Costs (tryAns.add dgsAns) ⊤ (fun _ => T) 1 (find A) (2 * (T + 1) + 1 + (12 * (T + 1) + 1))
      fun o => ∀ y ∈ o, True :=
    .step_bind <| .step_bind <| .andThen (P := ⊤) (.inl (.tries ((Spends.call trivial).imp fun _ _ _ _ => trivial)))
      fun _ _ => .step_bind <| .step_bind <| .inr <| .step_bind <| .step_bind <| .step_bind <|
        .tries ((Spends.call trivial).finish fun _ _ => .step_bind (.step fun _ _ => trivial))
  simpa using (costs.le (r' := 16 * (T + 1)) (by omega)).cost

/-- The test of Step 3 on coordinates. -/
private theorem test_iff {n k : ℕ} [NeZero n] {T S : ℚ} (hT : 0 < √(T : ℝ)) (hS : 0 < √(S : ℝ)) (y : Fin (k * n) → ℤ) :
    (y ≠ 0 ∧ (normSq y : ℤ) ≤ T ∧ ∀ l, (y l : ℚ) ^ 2 ≤ S) ↔
      latticePoint (stdVecs n k) y ≠ 0 ∧ ‖latticePoint (stdVecs n k) y‖ ≤ √T ∧ ∀ p, |latticePoint
        (stdVecs n k) y p| ≤ √S := by
  refine and_congr ((map_ne_zero_iff _ realizes_std.latticePoint_injective).symm) (and_congr ?_ ?_)
  · rw [Real.le_sqrt (norm_nonneg _) (Real.sqrt_pos.1 hT).le, latPoint_stdVecs,
      ← Negacyclic.vectorNorm_eq_norm_embedVec,
      vecNorm_ofCoords_sq]
    norm_cast
  · rw [← finProdFinEquiv.forall_congr_right]
    refine forall_congr' fun p => ?_
    rw [Real.le_sqrt (abs_nonneg _) (Real.sqrt_pos.1 hS).le, sq_abs, latPoint_stdVecs,
      show embedVec 1 (ofCoords y) p = y (finProdFinEquiv p) by simp [ofCoords]]
    norm_cast

/-- Step 1: what is proved of the first nonzero term `X` of the canonical filtration of `M`. -/
structure IsFirstTerm {n q d k : ℕ} [NeZero n] (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q))
    (X : Submodule ℤ (EuclideanSpace ℝ (Fin k × Fin n))) : Prop where
  eq_term (h : IsDiscreteLattice (lat A)) : X = term h 1
  semistable : Semistable X
  ndMax_eq : determinantSmoothing X = normalizedDet X
  nd_le : normalizedDet X ≤ (q : ℝ) ^ ((d : ℝ) / k)
  one_le : 1 ≤ normalizedDet X

/-- PAPER. Proof of Theorem D (a), Steps 1 and 2: the first nonzero term `X` of the canonical filtration of `M` is
semistable, `λ = nd_max X = nd X = nd₁ M ≤ q^(d/k)`, and `1 ≤ λ ≤ q`, as `X ⊆ R^k` is an integral lattice. -/
theorem first_term {a q d k : ℕ} (hk : d < k) (hq : 2 ≤ q) {A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)}
    {M : Submodule (Negacyclic ℤ (2 ^ a)) (Fin k → Negacyclic ℤ (2 ^ a))}
    (hM : ∀ y, y ∈ M ↔ A *ᵥ reduceVector q y = 0) {X Y} (chain : IsCanonicalList (modLat 1 M) (⊥ :: X :: Y)) :
    Semistable X ∧ determinantSmoothing X = normalizedDet X ∧
      normalizedDet X = successiveNormalizedDet (modLat 1 M) 1 ∧ normalizedDet X ≤ (q : ℝ) ^ ((d : ℝ) / k) ∧
      1 ≤ normalizedDet X ∧ normalizedDet X ≤ q := by
  obtain rfl : M = Negacyclic.kernelMod A := Submodule.ext hM
  have h := isModLat_lat (by omega) A
  have h0 : lat A ≠ ⊥ := h.isLat.rk_eq_zero_iff.not.1 (by rw [h.rk_eq]; exact (Nat.mul_pos hk.pos h.pos).ne')
  have pos := h.isLat.len_pos h0
  obtain rfl : X = term h.isLat 1 := by
    have second := congrArg (·[1]?) ((isCanonicalList_iff h.isLat).1 chain)
    simp only [terms, List.getElem?_map, List.getElem?_range (Nat.succ_lt_succ pos)] at second
    exact Option.some.inj second
  have stable := (isStableChain_iff h.isLat (Y := term h.isLat)).2 ⟨rfl, fun _ _ => rfl⟩
  have semistable : Semistable (term h.isLat 1) := along_bot (term h.isLat 1) ▸ stable.semistable 0 pos
  obtain ⟨⟨le, -, least⟩, -⟩ : IsDestabilizing (term h.isLat 1) _ := isDestabilizing_term_one h.isLat h0
  have hX := h.isLat.mono le
  have first := least.trans (h.isLat.minNormalizedDet_eq_ndj h0)
  obtain ⟨first_le, nd_le⟩ := nd_lat_le (by omega) A hk.pos
  have bound := first.trans_le (first_le.trans nd_le)
  refine ⟨semistable, semistable.ndMax_eq hX, first, bound, ?_, bound.trans (Real.rpow_le_self_of_one_le
    (mod_cast one_le_two.trans hq) (div_le_one_of_le₀ (mod_cast hk.le) k.cast_nonneg))⟩
  have integral : latOf (stdVecs _ k) ((term h.isLat 1).comap (latticePoint (stdVecs _ k))) = term h.isLat 1 :=
    Submodule.map_comap_eq_self (le.trans ((latOf_kerCoords A).ge.trans LinearMap.map_le_range))
  have rank : 2 * latticeRank (term h.isLat 1) ≠ 0 := by simpa using hX.rk_eq_zero_iff.not.2 semistable.1
  rw [← one_le_pow_iff_of_nonneg hX.nd_pos.le rank, pow_mul', hX.nd_pow, ← integral]
  exact one_le_covol_sq realizes_std.toIsGram _

section
variable {a q d k : ℕ} (hd : 1 ≤ d) (hk : d < k) (hq : 2 ≤ q) (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q))
include hd hk hq

omit hd hk in
private theorem realizes_ker : ((std (2 ^ a) k).sub (kerCoords A)).Realizes
    (fun i => latticePoint (stdVecs _ k) (hnfOf (kerCoords A) i)) (lat A) (zetaVec _ (2 ^ a)) :=
  latOf_kerCoords A ▸ realizes_std.sub (by rw [latOf_kerCoords]; exact fun _ => (isModLat_lat (by omega) A).apply_mem)

/-- Step 1, of the term that the text reads from the filtration. -/
theorem isFirstTerm {X} (hX : X = latOf (stdVecs _ k)
      (firstTerm (kerCoords A) (filtrationOf ((std (2 ^ a) k).sub (kerCoords A)).G))) : IsFirstTerm A X := by
  have h := isModLat_lat (by omega) A
  have h0 : lat A ≠ ⊥ := h.isLat.rk_eq_zero_iff.not.1 (by rw [h.rk_eq]; exact (Nat.mul_pos (by omega) h.pos).ne')
  have hl := h.isLat.len_pos h0
  obtain rfl : X = Euclid.term h.isLat 1 := by
    have hM := realizes_ker hq A
    have second := congrArg (·[1]?) hM.map_filtrationOf
    rw [show terms (hM.isLat ⊤) = terms h.isLat by congr 1; exact hM.lat_eq] at second
    simp only [terms, List.getElem?_map, List.getElem?_range (by omega : 1 < (degree h.isLat).len + 1)] at second
    obtain ⟨W, entry, image⟩ := Option.map_eq_some_iff.1 second
    rw [hX, firstTerm, latOf_map_vecMul, List.getD_eq_getElem?_getD, entry]
    exact image
  obtain ⟨Y, chain⟩ : ∃ Y, terms h.isLat = ⊥ :: term h.isLat 1 :: Y := by
    obtain ⟨m, len⟩ := Nat.exists_eq_add_one_of_ne_zero hl.ne'
    exact ⟨_, by rw [terms, len, List.range_succ_eq_map, List.range_succ_eq_map]; rfl⟩
  obtain ⟨semistable, ndMax_eq, -, nd_le, one_le, -⟩ :=
    first_term hk hq (fun _ => .rfl) ((isCanonicalList_iff h.isLat).2 chain.symm)
  exact ⟨fun _ => rfl, semistable, ndMax_eq, nd_le, one_le⟩

section
variable {W : Submodule ℤ (Fin (k * 2 ^ a) → ℤ)}
  (hW : W = firstTerm (kerCoords A) (filtrationOf ((std (2 ^ a) k).sub (kerCoords A)).G))
include hW

private theorem finrank_ne_zero : finrank ℤ W ≠ 0 := realizes_std.rk_latOf W ▸
  (realizes_std.isLat W).rk_eq_zero_iff.not.2 (isFirstTerm hd hk hq A (congrArg _ hW)).semistable.1

/-- Step 2 for `X`. -/
private theorem widths : IsWidths (k * 2 ^ a) (normalizedDet (latOf (stdVecs _ k) W))
    √(widthSq (k * 2 ^ a) (finrank ℤ W) (gramOf 1 W).det) √(twoSq (k * 2 ^ a) (finrank ℤ W) (gramOf 1 W).det)
    √(supSq (k * 2 ^ a) (finrank ℤ W) (gramOf 1 W).det) := by
  have h : IsGram 1 (stdVecs (2 ^ a) k) := realizes_std.toIsGram
  refine isWidths (le_mul_of_le_of_one_le (by omega) Nat.one_le_two_pow)
    (Nat.pos_of_ne_zero (finrank_ne_zero hd hk hq A hW)) (isFirstTerm hd hk hq A (congrArg _ hW)).one_le ?_
  rw [← h.covol_sq, ← (h.isLat W).nd_pow, h.rk_latOf, pow_mul']

private theorem isSubmod : IsSubmod (zetaVec _ (2 ^ a)) (latOf (stdVecs _ k) W) (lat A) :=
  have h := isModLat_lat (by omega) A
  (isFirstTerm hd hk hq A (congrArg _ hW)).eq_term h.isLat ▸ h.isSubmod_term 1

private theorem realizes_term : ((std (2 ^ a) k).sub W).Realizes
    (fun i => latticePoint (stdVecs _ k) (hnfOf W i)) (latOf (stdVecs _ k) W) (zetaVec _ (2 ^ a)) :=
  realizes_std.sub fun _ => (isSubmod hd hk hq A hW).apply_mem

/-- Step 2, last line: the hypotheses of Theorem B (d) hold for `X`. -/
private theorem within : (DgsQuery.mk (2 ^ a) _ ((std _ k).sub W) 0 (1 / 16)
    (widthSq (k * 2 ^ a) (finrank ℤ W) (gramOf 1 W).det)).Within (2 ^ a) k := by
  have hw := widths hd hk hq A hW
  have first := isFirstTerm hd hk hq A (congrArg _ hW)
  have hX := (isModLat_lat (by omega) A).sub (isSubmod hd hk hq A hW)
  have rank_le : finrank ℤ W ≤ k * 2 ^ a := W.finrank_le.trans_eq (by simp)
  have rank_pos : 0 < latticeRank (latOf (stdVecs _ k) W) / 2 ^ a := Nat.pos_of_ne_zero fun zero =>
    hX.isLat.rk_eq_zero_iff.not.2 first.semistable.1 (by rw [hX.rk_eq, zero, zero_mul])
  have wide := hw.minWidth_mul_le hX.isLat.nd_pos.le rank_le
  rw [← first.ndMax_eq] at wide
  obtain ⟨valid, -⟩ := DgsQuery.valid_of (c := 0) (ε := 1 / 16) (realizes_term hd hk hq A hW) hX rank_pos (by norm_num)
    (by norm_num) hw.pos (Real.sq_sqrt (Real.sqrt_pos.1 hw.pos).le) (by simpa using wide)
  exact ⟨valid, le_rfl, Nat.div_le_of_le_mul (rank_le.trans_eq (mul_comm ..))⟩

/-- Step 3: a vector that is returned satisfies the bounds of the theorem, as `τ ≤ Φ_r λ`, `τ' ≤ Φ_r^∞ λ` and
`λ ≤ q^(d/k)`. -/
theorem attempt_sure {y}
    (o : (attempt W ((std _ k).sub W) (widthsTask.run (k * 2 ^ a, finrank ℤ W, (gramOf 1 W).det))).Out ⊤ (some y)) :
    IsShort A y := by
  simp only [attempt, widthsTask_run, bind_eq, out_bind, out_step, exists_eq_left, vecOf_eq] at o
  obtain ⟨z, -, o⟩ := o
  have hw := widths hd hk hq A hW
  have nd_le := (isFirstTerm hd hk hq A (congrArg _ hW)).nd_le
  obtain ⟨passed, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (Eq.symm o)
  obtain ⟨-, two_le, sup_le⟩ := (test_iff hw.pos_two hw.pos_sup _).1 passed
  have mem : z ᵥ* hnfOf W ∈ kerCoords A := realizes_std.mem_latOf.1 (latOf_kerCoords A ▸ (isSubmod hd hk hq A hW).le
    ⟨_, (rowSpan_basisOf W).le (Matrix.mem_span_row.2 ⟨z, rfl⟩), rfl⟩)
  rw [kerCoords_eq_comap] at mem
  rw [latPoint_stdVecs] at two_le sup_le
  rw [← Negacyclic.vectorNorm_eq_norm_embedVec] at two_le
  refine ⟨⟨(map_ne_zero_iff _ ofCoords.injective).2 passed.1, mem, two_le.trans (hw.two_le.trans ?_)⟩,
    fun i j => le_trans (by simpa using sup_le (i, j)) (hw.sup_le.trans ?_)⟩
  · unfold Phi
    push_cast
    gcongr
  · unfold supFactor
    push_cast
    gcongr

/-- Step 4: a sample fails the test with probability at most `0.89`. -/
theorem attempt_prob : (attempt W ((std _ k).sub W)
    (widthsTask.run (k * 2 ^ a, finrank ℤ W, (gramOf 1 W).det))).prob dgsLaws (· = none) ≤ .ofReal 0.89 := by
  have hw := widths hd hk hq A hW
  have first := isFirstTerm hd hk hq A (congrArg _ hW)
  have hR := realizes_term hd hk hq A hW
  have hX := realizes_std.isLat W
  simp only [attempt, widthsTask_run, bind_eq]
  refine prob_ask_le fun μ hμ =>
    (((μ.pr_le_add_tv _ _).trans (add_le_add_right (hμ.2 (within hd hk hq A hW).1) _)).trans ?_)
  have exact_law := IsWidths.pr_le (by simpa using hw) hX first.semistable.1 hX.nd_pos first.ndMax_eq.le
  simp only [ite_eq_right_iff, reduceCtorEq, imp_false, test_iff hw.pos_two hw.pos_sup, ← latPoint_vecMul]
  rw [DgsQuery.pr_law hR hw.pos (Real.sq_sqrt (Real.sqrt_pos.1 hw.pos).le) fun v => ¬(v ≠ 0 ∧ ‖v‖ ≤ _ ∧ ∀ p, |v p| ≤ _),
    map_zero]
  simp only [ne_eq, ← Submodule.coe_eq_zero] at exact_law
  push_cast
  linarith [success_bounds.1]

end

/-- Theorem D (a), the calls and the outputs, whatever the samples are. -/
theorem find_abides : (find A).Abides (tryAns.add ⊤) (Both.Within (2 ^ a) k) fun o => ∀ y ∈ o, IsShort A y := by
  have h := (realizes_ker hq A).valid (isModLat_lat (by omega) A)
  have e : finrank ℤ (kerCoords A) / 2 ^ a = k := by rw [h.rank_eq, Nat.mul_div_cancel _ (by positivity)]
  refine .step_bind (.step_bind
    (.andThen (.inl (.tries (.call ⟨?_, e.ge.trans' (by omega), le_rfl, e.trans_le k.le_succ⟩))) ?_))
  · exact (congrArg (Given.Valid _ · _) e).mpr h
  rintro _ rfl
  refine .step_bind (.step_bind (.inr (.step_bind (.step_bind (.step_bind (.tries ⟨?_, ?_⟩))))))
  · rintro _ o y rfl
    exact attempt_sure hd hk hq A rfl o
  · exact .bind (.ask (within hd hk hq A rfl)) fun _ _ => .step_bind .step

/-- Step 4: "failure" has probability at most `1/4 + 1/4`. -/
theorem find_prob : (find A).prob (tryLaws.add dgsLaws) (· = none) ≤ 1 / 2 := by
  have both_fail :
      (tryFiltration 2 ⟨2 ^ a, _, (std _ k).sub (kerCoords A)⟩).prob tryLaws (· = none) ≤ .ofReal (1 / 2) ^ 2 :=
    prob_tries (prob_ask_le fun μ hμ => (μ.pr_singleton none).trans_le
      (ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hμ.2)))
  have all_rejected {W} (hW : W = firstTerm (kerCoords A) (filtrationOf ((std (2 ^ a) k).sub (kerCoords A)).G)) :
      (draw W).prob dgsLaws (· = none) ≤ .ofReal 0.89 ^ 12 :=
    prob_step_bind.trans_le (prob_step_bind.trans_le (prob_step_bind.trans_le
      (prob_tries (attempt_prob hd hk hq A hW))))
  rw [find, bind_eq, prob_step_bind, bind_eq, prob_step_bind]
  refine (prob_andThen (prob_inl.trans_le both_fail) fun Y o =>
    prob_step_bind.trans_le (prob_step_bind.trans_le (prob_inr.trans_le (all_rejected ?_)))).trans ?_
  · obtain ⟨μ, hμ, answer⟩ := out_tries (out_inl.1 o)
    rw [hμ.1 _ answer Y rfl]
  · calc ENNReal.ofReal (1 / 2) ^ 2 + .ofReal 0.89 ^ 12 = .ofReal ((1 / 2) ^ 2 + 0.89 ^ 12) := by
          rw [ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_pow (by norm_num),
            ENNReal.ofReal_pow (by norm_num)]
      _ ≤ .ofReal (1 / 4 + 1 / 4) := ENNReal.ofReal_le_ofReal (by linarith [success_bounds.2])
      _ = 1 / 2 := by rw [show (1 / 4 + 1 / 4 : ℝ) = 1 / 2 by norm_num]; simp

end

section
variable {Γ : Ctx} {n k : Γ.ι → ℕ} [∀ i, NeZero (n i)] (hn : PolyU Γ n) (hk : PolyU Γ k)
include hn hk

private theorem poly_keep {y : ∀ i, Fin (k i * n i) → ℤ} {s t : Γ.ι → ℚ} (hy : Poly Γ y) (hs : Poly Γ s)
    (ht : Poly Γ t) :
    Poly Γ fun i => if y i ≠ 0 ∧ (normSq (y i) : ℤ) ≤ s i ∧ ∀ l, (y i l : ℚ) ^ 2 ≤ t i then some (vecOf (y i))
      else none :=
  have he := PolyEnum.fin (hk.un_mul hn)
  have two {Γ : Ctx} : PolyU Γ fun _ => 2 := .const _
  have sq : Poly Γ fun i => normSq (y i) :=
    (Poly.dotProduct (.const _) hy hy).congr fun _ => Finset.sum_congr rfl fun _ _ => (sq _).symm
  .ite' ((hy.ne (.pi_zero he (.const 0))).and' (by poly)) (.some (.sisOfCoords hn hk hy)) .none

private theorem feas_attempt {X : ∀ i, Submodule ℤ (Fin (k i * n i) → ℤ)} {w : Γ.ι → ℚ × ℚ × ℚ} (hX : Poly Γ X)
    (hq : Poly Γ fun i => (std (n i) (k i)).sub (X i)) (hw : Poly Γ w) :
    Feas Γ (fun _ => dgsAns) fun i => attempt (X i) ((std (n i) (k i)).sub (X i)) (w i) :=
  .bind (.askDgs (.dgsQuery_mk hn.toPoly hq (by poly) (.const _) hw.fst) (Given.poly_G hq)) (by poly [poly_keep])

/-- Step 2. -/
private theorem poly_widths {X : ∀ i, Submodule ℤ (Fin (k i * n i) → ℤ)}
    (h : Poly Γ fun i => (finrank ℤ (X i), (gramOf 1 (X i)).det)) :
    Poly Γ fun i => widthsTask.run (k i * n i, finrank ℤ (X i), (gramOf 1 (X i)).det) :=
  have hr := hk.un_mul hn
  have hg : PolyU Γ fun i => finrank ℤ (X i) := .of_le h.fst hr fun _ => finrank_le_dim _
  have hD := h.snd
  have D0 i : 0 < (gramOf 1 (X i)).det := (realizes_std.toIsGram.basisOf (X i)).posDef.det_pos
  ((widthSq.poly hr hg hD D0).mk ((twoSq.poly hr hg hD D0).mk (supSq.poly hr hg hD D0))).congr
    fun _ => (widthsTask_run ..).symm

/-- Steps 2 and 3. -/
private theorem feas_draw {X : ∀ i, Submodule ℤ (Fin (k i * n i) → ℤ)} (hX : Poly Γ X) :
    Feas Γ (fun _ => dgsAns) fun i => draw (X i) := by
  simp only [draw, bind_eq]
  keep lattice := (poly_std hn hk).given_sub hX
  have gram := Given.poly_G lattice
  exact .step_share (gram.enum_of_matrix.un.toPoly.mk (.det (.const 1) gram)) fun numbers =>
    .bind (.step _ (poly_widths hn.weaken hk.weaken numbers)) (.tries (.const _)
      (feas_attempt hn.weaken⁺ hk.weaken⁺ hX.weaken⁺ lattice.weaken⁺ .var))

private theorem feas_term {M : ∀ i, Submodule ℤ (Fin (k i * n i) → ℤ)} {Y} (hM : Poly Γ M) (hY : Poly Γ Y) :
    Feas Γ (fun _ => tryAns.add dgsAns) fun i =>
      (Alg.step [0, 4, 1, 4] (firstTerm (M i) (Y i))).bind fun X => (draw X).inr :=
  have he := PolyEnum.fin (hk.un_mul hn)
  .bind (.step _ (.int_map (.pi_zero he (.const 0))
      (hY.list_getD (.const 1) (.zbot (.pi_zero hM.hnfOf.enum_of_matrix (.const 0))))
      ((Poly.const 1).vecMul he.weaken .var hM.hnfOf.weaken)))
    (.inr (feas_draw hn.weaken hk.weaken .var))

end

/-- A term of the filtration of the sublattice `M`, in the coordinates of the lattice. -/
private theorem det_term_map_le {r : ℕ} {G : Matrix (Fin r) (Fin r) ℚ} (hG : G.PosDef) (M) (j : ℕ) :
    (gramOf G (((filtrationOf (gramOf G M)).getD j ⊥).map (hnfOf M).vecMulLinear)).det ≤ max 1 (gramOf G M).det := by
  have basis := (isGram_vecsOf hG).basisOf M
  refine List.getD_of_forall (p := fun W => (gramOf G (Submodule.map (hnfOf M).vecMulLinear W)).det ≤ _)
    (fun W mem => ?_) ?_ j
  · have := det_term_le basis.posDef (isGram_vecsOf basis.posDef).map_filtrationOf mem
    rw [(isGram_vecsOf basis.posDef).covol_top_sq] at this
    refine le_trans (le_of_eq ?_) (mod_cast this : (gramOf (gramOf G M) W).det ≤ _)
    rw [← Rat.cast_inj (α := ℝ), ← (isGram_vecsOf hG).covol_sq, latOf_map_vecMul, basis.covol_sq]
  · have : IsEmpty (Fin (Module.finrank ℤ (⊥ : Submodule ℤ (Fin r → ℤ)))) := by simp
    rw [Submodule.map_bot]
    simp

/-- Step 1: `X` has determinant at most `q^(dn)`; the determinant of its Gram matrix is the square. -/
theorem det_firstTerm_le {n q d k : ℕ} [NeZero n] (hq : q ≠ 0) {A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)} {Y}
    (hY : Y = filtrationOf ((std n k).sub (kerCoords A)).G) :
    (gramOf 1 (firstTerm (kerCoords A) Y)).det ≤ (q ^ (d * n)) ^ 2 :=
  (hY ▸ det_term_map_le realizes_std.toIsGram.posDef _ 1).trans
    (max_le (one_le_pow₀ (one_le_pow₀ (Nat.one_le_cast.2 hq.bot_lt))) (det_kerCoords_le hq A))

/-- The algorithm makes polynomially many elementary steps; `M` and `X` are given by `poly(β)` bits (Lemma C.1). -/
theorem _root_.QL.Feas.sisFind {Γ : Ctx} {n q d k : Γ.ι → ℕ} [∀ i, NeZero (n i)]
    {A : ∀ i, Matrix (Fin (d i)) (Fin (k i)) (NegacyclicMod (n i) (q i))} (hn : PolyU Γ n) (hq : Poly Γ q)
    (hd : PolyU Γ d) (hk : PolyU Γ k) (hA : Poly Γ A) (q2 : ∀ i, 2 ≤ q i) :
    Feas Γ (fun _ => tryAns.add dgsAns) fun i => find (A i) := by
  have q0 i : q i ≠ 0 := by have := q2 i; omega
  simp only [find, bind_eq]
  keep kernel := poly_kerCoords hn hq hd hk hA q0
  keep lattice := (poly_std hn hk).given_sub kernel
  refine .andThen (.inl ?_) ?_
  · exact .tryFiltration (.const _) hn.toPoly lattice fun i => (realizes_std.toIsGram.basisOf _).posDef
  · exact .step_bind .var (feas_term hn.weaken hk.weaken kernel.weaken .var)

variable {stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)} {dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x)}

variable (stop dgs) in
/-- The quantum algorithm of Theorem D (a). -/
@[expose] noncomputable def solve {n q d k : ℕ} [NeZero n] (A : Matrix (Fin d) (Fin k) (NegacyclicMod n q)) :
    Alg runSig (Option (Fin k → Negacyclic ℤ n)) := (find A).subst (either stop dgs)

variable (hs : Stops stop) (hg : Samples dgs)
include hs hg

theorem noError_solve {a q d k : ℕ} (hd : 1 ≤ d) (hk : d < k) (hq : 2 ≤ q)
    (A : Matrix (Fin d) (Fin k) (NegacyclicMod (2 ^ a) q)) : NoError (solve stop dgs A) (IsShort A) :=
  hs.noError hg (hd.trans hk.le) (find_abides hd hk hq A).asks (find_abides hd hk hq A).sure (find_prob hd hk hq A)

/-- The number of steps in every execution, with `k_* ≤ k + 1`. -/
theorem prompt_solve {Γ : Ctx} {a q d k : Γ.ι → ℕ}
    {A : ∀ i, Matrix (Fin (d i)) (Fin (k i)) (NegacyclicMod (2 ^ a i) (q i))}
    (hn : PolyU Γ fun i => 2 ^ a i) (hq : Poly Γ q) (hd : PolyU Γ d) (hk : PolyU Γ k) (hA : Poly Γ A)
    (d1 : ∀ i, 1 ≤ d i) (dk : ∀ i, d i < k i) (q2 : ∀ i, 2 ≤ q i) (hb : PBd Γ fun i => budget (2 ^ a i) (k i + 1)) :
    Long.Prompt Γ fun i => solve stop dgs (A i) :=
  (hs.serves.add hg).prompt_subst (.sisFind hn hq hd hk hA q2)
    (fun i => asks_both ((d1 i).trans (dk i).le) (find_abides (d1 i) (dk i) (q2 i) _).asks) hb (.const 16)
    fun _ => find_wp _

end

/-! ## Theorem D (a) on tables of words: one program, told `n`, `κ`, `d` and `k` -/

open Machine MLWE

variable (stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)) (dgs : ∀ x : DgsQuery, Alg runSig (dgsSig.Answer x))

/-- The text, its calls being answered by `stop` and `dgs`. -/
@[expose] noncomputable def sisRun (a κ d k : ℕ) (x : List Bool) : Alg runSig (List Bool) :=
  (sisText a κ d k x).subst (Alg.either stop dgs)

theorem sisText_asks {a κ d k : ℕ} (hd : 1 ≤ d) (hk : d < k) (x) :
    (sisText a κ d k x).Asks (tryAns.add ⊤) (Both.Within (2 ^ a) k) := by
  rw [sisText]
  split
  exacts [(find_abides hd hk (by omega) _).asks.bind fun _ _ => .pure, .pure]

private theorem sisRun_eq (a κ d k : ℕ) (x : List Bool) : sisRun stop dgs a κ d k x =
    if 2 ≤ matAt κ x 0 1 1 0 0 then
      (solve stop dgs (matOfRows (m := d) (D := k) (matAt κ x 0 1 1 0 0).toNat (matAt κ x 1 (d * k) (2 ^ a)))).bind
        fun o => .pure (o.casesOn [] fun y => rowsBits (κ + k * 2 ^ a) (List.ofFn fun i => (y i).coefficients))
    else .pure [] := apply_ite (Alg.subst _) ..

/-- Told `n = 2^a`, `κ`, `d` and `k`, the program of `P` reads at least as many words as its input and its output
have, and carries out `sisText` within `N` steps. -/
@[expose] def CarriesSIS (P : Source) (N : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a κ d k, 1 ≤ d → d < k → κ * (1 + d * k * 2 ^ a) ≤ P.words [2 ^ a, κ, d, k] ∧
    (κ + k * 2 ^ a) * (k * 2 ^ a) ≤ P.words [2 ^ a, κ, d, k] ∧
    Conducts P [2 ^ a, κ, d, k] (N (2 ^ a) κ d k) (sisRun stop dgs a κ d k)

variable {stop dgs}

/-- The situations of the program: `n = 2^a`, `κ` and `1 ≤ d < k`. -/
private abbrev sisCtx : Ctx := toldAll (ι := {p : ℕ × ℕ × ℕ × ℕ // 1 ≤ p.2.2.1 ∧ p.2.2.1 < p.2.2.2}) false 1 4 (2 * 16)
  (fun p => 2 ^ p.1.1) (fun p => p.1.2.1) (fun p => p.1.2.2.1) fun p => p.1.2.2.2

private theorem poly_output {Γ : Ctx} {n κ k : Γ.ι → ℕ} [∀ i, NeZero (n i)]
    {o : ∀ i, Option (Fin (k i) → Negacyclic ℤ (n i))} (hκ : PolyU Γ κ) (ho : Poly Γ o) : Poly Γ fun i =>
      (o i).casesOn (motive := fun _ => List Bool) [] fun y =>
        rowsBits (κ i) (List.ofFn fun j => (y j).coefficients) := by
  have h : Poly (Γ.ext (fun i => Fin (k i) → Negacyclic ℤ (n i)) fun i y => o i = some y) fun p j =>
      (p.2.1 j).coefficients :=
    Poly.var.fun_map (φ := fun _ => Negacyclic.coefficients) (.cyc_coef .var)
  apply ho.optionCases .nil
  exact .rowsBits hκ.weaken h.ofFn_fun

theorem prompt_of (hs : Stops stop) (hg : Samples dgs) {Γ : Ctx} {a κ d k : Γ.ι → ℕ} {x : Γ.ι → List Bool}
    (hn : PolyU Γ fun i => 2 ^ a i) (hκ : PolyU Γ κ) (hd : PolyU Γ d) (hk : PolyU Γ k) (hx : Poly Γ x)
    (d1 : ∀ i, 1 ≤ d i) (dk : ∀ i, d i < k i) (hb : PBd Γ fun i => budget (2 ^ a i) (k i + 1)) :
    Long.Prompt Γ fun i => sisRun stop dgs (a i) (κ i) (d i) (k i) (x i) := by
  have u (m : ℕ) : PolyU Γ fun _ => m := .const _
  have hq : Poly Γ fun i => matAt (κ i) (x i) 0 1 1 0 0 := by poly
  have hA := Poly.matOfRows hq.int_toNat hk hd (.matAt hκ hx (u 1) (hd.un_mul hk) hn)
  have timed := prompt_solve hs hg (Γ := Γ.sub fun i => 2 ≤ matAt (κ i) (x i) 0 1 1 0 0)
    hn.weakenSub hq.int_toNat.weakenSub hd.weakenSub hk.weakenSub hA.weakenSub (fun _ => d1 _) (fun _ => dk _)
    (fun p => (Int.le_toNat (by have := p.2; omega)).2 p.2) hb.weakenSub
  simp only [sisRun_eq]
  exact .ite ((Poly.const 2).int_le hq) (timed.map (by poly [poly_output])) (.pure .nil)

private theorem prompt_sisText (hs : Stops stop) (hg : Samples dgs) :
    Long.Prompt sisCtx fun p => sisRun stop dgs p.1.1.1 p.1.1.2.1 p.1.1.2.2.1 p.1.1.2.2.2 p.2 :=
  prompt_of hs hg (toldAll_n le_rfl (by decide)) (toldAll_κ le_rfl (by decide)) (toldAll_D le_rfl (by decide))
    (toldAll_m le_rfl (by decide)) toldAll_bits (fun p => p.1.2.1) (fun p => p.1.2.2)
    ((toldAll_pow le_rfl).of_le fun p => Nat.pow_le_pow_right two_pos
      (budgetExp_succ_le (p.1.2.1.trans_lt p.1.2.2)))

private theorem time_le {a κ d k : ℕ} (T e : ℕ) (hκ : 1 ≤ κ) (hd : 1 ≤ d) (hk : d < k) :
    2 ^ T * (levelAll false 1 2 16 (2 ^ a) κ d k + 2) ^ e ≤
      2 ^ (max (2 * 16 * e) (T + 14 * e) * (k ^ 2 * (a + 1) + k ^ 4) ^ 2) *
        (matrixBits κ 1 1 + matrixBits κ (d * k) (2 ^ a)) ^ max (2 * 16 * e) (T + 14 * e) := by
  have hs : 2 ^ a + κ + d + k + 2 ≤ matrixBits κ 1 1 + matrixBits κ (d * k) (2 ^ a) := by
    have hn : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    simp only [matrixBits, Crypto.wordBits]
    generalize 2 ^ a = n at *
    obtain ⟨κ, rfl⟩ := Nat.exists_eq_add_of_le' hκ
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (hd.trans hk.le)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hd
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    ring_nf; omega
  exact levelAll_pow_le T e hs (Nat.add_le_add_right (Nat.mul_le_mul_left _ a.le_succ) _)

private theorem room_le {n κ d k L : ℕ} (h : (n + κ + d + k + 2) ^ 4 ≤ L) :
    κ * (1 + d * k * n) ≤ L ∧ matrixBits (κ + k * n) k n ≤ 64 * L := by
  refine ⟨le_trans ?_ h, (Nat.mul_assoc ..).trans_le (Nat.mul_le_mul_left 64 (le_trans ?_ h))⟩
  all_goals
    ring_nf
    omega

private theorem supFactor_le {r : ℕ} (hr : 1 ≤ r) : supFactor r ≤ 2 ^ (64 * r) := by
  have h1 : (1 : ℝ) ≤ r := mod_cast hr
  have h2 : (r : ℝ) ≤ 2 ^ r := mod_cast Nat.lt_two_pow_self.le
  have hs : √r ≤ r := Real.sqrt_le_iff.2 ⟨r.cast_nonneg, by nlinarith⟩
  have hl : √(Real.log (16 * r)) ≤ 16 * r :=
    Real.sqrt_le_iff.2 ⟨by positivity, (Real.log_le_self (by positivity)).trans (by nlinarith)⟩
  calc _ ≤ (√r + 7) * √(Real.log (16 * r)) := div_le_self (by positivity) (by linarith [Real.two_le_pi])
    _ ≤ (2 ^ 3 * 2 ^ r) * (2 ^ 4 * 2 ^ r) := by gcongr <;> linarith
    _ ≤ _ := by simp only [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)

/-- The words that are written for a short vector spell a short solution. -/
private theorem isShortSolution {n κ q d k : ℕ} [NeZero n] (hκ : 1 ≤ κ) (hk : d < k) (hq : 1 ≤ q)
    (lt : (q : ℤ) < 2 ^ (64 * κ - 1)) {A : Matrix (Fin (d * k)) (Fin n) ℤ} {y : Fin k → Negacyclic ℤ n}
    (h : IsShort (matOfRows (m := d) (D := k) q A) y) : IsShortSolution q A
      (MatrixInMemory.mat (κ := κ + k * n)
        (word _ (rowsBits (κ + k * n) (List.ofFn fun i => (y i).coefficients)))) := by
  have e : MatrixInMemory.mat (κ := κ + k * n) (word _ (rowsBits (κ + k * n) (List.ofFn fun i => (y i).coefficients))) =
      .of fun i => (y i).coefficients := by
    refine funext fun i => (mat_word (by omega) (fun v hv t => ?_) i).trans (by simp; rfl)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
    have h₁ : (q : ℝ) ^ ((d : ℝ) / k) ≤ q := Real.rpow_le_self_of_one_le (mod_cast hq)
      (div_le_one_of_le₀ (mod_cast hk.le) k.cast_nonneg)
    have h₂ := (h.sup_le j t).trans (mul_le_mul (supFactor_le (Nat.mul_pos (by omega) (NeZero.pos n))) h₁
      (by positivity) (by positivity))
    rw [show 64 * (κ + k * n) - 1 = 64 * (k * n) + (64 * κ - 1) by omega, pow_add]
    exact lt_of_le_of_lt (mod_cast h₂) (mul_lt_mul_of_pos_left lt (by positivity))
  rw [e]
  exact isShortSolution_iff.2 h

theorem sisText_spec (hs : Stops stop) (hg : Samples dgs) {a κ d k L : ℕ} (hκ : 1 ≤ κ) (hd : 1 ≤ d) (hk : d < k)
    (x : SISWord κ d k (2 ^ a)) (hL : κ * (1 + d * k * 2 ^ a) ≤ L) (hq : 2 ≤ x.1.mat 0 0)
    {good : MatrixInMemory (κ + k * 2 ^ a) k (2 ^ a) → Prop}
    (e : good = fun y => IsShortSolution (x.1.mat 0 0) x.2.mat y.mat) :
    (sisRun stop dgs a κ d k (inputBits L x.words)).Sure runLaws.ans (fun l => l = [] ∨ good (word _ l)) ∧
      (sisRun stop dgs a κ d k (inputBits L x.words)).prob runLaws (fun l => ¬good (word _ l)) ≤ 1 / 2 := by
  obtain ⟨q, eq⟩ := Int.eq_ofNat_of_zero_le (zero_le_two.trans hq)
  obtain ⟨e₁, e₂⟩ := matAt_pair x.1 x.2 hL
  have lt := mat_lt x.1 0 0
  rw [sisRun_eq, SISWord.words, e₁, e₂, ite_eq_left hq, e, eq, Int.toNat_natCast]
  rw [eq] at hq lt
  obtain ⟨sure, fail⟩ := noError_solve hs hg hd hk (q := q) (by omega) (matOfRows q x.2.mat)
  refine ⟨sure.bind fun o h => .pure ?_, (Alg.prob_mono (t := solve ..) fun o h => ?_).trans fail⟩
  · cases o
    exacts [.inl rfl, .inr (isShortSolution hκ hk (by omega) lt (h _ rfl))]
  · cases o
    exacts [fun _ => rfl,
      fun e => (e (isShortSolution hκ hk (by omega) lt (sure _ h _ rfl))).elim]

/-- Theorem D (a) on tables of words, of a program that carries out the paper's algorithm. -/
theorem exists_moduleSIS (hs : Stops stop) (hg : Samples dgs) :
    ∃ᵈ (P : Source) (N) (C), ModuleSIS P.long N C ∧ CarriesSIS stop dgs P N := by
  obtain ⟨P, N, T, e, bounds, H⟩ := exists_conducts_four (prompt_sisText hs hg)
  have conducts a κ {d k} (hd : 1 ≤ d) (hk : d < k) :
      Conducts P [2 ^ a, κ, d, k] (N (2 ^ a) κ d k) (sisRun stop dgs a κ d k) := H ⟨(a, κ, d, k), hd, hk⟩
  have room n κ d k := room_le (bounds.room n κ d k)
  have fast a κ d k (hκ : 1 ≤ κ) (hd : 1 ≤ d) (hk : d < k) := (bounds.fast (2 ^ a) κ d k).trans (time_le T e hκ hd hk)
  have printed a κ d k (hκ : 1 ≤ κ) (hd : 1 ≤ d) (hk : d < k) := le_trans (a := (N (2 ^ a) κ d k : ℝ))
    (mod_cast fast a κ d k hκ hd hk) (ModuleLattices.two_rpow_mul_le (a := a) (k := k)
      (le_add_right (by simp only [matrixBits, Crypto.wordBits]; omega)) (by positivity) le_rfl)
  refine ⟨P, N, _, ⟨fun a κ d k T _ hd hk => (conducts a κ hd hk).halts, fast, printed, ?finds⟩, ?carries⟩
  case finds =>
    intro a κ d k T hκ hd hk hN x hq
    obtain ⟨input, output⟩ := room (2 ^ a) κ d k
    obtain ⟨sure, fail⟩ := sisText_spec hs hg hκ hd hk x input hq rfl
    exact (conducts a κ hd hk).finds hN output sure fail
  case carries =>
    intro a κ d k hd hk
    obtain ⟨input, output⟩ := room (2 ^ a) κ d k
    exact ⟨input, Nat.le_of_mul_le_mul_left ((Nat.mul_assoc ..).symm.trans_le output) (by decide), conducts a κ hd hk⟩

end QL.SIS
