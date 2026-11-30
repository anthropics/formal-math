/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Course.Meets
import QL.P02.Decoder.Estimate
import QL.Comb.List.Basic
import QL.Lattice.Smoothing.Closure
import QL.P02.Q.Draw
import QL.Text.Alg.Value.Compute
public import QL.P02.Decoder.Algorithms
public import QL.Lattice.Smoothing.Smooth
import QL.P02.Q.Step
import QL.Num.Logs.Basic
public import QL.Gauss.Weight.TailFn
import QL.Lattice.Euclid.Flag.Basic
import QL.Comb.List.Split

/-! # Paper 2, Lemma 21.8 and Proposition 21.10, for exact (`η = 0`) and for rounded numbers -/

public section

namespace QL.P02

open Euclid Module Real Submodule MeasureTheory Matrix Alg InnerProductSpace
open scoped Pointwise

/-! ## The vectors that the algorithms compute lie in the span of the lattice; the nearest plane step -/

section
variable {K : Type} {S : Interface} {n k k' m q p l : ℕ} {Y : Submodule ℤ (Vec (Fin n))} {V : Submodule ℝ (Vec (Fin n))}
  {ans : AllowedAnswers S}

theorem sure_rep {α : Type} {t : Alg S α} {P : α → Prop} (h : t.Sure ans P) (N : ℕ) :
    (rep N t).Sure ans fun u => u.length = N ∧ ∀ a ∈ u, P a :=
  (Sure.mapA_forall fun _ _ => h).mono fun _ h => ⟨h.1.trans List.length_replicate, h.2⟩

/-- The vectors of the experiment lie in `Y`. -/
@[expose] def PointsIn (Y : Submodule ℤ (Vec (Fin n))) (y : Points K n m) : Prop :=
  (∀ i, toSpace (y.1 i).1 ∈ Y) ∧ ∀ i, toSpace (y.2 i).1 ∈ Y

/-- The vectors of all experiments lie in `Y`. -/
@[expose] def MomIn (Y : Submodule ℤ (Vec (Fin n))) (ω : Mom K n k m q) : Prop :=
  ∀ b ∈ ω, ∀ c ∈ b, ∀ d ∈ c.2, ∀ x ∈ d, PointsIn Y x.1

section
variable (D : Draws S K k m q p) {samp : K → Alg S (QVec n)} (h : ∀ σ, (samp σ).Sure ans (toSpace · ∈ Y))
include h

theorem sure_drawPoints (σ χ : K) : (drawPoints D samp σ χ).Sure ans (PointsIn Y) := by
  have family : (tab fun _ : Fin m => (samp σ).bind fun z => (D.noise χ).bind fun e => .pure (z, e)).Sure ans
      fun g => ∀ i, toSpace (g i).1 ∈ Y := fun g out i => by
    obtain ⟨z, hz, e, -, eq⟩ := out_tab out i
    exact eq ▸ h _ _ hz
  exact family.bind fun _ hg => family.bind fun _ hg' => .pure ⟨hg, hg'⟩

theorem sure_drawBatch [Field K] (N c t : ℕ) (h' σ₀ : K) (χ) :
    (drawBatch D samp N c t h' σ₀ χ).Sure ans fun b => ∀ c ∈ b, ∀ d ∈ c.2, ∀ x ∈ d, PointsIn Y x.1 := by
  have one (σ χ : K) : (drawExp D samp σ χ).Sure ans fun x => PointsIn Y x.1 := by
    rintro _ ⟨y, hy, _, -, _, -, rfl⟩
    exact sure_drawPoints D h σ χ y hy
  refine Sure.bind (P := ⊤) (fun _ _ => trivial) fun _ _ => (Sure.mapA_forall fun φ _ => ?_).mono fun _ h => h.2
  exact (sure_rep (sure_rep (one _ _) t) c).bind fun _ hx => .pure fun d hd => (hx.2 d hd).2

theorem sure_drawMom [Field K] (A : Arith K) (v e p₀ : K) (c : ℕ) (h' σ₀ : K) (χ) :
    (drawMom A D samp v e p₀ c h' σ₀ χ).Sure ans (MomIn Y) :=
  (sure_rep (sure_drawBatch D h _ c _ h' σ₀ χ) _).mono fun _ h => h.2

theorem sure_drawOmega [Field K] [LinearOrder K] [FloorRing K] (P : Setup K n k' q) (ϱ p₀ : K) :
    (P.drawOmega D samp ϱ p₀).Sure ans fun ω => ω.length = P.stages ϱ ∧ ∀ a ∈ ω, MomIn Y a :=
  (Sure.mapA_forall fun _ _ => sure_drawMom D h _ _ _ _ _ _ _ _).mono fun _ h => ⟨h.1.trans List.length_range, h.2⟩

end

variable [Field K] [LinearOrder K] [Emb K]

/-- The matrices whose columns, read in the rows `g`, lie in `V`. For `g = Fin.castSucc` the columns lie in `V ⊕ ℝ`. -/
@[expose] def colsIn (V : Submodule ℝ (Vec (Fin n))) {a b : Type} (g : Fin n → a) : Submodule K (Matrix a b K) where
  carrier := {M | ∀ c, vecK (fun j => M (g j) c) ∈ V}
  zero_mem' _ := (vecK_zero (K := K)).symm ▸ V.zero_mem
  add_mem' {M N} h h' c := (vecK_add (fun j => M (g j) c) fun j => N (g j) c).symm ▸ V.add_mem (h c) (h' c)
  smul_mem' x M h c := (vecK_smul x fun j => M (g j) c).symm ▸ V.smul_mem _ (h c)

theorem expScore_mem (hY : ∀ y ∈ Y, y ∈ V) (τ σ χ : K) {x : Points K n m} (h : PointsIn Y x) :
    expScore τ σ χ x ∈ colsIn V .castSucc := by
  have one (y : QVec n × K) (hy : toSpace y.1 ∈ Y) :
      vecMulVec (expPoint σ χ y) (expPoint σ χ y) ∈ colsIn V .castSucc := by
    intro c
    convert V.smul_mem (re (expPoint σ χ y c * σ⁻¹)) (hY _ hy) using 1
    ext j
    simp [vecMulVec_apply, expPoint, toK]
    ring
  exact smul_mem _ τ (sum_mem fun i _ => sub_mem (one _ (h.1 i)) (one _ (h.2 i)))

theorem statMat_mem {l : List (KMat K n)} (h : ∀ A ∈ l, A ∈ colsIn V .castSucc) : statMat l ∈ colsIn V .castSucc :=
  smul_mem _ _ (List.getD_of_forall h (zero_mem _) 1)

theorem statCol_mem {l : List (KMat K n)} (h : ∀ A ∈ l, A ∈ colsIn V .castSucc) : statCol l ∈ colsIn V .castSucc :=
  fun _ => statMat_mem h (.last n)

theorem sure_firstAccepting [Enc K] [FloorRing K] (hY : ∀ y ∈ Y, y ∈ V) (lab : QVec n → Fin k' → ZMod q) (τ σ χ : K) (u)
    {xs : List (Exp K n k m q)} (h : ∀ x ∈ xs, PointsIn Y x.1) {ans} :
    (firstAccepting lab τ p σ χ u xs).Sure ans (· ∈ colsIn V .castSucc) := by
  refine (Sure.forEachUntil (P := (· ∈ colsIn V .castSucc)) (fun _ _ => True) trivial fun u x v s e _ => ?_).bind
    fun r hr => .step ?_
  · rintro _ ⟨b, -, rfl⟩
    split
    exacts [expScore_mem hY _ _ _ (h x (by simp [e])), trivial]
  · cases r; exacts [zero_mem _, hr]

theorem sure_acceptedScore [Enc K] [FloorRing K] (hY : ∀ y ∈ Y, y ∈ V) (D : Draws S K k m q p)
    {samp : K → Alg S (QVec n)}
    (h : ∀ σ, (samp σ).Sure ans (toSpace · ∈ Y)) (lab : QVec n → Fin k' → ZMod q) (τ : K) (t : ℕ) (σ χ : K) (u) :
    (acceptedScore D samp lab τ t σ χ u).Sure ans (· ∈ colsIn V .castSucc) := by
  refine .bind (fun _ => id) ?_
  rintro (_ | A) out <;> refine .step ?_
  · exact zero_mem _
  obtain ⟨y, hy, _, -, _, -, _, -, eq⟩ := out_tries out
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (Eq.symm eq)
  exact expScore_mem hY _ _ _ (sure_drawPoints D h σ χ y hy)

section
variable {a b : Type} [Fintype a] [Fintype b] {W : Submodule K (Matrix a b K)} {stat : List (KMat K n) → Matrix a b K}
  (hs : ∀ l, (∀ A ∈ l, A ∈ colsIn V .castSucc) → stat l ∈ W)
include hs

omit [Fintype a] [Fintype b] in
theorem meanOf_mem {l : List (List (KMat K n))} (hl : ∀ x ∈ l, ∀ A ∈ x, A ∈ colsIn V .castSucc) : meanOf stat l ∈ W :=
  smul_mem _ _ (list_sum_mem (List.forall_mem_map.2 fun x hx => hs x (hl x hx)))

omit [Emb K] hs in
theorem medianOf_mem (e : K) {l : List (Matrix a b K)} (hl : ∀ M ∈ l, M ∈ W) : medianOf e l ∈ W :=
  (median_mem_or _ l).elim (hl _) fun zero => (congrArg (· ∈ W) zero).mpr W.zero_mem

theorem sure_estimate [Enc K] [Enumeration a] [Enumeration b] [Enc a] [Enc b] [FloorRing K] (hY : ∀ y ∈ Y, y ∈ V)
    (lab : QVec n → Fin k' → ZMod q) (τ : K) (F : Fam K n) (e : K)
    {ω : Mom K n k m q} (h : MomIn Y ω) {ans} : (estimate lab τ p F stat e ω).Sure ans (· ∈ W) := by
  have scores (b) (hb : b ∈ ω) :
      (batchScores lab τ p F b).Sure ans fun l => ∀ x ∈ l, ∀ A ∈ x, A ∈ colsIn V .castSucc := by
    refine (Sure.mapA_forall fun c hc => ?_).mono fun _ h => h.2
    exact (Sure.mapA_forall fun d hd => sure_firstAccepting hY _ _ _ _ _ (h b hb c hc d hd)).mono fun _ h => h.2
  have means (b) (hb : b ∈ ω) : (batchMean lab τ p F stat b).Sure ans (· ∈ W) :=
    (scores b hb).bind fun l hl => .step (meanOf_mem hs hl)
  exact (Sure.mapA_forall means).bind fun l hl => .step (medianOf_mem e hl.2)

end

/-- Fact 2.1 (d) and (g), as used in step 3 of the decoder. -/
theorem nearestDual_eq [FloorRing K] {B : List (QVec n)} (hB : Indep B) {t : Fin n → K} {w : Coefficients B.length}
    {d : Vec (Fin n)} (hd : d ∈ spanL B) (e : vecK t = d + latticePoint (dualFamily (fam B)) w)
    (lt : 2 * maxGramSchmidtNorm (fam B) * ‖d‖ < 1) :
    nearestDual B t = w := by
  rw [latticePoint_eq_sum_cast ℝ] at e
  set b := dualFamily (fam B) ∘ Fin.rev with hb
  set G : Matrix _ _ K := ((gramL B)⁻¹.map (↑) : Matrix _ _ K).submatrix Fin.rev Fin.rev with hG
  set τ : Fin B.length → K := fun i => toK B[i.rev] ⬝ᵥ t with hτ
  have indep : LinearIndependent ℝ b := hB.isBasis.dual.rev.indep
  have span_eq : span ℝ (Set.range b) = spanL B := by
    rw [← hB.isBasis.dual.rev.linearSpan_eq, hB.isBasis.isLat.linearSpan_dual, sp_latL]
  have gram_eq : gram ℝ b = G.map re := by
    rw [show gram ℝ b = (gram ℝ (dualFamily (fam B))).submatrix Fin.rev Fin.rev from rfl, gram_dualFamily hB, gram_fam,
      matR, Matrix.inv_map_ringHom]
    ext i j
    simp [hG]
  have reversed : ∑ j, (w j.rev : ℝ) • b j = ∑ j, (w j : ℝ) • dualFamily (fam B) j :=
    Equiv.sum_comp Fin.revPerm fun j => (w j : ℝ) • dualFamily (fam B) j
  have mem : ∑ j, (w j : ℝ) • dualFamily (fam B) j ∈ spannedLattice b := mem_spannedLattice.2 ⟨w ∘ Fin.rev, reversed⟩
  have coords : ∑ i, re (τ i) • b i = vecK t := by
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).1
      (e ▸ add_mem (span_eq ▸ hd) (span_subset_span ℤ ℝ _ mem) : vecK t ∈ span ℝ (Set.range b))
    have dual (i j : Fin B.length) : ⟪toSpace B[i.rev], b j⟫_ℝ = if i = j then 1 else 0 := by
      simpa only [Fin.rev_inj] using! (real_inner_comm ..).trans (inner_dualFamily hB j.rev i.rev)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hc
    rw [hτ, ← inner_vecK, vecK_toK, ← hc, inner_sum]
    simp only [inner_smul_right, dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have computed := isNearest_nearestPlane indep (fun _ _ => re_lt_re.2) gram_eq τ
  have short (i) : ‖d‖ < ‖gramSchmidt ℝ b i‖ / 2 := by
    have pos : 0 < ‖gramSchmidt ℝ (fam B) i.rev‖ := norm_pos_iff.2 (gramSchmidt_ne_zero _ hB)
    rw [hb, norm_gs_dualFamily_rev hB, inv_eq_one_div, div_div, lt_div_iff₀ (by positivity)]
    nlinarith [norm_gramSchmidtVector_le_maxGramSchmidtNorm (fam B) i.rev, norm_nonneg d]
  rw [coords, e] at computed
  have same :=
    (computed.unique indep ((isNearest_zero indep (span_eq ▸ hd) fun i => by linarith [short i]).add mem)).trans
    ((zero_add _).trans reversed.symm)
  funext j
  simpa only [Fin.rev_rev, Int.cast_inj] using! Fintype.linearIndependent_iffₛ.1 indep _ _ same j.rev

end

variable {K : Type} [Field K] [LinearOrder K] {S : Interface} {n k m q p l : ℕ} {ϱ p₀ ε₀ : K}

/-! ## The points `ξ₀, ξ₁, …` -/

theorem gpt_mem {B : List (QVec n)} (l e) : gridPoint (fam B) l e ∈ spanL B :=
  sum_mem fun _ _ => smul_mem _ _ (LinearMap.BilinForm.dualFamily_mem _ _ _)

namespace Setup

variable {k' : ℕ} {P : Setup K n k' q} {e : Fin n → K} {ξ : List (Fin n → K)} {i : ℕ}

theorem far_append (h : i + 1 < ξ.length) (x) : P.Far ϱ e (ξ ++ [x]) i ↔ P.Far ϱ e ξ i := by
  simp only [Setup.Far, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem exists_least_far {I : ℕ} (h : ∃ i < I, P.Far ϱ e ξ i) : ∃ i < I, P.Far ϱ e ξ i ∧ ∀ j < i, ¬P.Far ϱ e ξ j := by
  classical
  obtain ⟨lt, far⟩ := Nat.find_spec h
  exact ⟨_, lt, far, fun j hj far' => Nat.find_min h hj ⟨hj.trans lt, far'⟩⟩

theorem segment_eq [FloorRing K] (hi : i < P.stages ϱ) (far : P.Far ϱ e ξ i) (least : ∀ j < i, ¬P.Far ϱ e ξ j) :
    P.segment ϱ e ξ = (4 ^ i * ϱ, (P.d ϱ i)⁻¹ • (e - ξ.getD i 0)) := by
  classical
  have found : (List.range (P.stages ϱ)).find? (fun i => decide (P.Far ϱ e ξ i)) = some i := by
    rw [List.find?_range_eq_some]
    simpa [far, hi] using least
  unfold Setup.segment
  convert rfl <;> simp only [found, Option.getD_some]

/-- The error vector with the coefficients `e`. -/
noncomputable abbrev errPt (P : Setup K n k' q) (l : ℕ) (e : Coefficients P.B.length) : Fin n → K := toK (gptQ P.B l e)

/-- The point `x₁` of the decoder for the coset of `e`. -/
noncomputable abbrev startPt (P : Setup K n k' q) (l : ℕ) (e : Coefficients P.B.length) : Fin n → K :=
  toK (gptQ P.B l fun j => (Ket.residueOf (2 ^ l) e j).val)

/-- The error vector has length at most `d₀`. -/
abbrev Short (P : Setup K n k' q) (l : ℕ) (ϱ : K) (e : Coefficients P.B.length) : Prop :=
  (normSq (gptQ P.B l e) : K) ≤ P.d ϱ 0 ^ 2

variable [Emb K]

theorem d_pos (h : 0 < P.χ₀) (hϱ : 0 < ϱ) (i) : 0 < re (P.d ϱ i) := re_pos.2 (by unfold Setup.d; positivity)

theorem re_d (i) : re (P.d ϱ i) = re P.χ₀ / (4 ^ i * re ϱ) := by
  simp only [Setup.d, map_mul, map_pow, map_inv₀, map_div₀, map_ofNat, inv_pow]
  ring

theorem not_far (h : 0 < P.χ₀) (hϱ : 0 < ϱ) :
    ¬P.Far ϱ e ξ i ↔ ‖vecK (e - ξ.getD (i + 1) 0)‖ ≤ re (P.d ϱ (i + 1)) := by
  rw [Setup.Far, not_lt, ← re_le_re, ← norm_vecK_sq, map_pow,
    pow_le_pow_iff_left₀ (norm_nonneg _) (d_pos h hϱ _).le two_ne_zero]

end Setup

/-- What holds of the points `ξ₀, …, ξᵢ` in every run. -/
structure Track [Emb K] (V : Submodule ℝ (Vec (Fin n))) (i : ℕ) (ξ : List (Fin n → K)) : Prop where
  length : ξ.length = i + 1
  zero : ξ.getD 0 0 = 0
  all : ∀ x ∈ ξ, vecK x ∈ V

namespace Track

variable [Emb K] {V : Submodule ℝ (Vec (Fin n))} {i : ℕ} {ξ : List (Fin n → K)} (h : Track V i ξ)

theorem start : Track V 0 [(0 : Fin n → K)] := ⟨rfl, rfl, by simp⟩

include h

theorem last : ξ.getLastD 0 = ξ.getD i 0 := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h.length, List.getD_eq_getElem?_getD]
  rfl

theorem mem (j) : vecK (ξ.getD j 0) ∈ V := List.getD_of_forall h.all (vecK_zero (K := K) ▸ V.zero_mem) j

theorem getD_append {j} (hj : j ≤ i) (x) : (ξ ++ [x]).getD j 0 = ξ.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left ((Nat.lt_succ_of_le hj).trans_eq h.length.symm)]

theorem append {x} (hx : vecK x ∈ V) : Track V (i + 1) (ξ ++ [x]) :=
  ⟨by simp [h.length], (h.getD_append i.zero_le x).trans h.zero, by simpa [or_imp, forall_and, hx] using h.all⟩

end Track

variable [Emb K] {X : Submodule ℤ (Vec (Fin n))} {O : Over X k q} {P : Setup K n O.k' q} {ε η H : ℝ} {T : Test k m q p}
  {D : Draws S K k m q p} {E : Fn S} {ans : AllowedAnswers S} {samp : K → Alg S (QVec n)} {law : K → PMF (QVec n)}

namespace Setup.Good

variable (hP : P.Good O m ε η) (hϱ : 0 < ϱ)
include hP

theorem errPt_mem (e) : vecK (P.errPt l e) ∈ linearSpan X := by
  rw [vecK_toK, vecR_gptQ hP.indep]
  exact hP.linearSpan_eq.ge (gpt_mem l e)

include hϱ

theorem s_pos : 0 < re (P.s ϱ) := by
  have n_pos : 0 < n := hP.n_ge.trans_lt' (by norm_num)
  exact (hP.arith.s ϱ hϱ).1.trans_lt' (by positivity [hP.conv.α_pos, re_pos.2 hϱ])

variable {e : Coefficients P.B.length} (he : P.Short l ϱ e) {ξ : List (Fin n → K)}
include he

/-- If no earlier index is far, the point `ξⱼ` is within distance `dⱼ` of `e`. -/
theorem norm_sub_le {i j} (h : Track (linearSpan X) i ξ) (least : ∀ j' < j, ¬P.Far ϱ (P.errPt l e) ξ j') :
    ‖vecK (P.errPt l e - ξ.getD j 0)‖ ≤ re (P.d ϱ j) := by
  cases j with
  | zero =>
    rw [h.zero, sub_zero, vecK_toK, ← pow_le_pow_iff_left₀ (norm_nonneg _) (d_pos hP.χ_pos hϱ 0).le two_ne_zero,
      norm_vecR_sq]
    simpa using re_le_re.2 he
  | succ j => exact (not_far hP.χ_pos hϱ).1 (least j j.lt_succ_self)

/-- Then it gives a segment. -/
theorem isSeg {i j} (h : Track (linearSpan X) i ξ) (least : ∀ j' < j, ¬P.Far ϱ (P.errPt l e) ξ j') :
    IsSeg X (re (4 ^ j * ϱ)) (vecK ((P.d ϱ j)⁻¹ • (P.errPt l e - ξ.getD j 0))) := by
  have d_pos := d_pos hP.χ_pos hϱ j
  refine ⟨re_pos.2 (by positivity), ?_, ?_⟩
  · rw [vecK_smul, vecK_sub]
    exact smul_mem _ _ (sub_mem (hP.errPt_mem e) (h.mem j))
  · rw [vecK_smul, norm_smul, map_inv₀, norm_inv, norm_of_nonneg d_pos.le, inv_mul_le_one₀ d_pos]
    exact hP.norm_sub_le hϱ he h least

variable [FloorRing K]

omit he in
/-- P02, proof of Lemma 21.8: `d_I = 4^(-I) d₀ < 1/(2 ‖B̃‖)`, by the choice of `I`. -/
theorem last_d_lt : re (P.d ϱ (P.stages ϱ)) < 1 / (2 * maxGramSchmidtNorm (fam P.B)) := by
  have gs_pos : 0 < maxGramSchmidtNorm (fam P.B) := hP.indep.maxGramSchmidtNorm_pos hP.ne
  have d_pos := d_pos hP.χ_pos hϱ 0
  have shrink : re (P.d ϱ (P.stages ϱ)) = re (P.d ϱ 0) / 4 ^ P.stages ϱ := by simp only [re_d]; ring
  rw [shrink, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(stages_le_iff hP.indep d_pos.le).1 le_rfl, mul_pos gs_pos d_pos]

/-- If no index is far, the output is `e`. -/
theorem output_eq (h : Track (linearSpan X) (P.stages ϱ) ξ) (none : ∀ j < P.stages ϱ, ¬P.Far ϱ (P.errPt l e) ξ j) :
    (fun j => ((Ket.residueOf (2 ^ l) e j).val : ℤ) - 2 ^ l * nearestDual P.B (P.startPt l e - ξ.getLastD 0) j) =
      e := by
  obtain ⟨w, lift, start⟩ := exists_val_red (l := l) (fam P.B) e
  rw [nearestDual_eq hP.indep (w := w) (d := vecK (P.errPt l e - ξ.getD (P.stages ϱ) 0))]
  · exact funext fun j => by simp [congrFun lift j]
  · rw [vecK_sub]
    exact hP.linearSpan_eq.le (sub_mem (hP.errPt_mem e) (h.mem _))
  · rw [h.last, vecK_sub, vecK_sub, vecK_toK, vecK_toK, vecR_gptQ hP.indep, vecR_gptQ hP.indep, lift, start]
    abel
  · exact (lt_div_iff₀' (by positivity [hP.indep.maxGramSchmidtNorm_pos hP.ne])).1
      ((hP.norm_sub_le hϱ he h none).trans_lt (hP.last_d_lt hϱ))

end Setup.Good

theorem Setup.sure_stage [Enc K] [FloorRing K] {V : Submodule ℝ (Vec (Fin n))} (hY : ∀ y ∈ O.Y, y ∈ V)
    {ω : Mom K n k m q}
    (h : MomIn O.Y ω) (x₁ i) {ξ} (hξ : vecK ξ ∈ V) {ans} : (P.stage p ϱ x₁ i ω ξ).Sure ans (vecK · ∈ V) := by
  refine (sure_estimate (fun _ => statCol_mem) hY _ _ _ _ h).bind fun y hy => .step ?_
  split
  · rw [vecK_add]
    convert V.add_mem hξ (V.smul_mem (re (P.d ϱ i / y (.last n) ())) (hy ())) using 2
    ext j
    simp
    ring
  · exact hξ

/-- P02, after Algorithm 21.9: if the output is not `e`, some `i < I` has `‖e - ξ_(i+1)‖ > d_(i+1)`, and the least one
gives a segment. The vectors in `ω` lie in `Y`. -/
theorem Setup.Good.sure_decode [Enc K] [FloorRing K] (hP : P.Good O m ε η) (hϱ : 0 < ϱ) {ω : Omega K n k m q}
    (len : ω.length = P.stages ϱ) (mem : ∀ a ∈ ω, MomIn O.Y a) {e : Coefficients P.B.length} (he : P.Short l ϱ e) :
    (P.decode p l ϱ ω (Ket.residueOf (2 ^ l) e)).Sure ⊤ fun r => r.1 ≠ e →
      (∃ i < P.stages ϱ, P.Far ϱ (P.errPt l e) r.2 i) ∧
      let x := P.segment ϱ (P.errPt l e) r.2
      IsSeg X (re x.1) (vecK x.2) ∧ ϱ ≤ x.1 ∧ 4 * x.1 ≤ 4 ^ P.stages ϱ * ϱ := by
  refine .step_bind <| (Sure.forEach (fun u ξ => Track (linearSpan X) u.length ξ) .start fun u x v ξ split h => ?_).bind
    fun ξ h => .compute_bind sure_planeDual (.step fun ne => ?_)
  · have drawn : x.1 ∈ ω := List.fst_mem_of_mem_zipIdx (k := 0) (by simp [split])
    exact (Setup.sure_stage O.le_sp (mem _ drawn) _ _ (h.last ▸ h.mem _)).bind fun _ hx =>
      .pure (by simpa using h.append hx)
  rw [List.length_zipIdx, len] at h
  have some_far : ∃ i < P.stages ϱ, P.Far ϱ (P.errPt l e) ξ i := by
    by_contra none
    exact ne (hP.output_eq hϱ he h fun j hj far => none ⟨j, hj, far⟩)
  obtain ⟨i, hi, far, least⟩ := Setup.exists_least_far some_far
  rw [Setup.segment_eq hi far least]
  refine ⟨some_far, hP.isSeg hϱ he h least, le_mul_of_one_le_left hϱ.le (one_le_pow₀ (by norm_num)), ?_⟩
  rw [← mul_assoc, ← pow_succ']
  gcongr
  exacts [by norm_num, hi]

/-! ## Lemma 21.8 -/

variable [FloorRing K] [NeZero q]

/-- The invariant of the proof of Lemma 21.8: the least index that is far gives a segment that is not decodable. -/
structure Setup.Sound (P : Setup K n O.k' q) (T : Test k m q p) (ϱ : K) (e : Fin n → K) (i : ℕ) (ξ : List (Fin n → K)) :
    Prop where
  track : Track (linearSpan X) i ξ
  stuck : ∀ j < i, P.Far ϱ e ξ j → (∀ j' < j, ¬P.Far ϱ e ξ j') → P.Stuck T (4 ^ j * ϱ, (P.d ϱ j)⁻¹ • (e - ξ.getD j 0))

omit [FloorRing K] in
theorem Setup.Sound.append {e x : Fin n → K} {i ξ} (h : P.Sound T ϱ e i ξ) (hx : vecK x ∈ linearSpan X)
    (new : P.Far ϱ e (ξ ++ [x]) i → (∀ j < i, ¬P.Far ϱ e ξ j) → P.Stuck T (4 ^ i * ϱ, (P.d ϱ i)⁻¹ • (e - ξ.getD i 0))) :
    P.Sound T ϱ e (i + 1) (ξ ++ [x]) := by
  refine ⟨h.track.append hx, fun j hj far least => ?_⟩
  have old {j'} (lt : j' < i) : P.Far ϱ e (ξ ++ [x]) j' ↔ P.Far ϱ e ξ j' :=
    Setup.far_append (h.track.length ▸ Nat.succ_lt_succ lt) x
  have least' (j') (hj' : j' < j) : ¬P.Far ϱ e ξ j' := mt (old (by omega)).2 (least j' hj')
  rw [h.track.getD_append (Nat.le_of_lt_succ hj)]
  rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | lt
  exacts [new far least', h.stuck j lt ((old lt).1 far) least']

/-- The random choices of stage `i`. -/
private noncomputable abbrev Setup.drawStage (P : Setup K n O.k' q) (D : Draws S K k m q p) (samp : K → Alg S (QVec n))
    (ϱ p₀ : K) (i : ℕ) : Alg S (Mom K n k m q) :=
  drawMom P.A D samp (K0 m n ^ 2) (P.θ₀ / 240) p₀ 2 P.h (4 ^ i * ϱ) (· * P.χ₀)

section
variable (hR : P.Ready O D samp law E ans T ε η H) (hϱ : 0 < ϱ) (hp : 0 < p₀) (hp' : p₀ < 1)
  (acc : P.AccDec m O.Y law ϱ)
include hR hϱ hp hp' acc

/-- P02, proof of Lemma 21.8. At a decodable segment the stage divides the distance to `e` by four. -/
private theorem pr_stage_far [Enc K] {i : ℕ} (hi : i < P.stages ϱ) {ξ x₁ e : Fin n → K} (hx : vecK x₁ - vecK e ∈ dual X)
    (seg : IsSeg X (re (4 ^ i * ϱ)) (vecK ((P.d ϱ i)⁻¹ • (e - ξ))))
    (dec : Decodable (re P.χ₀) (re P.h) O T (re (4 ^ i * ϱ)) (vecK ((P.d ϱ i)⁻¹ • (e - ξ))) (re P.δ)) :
    (pr E ((P.drawStage D samp ϱ p₀ i).bind fun w => (P.stage p ϱ x₁ i w ξ).subst D.run)
      fun ξ' => ¬‖vecK (e - ξ')‖ ≤ re (P.d ϱ (i + 1))) ≤ .ofReal (re p₀) := by
  have hP := hR.setup
  have hE := hR.draws.upper
  have d_pos := Setup.d_pos hP.χ_pos hϱ i
  have onSegment (μ) : let c := segConf (re P.χ₀) (re (4 ^ i * ϱ)) (vecK ((P.d ϱ i)⁻¹ • (e - ξ))) μ
      outcomeLaw O T c (vecK (x₁ - ξ)) = outcomeLaw O T c c.offset := by
    simp only [map_mul, map_pow, map_ofNat, vecK_smul, map_inv₀, vecK_sub]
    exact outcomeLaw_stage O T (re_pos.2 hP.χ_pos) (re_pos.2 hϱ) (by rw [Setup.re_d, inv_pow]; ring) hx
      (mul_left_comm ..|>.trans (mul_assoc ..).symm) rfl
  have widths : Set.Icc (re (4 ^ i * ϱ)) ((1 + η) * exp (re P.h) * re (4 ^ i * ϱ)) ⊆
      Set.Icc (re ϱ) (4 ^ P.stages ϱ * exp (re P.h) * re ϱ) := by
    have ϱ_pos := re_pos.2 hϱ
    rw [map_mul, map_pow, map_ofNat]
    exact Set.Icc_subset_Icc (by logs) (by logs [hP.conv.η_le_small, hP.η_nonneg])
  obtain ⟨_, rerand, -⟩ := hR.draws.rerand
  obtain ⟨_, bit, -⟩ := hR.draws.bit
  refine le_trans (wp_mono (t := drawMom ..) hE.good fun w _ => ?_)
    ((P.wp_estimate_ahead hE bit rerand hR.draws.run _ _).trans
      (pr_estimate_col hR seg hp hp' onSegment (acc.mono le_rfl widths)))
  rw [wp_subst, wp_subst]
  refine prob_mono (hE := hE.subst) (t := estimate ..) fun y _ => not_imp_comm.1 fun close => ?_
  obtain ⟨pos, lt⟩ := dec.read T seg hP.conv (y := fun i => re (y i ()))
    (by simpa [theta0, varpi, map_ofNat] using close)
  have step : vecK (e - (ξ + fun j => P.d ϱ i * y j.castSucc () / y (.last n) ())) = -re (P.d ϱ i) •
      ((re (y (.last n) ()))⁻¹ • zPart (fun i => re (y i ())) - vecK ((P.d ϱ i)⁻¹ • (e - ξ))) := by
    ext j
    simp [zPart]
    field
  have quarter : re (P.d ϱ (i + 1)) = re (P.d ϱ i) * (1 / 4) := by simp only [Setup.re_d]; ring
  rw [ite_eq_left (re_pos.1 pos), step, quarter, norm_smul, norm_neg, norm_of_nonneg d_pos.le]
  gcongr

variable {e : Coefficients P.B.length} (he : P.Short l ϱ e)
include he

/-- A stage keeps the invariant, except with probability `p₀`. -/
private theorem pr_stage [Enc K] {i : ℕ} (hi : i < P.stages ϱ) {ξ} (h : P.Sound T ϱ (P.errPt l e) i ξ) :
    (pr E ((P.drawStage D samp ϱ p₀ i).bind fun w => ((P.stage p ϱ (P.startPt l e) i w (ξ.getLastD 0)).bind fun ξ' =>
      .pure (ξ ++ [ξ'])).subst D.run) fun s => ¬P.Sound T ϱ (P.errPt l e) (i + 1) s) ≤ .ofReal (re p₀) := by
  have hP := hR.setup
  have hE := hR.draws.upper
  let now := (P.drawStage D samp ϱ p₀ i).bind fun w => (P.stage p ϱ (P.startPt l e) i w (ξ.getD i 0)).subst D.run
  have mem : now.Sure ans (vecK · ∈ linearSpan X) :=
    (sure_drawMom D hR.sampler.mem _ _ _ _ _ _ _ _).bind fun w hw s o =>
    Setup.sure_stage O.le_sp hw _ _ (h.track.mem i) s (out_subst.1 o)
  have coset : vecK (P.startPt l e) - vecK (P.errPt l e) ∈ dual X := by
    obtain ⟨w, lift, start⟩ := exists_val_red (l := l) (fam P.B) e
    rw [vecK_toK, vecK_toK, vecR_gptQ hP.indep, vecR_gptQ hP.indep, lift, start, add_sub_cancel_left]
    exact (congrArg dual hP.lat_eq).le (hP.indep.isBasis.dual.latticePoint_mem w)
  refine le_trans (b := pr E now fun x => ¬P.Sound T ϱ (P.errPt l e) (i + 1) (ξ ++ [x])) (le_of_eq ?_) ?_
  · simp only [now, pr_def, wp_bind, wp_subst, wp_pure, h.track.last]
  by_cases stuck : (∀ j < i, ¬P.Far ϱ (P.errPt l e) ξ j) →
      P.Stuck T (4 ^ i * ϱ, (P.d ϱ i)⁻¹ • (P.errPt l e - ξ.getD i 0))
  · exact (prob_eq_zero fun x o => not_not.2 (h.append (mem x o) fun _ => stuck)).le.trans zero_le
  obtain ⟨least, free⟩ := Classical.not_imp.1 stuck
  have seg := hP.isSeg hϱ he h.track least
  refine (prob_mono fun x o => mt fun near => h.append (mem x o) fun far => absurd far ?_).trans
    (pr_stage_far hR hϱ hp hp' acc hi coset seg (not_not.1 (not_and.1 free seg)))
  rwa [Setup.not_far hP.χ_pos hϱ, List.getD_eq_getElem?_getD, ← h.track.length, List.getElem?_concat_length,
    h.track.length]

/-- P02 Lemma 21.8, for exact and for rounded numbers. -/
theorem pr_decode [Enc K] :
    (pr E ((P.drawOmega D samp ϱ p₀).bind fun ω => (P.decode p l ϱ ω (Ket.residueOf (2 ^ l) e)).subst D.run)
    fun r => ¬(r.1 = e ∨ (∃ i < P.stages ϱ, P.Far ϱ (P.errPt l e) r.2 i) ∧ P.Stuck T (P.segment ϱ (P.errPt l e) r.2))) ≤
      .ofReal (P.stages ϱ * re p₀) := by
  have hE := hR.draws.upper
  let step (a : Mom K n k m q × ℕ) (ξ : List (Fin n → K)) :=
    (P.stage p ϱ (P.startPt l e) a.2 a.1 (ξ.getLastD 0)).bind fun ξ' => .pure (ξ ++ [ξ'])
  have stages := prob_forEach_le (l := List.range' 0 (P.stages ϱ)) (s := [0])
    (k := fun i ξ => (P.drawStage D samp ϱ p₀ i).bind fun w => (step (w, i) ξ).subst D.run)
    (fun u => P.Sound T ϱ (P.errPt l e) u.length) (fun _ => .ofReal (re p₀)) ⟨.start, nofun⟩ fun u i v ξ split h => by
      obtain ⟨rfl, hi⟩ := List.range'_eq_append_cons split
      simpa only [List.length_append, List.length_singleton, zero_add] using pr_stage hR hϱ hp hp' acc he hi h
  rw [List.length_range', List.map_const', List.sum_replicate, List.length_range', nsmul_eq_mul] at stages
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine le_trans ?_ ((hE.wp_forEach_ahead hR.draws.run (f := step)
    (fun _ _ => Finitary.lawful (by walk !) _) ..).trans stages)
  rw [← List.range_eq_range']
  refine wp_mono (t := P.drawOmega D samp ϱ p₀) hE.good fun ω _ => ?_
  rw [wp_subst, wp_subst]
  simp only [Setup.decode, wp_bind, out_planeDual.computed.wp_free hE.subst.good, wp_step]
  refine prob_mono (hE := hE.subst) (t := forEach ω.zipIdx _ _) fun ξ _ => mt fun h => ?_
  by_cases some_far : ∃ i < P.stages ϱ, P.Far ϱ (P.errPt l e) ξ i
  · obtain ⟨i, hi, far, least⟩ := Setup.exists_least_far some_far
    exact .inr ⟨some_far, Setup.segment_eq hi far least ▸ h.stuck _ hi far least⟩
  · exact .inl (hR.setup.output_eq hϱ he h.track fun j hj far => some_far ⟨j, hj, far⟩)

end

/-! ## Proposition 21.10 -/

/-- P02, proof of Proposition B.2: `𝔅(t) ≤ 0.179` for `t` close to `1`. -/
theorem tailFn_le {t : ℝ} (h : 0.9999 ≤ t) : tailFn t ≤ 0.179 := by
  have start : (√(2 * π))⁻¹ ≤ 0.9999 := by linarith [inv_sqrt_two_pi_lt]
  exact (tailFn_antitoneOn start (start.trans h) h).trans
    (by unfold tailFn; interval)

section
variable (hP : P.Good O m ε η) (hϱ : 0 < ϱ)
include hP hϱ
omit [FloorRing K] [NeZero q]

/-- Fact 2.3 (b) for the error vectors. -/
theorem Setup.Good.pr_long_le {t : ℝ} (ht : (√(2 * π))⁻¹ ≤ t) (le : t * √n * re (P.s ϱ) ≤ re (P.d ϱ 0)) :
    (gridGaussian (fam P.B) l (re (P.s ϱ))).prob {e | ¬P.Short l ϱ e} ≤ tailFn t ^ n := by
  have tail := (hP.indep.isBasis.grid l).pr_xLaw_tail (hP.s_pos hϱ) hP.indep.length_le ht
  simp only [xLaw_grid, latPoint_grid] at tail
  refine (PMF.pr_mono _ fun e long => le.trans (le_of_sq_le_sq ?_ (norm_nonneg _))).trans tail
  rw [← vecR_gptQ hP.indep, norm_vecR_sq]
  simpa using (re_lt_re.2 (not_le.1 long)).le

/-- P02, proof of Proposition B.2: the rounded numbers satisfy `d₀ ≥ (1 - 2η) √n s(ϱ)`. -/
theorem Setup.Good.le_d_zero : (1 - 2 * η) * √n * re (P.s ϱ) ≤ re (P.d ϱ 0) := by
  have n_pos : 0 < n := hP.n_ge.trans_lt' (by norm_num)
  have ϱ_pos := re_pos.2 hϱ
  have η_nonneg := hP.η_nonneg
  have η_le := hP.η_le.trans hP.conv.eps_le_small
  have d_pos := Setup.d_pos hP.χ_pos hϱ 0
  have exact_width : re P.α / (√(2 * n) * re ϱ) = re P.α / √2 / re ϱ / √n :=
    (Arith.exact_s n m _ (re P.δ) _).2.symm
  have width : √n * re (P.s ϱ) ≤ (1 + η) ^ 2 * re (P.d ϱ 0) := by
    have upper : re (P.s ϱ) ≤ (1 + η) * (re P.α / √2 / re ϱ / √n) := exact_width ▸ (hP.arith.s ϱ hϱ).2
    calc _ ≤ √n * ((1 + η) * (re P.α / √2 / re ϱ / √n)) := by gcongr
      _ = (1 + η) * (re P.α / √2 / re ϱ) := by field
      _ ≤ (1 + η) * ((1 + η) * re P.χ₀ / re ϱ) := by grw [hP.conv.le_χ]
      _ = _ := by rw [Setup.re_d]; ring
  calc _ ≤ (1 - 2 * η) * ((1 + η) ^ 2 * re (P.d ϱ 0)) := by
        rw [mul_assoc]
        gcongr
        linarith
    _ = (1 - η ^ 2 * (3 + 2 * η)) * re (P.d ϱ 0) := by ring
    _ ≤ _ := mul_le_of_le_one_left d_pos.le (sub_le_self _ (by positivity))

/-- P02, proof of Proposition 21.10, proof of Proposition B.2. An error vector is longer than `d₀` with probability at
most `0.18^n`; for rounded numbers `0.179^n`, which leaves room for the error of the sampler. -/
theorem Setup.Good.pr_long : (gridGaussian (fam P.B) l (re (P.s ϱ))).prob {e | ¬P.Short l ϱ e} + η * 0.001 ^ n ≤
    0.18 ^ n := by
  have n_pos : 0 < n := hP.n_ge.trans_lt' (by norm_num)
  have η_le := hP.η_le.trans hP.conv.eps_le_small
  have close : 0.9999 ≤ 1 - 2 * η := by linarith
  have tail := hP.pr_long_le (l := l) hϱ (by linarith [inv_sqrt_two_pi_lt]) (hP.le_d_zero hϱ)
  calc _ ≤ (0.179 : ℝ) ^ n + 1 * 0.001 ^ n := by
        gcongr
        · exact tail.trans (pow_le_pow_left₀ (tailFn_nonneg (by linarith)) (tailFn_le close) _)
        · linarith
    _ ≤ (0.179 + 0.001) ^ n := by
        rw [one_mul]
        exact pow_add_pow_le (by norm_num) (by norm_num) n_pos.ne'
    _ = _ := by norm_num

end

variable {err : Alg S (Coefficients P.B.length)} {μ : PMF (Coefficients P.B.length)} {f₀ : ℝ} {N₁ : ℕ}

section
variable (hE : Upper E ans) (run : ∀ y, Law E (D.run y) (T.law y))
include hE run

omit hE [Emb K] [NeZero q] in
theorem Setup.exists_law_trial [Enc K] {k' : ℕ} (P : Setup K n k' q) (ω e) : ∃ κ, Law E (P.trial D l ϱ ω e) κ ∧
    (P.Short l ϱ e → κ.prob {y | y.isLeft} = (P.decLaw T l ϱ ω (Ket.residueOf (2 ^ l) e)).real e) := by
  simp only [Setup.trial, Law, wp_bind, wp_step, wp_whether]
  split
  · obtain ⟨ν, dist, -, output⟩ := P.dist_decode T l ϱ ω (Ket.residueOf (2 ^ l) e)
    refine ⟨_, (dist.subst fun x _ => run x).map_step _, fun _ => ?_⟩
    rw [← output, ← PMF.pr_singleton, PMF.pr_map, PMF.pr_map]
    congr 1
    ext r
    by_cases r.1 = e <;> simp [*]
  · exact ⟨_, Law.pure _, fun h => absurd h ‹_›⟩

variable (hP : P.Good O m ε η) (hϱ : 0 < ϱ) (herr : Law E err μ)
  (hμ : μ.totalVariation (gridGaussian (fam P.B) l (re (P.s ϱ))) ≤ η * 0.001 ^ n) (hf : 0.18 ^ n ≤ f₀ / 2)
include hP hϱ herr hμ hf
omit [NeZero q]

omit hE hf in
/-- P02, proof of Proposition 21.10, proof of Proposition B.2: a repetition returns a segment with probability at least
`f(ω) - 0.18^n`. -/
theorem pr_trial_pass [Enc K] (ω) :
    pr E (err.bind (P.trial D l ϱ ω)) (·.isLeft) ≤ .ofReal (1 - (P.failure T l ϱ ω - 0.18 ^ n)) := by
  choose κ hκ pass using P.exists_law_trial run (l := l) (ϱ := ϱ) ω
  set g := gridGaussian (fam P.B) l (re (P.s ϱ)) with hg
  have success :
      g.expectation (fun e => (κ e).prob {y | y.isLeft}) ≤
        decodingProbability (fam P.B) l (re (P.s ϱ)) (P.decLaw T l ϱ ω) +
      g.prob {e | ¬P.Short l ϱ e} :=
    PMF.ex_le_ex_add_pr (fun _ => PMF.pr_le_one ..) (fun _ => PMF.real_nonneg ..) fun e _ he =>
      (pass e (not_not.1 he)).le
  rw [(herr.bind fun e _ => hκ e).pr]
  refine ENNReal.ofReal_le_ofReal ?_
  grw [PMF.pr_le_add_tv _ (g.bind κ), PMF.tv_bind_left, hμ, PMF.pr_bind, success]
  linarith [hP.pr_long (l := l) hϱ, show P.failure T l ϱ ω = 1 - decodingProbability _ l _ (P.decLaw T l ϱ ω) from rfl]

/-- P02, after Proposition 21.10: part (b) holds for every distribution of `ω`. Steps 2 and 3 of TestDecoder follow an
arbitrary procedure `draw`. -/
theorem pr_failure_of_draw [Enc K] (draw : Alg S (Omega K n k m q)) :
    (pr E (draw.bind fun ω => (forEachUntil (List.replicate N₁ ()) () fun _ _ => err.bind (P.trial D l ϱ ω)).bind
      fun r => .step [21, 9, 3] (r.map (fun _ => ω) id)) fun r => ∃ ω, r = .inl ω ∧ f₀ < P.failure T l ϱ ω) ≤
      .ofReal (exp (-f₀ * N₁ / 2)) := by
  refine prob_bind_le_of_forall fun ω _ => ?_
  by_cases bad : f₀ < P.failure T l ϱ ω
  · have one : pr E (err.bind (P.trial D l ϱ ω)) (·.isLeft) ≤ .ofReal (1 - f₀ / 2) :=
      (pr_trial_pass run hP hϱ herr hμ ω).trans (ENNReal.ofReal_le_ofReal (by linarith))
    calc _ ≤ pr E (forEachUntil (List.replicate N₁ ()) () fun _ _ => err.bind (P.trial D l ϱ ω)) (·.isLeft) :=
          prob_mono (t := forEachUntil ..) fun r _ => by cases r <;> simp
      _ ≤ .ofReal (1 - f₀ / 2) ^ N₁ := (prob_forEachUntil_le_pow ⊤ trivial (fun _ _ _ _ _ _ _ _ => trivial)
          fun _ _ _ _ _ _ => one).trans_eq (by rw [List.length_replicate])
      _ ≤ .ofReal (exp (-f₀ / 2)) ^ N₁ := by gcongr; linarith [add_one_le_exp (-f₀ / 2)]
      _ = _ := by
          rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
          congr 2
          ring
  · refine (prob_eq_zero ?_).le.trans zero_le
    refine .bind (fun _ _ => trivial) fun r _ => .step ?_
    rcases r with _ | _ <;> rintro ⟨_, ⟨⟩, h⟩
    exact bad h

/-- P02 Proposition 21.10 (b): for every test `T` and every procedure `samp`. -/
theorem pr_round_failure [Enc K] :
    (pr E (P.round D samp err l ϱ ε₀ N₁) fun r => ∃ ω, r = .inl ω ∧ f₀ < P.failure T l ϱ ω) ≤
    .ofReal (exp (-f₀ * N₁ / 2)) :=
  pr_failure_of_draw hE run hP hϱ herr hμ hf _

end

/-- P02 Proposition 21.10 (b): the bound is at most `ε₀/5`. -/
theorem exp_le_fifth {ε₀ f₀ N : ℝ} (hε : 0 < ε₀) (hf : 0 < f₀) (hN : 2 * log (5 / ε₀) / f₀ ≤ N) :
    exp (-f₀ * N / 2) ≤ ε₀ / 5 := by
  rw [← inv_div 5, ← exp_log (by positivity : 0 < 5 / ε₀), ← exp_neg, exp_le_exp]
  linarith [(div_le_iff₀ hf).1 hN]

/-- What Proposition 21.10 (a) says of a segment that is returned. -/
@[expose] def Setup.Found (P : Setup K n O.k' q) (T : Test k m q p) (ϱ : K) (x : K × (Fin n → K)) : Prop :=
  P.Stuck T x ∧ ϱ ≤ x.1 ∧ 4 * x.1 ≤ 4 ^ P.stages ϱ * ϱ

variable (hR : P.Ready O D samp law E ans T ε η H) (hϱ : 0 < ϱ) (acc : P.AccDec m O.Y law ϱ)
include hR hϱ acc

/-- One repetition returns a wrong segment with probability at most `I p₀`, by Lemma 21.8. -/
private theorem pr_trial_wrong [Enc K] (hp : 0 < p₀) (hp' : p₀ < 1) (e) :
    ((P.drawOmega D samp ϱ p₀).wp E 0 fun ω =>
      pr E (P.trial D l ϱ ω e) fun y => ¬y.elim (fun _ => True) (P.Found T ϱ)) ≤
      .ofReal (P.stages ϱ * re p₀) := by
  have hE := hR.draws.upper
  by_cases he : P.Short l ϱ e
  · refine le_trans (wp_mono hE.good fun ω hω => ?_) (pr_decode hR hϱ hp hp' acc he)
    obtain ⟨len, mem⟩ := sure_drawOmega D hR.sampler.mem P ϱ p₀ ω hω
    rw [Setup.trial, pr_def, wp_bind, wp_step, wp_whether, ite_eq_left (show _ ≤ _ from he)]
    refine prob_mono (hE := hE) (t := (P.decode p l ϱ ω _).subst D.run) fun r hr => mt fun h => ?_
    split
    · trivial
    · have sure := hR.setup.sure_decode hϱ len mem he r ((out_subst.1 hr).mono fun _ _ _ => trivial) ‹_›
      exact ⟨(h.resolve_left ‹_›).2, sure.2.2⟩
  · refine (wp_le_const fun ω _ => ?_).trans zero_le
    rw [Setup.trial, pr_def, wp_bind, wp_step, wp_whether, ite_eq_right (show ¬_ ≤ _ from he)]
    simp

variable (herr : Law E err μ)
include herr

/-- P02, proof of Proposition 21.10: all runs satisfy (i) or (ii) of Lemma 21.8, except with probability
`N₁ I p ≤ ε₀/5`. -/
private theorem pr_round_wrong [Enc K] (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 4) (hN : 0 < N₁) :
    (pr E (P.round D samp err l ϱ ε₀ N₁) fun r => ∃ x, r = .inr x ∧ ¬P.Found T ϱ x) ≤ .ofReal (re ε₀ / 5) := by
  have hE := hR.draws.upper
  set p₀ := ε₀ / (5 * (P.stages ϱ + 1) * N₁) with hp₀
  have p_pos : 0 < p₀ := by positivity
  have p_lt : p₀ < 1 := by
    have N_ge : (1 : K) ≤ N₁ := mod_cast hN
    rw [hp₀, div_lt_one (by positivity)]
    nlinarith [(P.stages ϱ).cast_nonneg (α := K)]
  let wrong (ω e) := pr E (P.trial D l ϱ ω e) fun y => ¬y.elim (fun _ => True) (P.Found T ϱ)
  have repeated (ω) : (pr E (forEachUntil (List.replicate N₁ ()) () fun _ _ => err.bind (P.trial D l ϱ ω))
      fun y => ¬y.elim (fun _ => True) (P.Found T ϱ)) ≤ N₁ * ∑' e, μ e * wrong ω e := by
    simpa only [List.map_replicate, List.sum_replicate, nsmul_eq_mul] using prob_forEachUntil_le
      (l := List.replicate N₁ ()) (k := fun _ _ => err.bind (P.trial D l ϱ ω)) (P := P.Found T ϱ) (fun _ _ => True)
      (fun _ => ∑' e, μ e * wrong ω e) trivial
      fun _ _ _ _ _ _ => (herr _).le
  have total : N₁ * (P.stages ϱ * re p₀) ≤ re ε₀ / 5 := by
    have ε_pos := re_pos.2 hε
    simp only [hp₀, map_div₀, map_mul, map_add, map_natCast, map_ofNat, map_one]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) < re ε₀ * N₁ by positivity]
  calc _ ≤ (P.drawOmega D samp ϱ p₀).wp E 0 fun ω => N₁ * ∑' e, μ e * wrong ω e :=
        wp_mono (t := P.drawOmega D samp ϱ p₀) hE.good fun ω _ =>
          (prob_mono (t := forEachUntil ..) fun r _ => by cases r <;> simp).trans (repeated ω)
    _ ≤ N₁ * ∑' e, μ e * (P.drawOmega D samp ϱ p₀).wp E 0 (wrong · e) := by grw [hE.wp_mul, hE.wp_tsum]
    _ ≤ N₁ * .ofReal (P.stages ϱ * re p₀) := by
        gcongr
        exact PMF.tsum_mul_le fun e _ => pr_trial_wrong hR hϱ acc p_pos p_lt e
    _ ≤ _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul N₁.cast_nonneg]
        exact ENNReal.ofReal_le_ofReal total

variable (hμ : μ.totalVariation (gridGaussian (fam P.B) l (re (P.s ϱ))) ≤ η * 0.001 ^ n) (hf : 0.18 ^ n ≤ f₀ / 2)
  (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 4) (hN : 2 * log (5 / re ε₀) / f₀ ≤ N₁)
include hμ hf hε hε' hN

/-- P02 Proposition 21.10 (a), first claim, for exact and for rounded numbers. -/
theorem pr_round [Enc K] : (pr E (P.round D samp err l ϱ ε₀ N₁) fun r =>
    ¬r.elim (fun ω => P.failure T l ϱ ω ≤ f₀) (P.Found T ϱ)) ≤ .ofReal (re ε₀) := by
  have hE := hR.draws.upper
  have ε_pos := re_pos.2 hε
  have ε_le : re ε₀ ≤ 1 / 4 := by simpa [map_ofNat] using re_le_re.2 hε'
  have f_pos : 0 < f₀ := by linarith [pow_pos (by norm_num : (0 : ℝ) < 0.18) n]
  have log_pos : 0 < log (5 / re ε₀) := log_pos (by rw [lt_div_iff₀ ε_pos]; linarith)
  have N_pos : 0 < N₁ := Nat.cast_pos.1 (hN.trans_lt' (by positivity))
  calc _ ≤ pr E (P.round D samp err l ϱ ε₀ N₁) fun r =>
        (∃ ω, r = .inl ω ∧ f₀ < P.failure T l ϱ ω) ∨ ∃ x, r = .inr x ∧ ¬P.Found T ϱ x :=
        prob_mono fun r _ => by cases r <;> simp
    _ ≤ .ofReal (re ε₀ / 5) + .ofReal (re ε₀ / 5) := by
        grw [prob_or_le, pr_round_failure hE hR.draws.run hR.setup hϱ herr hμ hf, exp_le_fifth ε_pos f_pos hN,
          pr_round_wrong hR hϱ acc herr hε hε' N_pos]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- P02 Proposition 21.10 (a), second claim. -/
theorem pr_round_of_isSmooth [Enc K] (hT : IsDist T (re P.α) (re P.δ)) (smooth : IsSmooth ε (re ϱ / 2) X) :
    (pr E (P.round D samp err l ϱ ε₀ N₁) fun r => ¬∃ ω, r = .inl ω ∧ P.failure T l ϱ ω ≤ f₀) ≤ .ofReal (re ε₀) := by
  have hP := hR.setup
  refine (prob_mono (hE := hR.draws.upper) fun r _ => mt fun h => ?_).trans (pr_round hR hϱ acc herr hμ hf hε hε' hN)
  rcases r with ω | x
  · exact ⟨ω, rfl, h⟩
  · obtain ⟨⟨seg, stuck⟩, le, -⟩ := h
    have wider : re ϱ / 2 ≤ re x.1 / 2 := by linarith [re_le_re.2 le]
    exact absurd (decodable_of_isSmooth T hP.isLat seg hP.conv hT
      (smooth.mono hP.ε_pos (half_pos (re_pos.2 hϱ)) hP.isLat wider)) stuck

end QL.P02
