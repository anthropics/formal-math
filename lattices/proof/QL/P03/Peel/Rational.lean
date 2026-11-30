/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Peel.Algorithm
public import QL.Algo.Draw.Lattice.Bits
public import QL.Run.Texts.Compose
public import QL.Close.Words.Shapes
import QL.Algo.Draw.Gaussian.Cont
import QL.P03.Peel.Peeling
import QL.P02.Cut.Alg
import QL.Algo.Lattice.Routines
import QL.Num.Logs.Basic
import QL.Algo.Lattice.Data.Size

/-! # Paper 3, Appendix B.3: Peel on a rational lattice, with rational numbers and random bits -/

public section

namespace QL.P03

open InnerProductSpace (gramSchmidt)

section

/-! ## Appendix B.3: the computations of Peel on a rational lattice -/

open P02 Euclid Matrix Submodule

variable {n : ℕ} {K : Type}

/-- The same history in `ℝ^n`. -/
noncomputable abbrev histR (h : Hist (QVec n)) : Hist (Vec (Fin n)) := h.vectors toSpace

variable {ρ : Rules (QVec n) K} {Θ B C : List (QVec n)} {h : Hist (QVec n)}

theorem detSq_eq (hC : Indep C) : (detSq C : ℝ) = covolume (latL C) ^ 2 := by
  rw [latL, spannedLattice, covol_sq_span hC, detSq, Rat.cast_det]
  congr 1
  ext i j
  exact (inner_toSpace C[i] C[j]).symm

theorem detSq_pos (hC : Indep C) : 0 < detSq C := by
  have := hC.isLat.covol_pos
  exact_mod_cast (by positivity : (0 : ℝ) < _).trans_eq (detSq_eq hC).symm

theorem vecR_one_sub_projL (U : List (QVec n)) (v) :
    toSpace ((1 - projL U) *ᵥ v) = projAlong (latL U) (toSpace v) := by
  simp only [vecR_mulVec, act_one_sub_projL, projAlong, projAlong, sp_latL]

private theorem spanL_cols_one_sub_projL (U : List (QVec n)) : spanL (cols (1 - projL U)) = (spanL U)ᗮ := by
  refine le_antisymm (spanL_le.2 (List.forall_mem_ofFn_iff.2 fun j => ?_)) fun v hv => ?_
  · rw [← mulVec_single_one, vecR_mulVec, act_one_sub_projL]
    exact starProjection_apply_mem _ _
  · have fixed : v = ∑ j, v j • toSpace ((1 - projL U).col j) := by
      ext i
      refine (congrArg (· i) (starProjection_eq_self_iff.2 hv)).symm.trans ?_
      rw [← ContinuousLinearMap.coe_coe, ← act_one_sub_projL, act_coord]
      simp [mul_comm, toSpace, toSpace]
    exact fixed ▸ sum_mem fun j _ => smul_mem _ _ (fam_mem_spanL (List.mem_ofFn.2 ⟨j, rfl⟩))

private theorem liftQ_spec {k : ℕ} {A : Matrix (Fin k) (Fin n) ℚ} {w v} (hv : v ∈ listSpan ℤ C) (e : A *ᵥ v = w) :
    liftQ C A w ∈ listSpan ℤ C ∧ A *ᵥ liftQ C A w = w :=
  ⟨zSolve_mem (fg_listSpan C) _ _, map_zSolve (f := A.mulVecLin.restrictScalars ℤ) (fg_listSpan C) ⟨v, hv, e⟩⟩

theorem Hist.length_held_add {V : Type} (ς) : ∀ h : Hist V, (h.held ς).length + (h.held (!ς)).length = h.length
  | [] => rfl
  | (ς', _) :: h => by
    have ih := length_held_add ς h
    cases ς <;> cases ς' <;> simp [held] at ih ⊢ <;> omega

section
variable (hΘ : Indep Θ) (len : Θ.length = n) (hh : Held toSpace (latL Θ) h)
include hΘ

theorem isBasis_sideL (ς) : IsBasis (fam (sideL Θ ς)) (side (latL Θ) ς) := by
  cases ς
  exacts [⟨hΘ.latL_dualL.1, hΘ.latL_dualL.2⟩, hΘ.isBasis]

include hh

theorem indep_held (ς) : Indep (h.held ς) := (hh.isBasis_held hΘ.isLat ς).indep

/-- The lift lies in `X₂`, and its projection is `x`. -/
private theorem liftQ_mem {ς x} (hx : toSpace x ∈ side (block (latL Θ) (histR h)) ς) :
    let v := liftQ (sideL Θ ς) (1 - projL (h.held ς)) x
    toSpace v ∈ h.top toSpace (latL Θ) ς ∧ (1 - projL (h.held ς)) *ᵥ v = x := by
  intro v
  obtain ⟨sat, quot⟩ := hh.chain hΘ.isLat ς
  have top := h.top_eq (φ := toSpace) (X := latL Θ) ς
  have whole := (isBasis_sideL hΘ ς).spannedLattice_eq
  obtain ⟨_, hw, proj⟩ := mem_along.1 (quot.le hx)
  obtain ⟨w, hw', rfl⟩ := exists_of_mem_latL (whole.ge (top.le hw).1)
  obtain ⟨mem, solves⟩ :=
    liftQ_spec hw' (toSpace_injective ((vecR_one_sub_projL _ w).trans proj))
  have differ : toSpace v - toSpace w ∈ linearSpan (latL (h.held ς)) := by
    rw [← projAlong_eq_zero_iff, map_sub, ← vecR_one_sub_projL, solves]
    exact sub_eq_zero.2 proj.symm
  have orth : toSpace v ∈ (linearSpan (spannedLattice (toSpace ∘ (h.held (!ς)).get)))ᗮ :=
    sub_add_cancel (toSpace v) (toSpace w) ▸
      add_mem ((span_le (R := ℝ)).2 (fun _ hu => (top.le (sat.le hu)).2) differ)
      (top.le hw).2
  exact ⟨top.ge ⟨whole.le (mem_spanZ.1 mem), orth⟩, solves⟩

/-- After size reduction, a lift differs from its projection by a vector of the fundamental box of the earlier
lifts. -/
theorem shorten_spec (ς) (v : QVec n) :
    toSpace (nearest (h.held ς) (projL (h.held ς) *ᵥ v)) ∈ latL (h.held ς) ∧ ∃ c : Fin (h.held ς).length → ℝ,
      (∀ i, |c i| ≤ 1 / 2) ∧ toSpace (v - nearest (h.held ς) (projL (h.held ς) *ᵥ v)) =
        projAlong (latL (h.held ς)) (toSpace v) + ∑ i, c i • gramSchmidt ℝ (fam (h.held ς)) i := by
  obtain ⟨near, c, hc, e⟩ := (indep_held hΘ hh ς).isNearest (t := projL (h.held ς) *ᵥ v) ((isProj_projOf _).map_mem v)
  refine ⟨near, c, fun i => abs_le.2 ⟨(hc i).1, (hc i).2.le⟩, ?_⟩
  rw [← vecR_one_sub_projL, sub_mulVec, one_mulVec, map_sub toSpace v (projL _ *ᵥ v), e]
  exact (map_sub toSpace v _).trans (by abel)

include len

variable [∀ h k, (smithTask h k).Method]

theorem isBasis_topBasis (ς) : IsBasis (fam (topBasis Θ h ς)) (h.top toSpace (latL Θ) ς) := by
  obtain ⟨indep, -, take⟩ := adapted_spec (isBasis_sideL hΘ ς).indep (cols (1 - projL (h.held (!ς))))
  obtain ⟨sat, quot⟩ := hh.chain hΘ.isLat ς
  have top : latL (sideL Θ ς) ⊓ (spanL (cols (1 - projL (h.held (!ς))))).restrictScalars ℤ =
      h.top toSpace (latL Θ) ς := by
    rw [h.top_eq, show latL _ = _ from (isBasis_sideL hΘ ς).spannedLattice_eq, spanL_cols_one_sub_projL, ← sp_latL]
    rfl
  have rank : latticeRank (h.top toSpace (latL Θ) ς) = n - (h.held (!ς)).length := by
    have sum := sat.rk_along_add ((isLat_side hΘ.isLat ς).mono (isSat_blockTop ..).le)
    have le := (hh.defined.block_spec hΘ.isLat).2.1
    rw [← quot, hh.defined.rk_side hΘ.isLat (hΘ.rk_latL.trans len), (hh.isBasis_held hΘ.isLat ς).spannedLattice_eq,
      (hh.isBasis_held hΘ.isLat ς).latticeRank_eq] at sum
    rw [hΘ.rk_latL, len] at le
    have held := h.length_held_add ς
    rw [Hist.length_vectors] at sum le
    omega
  rw [top, rank] at take
  exact ⟨(indep.take _).1, take⟩

theorem isBasis_sideBasis (ς) : IsBasis (fam (sideBasis Θ h ς)) (side (block (latL Θ) (histR h)) ς) := by
  obtain ⟨sat, quot⟩ := hh.chain hΘ.isLat ς
  have top := isBasis_topBasis hΘ len hh ς
  obtain ⟨indep, spans, -⟩ := quot_bases top.indep (indep_held hΘ hh ς) (top.spannedLattice_eq.symm ▸ sat :)
  exact ⟨indep, spans.trans ((congrArg (quotientLattice _) top.spannedLattice_eq).trans quot.symm)⟩

end

variable [∀ h k, (smithTask h k).Method]

theorem out_shorten {ς v v'} :
    ((Desk.rat ρ Θ B).shorten h ς v).Out ⊤ v' ↔ v' = v - nearest (h.held ς) (projL (h.held ς) *ᵥ v) :=
  ⟨fun ⟨_, out, e⟩ => out_nearestText.1 out ▸ e, fun e => ⟨_, out_nearestText.2 rfl, e⟩⟩

theorem out_reduce : ((Desk.rat ρ Θ B).reduce C).Out ⊤ (combine C (sizeRed (gramL C))) :=
  have : (sizeRedText (gramL C) : Alg noInterface _).Halts := .of_events (meets_sizeRedText (ok := ⊤)).events
  ⟨_, Alg.out_iff.2 sure_sizeRedText.val.symm, rfl⟩

/-- The computations on vectors (the first two rules of Appendix B.3) are correct. -/
theorem sound_rat (hΘ : Indep Θ) (len : Θ.length = n) (hB : IsBasis (fam B) (latL Θ)) :
    (Desk.rat ρ Θ B).Sound n (latL Θ) (maxGramSchmidtNorm (fam B)) := by
  refine ⟨hΘ.isLat, hΘ.rk_latL.trans len, toSpace_injective, fun C x hx => ?surj, fun h =>
    ?ends, fun h hh pos => ?quot,
    fun h ς hh => isBasis_sideBasis hΘ len hh ς, fun C v hC hv => ?ofFull, fun h ς x hh hx => ?lift,
    fun h ς v => ⟨_, out_shorten.2 rfl, fun hh mem => ?shorten⟩, fun h y hh ⟨_, hv, unit⟩ => ?gen,
    fun A => ⟨_, out_reduce, fun hA => ?reduce⟩⟩
  case surj => exact (exists_of_mem_latL hx).imp fun _ => And.right
  case ends => exact have ⟨p, computed⟩ := exists_out_quotientText; ⟨p.1, p, computed, rfl⟩
  case quot =>
    obtain ⟨sat, quot⟩ := hh.chain hΘ.isLat true
    have top : h.top toSpace (latL Θ) true = latL B := by
      rw [Hist.top, Hist.turn_true, blockTop_eq (Hist.forall_sign_vectors pos)]
      exact hB.spannedLattice_eq.symm
    refine (sure_quotientText hB.indep (indep_held hΘ hh true) (top ▸ sat :)).bind fun p ⟨basis, gs_le, _⟩ => ?_
    exact .pure ⟨⟨basis.indep, basis.spannedLattice_eq.trans (top ▸ quot.symm :)⟩, gs_le⟩
  case ofFull =>
    obtain ⟨indep, spans, -, -, short, -⟩ := Indep.basisFrom hC (U := v) hv.indep (hv.card.trans (Indep.rk_latL hC))
      fun u hu => have ⟨i, hi, e⟩ := List.getElem_of_mem hu; mem_spanZ.2 (e ▸ hv.mem ⟨i, hi⟩)
    exact ⟨⟨indep, spans⟩, short⟩
  case lift =>
    obtain ⟨mem, solves⟩ := liftQ_mem hΘ hh hx
    exact ⟨mem, (vecR_one_sub_projL ..).symm.trans (congrArg toSpace solves)⟩
  case shorten =>
    have near := (shorten_spec hΘ hh ς v).1
    refine ⟨Set.mem_of_eq_of_mem (map_sub toSpace v _) (sub_mem mem ((hh.chain hΘ.isLat ς).1.le near)), ?_⟩
    change projAlong (latL (h.held ς)) (toSpace (v - _)) = projAlong (latL (h.held ς)) (toSpace v)
    rw [map_sub toSpace, map_sub, projAlong_of_mem near, sub_zero]
  case gen =>
    have top := h.top_eq (φ := toSpace) (X := latL Θ) true
    have solves {v} : rowsOf (y :: h.held false) *ᵥ v = (fun i => if i.1 = 0 then 1 else 0) ↔
        inner ℝ (toSpace y) (toSpace v) = 1 ∧ toSpace v ∈ (linearSpan (latL (h.held false)))ᗮ := by
      refine .trans ?_ (and_congr_right' (mem_orthogonal_lat (φ := toSpace))).symm
      rw [List.forall_mem_iff_get, funext_iff]
      simp only [inner_toSpace, List.length_cons, Fin.forall_fin_succ]
      norm_cast
    have inner_eq {v} (orth : toSpace v ∈ (linearSpan (latL (h.held false)))ᗮ) :
        inner ℝ (h.drawn toSpace false y) (toSpace v) = inner ℝ (toSpace y) (toSpace v) := by
      rw [real_inner_comm, real_inner_comm (toSpace v)]
      exact inner_projAlong orth _
    obtain ⟨mem, orth⟩ := top.le hv
    obtain ⟨v, hv', rfl⟩ := exists_of_mem_latL mem
    obtain ⟨mem, lifted⟩ := liftQ_spec hv' (solves.2 ⟨inner_eq orth ▸ unit, orth⟩)
    obtain ⟨unit, orth⟩ := solves.1 lifted
    exact ⟨top.ge ⟨mem_spanZ.1 mem, orth⟩, (inner_eq orth).trans unit⟩
  case reduce =>
    have indep : Indep A := hA.indep
    have unit : IsUnit (sizeRed (gramL A)).det := det_sizeRed (gramL A) ▸ isUnit_one
    refine ⟨⟨(indep.combine unit).1, (indep.combine unit).2.trans hA.spannedLattice_eq⟩, ?_⟩
    have norms := indep.isGram.sizeRed.2.2
    refine List.ext_getElem (by simp [Desk.rat]) fun i _ _ => ?_
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact (congrArg (fun b => ‖gramSchmidt ℝ b _‖) (fam_combine _)).trans
      ((congrArg norm (gramSchmidtVector_comp_cast ..)).trans (norms _))

end

open P02 Euclid Real
open QL.Common (HasCoins)

noncomputable instance : PeelReals := ⟨fun _ => inferInstance, fun _ _ _ => inferInstance, fun _ => inferInstance⟩

/-- The first `k + 1` digits differ from `x` by a factor in `[1 - 2^(-k), 1]`. -/
theorem leading_mem {x : ℝ} (hx : 0 < x) (k : ℕ) : (leading x k : ℝ) ∈ Set.Icc ((1 - 2⁻¹ ^ k) * x) x := by
  have unit : 1 ≤ 2⁻¹ ^ k * x * 2 ^ (k + 1 - Int.clog 2 x) := by
    have le : (2 : ℝ) ^ (Int.clog 2 x - 1) ≤ x := mod_cast (Int.zpow_pred_clog_lt_self (b := 2) one_lt_two hx).le
    logs
  constructor <;> logs [leading]

theorem appUp_mem {x : ℝ} [HasApp x] (hx : 1 / 2 ≤ x) (k : ℕ) :
    (appUp x (k + 1) : ℝ) ∈ Set.Icc x ((1 + 2 * 2⁻¹ ^ k) * x) := by
  obtain ⟨lower, upper⟩ := abs_le.1 (app_spec x (k + 1))
  constructor <;> logs [appUp]

variable {n : ℕ} {S : Interface}

private theorem exp_epsB (n : ℕ) (hn : 1 ≤ n) :
    exp (-epsB n) ^ 2 ≤ 1 - 2⁻¹ ^ (5 * n) ∧ 1 + 2 * 2⁻¹ ^ (5 * n) ≤ exp (epsB n) ^ 2 := by
  have pos : (0 : ℝ) < 2⁻¹ ^ (5 * n) := by positivity
  have small : (2⁻¹ : ℝ) ^ (5 * n) ≤ 2⁻¹ := by logs
  rw [epsB]
  generalize (2⁻¹ : ℝ) ^ (5 * n) = e at *
  constructor <;> logs

theorem logb_nd {C : List (QVec n)} (hC : Indep C) : logb 2 (normalizedDet (latL C)) = lgNd C := by
  rw [normalizedDet, lgNd, detSq_eq hC, hC.rk_latL]
  logs [hC.isLat.covol_pos]

/-- The square of `a`, rounded down. -/
private theorem leading_sq_mem (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (e : b = a ^ 2) :
    (leading b (5 * n) : ℝ) ∈ Set.Icc ((exp (-epsB n) * a) ^ 2) (a ^ 2) := by
  obtain ⟨lower, upper⟩ := leading_mem (pow_pos ha 2) (5 * n)
  rw [e, mul_pow]
  exact ⟨(mul_le_mul_of_nonneg_right (exp_epsB n hn).1 (sq_nonneg _)).trans lower, upper⟩

theorem half_le_omega_sq (nb : ℕ) (h : 1 ≤ nb) : 1 / 2 ≤ log (2 * nb + 4 : ℕ) / π := by interval

theorem two_rpow_sq {W : ℝ} (hW : 0 < W) : ((2 : ℝ) ^ (logb 2 W / 2)) ^ 2 = W := by logs

/-- The number `U₀ - U` is replaced by a multiple of `2^(-6n)` that is smaller by at most `2^(-5n)`. -/
private theorem uGap_mem [PeelReals] (hn : 2 ≤ n) (rs : ℕ) (W T : ℚ) (Θ C : List (QVec n)) : (uGap rs W T Θ C : ℝ) ∈
    Set.Icc (uZero rs W T - (lgNd C - lgNd Θ) - 2⁻¹ ^ (5 * n)) (uZero rs W T - (lgNd C - lgNd Θ)) := by
  have threshold := abs_le.1 (app_spec _ (h := PeelReals.uZero rs W T) (6 * n + 2))
  have whole := abs_le.1 (app_spec _ (h := PeelReals.lgNd Θ) (6 * n + 2))
  have block := abs_le.1 (app_spec _ (h := PeelReals.lgNd C) (6 * n + 2))
  have quarter : (2⁻¹ : ℝ) ^ (6 * n + 2) = 2⁻¹ ^ (6 * n) / 4 := by ring
  have small : (2⁻¹ : ℝ) ^ (6 * n) * 4 ≤ 2⁻¹ ^ (5 * n) := by logs
  have floor (a : ℚ) : ((⌊a * 2 ^ (6 * n)⌋ / 2 ^ (6 * n) : ℚ) : ℝ) ∈ Set.Icc (a - 2⁻¹ ^ (6 * n) : ℝ) a := by
    constructor <;> logs
  obtain ⟨lower, upper⟩ := floor (uBase rs W T Θ - app _ (h := PeelReals.lgNd C) (6 * n + 2) - 2⁻¹ ^ (6 * n))
  simp only [uBase, Rat.cast_sub, Rat.cast_add, Rat.cast_pow, Rat.cast_inv, Rat.cast_ofNat] at lower upper
  have pos : (0 : ℝ) < 2⁻¹ ^ (6 * n) := by positivity
  exact ⟨le_trans (by linarith) lower, upper.trans (by linarith)⟩

/-- The numbers of Peel follow the third and the fifth rule of Appendix B.3. -/
theorem near_ratRules [PeelReals] [∀ h k, (smithTask h k).Method]
    {P : PeelPar n} {W T : ℚ} {Θ B : List (QVec n)} (hn : 2 ≤ n) (hnb : n ≤ P.nb) (hW : 0 < W)
    (hT : 0 < T) (hΘ : Indep Θ) (len : Θ.length = n) (hw : P.w = logb 2 W / 2) :
    (Desk.rat (ratRules P.nb W T Θ) Θ B).Near P (logb 2 T / 2) (epsB n) (2⁻¹ ^ (5 * n)) (latL Θ) := by
  have one_le : 1 ≤ n := by omega
  have eW : (2 ^ P.w) ^ 2 = (W : ℝ) := hw ▸ two_rpow_sq (mod_cast hW)
  have eT : (2 ^ (logb 2 T / 2)) ^ 2 = (T : ℝ) := two_rpow_sq (mod_cast hT)
  have hX : IsDiscreteLattice (latL Θ) := hΘ.isLat
  have rank : latticeRank (latL Θ) = n := hΘ.rk_latL.trans len
  refine ⟨?_, fun h ς hh lt => ?_, fun h hh lt => ?_, fun h hh lt => ?_⟩
  · have ⟨l, u⟩ := @appUp_mem _ (PeelReals.omegaSq P.nb) (half_le_omega_sq P.nb (by omega)) (5 * n)
    rw [mul_pow, omega_sq]
    exact ⟨l, u.trans (mul_le_mul_of_nonneg_right (exp_epsB _ one_le).2 (omega_sq P.nb ▸ sq_nonneg _))⟩
  · have side := isBasis_sideBasis hΘ len hh ς
    have rank_pos : (0 : ℝ) < (n - h.length : ℕ) := Nat.cast_pos.2 (by omega)
    rw [strategy_s hX rank hh.defined, Hist.length_vectors]
    unfold Desk.widthAt
    have side_pos := side.isLat.nd_pos
    split_ifs
    · exact leading_sq_mem one_le (by positivity) (by rw [div_pow, sq_sqrt rank_pos.le, mul_pow, eT])
    · refine leading_sq_mem one_le (by positivity) ?_
      rw [div_pow, sq_sqrt rank_pos.le, mul_pow, eW]
      exact congrArg (W * normalizedDet · ^ 2 / _) side.spannedLattice_eq
  · have hC : IsBasis _ (block (latL Θ) (histR h)) := isBasis_sideBasis hΘ len hh true
    have gap : logb 2 T / 2 - P.w' - relU (latL Θ) (block (latL Θ) (histR h)) =
        uZero (rstar P.nb) W T - (lgNd (sideBasis Θ h true) - lgNd Θ) := by
      rw [uZero, PeelPar.w', hw, relU, logb_div hC.isLat.nd_pos.ne' hX.nd_pos.ne', ← logb_nd hC.indep, ← logb_nd hΘ,
        show latL _ = _ from hC.spannedLattice_eq, Nat.cast_pred (by have := sixteen_le_rstar P.nb; omega)]
    have ⟨lower, upper⟩ := uGap_mem hn (rstar P.nb) W T Θ (sideBasis Θ h true)
    rw [strategy_p hX rank hh.defined, strategy_p hX rank hh.defined, Hist.length_vectors, Desk.p]
    split_ifs
    · exact ⟨le_rfl, le_rfl⟩
    rw [show (Desk.rat (ratRules P.nb W T Θ) Θ B).φ = toSpace from rfl, gap]
    simp only [Desk.probAt, Desk.rat, ratRules, Rat.cast_min, Rat.cast_mul, Rat.cast_max, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_one, Rat.cast_zero, sub_zero, Set.mem_Icc]
    constructor <;> gcongr
  · have side : IsBasis _ (block (latL Θ) (histR h)) := isBasis_sideBasis hΘ len hh true
    refine leading_sq_mem one_le (mul_pos (by positivity) side.isLat.nd_pos) ?_
    rw [mul_pow, eW]
    exact congrArg (W * normalizedDet · ^ 2) side.spannedLattice_eq

open MeasureTheory in
/-- Proof of Proposition B.4: the random bits are the first `k` digits of the uniform number. -/
private theorem map_bernApx {k : ℕ} {θ : ℚ} {m : ℕ} (e : θ = m / 2 ^ k) : (Draw.bernApx θ k).map (!·) = sign θ := by
  refine PMF.toMeasure_injective ?_
  have digits := Draw.measurePreserving_floor (N := 2 ^ k) Nat.one_le_two_pow
  rw [Draw.bernApx, PMF.map_comp, ← PMF.toMeasure_map _ _ .of_discrete, ← digits.map_eq,
    Measure.map_map .of_discrete digits.measurable, ← map_cmp]
  refine Measure.map_congr ((ae_restrict_mem measurableSet_Ico).mono fun u hu => ?_)
  have floor : ((⌊u * (2 ^ k : ℕ)⌋₊ : ℚ) : ℝ) = ⌊u * 2 ^ k⌋ := by
    rw [← Int.natCast_floor_eq_floor (mul_nonneg hu.1 (by positivity))]
    simp
  have cast : (θ : ℝ) = (m : ℤ) / 2 ^ k := by simp [e]
  rw [Function.comp_apply, Function.comp_apply, ← decide_not, decide_eq_decide, not_lt, ← Rat.cast_le (K := ℝ),
    Rat.cast_div, floor, cast, Rat.cast_pow, Rat.cast_ofNat]
  exact (div_two_pow_le_iff_floor ..).symm

private theorem exists_prob_eq [PeelReals] (nb : ℕ) (W T : ℚ) (Θ C : List (QVec n)) (h) :
    ∃ m : ℕ, (ratRules nb W T Θ).prob h C = m / 2 ^ (5 * n) := by
  obtain ⟨z, hz⟩ : ∃ z : ℤ, uGap (rstar nb) W T Θ C = z / 2 ^ (6 * n) := ⟨_, rfl⟩
  refine ⟨min (2 ^ (5 * n)) z.toNat, ?_⟩
  have e : (2 : ℚ) ^ n * max (z / 2 ^ (6 * n) : ℚ) 0 = z.toNat / 2 ^ (5 * n) := by
    rw [← zero_div ((2 : ℚ) ^ (6 * n)), max_div_div_right (by positivity), show 6 * n = n + 5 * n by ring, pow_add,
      ← Int.cast_natCast, Int.ofNat_toNat]
    push_cast; field_simp
  simp only [ratRules, hz, e]
  push_cast
  rw [← min_div_div_right (by positivity), div_self (by positivity)]

/-- A width `s ≥ ω ‖C̃‖` satisfies the condition of the sampler. -/
theorem kleinOk {nb : ℕ} {C : List (QVec n)} {s : ℚ} (hC : Indep C) (h0 : C ≠ []) (len : C.length ≤ nb)
    (le : omega nb ^ 2 * maxGramSchmidtNorm (fam C) ^ 2 ≤ s) : Draw.KleinOk C s 0 := by
  have gs_pos : 0 < maxGramSchmidtNorm (fam C) := hC.maxGramSchmidtNorm_pos h0
  have mono : omega C.length ≤ omega nb := by unfold omega; gcongr
  have s_pos : (0 : ℝ) < s := lt_of_lt_of_le (by positivity) le
  exact ⟨hC, zero_mem _, mod_cast s_pos, (mul_le_mul_of_nonneg_left mono gs_pos.le).trans (by logs)⟩

/-- `γ ≤ 2^w ≤ 2^⌈w⌉` -/
theorem le_two_pow_wAbove {γ : ℝ} {W : ℚ} (h : γ ^ 2 ≤ W) : γ ≤ 2 ^ wAbove W := by
  have le : W ≤ 4 ^ Nat.clog 4 ⌈W⌉₊ := (Nat.le_ceil W).trans (mod_cast Nat.le_pow_clog (by norm_num) _)
  exact le_of_sq_le_sq (h.trans (by logs)) (by positivity)

/-- The subroutines of Appendix B.3: samples within `2^(-5n)`, signs from `5n` bits, `𝒜` run on the matrix of Lemma B.1,
which increases norms by a factor of at most `(1 - ε)^(-1/2)`. -/
theorem good_ratSubs [PeelReals] [Draw.Reals] [∀ h k, (smithTask h k).Method] [HasCoins S]
    {𝒜 : ∀ r, QMat r → Alg S (Option (Fin r → QVec r))} {L : Laws S}
    {P : PeelPar n} {γ : ℝ} {W T : ℚ} {Θ B : List (QVec n)} (hn : 2 ≤ n) (hγ : 0 ≤ γ) (hW : γ ^ 2 ≤ W)
    (hc : Common.Fair L)
    (hA : ∀ r M, 1 ≤ r → r ≤ P.r₁ → Common.HasIndependentColumns M →
      (∃ μ, (𝒜 r M).Dist L μ) ∧ (𝒜 r M).prob L (fun o => ¬∃ v ∈ o, (Common.SIVP r γ).IsSolution M v) ≤ 2⁻¹ ^ r) :
    (ratSubs 𝒜 W).Good (.rat (ratRules P.nb W T Θ) Θ B) P L (exp (epsB n) * γ) (2⁻¹ ^ (5 * n)) := by
  refine ⟨fun C s hC h0 len le => ?_, fun h => ?_, fun C hC h0 len => ?_⟩
  · have ok := kleinOk hC h0 len le
    refine ⟨_, (Draw.dist_klein C s 0 _).coined hc, ?_⟩
    change PMF.totalVariation _ (cosetLaw (latL C) √(s : ℚ) 0) ≤ _
    rw [← map_zero toSpace, ← Draw.map_exact hC (sqrt_pos.2 (Rat.cast_pos.2 ok.pos))]
    exact (PMF.tv_map_le ..).trans (Draw.tv_kleinLaw ok (by omega))
  · obtain ⟨m, e⟩ := exists_prob_eq P.nb W T Θ (sideBasis Θ h true) h
    change (Subs.flip _ ((ratRules P.nb W T Θ).prob h (sideBasis Θ h true))).Dist L
      (sign ((ratRules P.nb W T Θ).prob h (sideBasis Θ h true) : ℚ))
    rw [← map_bernApx e]
    exact ((Draw.dist_bern _ _).coined hc).map _
  · have basis := isBasis_chol hC (j := 5 * n) (by omega)
    obtain ⟨⟨μ, law⟩, prob⟩ := hA _ _ (List.length_pos_iff.2 h0) len basis
    let M := chol (gramL C) (5 * n)
    let read (o : Option (Fin C.length → QVec C.length)) :=
      (Common.clip (Common.solBd (wAbove W) M) o).map fun v => List.ofFn fun i => back C M (v i)
    refine ⟨⟨μ.map read, (always_cholText (Indep.posDef hC)).dist_bind fun f => law.map read f⟩, le_trans ?_ prob⟩
    refine (wp_cholText_bind (Indep.posDef hC) _).trans_le ?_
    change (𝒜 _ M).prob L (fun o => ¬IsSivp toSpace _ C (read o)) ≤ _
    refine Alg.prob_mono fun o _ h ⟨v, hv, sol⟩ => h ?_
    have ⟨a, b⟩ := sivp_back hC (by omega) hγ sol
    have short : v ∈ Common.clip (Common.solBd (wAbove W) M) o := by
      rwa [Common.clip_of_le fun z e => Option.mem_unique e hv ▸ Common.fits_SIVP (le_two_pow_wAbove hW) _ v basis sol]
    refine ⟨_, Option.mem_map_of_mem _ short,
      a, fun x hx => (b x hx).trans (mul_le_mul_of_nonneg_right ?_ (lam_nonneg ..))⟩
    logs [(exp_epsB n (by omega)).1]

theorem near_roundDesk [PeelReals] [∀ h k, (smithTask h k).Method]
    {P : PeelPar n} {W : ℚ} {Θ B : List (QVec n)} (hP : P.Valid) (hW : 0 < W) (hΘ : Indep Θ)
    (len : Θ.length = n) (hw : P.w = logb 2 W / 2) (i : ℕ) :
    (roundDesk P W Θ B i).Near P (P.w + i) (epsB n) (2⁻¹ ^ (5 * n)) (latL Θ) := by
  have e : logb 2 (W * 4 ^ i : ℚ) / 2 = P.w + i := by logs
  exact e ▸ near_ratRules (by have := hP.ranks; omega) hP.le hW (by positivity) hΘ len hw

end QL.P03
