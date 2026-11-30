/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Transfer.Embed
import QL.Run.Texts.Repeat
public import QL.P03.Reductions
import QL.P02.Iterate.Checker
import QL.P02.Q.Step
import QL.Close.Format.Printed
import QL.Text.Alg.Value.Compute
import QL.Num.Logs.Basic
import QL.Text.Alg.Law.Weights
import QL.Prob.Tail.Trials
public import QL.P03.PartOne.ShortDual
public import QL.Quantum.Listing.Read.Requests

/-! # Paper 3, Proposition 16.1: an algorithm as in Definition 15.2 from a solver for SVP -/

public section

namespace QL.P03

section

open P02 QL.Draw Euclid Matrix Real Alg

namespace Svp

variable {n : ℕ} (γ T : ℚ) (B : QMat n)

/-- The hypotheses of Proposition 16.1. -/
@[sign] structure Ok : Prop where
  rank : 16 ≤ n
  factor : 1 ≤ γ
  pos : 0 < T
  isBasis : Common.HasIndependentColumns B

variable {γ T B} {x e : QVec n} {v : QVec (n + 1)}

/-! ## The parameters -/

theorem root_mem (h : 16 ≤ n) : (root n : ℝ) ∈ Set.Icc √n (1.01 * √n) := by
  have lower : ((10 ^ 4 * n).sqrt : ℝ) ≤ √(10 ^ 4 * n : ℕ) := Real.nat_sqrt_le_real_sqrt
  have upper : √(10 ^ 4 * n : ℕ) ≤ ((10 ^ 4 * n).sqrt : ℝ) + 1 := Real.real_sqrt_le_nat_sqrt_succ
  have scale : √(10 ^ 4 * n : ℕ) = 100 * √n := by logs
  have four : (4 : ℝ) ≤ √n := by logs
  rw [root, Rat.cast_div, Rat.cast_natCast, Nat.cast_add_one, Rat.cast_ofNat]
  rw [scale] at lower upper
  generalize ((10 ^ 4 * n).sqrt : ℝ) = r at *
  constructor <;> linarith

@[sign] private theorem root_pos : 0 < root n := by
  unfold root
  positivity

namespace Ok

variable (h : Ok γ T B)
include h

theorem indep : Indep (cols B) := indep_cols.2 h.isBasis

theorem det : IsUnit B.det := h.isBasis.det_ne_zero.isUnit

private theorem γ_pos : 0 < γ := one_pos.trans_le h.factor

@[sign] theorem s_pos : 0 < s n γ T :=
  one_div_pos.2 (mul_pos (mul_pos (mul_pos (by norm_num) h.γ_pos) root_pos) h.pos)

@[sign] theorem χ_pos : 0 < χ n γ T := mul_pos h.s_pos root_pos

private theorem mul_s : 2.1 * γ * root n * s n γ T = (1 / T : ℝ) := by
  rw [s]
  push_cast
  field_simp

/-- `2.1 γ √n s ≤ 2^(-t)` -/
theorem s_le : 2.1 * γ * √n * s n γ T ≤ (1 / T : ℝ) := by
  grw [← h.mul_s, (root_mem h.rank).1]

/-- `0.99 · 2^(-t) ≤ 2.1 γ √n s` -/
theorem le_s : 0.99 * (1 / T : ℝ) ≤ 2.1 * γ * √n * s n γ T := by
  have nonneg : 0 ≤ γ * √n * s n γ T := by positivity
  grw [← h.mul_s, (root_mem h.rank).2]
  linarith

theorem χ_mem : (χ n γ T : ℝ) ∈ Set.Icc (s n γ T * √n) (1.01 * (s n γ T * √n)) := by
  have s0 : (0 : ℝ) < s n γ T := mod_cast h.s_pos
  obtain ⟨lower, upper⟩ := root_mem h.rank
  rw [χ, Rat.cast_mul]
  constructor <;> nlinarith

theorem short_le : √(2 * n) / s n γ T ≤ (4 * n * γ * T : ℝ) := by logs [h.le_s, h.s_pos, h.pos, h.rank, h.factor]

theorem sqrt_s_sq : √(s n γ T ^ 2 : ℚ) = s n γ T := by rw [Rat.cast_pow, sqrt_sq (mod_cast h.s_pos.le)]

theorem gridOk : GridOk (cols B) n (s n γ T ^ 2) where
  indep := h.indep
  ne := List.ne_nil_of_length_pos (by rw [length_cols]; linarith [h.rank])
  length_le := (length_cols B).le
  large := h.rank
  pos := pow_pos h.s_pos 2

/-! ## The analysis -/

theorem isBasis_basis (x) : Common.HasIndependentColumns (basis γ T B x) :=
  (Common.isBasis_iff_det.2 (isUnit_det_lamBasis h.det one_pos h.χ_pos).ne_zero).inv_transpose

private theorem mem_lat_basis : toSpace v ∈ Common.latticeOf (basis γ T B x) ↔ InEmb (cols B) 1 (χ n γ T) x v := by
  rw [inEmb_iff one_pos h.χ_pos h.det, basis,
    (Common.isBasis_iff_det.2 (isUnit_det_lamBasis h.det one_pos h.χ_pos).ne_zero).lat_inv_transpose]
  rfl

theorem sure_short {ans} : (short γ T B x).Sure ans fun v => v ≠ 0 ∧ InEmb (cols B) 1 (χ n γ T) x v := by
  refine .step_bind ?_
  rintro _ ⟨_ | w, out, _, _, rfl⟩
  · refine ⟨fun zero => h.χ_pos.ne' ?_, by simp [InEmb, embParts, h.χ_pos.ne']⟩
    simpa using congrFun zero (.last n)
  · obtain ⟨-, found⟩ := out_best out
    simp only [decide_eq_true_eq] at found
    exact ⟨found.1, h.mem_lat_basis.1 ((lat_eq_latL _).ge (mem_spanZ.1 found.2))⟩

theorem mem_of_tested (hx : x - e ∈ listSpan ℤ (dualL (cols B))) (hv : InEmb (cols B) 1 (χ n γ T) x v) {w}
    (hw : tested γ T x e v = some w) : toSpace w ∈ dual (Common.latticeOf B) ∧ w ≠ 0 ∧ ‖toSpace w‖ ≤ 1 / T := by
  obtain ⟨⟨ne, le⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 hw
  refine ⟨(mem_dualL_cols h.det).1 (hv.far_mem hx), ne, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [norm_vecR_sq, one_div]
  exact_mod_cast le

/-- `Emb(x)` contains `(e, χ)`, of norm at most `(s² n + χ²)^(1/2) ≤ 1.43 s √n`. -/
private theorem lam_basis_le (hx : x - e ∈ listSpan ℤ (dualL (cols B))) (he : ‖toSpace e‖ ≤ s n γ T * √n) :
    Euclid.successiveMinimum (Common.latticeOf (basis γ T B x)) 1 ≤ 1.43 * (s n γ T * √n) := by
  have mem : InEmb (cols B) 1 (χ n γ T) x (Fin.snoc e (χ n γ T)) := by
    simpa [InEmb, embParts, h.χ_pos.ne'] using neg_mem hx
  have ne : toSpace (Fin.snoc e (χ n γ T)) ≠ 0 := fun zero => by
    simpa [h.χ_pos.ne'] using congrArg (· (.last n)) zero
  have fst : (toExt n (toSpace (Fin.snoc e (χ n γ T)))).fst = toSpace e := by
    ext
    simp [Fin.init]
  have norm_sq : ‖toSpace (Fin.snoc e (χ n γ T) : QVec (n + 1))‖ ^ 2 = ‖toSpace e‖ ^ 2 + χ n γ T ^ 2 := by
    rw [← (toExt n).norm_map, WithLp.prod_norm_sq_eq_of_L2, fst]
    simp only [toExt_snd, castPoint_apply, eq_ratCast, Fin.snoc_last, norm_eq_abs, sq_abs]
  calc _ ≤ ‖toSpace (Fin.snoc e (χ n γ T) : QVec (n + 1))‖ := lam_one_le (h.mem_lat_basis.2 mem) ne
    _ ≤ √((s n γ T * √n) ^ 2 + χ n γ T ^ 2) := le_sqrt_of_sq_le (by grw [norm_sq, he])
    _ ≤ 1.43 * (s n γ T * √n) := by
      refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
      grw [h.χ_mem.2]
      linarith [sq_nonneg (s n γ T * √n)]

/-- `‖w'‖ ≤ √2 · 1.43 γ s √n ≤ 2^(-t)` -/
private theorem normSq_far_le (hx : x - e ∈ listSpan ℤ (dualL (cols B))) (hv : InEmb (cols B) 1 (χ n γ T) x v)
    (he : ‖toSpace e‖ ≤ s n γ T * √n)
    (hγ : ‖toSpace v‖ ≤ γ * Euclid.successiveMinimum (Common.latticeOf (basis γ T B x)) 1) :
    P02.normSq (far x e (embParts 1 (χ n γ T) x v)) ≤ T⁻¹ ^ 2 := by
  have root : √2 ≤ 1.42 := sqrt_le_iff.2 (by norm_num)
  have nonneg : 0 ≤ γ * (s n γ T * √n) := by positivity
  rw [← Rat.cast_le (K := ℝ), ← norm_vecR_sq, Rat.cast_pow, Rat.cast_inv, ← one_div]
  gcongr
  have short : ‖toSpace v‖ ≤ 1.43 * γ * (s n γ T * √n) := by
    grw [hγ, h.lam_basis_le hx he, mul_left_comm, ← mul_assoc]
  calc _ ≤ √2 * (1.43 * γ * (s n γ T * √n)) := by
        simpa using hv.norm_far_le (u := e) one_pos h.χ_pos short (by simpa using he.trans h.χ_mem.1)
    _ ≤ 1 / T := by
      grw [root, ← h.s_le]
      linarith

/-- If `v` solves `SVP_γ` and the test returns `⊥`, then the decoding algorithm stops with `e`. -/
private theorem stops_of_tested_eq_none (hx : x - e ∈ listSpan ℤ (dualL (cols B))) (ne : v ≠ 0)
    (hv : InEmb (cols B) 1 (χ n γ T) x v) (he : ‖toSpace e‖ ≤ s n γ T * √n)
    (hγ : ‖toSpace v‖ ≤ γ * Euclid.successiveMinimum (Common.latticeOf (basis γ T B x)) 1)
    (no : tested γ T x e v = none) :
    Stops (cols B) (embParts 1 (χ n γ T) x v) ∧
      x + ((embParts 1 (χ n γ T) x v).2 : ℚ)⁻¹ • (embParts 1 (χ n γ T) x v).1 = e := by
  refine hv.stops one_pos h.χ_pos ne hx (by_contra fun far_ne => ?_)
  rw [tested, ite_eq_left ⟨far_ne, h.normSq_far_le hx hv he hγ⟩] at no
  cases no

variable {bd : QMat (n + 1) → ℕ} {𝒪 : Common.RandomFunction (QMat (n + 1)) fun _ => QVec (n + 1)}
  (fits : (Common.SVP (n + 1) γ).Fits bd)
include fits

/-- One run fails to solve `SVP_γ` with probability at most `1/3`. -/
private theorem prob_query (hx : 2 / 3 ≤ (Common.SVP (n + 1) γ).wins (basis γ T B x) (𝒪 (basis γ T B x))) :
    ((ask (S := SvpRun n) (basis γ T B x)).prob (.one (𝒪.clip bd)) fun o =>
      ¬∃ y ∈ o, (Common.SVP (n + 1) γ).IsSolution (basis γ T B x) y) ≤ .ofReal (1 / 3) := by
  have wins : 2 / 3 ≤
      (𝒪.clip bd (basis γ T B x)).prob {o | ∃ y ∈ o, (Common.SVP (n + 1) γ).IsSolution (basis γ T B x) y} :=
    hx.trans_eq (fits.wins_clip (h.isBasis_basis x) (𝒪 _)).symm
  rw [(Law.ask rfl).prob]
  exact ENNReal.ofReal_le_ofReal ((PMF.pr_compl _ _).trans_le ((sub_le_sub_left wins 1).trans (by norm_num)))

/-- One of the seven runs solves `SVP_γ`, except with probability `3^(-7)`. -/
theorem prob_short (hx : 2 / 3 ≤ (Common.SVP (n + 1) γ).wins (basis γ T B x) (𝒪 (basis γ T B x))) :
    ((short γ T B x).prob (.one (𝒪.clip bd)) fun v =>
      ¬‖toSpace v‖ ≤ γ * Euclid.successiveMinimum (Common.latticeOf (basis γ T B x)) 1) ≤
      .ofReal ((1 / 3) ^ 7) := by
  classical
  rw [ENNReal.ofReal_pow (by norm_num)]
  refine le_trans (prob_mono (t := best ..) fun o _ long => ?_) (prob_best ?_ ?_ (h.prob_query fits hx))
  · rintro ⟨v, rfl, -, -, le⟩
    exact long le
  · rintro v - ⟨mem, ne, -⟩
    exact decide_eq_true ⟨ne, mem_spanZ.2 ((lat_eq_latL _).le mem)⟩
  · rintro v v' - - ⟨-, -, le⟩ found shorter
    obtain ⟨ne, mem⟩ := of_decide_eq_true found
    refine ⟨(lat_eq_latL _).ge (mem_spanZ.1 mem), ne, le_trans (le_of_sq_le_sq ?_ (norm_nonneg _)) le⟩
    rw [norm_vecR_sq, norm_vecR_sq]
    exact_mod_cast shorter

/-- A run of the test returns a vector with probability at least `f - 0.0005`. -/
theorem prob_test (h𝒪 : ∀ c, 2 / 3 ≤ (Common.SVP (n + 1) γ).wins (basis γ T B (rep γ T B c))
    (𝒪 (basis γ T B (rep γ T B c)))) {κ} (hκ : ∀ c, (decode γ T B c).Dist (.one (𝒪.clip bd)) (κ c)) :
    (test γ T B (numbers γ T B)).prob (Common.askLaws bd 𝒪.spec) (· = none) ≤
      .ofReal (decodingProbability (fam (cols B)) (lgR γ T B) √(s n γ T ^ 2 : ℚ) κ + 0.0005) := by
  have errors : tailFn 1 ^ n + (1 / 3) ^ 7 + 2⁻¹ ^ 16 < 0.0005 := by
    have small : tailFn 1 ^ n ≤ 0.18 ^ 16 := by logs [tailFn_nonneg zero_le_one, tailFn_one_lt, h.rank]
    linarith
  have tail := pr_gLaw_tail (l := lgR γ T B) h.indep h.gridOk.length_le
    (sqrt_pos.2 (Rat.cast_pos.2 h.gridOk.pos)) Step.inv_sqrt_two_pi_lt_one.le
  let succ (e : Coefficients (cols B).length) : ℝ := (κ (Ket.residueOf _ e)).real e
  have succ_mem (e) : succ e ∈ Set.Icc 0 1 := ⟨PMF.real_nonneg .., (PMF.pr_singleton ..).ge.trans (PMF.pr_le_one ..)⟩
  refine (Common.wp_coined Common.fair_ask _).trans_le (le_trans (h.gridOk.wp_gridDraw_le (p := 16) (by norm_num)
    (fun _ => prob_le_one) succ_mem (r := (1 / 3) ^ 7) (by positivity) tail fun e he => ?_) ?_)
  · have returns : (decode γ T B (Ket.residueOf _ e)).prob (.one (𝒪.clip bd)) (· = e) = .ofReal (succ e) :=
      ((hκ _).prob _).trans (congrArg _ (PMF.pr_singleton ..))
    rw [Set.mem_ofPred_eq, one_mul, h.sqrt_s_sq, mul_comm, not_le] at he
    have laws : (fun x => (·.map (Common.clip (bd x))) '' 𝒪.spec x) = Laws.one (S := SvpRun n) (𝒪.clip bd) :=
      funext fun _ => Set.image_singleton
    simp only [← returns]
    refine prob_inr.trans_le ?_
    rw [laws]
    refine le_trans (prob_mono (t := short γ T B _) fun v out no => or_iff_not_imp_right.2 fun good => ?_)
      (prob_or_le.trans (add_le_add_right (h.prob_short fits (h𝒪 _)) _))
    obtain ⟨ne, hv⟩ := h.sure_short v out
    obtain ⟨stops, eq⟩ := h.stops_of_tested_eq_none (cosetRep_red_sub e) ne hv he.le (not_not.1 good) no
    rw [decoded, ite_eq_left stops, eq, gridCoef_gptQ h.indep]
  · refine ENNReal.ofReal_le_ofReal ?_
    rw [← decodingProbability]
    linarith

end Ok

/-! ## Running times and numbers of calls -/

theorem fits (γ : ℚ) : (Common.SVP (n + 1) γ).Fits (bound γ) := by
  have le : γ ≤ 2 ^ leafCount γ := (le_abs_self γ).trans (rat_abs_lt_two_pow_leafCount γ).le
  exact Common.fits_SVP (mod_cast le)

/-- The answers are read up to the maximal size of a solution. -/
abbrev runAns (γ : ℚ) : AllowedAnswers (SvpRun n) := fun M o => ∀ y ∈ o, leafCount y ≤ bound γ M

theorem total_short {ans : AllowedAnswers (SvpRun n)} : (short γ T B x).total ans 1 ≤ (7 : ℕ) :=
  (wp_collect_le fun _ _ => total_ask_le _).trans_eq (by simp)

theorem total_test {ans : AllowedAnswers (SvpAsk n)} {g} : (test γ T B g).total ans (Sum.elim 0 1) ≤ (7 : ℕ) := by
  refine (total_bind_le (x := 0) ((wp_inl _).trans_le ?_) fun e _ => ?_).trans_eq (zero_add _)
  · exact (wp_mono_laws (fun _ => le_rfl) (fun _ => Nat.cast_zero.le) le_rfl).trans wp_zero.le
  · have runs :=
      total_short (γ := γ) (T := T) (B := B) (x := rep γ T B (Ket.residueOf _ e)) (ans := fun M => ans (.inr M))
    exact (wp_inr _).trans_le runs

private theorem exists_dist_decode {𝒪} (c) : ∃ μ, (decode γ T B c).Dist (.one 𝒪) μ := by
  have rounds : (short γ T B (rep γ T B c)).wp ((Laws.one 𝒪).fn 0) 1 0 ≤ (7 : ℕ) * (0 + 1) + 1 :=
    wp_collect_le fun _ _ => wp_ask_le ..
  exact exists_dist (ne_top_of_le_ne_top (by finiteness) rounds)

/-- The input and the parameters are at hand. -/
structure Given (Γ : Ctx) {n : Γ.ι → ℕ} (γ T : Γ.ι → ℚ) (B : ∀ i, QMat (n i)) : Prop where
  hγ : Poly Γ γ
  hT : Poly Γ T
  hB : Poly Γ B
  dual : Poly Γ fun i => dualL (cols (B i))
  s : Poly Γ fun i => s (n i) (γ i) (T i)
  χ : Poly Γ fun i => χ (n i) (γ i) (T i)
  lgR : PolyU Γ fun i => lgR (γ i) (T i) (B i)
  ok : ∀ i, Ok (γ i) (T i) (B i)

/-- The parameters are computed. -/
theorem given {Γ : Ctx} {n : Γ.ι → ℕ} {γ T : Γ.ι → ℚ} {B : ∀ i, QMat (n i)} (hγ : Poly Γ γ) (hT : Poly Γ T)
    (hB : Poly Γ B) (ok : ∀ i, Ok (γ i) (T i) (B i)) : Given Γ γ T B :=
  have hn := hB.enum_of_matrix.un
  have width : Poly Γ fun i => s (n i) (γ i) (T i) := by poly [Svp.s, root]
  have dual := poly_dualL hn (poly_cols_sq hB)
  have grid := poly_lgGrid dual hn.toPoly (s2 := fun i => s (n i) (γ i) (T i) ^ 2) (by poly)
  ⟨hγ, hT, hB, dual, width, by poly [Svp.χ, root], grid, ok⟩

namespace Given

variable {Γ : Ctx} {n : Γ.ι → ℕ} {γ T : Γ.ι → ℚ} {B : ∀ i, QMat (n i)} (h : Given Γ γ T B) {x : ∀ i, QVec (n i)}
  {c : ∀ i, Coset (P02.cols (B i)).length (Svp.lgR (γ i) (T i) (B i))}
include h

local_rules [le] Given

/-- The parameters are read from a variable. -/
theorem read : Given (Γ.ext _ fun i y => y = Svp.params (γ i) (T i) (B i)) (fun y => γ y.1) (fun y => T y.1)
    fun y => B y.1 :=
  have stored := Poly.var.congr fun y : (Γ.ext _ fun i y => y = Svp.params (γ i) (T i) (B i)).ι => y.2.2
  ⟨h.hγ.weaken, h.hT.weaken, h.hB.weaken, stored.fst, stored.snd.fst, stored.snd.snd.fst,
    .of_bd stored.snd.snd.snd h.lgR.bd.weaken, fun _ => h.ok _⟩

theorem hn : PolyU Γ n := h.hB.enum_of_matrix.un

theorem cols : Poly Γ fun i => cols (B i) := poly_cols_sq h.hB

theorem s_sq : Poly Γ fun i => Svp.s (n i) (γ i) (T i) ^ 2 := by poly [h.s]

/-- The dual basis and the number `s` are computed once, also for `χ` and `lg R`. -/
theorem params : Poly Γ fun i => params (γ i) (T i) (B i) :=
  h.dual.share fun dual => h.s.weaken.share fun width =>
    have rank := h.hn.weaken.weaken
    dual.weaken.mk (width.mk (.mk (by poly [Svp.χ, root])
      (poly_lgGrid dual.weaken (PolyU.toPoly rank) (by poly)).toPoly))

theorem rep (hc : Poly Γ c) : Poly Γ fun i => rep (γ i) (T i) (B i) (c i) :=
  poly_gptQ_of_dual h.dual h.hn h.cols h.lgR (by poly)

theorem basis (hx : Poly Γ x) : Poly Γ fun i => basis (γ i) (T i) (B i) (x i) := by
  poly [Svp.basis, poly_lamBasis h.hB (.const 1) h.χ hx]

theorem readable : Common.Readable Γ (fun i _ => QVec (n i + 1)) (fun i => bound (n := n i) (γ i)) fun _ _ => True :=
  ⟨by poly [bound], .pi (.fin h.hn.un_succ.weaken) .rat⟩

theorem short (hx : Poly Γ x) :
    Brisk Γ (fun i => runAns (γ i)) fun i => short (γ i) (T i) (B i) (x i) := by
  refine Feas.step_share (h.basis hx) fun kept => Feas.share (poly_spanZ h.hn.un_succ.weaken (poly_cols_sq kept))
    fun lattice => .bind (.best (.const _) ?_ ?_ (by poly)) (.step _ (by poly [h.χ]))
  · exact .ask (PolyT.congr kept.weaken fun _ => rfl)
      (Small.of_le (Common.polyU_solBd h.hγ.un_leafCount.weaken⁺ kept.weaken).bd fun _ _ => id).option
  · refine (Poly.and' (by poly) ?_).of_enc fun _ => @enc_prop _ (_)
    exact Poly.var.zmem lattice.weaken fun _ => fg_listSpan _

theorem decode (hc : Poly Γ c) :
    Brisk Γ (fun i => runAns (γ i)) fun i => decode (γ i) (T i) (B i) (c i) :=
  Feas.step_share (h.rep hc) fun kept => .bind ((h.le Ctx.Le.refl.ext).short kept)
    (.step _ (by poly [decoded, poly_stops, h.dual, h.cols, h.lgR, h.χ, kept]))

private theorem test {g : ∀ i, Klein.Ortho (P02.cols (B i)).length}
    (draw : Brisk Γ (fun _ => ⊤) fun i => Draw.kleinFrom 0 16 (g i)) :
    Brisk Γ (fun i => Common.askAns (bound (γ i))) fun i => test (γ i) (T i) (B i) (g i) := by
  refine .bind (Common.brisk_coined_ask draw) ?_
  refine .bind (.step _ ?_) (.bind (.inr ((h.le Ctx.Le.refl.ext.ext).short .var)) (.step _ ?_))
  · exact (h.le Ctx.Le.refl.ext).rep (by poly [Lwe.residueOf, h.cols, h.lgR])
  · poly [tested, poly_gptQ_of_dual, h.dual, h.hn, h.cols, h.lgR, h.χ]

theorem allTests : Brisk Γ (fun i => Common.askAns (bound (γ i))) fun i => allTests (γ i) (T i) (B i) :=
  brisk_gridNumbers h.hn h.cols h.s_sq (h.ok · |>.gridOk) h.lgR h.dual (.un_const 16) fun le draw =>
    .best (.const _) ((h.le le).test draw) (.const _) (.const _)

/-- The instances have polynomial size. -/
theorem exists_bound :
    ∃ K, PBd Γ K ∧ ∀ i c, leafCount (Svp.basis (γ i) (T i) (B i) (Svp.rep (γ i) (T i) (B i) c)) ≤ K i := by
  have h' := h.le (Δ := Γ.all fun i => Coset (P02.cols (B i)).length (Svp.lgR (γ i) (T i) (B i))) Ctx.Le.refl.ext
  obtain ⟨K, hK, le⟩ := (h'.basis (h'.rep .var)).2.of_ext
    ((Small.pi (P := fun _ _ => True) (.fin h.cols.un_length) (.zmod (by poly [h.lgR]))).mono fun _ _ _ _ => trivial)
  exact ⟨K, hK, fun i c => le i c trivial⟩

end Given

end Svp

end

/-! ## The algorithm with coherent calls to the solver -/

open QL.Common Alg
open Euclid (dual)

/-- The constant `C` of Proposition 16.1, in the norm bound and in the number of calls. -/
@[expose] def cSvp : ℕ := 10 ^ 4

/-- The numbers `n`, `j`, `γ` and a bound for the size of `(B, 2^t, γ)`. -/
abbrev SvpPar : Type := UnaryNumber × UnaryNumber × ℚ × ℕ

namespace SvpPar

variable (i : SvpPar)

/-- The rank `n`. -/
abbrev n : ℕ := i.1.n
/-- The number `j` of vectors. -/
abbrev j : ℕ := i.2.1.n
/-- The factor `γ`. -/
abbrev γ : ℚ := i.2.2.1
/-- The bound for the size of `(B, 2^t, γ)`. -/
abbrev bound : ℕ := i.2.2.2

/-- The inputs `(B, 2^t)` of Proposition 16.1. -/
structure Inst (x : RatMatrix i.n i.n × ℚ) : Prop where
  rank : 16 ≤ i.n
  factor : 1 ≤ i.γ
  isBasis : HasIndependentColumns x.1
  pos : 0 < x.2
  one_le_j : 1 ≤ i.j
  j_le : i.j ≤ i.n
  size_le : bitSize (x.1, x.2, i.γ) ≤ i.bound

theorem Inst.ok {i : SvpPar} {x} (h : i.Inst x) : Svp.Ok i.γ x.2 x.1 := ⟨h.rank, h.factor, h.pos, h.isBasis⟩

end SvpPar

/-- The task of Proposition 16.1. -/
@[expose] def SvpTask (i : SvpPar) :
    Search (RatMatrix i.n i.n × ℚ) fun _ => (Fin i.j → RatVector i.n) ⊕ RatVector i.n where
  IsInstance := i.Inst
  IsSolution x := Sum.elim
    (fun v => LinearIndependent ℚ v ∧ ∀ k, toSpace (v k) ∈ latticeOf x.1 ∧ ‖toSpace (v k)‖ ≤
      cSvp * i.n * i.γ * x.2)
    fun y => toSpace y ∈ dual (latticeOf x.1) ∧ y ≠ 0 ∧ ‖toSpace y‖ ≤ 1 / x.2

namespace Svp

open P02 Real

section
variable {n : ℕ} (γ T : ℚ) (B : QMat n) (a o j : ℕ)

theorem run_eq (M : QMat (n + 1)) : run γ a M = (runOn a readOut M).bind fun y => .pure (clip (bound γ M) y) := by
  rw [run, runCircuit_reading]

/-- The `N₀` runs of the test. -/
@[expose] noncomputable def tests : Alg holeSig (Option (QVec n)) :=
  (allTests γ T B).subst (Hole.query a o (bound γ))

/-- The algorithm of Proposition 16.1, after the computation of the parameters. -/
@[expose] noncomputable def transfer (v : BinaryTree) (qs : Alg holeSig (Coefficients (cols B).length)) :
    Alg holeSig (Option ((Fin j → QVec n) ⊕ QVec n)) :=
  (tests γ T B a o).bind fun r => if r.isSome then .pure (r.map .inr) else
    ((Alg.step [16, 1, 7] v).bind fun _ => collect (cols B) n (s n γ T ^ 2) j (54 * (j + 2)) qs).bind fun o =>
      .pure (o.map fun U => .inl fun i => U.getD i 0)

/-- The answers to the calls of the text. -/
@[expose] noncomputable def serve (qs : Alg holeSig (Coefficients (cols B).length)) :
    ∀ q : (SvpAsk n ⊞ onceSig (cols B).length).Query, Alg holeSig ((SvpAsk n ⊞ onceSig (cols B).length).Answer q)
  | .inl q => Hole.query a o (bound γ) q
  | .inr _ => qs

theorem subst_search (v : BinaryTree) (qs : Alg holeSig (Coefficients (cols B).length)) :
    (search γ T B j v).subst (serve γ B a o qs) = transfer γ T B a o j v qs := by
  refine congrArg₂ Alg.bind (subst_subst ..) (funext fun r => ?_)
  cases r
  exacts [congrArg (fun t => ((Alg.step _ v).bind fun _ => t).bind _) (subst_collect ..), rfl]

variable {γ T B a o j} {b w : ℕ} (h : Ok γ T B) {β : HBox a o} {qs : Alg holeSig (Coefficients (cols B).length)}
  {D : HBox ((cols B).length * lgR γ T B) ((cols B).length * w)} {μ : PMF (Coefficients (cols B).length)}
include h

theorem Ok.sure_tests : (tests γ T B a o).Sure (holeLaws β).ans fun r => ∀ y ∈ r,
    toSpace y ∈ Euclid.dual (Common.latticeOf B) ∧ y ≠ 0 ∧ ‖toSpace y‖ ≤ 1 / T := by
  rintro _ out y rfl
  obtain ⟨e, -, _, ⟨_, _, rfl⟩, v, hv, _, _, tested⟩ := (out_best (out_step_bind.1 (out_subst.1 out))).1
  exact h.mem_of_tested (cosetRep_red_sub e) (h.sure_short v (out_inr.1 hv)).2 tested.symm

/-- The vectors that Corollary 2.7 provides are an output of the first kind. -/
private theorem Ok.sol_inl {U : List (QVec n)} (indep : Indep U)
    (all : ∀ y ∈ U, toSpace y ∈ latL (cols B) ∧ ‖toSpace y‖ ≤ √(2 * n) / √(s n γ T ^ 2 : ℚ)) :
    (SvpTask (⟨n⟩, ⟨U.length⟩, γ, b)).IsSolution (B, T) (.inl fun i => U.getD i 0) := by
  have list : List.ofFn (fun i : Fin U.length => U.getD i 0) = U := by simp
  refine ⟨indep_ofFn.1 (list.symm ▸ indep), fun k => ?_⟩
  obtain ⟨mem, le⟩ := all (U.getD k 0) (by simp)
  refine ⟨(lat_eq_latL B).ge mem, ?_⟩
  calc ‖toSpace (U.getD k 0)‖ ≤ √(2 * n) / s n γ T := le.trans_eq (by rw [h.sqrt_s_sq])
    _ ≤ 4 * n * γ * T := h.short_le
    _ ≤ cSvp * n * γ * T := by
      gcongr
      norm_num [cSvp]

/-- The step «The analysis». -/
theorem Ok.prob_transfer {v : BinaryTree} (hj : j ≤ n)
    (hβ : ∀ c, 2 / 3 ≤ (SVP (n + 1) γ).wins (basis γ T B (rep γ T B c))
      (β.orc _ (fun _ => QVec (n + 1)) (basis γ T B (rep γ T B c))))
    (hD : ∀ c, (decode γ T B c).Dist (.one ((β.orc _ _).clip (bound γ))) ((boxDecoder D).law c))
    (hqs : qs.Dist (holeLaws β) μ)
    (near : (boxDecoder D).NearQ (fam (cols B)) n √(s n γ T ^ 2 : ℚ) (√2 / √(s n γ T ^ 2 : ℚ)) μ) :
    ((transfer γ T B a o j v qs).prob (holeLaws β) fun r => ¬∃ y ∈ r, (SvpTask (⟨n⟩, ⟨j⟩, γ, b)).IsSolution (B, T) y) ≤
      .ofReal (1 / 4) := by
  have found (y) (out : (tests γ T B a o).Out (holeLaws β).ans (some y)) :
      ((Alg.pure (some (.inr y))).prob (holeLaws β) fun r => ¬∃ y ∈ r, (SvpTask (⟨n⟩, ⟨j⟩, γ, b)).IsSolution (B, T) y) =
        0 :=
    prob_eq_zero (.pure (not_not.2 ⟨_, rfl, h.sure_tests _ out y rfl⟩))
  obtain hf | hf := le_or_gt (1 - (boxDecoder D).success (fam (cols B)) √(s n γ T ^ 2 : ℚ)) 0.003
  · have runs : 54 * (j + log (1 / (1 / 4))) ≤ (54 * (j + 2) : ℕ) := by
      push_cast
      linarith [log_le_of_le_two_pow (x := 1 / (1 / 4)) (k := 2) (by norm_num) (by norm_num)]
    have collected := h.gridOk.prob_collect hf hqs near (hj.trans_eq (length_cols B).symm) (by norm_num)
      (by norm_num) runs
    refine prob_bind_le_of_forall (t := tests γ T B a o) ?_
    rintro (_ | y) out
    · refine (prob_bind_pure _).le.trans (le_trans (prob_mono ?_) collected)
      rintro _ - no ⟨U, rfl, rfl, indep, all⟩
      exact no ⟨_, rfl, h.sol_inl indep all⟩
    · exact (found y out).trans_le zero_le
  · have one : (test γ T B (numbers γ T B)).prob (askLaws (bound γ) (β.orc _ _).spec) (· = none) ≤
        .ofReal (1 - 0.0025) := by
      refine (h.prob_test (fits γ) hβ hD).trans (ENNReal.ofReal_le_ofReal ?_)
      unfold Decoder.success at hf
      linarith
    have all : (tests γ T B a o).prob (holeLaws β) (· = none) ≤ .ofReal (1 / 4) := by
      refine ((Hole.plugs_ask β).prob_le _).trans (le_trans (prob_mono ?_) ((prob_best (P := ⊤) (by simp) (by simp)
        (le_trans (prob_mono ?_) one)).trans ?_))
      · rintro _ - rfl
        simp
      · rintro (_ | _) - <;> simp
      exact (ofReal_one_sub_pow_le (m := 2) (by norm_num) (by norm_num [nZero])).trans_eq (by norm_num)
    refine (prob_bind_le (r' := 0) all ?_).trans_eq (add_zero _)
    rintro (_ | y) out ne
    · exact (ne rfl).elim
    · exact (found y out).le

end

variable {Γ : Ctx} {n a o j : Γ.ι → ℕ} {γ T : Γ.ι → ℚ} {B : ∀ i, QMat (n i)} (h : Given Γ γ T B)
include h

/-- The decoder that Lemma 2.4 constructs from the decoding algorithm; «we regard the qubits of these output bits as
the output register». -/
theorem Given.exists_decoder [HMode] [Phase] [Among] (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) :
    ∃ (w : Γ.ι → ℕ)
      (U : ∀ i, HUnit ((P02.cols (B i)).length * Svp.lgR (γ i) (T i) (B i)) ((P02.cols (B i)).length * w i)),
      PolyU Γ w ∧ Poly Γ U ∧ (PBd Γ fun i => (U i).cost) ∧ ∀ i, (U i).WF (a i) (o i) ∧ (U i).Chain 7 ∧
        Builds (a i) (o i) (decoder (γ i) (T i) (B i) (enc ((U i).template, UnaryNumber.mk (w i)))) (U i).expand ∧
        ∀ wf (β : HBox (a i) (o i)) c, (Svp.decode (γ i) (T i) (B i) c).Dist (.one ((β.orc _ _).clip (bound (γ i))))
          ((boxDecoder ((U i).expand.box wf β)).law c) := by
  let Δ := Γ.all fun i => Coset (P02.cols (B i)).length (Svp.lgR (γ i) (T i) (B i))
  have h' := h.le (Δ := Δ) Ctx.Le.refl.ext
  have decode := h'.decode .var
  have sure (x : Δ.ι) (M : QMat (n x.1 + 1)) : (run (γ x.1) (a x.1) M).Sure (runsAns (o x.1)) (runAns (γ x.1) M) := by
    rintro _ ⟨_, -, rfl⟩ y hy
    simpa using (Option.filter_eq_some_iff.1 hy).2
  have runs : Brisk (Δ.all fun x => QMat (n x.1 + 1)) (fun y => runsAns (o y.1.1)) fun y =>
      run (γ y.1.1) (a y.1.1) y.2.1 :=
    .congr (.bind (brisk_runOn ha.weaken.weaken ho.weaken.weaken .var (poly_readOut h'.readable.dec.weaken .var))
      (.pure (poly_clip h'.readable.bound.weaken .var))) fun _ => (run_eq ..).symm
  obtain ⟨w, U, hw, hU, cost, spec⟩ := exists_chain_unit hΓ h.cols.un_length h.lgR ha ho (.un_const 7)
    (decode.subst (runs.le (Ctx.Le.refl.ext.cut .var fun _ => trivial)) (fun x M _ => sure x M) fun _ _ => trivial)
    fun x => (total_subst_le (p := 1) (fun M _ => sure x M) fun M _ =>
      run_eq .. ▸ (total_runOn _ M).trans_eq Nat.cast_one.symm).trans total_short
  refine ⟨w, U, hw, hU, cost, fun i => ?_⟩
  obtain ⟨wf, chain, simulates, law⟩ := spec i
  refine ⟨wf, chain, (simulates.builds_written wf chain).among, fun _ β c => ?_⟩
  obtain ⟨μ, hμ⟩ := exists_dist_decode (𝒪 := (β.orc _ _).clip (bound (γ i))) c
  rw [law_boxDecoder, (HUnit.emb_expand_pad wf β).law, ← law_boxDecoder]
  exact hμ.congr (law wf β c μ (hμ.subst fun (M : QMat (n i + 1)) _ =>
    run_eq .. ▸ (dist_runOn_orc (O := fun _ => QVec (n i + 1)) β M).map (clip (bound (γ i) M)))).symm

/-- The step «The number of steps». -/
theorem Given.hfast_transfer [HMode] [Phase] {v : Γ.ι → BinaryTree}
    {qs : ∀ i, Alg holeSig (Coefficients (P02.cols (B i)).length)} (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j)
    (j1 : ∀ i, 1 ≤ j i)
    (collected : HFast Γ a o (fun _ => 1) (fun i => 54 * (j i + 2) * 14) fun i => (Alg.step [16, 1, 7] (v i)).bind
      fun _ => collect (P02.cols (B i)) (n i) (Svp.s (n i) (γ i) (T i) ^ 2) (j i) (54 * (j i + 2)) (qs i)) :
    HFast Γ a o (fun _ => 1) (fun i => cSvp * j i) fun i =>
      transfer (γ i) (T i) (B i) (a i) (o i) (j i) (v i) (qs i) := by
  have tests : HFast Γ a o (fun _ => 1) (fun _ => nZero * 7) fun i => tests (γ i) (T i) (B i) (a i) (o i) :=
    (Fast.of_brisk h.allTests h.readable).hole ha ho fun _ =>
      (wp_collect_le fun _ _ => total_test).trans_eq (by simp)
  have vectors := collected.map
    (f := fun i o => o.map fun U => (.inl fun k => U.getD k 0 : (Fin (j i) → _) ⊕ QVec (n i))) (by poly)
  refine (tests.bind (N' := fun _ => 1) (c' := fun i => 54 * (j i + 2) * 14)
    (.ite (by poly) ?_ (vectors.le Ctx.Le.refl.ext.sub))).mono (.const 2) (by simp) fun i => ?_
  · exact (HFast.pure (by poly)).mono (.const 0) (by simp) (by simp)
  · have one := j1 i
    simp only [nZero, cSvp]
    omega

omit h in
/-- The printed algorithm after its first line. -/
private def afterParams [P02.Turns] {n : ℕ} (γ T : ℚ) (B : QMat n) (j : ℕ) :
    Printed (Option ((Fin j → QVec n) ⊕ QVec n)) :=
  fun _ _ 𝓢 s' => ∃ (𝓓 : Template) (w : ℕ), 𝓓.calls = 7 ∧ let v := enc (𝓓, UnaryNumber.mk w)
  Printed.calling (search γ T B j v) (Sum.rec (fun q => .asking (bound γ) (.ask q)) fun _ =>
    (qsampleP (P02.cols B) n (Svp.lgR γ T B) (s n γ T ^ 2) (2 / s n γ T ^ 2)).after (decoder γ T B v)) 𝓢 s'

/-- The decoder is written once; all runs of QSample read it from its record. -/
private theorem Given.does_afterParams [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] (hΓ : (QCtx.of Γ).Ok)
    (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j) (j1 : ∀ i, 1 ≤ j i) (j_le : ∀ i, j i ≤ n i)
    (b : Γ.ι → ℕ) : HDoes Γ a o (fun _ => 1) (fun i => cSvp * j i) (fun i _ => afterParams (γ i) (T i) (B i) (j i))
      fun i β μ => (∀ c, 2 / 3 ≤ (SVP (n i + 1) (γ i)).wins (Svp.basis (γ i) (T i) (B i) (Svp.rep (γ i) (T i) (B i) c))
          (β.orc _ (fun _ => QVec (n i + 1)) (Svp.basis (γ i) (T i) (B i) (Svp.rep (γ i) (T i) (B i) c)))) →
        μ.prob {r | ¬∃ y ∈ r, (SvpTask (⟨n i⟩, ⟨j i⟩, γ i, b i)).IsSolution (B i, T i) y} ≤ 0.49 := by
  obtain ⟨w, U, hw, hU, cost, unit⟩ := h.exists_decoder hΓ ha ho
  choose wf chain builds decodes using unit
  have calls (i) : (U i).calls = 7 := congrArg List.length (chain i).flags
  let v i := enc ((U i).template, UnaryNumber.mk (w i))
  let Δ := Γ.ext (fun _ => BinaryTree) fun i x => x = v i
  have h' := h.le (Δ := Δ) Ctx.Le.refl.ext
  have written : Poly Δ fun x => ((U x.1).template, UnaryNumber.mk (w x.1)) := Poly.var.of_enc fun x => x.2.2
  have decoder := poly_unit_of_template written.fst (h'.cols.un_length.un_mul h'.lgR)
    (h'.cols.un_length.un_mul written.snd) fun x => (chain x.1).plain (wf x.1)
  have steps : PBd Δ fun x => (U x.1).expand.cost :=
    ((PBd.const 3).mul cost.weaken).of_le fun _ => HUnit.cost_expand_le
  obtain ⟨q, hq, samples, law⟩ := exists_gridSample h'.cols h'.hn h'.s_sq (h'.ok · |>.gridOk) h'.lgR
    (hΓ.extPar ..) written.snd
  have runs := hfast_collect (N := fun x : Δ.ι => 54 * (j x.1 + 2)) h'.hn h'.cols h'.hn.toPoly h'.s_sq hj.toPoly.weaken
    (by poly) hq
  have filled := (runs.fill decoder steps (fun x => (wf x.1).expand) runs.wires_le_cost).mono (N' := fun _ => 1)
    (.const 1) (by simp) fun x =>
      (Nat.mul_le_mul_left _ (HUnit.calls_expand.trans (calls x.1)).le).trans_eq (mul_assoc ..)
  have stored := hfast_stored (line := [16, 1, 7]) (c := fun i => 54 * (j i + 2) * 14)
    (γ := fun i => Option (List (QVec (n i)))) (hU.hunit_template.mk hw).enc filled
  refine .of_dist (h.hfast_transfer (qs := fun i => (q ⟨i, _, rfl⟩).subst (Hole.fill (U i).expand)) ha ho hj j1
      (stored.congr fun _ => congrArg (fun t => Alg.bind _ fun _ => t) (subst_collect ..)))
    (fun i => .mono (P := .calling _ _) ?_ fun _ _ printed => ⟨_, w i, HUnit.calls_template.trans (calls i), printed⟩)
    fun i β _ env run hβ => run.below.pr_le (by norm_num) ?_
  · refine subst_search .. ▸ .calling (ans := ⊤) (fun _ _ _ => trivial) ?_
    rintro (q | _) -
    exacts [.asking _ (.ask q), (samples ⟨i, _, rfl⟩).after (wf i).expand (builds i)]
  obtain ⟨μ, hμ, near⟩ := law ⟨i, _, rfl⟩ ((U i).expand.box (wf i).expand β) env
  exact ((h.ok i).prob_transfer (j_le i) hβ (decodes i _ β) (hμ.hole_fill (hq.wf ⟨i, _, rfl⟩)) near).trans
    (ENNReal.ofReal_le_ofReal (by norm_num))

/-- Proposition 16.1 in any context. -/
theorem Given.does_printed [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] (hΓ : (QCtx.of Γ).Ok)
    (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j) (j1 : ∀ i, 1 ≤ j i) (j_le : ∀ i, j i ≤ n i) (b : Γ.ι → ℕ) :
    HDoes Γ a o (fun _ => 1) (fun i => cSvp * j i) (fun i _ => printed (γ i) (T i) (B i) (j i)) fun i β μ =>
      (∀ c, 2 / 3 ≤ (SVP (n i + 1) (γ i)).wins (Svp.basis (γ i) (T i) (B i) (Svp.rep (γ i) (T i) (B i) c))
        (β.orc _ (fun _ => QVec (n i + 1)) (Svp.basis (γ i) (T i) (B i) (Svp.rep (γ i) (T i) (B i) c)))) →
      μ.prob {r | ¬∃ y ∈ r, (SvpTask (⟨n i⟩, ⟨j i⟩, γ i, b i)).IsSolution (B i, T i) y} ≤ 0.49 := by
  refine .recorded [16, 1, 1] h.params (P := fun i _ => afterParams (γ i) (T i) (B i) (j i))
    (h.read.does_afterParams (hΓ.extPar ..) ha.weaken ho.weaken hj.weaken (j1 ·.1) (j_le ·.1) (b ·.1)) ?_
  rintro i 𝓑 t ⟨_, V, ⟨𝓓, w, seven, rest⟩, serves⟩
  obtain ⟨_, V', whole, serves'⟩ := FollowsAt.within (P := .calling _ _) (f := fun t => (Alg.step [16, 1, 1]
    (Svp.params (γ i) (T i) (B i))).bind fun _ => t) ⟨_, V, rest, serves⟩ fun serves =>
      .bind (.step ..) fun _ _ => serves
  exact ⟨_, V', ⟨𝓓, w, seven, whole⟩, serves'⟩

end Svp

/-- The size of the instances of `SVP` is at most the `e`-th power of the size of `(B, 2^t, γ)`. -/
@[expose] def SvpSizes (e : ℕ) : Prop :=
  ∀ (i : SvpPar) x, i.Inst x → ∀ c, bitSize (Svp.basis i.γ x.2 x.1 (Svp.rep i.γ x.2 x.1 c)) ≤ i.bound ^ e

theorem exists_svpSizes : ∃ᵈ e : ℕ, SvpSizes e := by
  let ι := (i : SvpPar) × {x // i.Inst x}
  let input (z : ι) := (z.2.1.1, z.2.1.2, z.1.γ)
  have given : Poly (.given input) input := .given
  obtain ⟨K, hK, le⟩ := (Svp.given given.snd.snd given.snd.fst given.fst fun z => z.2.2.ok).exists_bound
  have two (z : ι) : 2 ≤ leafCount (input z) := Nat.add_le_add (BinaryTree.size_pos _) (BinaryTree.size_pos _)
  obtain ⟨e, he⟩ := ((PBd.const 2).mul hK).exists_le_pow two
  refine ⟨e, fun i x hx c => ?_⟩
  calc _ ≤ 2 * leafCount (Svp.basis i.γ x.2 x.1 (Svp.rep i.γ x.2 x.1 c)) := (Nat.le_succ _).trans (length_bitsOf _).le
    _ ≤ 2 * K ⟨i, x, hx⟩ := Nat.mul_le_mul_left 2 (le ⟨i, x, hx⟩ c)
    _ ≤ leafCount (x.1, x.2, i.γ) ^ e := he ⟨i, x, hx⟩
    _ ≤ i.bound ^ e := Nat.pow_le_pow_left ((leafCount_le_length_bitsOf _).trans hx.size_le) e

/-- P03 Proposition 16.1, for boxes. -/
theorem toAlg_fromSvp {e : ℕ} (he : SvpSizes e) [HMode] [Phase] [Among] [P02.Turns] [P02.Turns.Built] :
    ToAlg (fun (w : Par SvpPar) β => Solver (SVP (w.1.n + 1) w.1.γ) (w.1.bound ^ e) β)
      (fun i => (SvpTask i).IsInstance) (fun i => Wins (SvpTask i) fun _ => 1 / 2) (fun i => cSvp * i.j)
      fun i x => Svp.printed i.γ x.2 x.1 i.j := by
  let Γ := RedCtx fun i => (SvpTask i).IsInstance
  let input (z : Γ.ι) := (z.1, z.2.1)
  have given : Poly (.given input) input := .given
  obtain ⟨par, a, o⟩ : Poly _ _ ∧ PolyU _ _ ∧ PolyU _ _ := ⟨given.fst.fst, given.fst.snd.fst, given.fst.snd.snd⟩
  have input_given := Svp.given par.snd.snd.fst given.snd.snd given.snd.fst fun z => z.2.2.ok
  have does := input_given.does_printed (.of given.un_leafCount .sz) a o par.snd.fst (·.2.2.one_le_j) (·.2.2.j_le)
    (·.1.1.bound)
  have known : Γ.Le (ParCtx SvpPar) (·.1) := Ctx.Le.refl.ext
  have computed : Poly Γ input := (known.param.mk (known.ins.mk known.outs)).mk .var
  exact .of_does ((Poly.un_const cSvp).un_mul Poly.self.snd.fst)
    ((does.le (Δ := Γ) (φ := id) (.of_sz computed.1 computed.2)).tolerant.imp fun z _ _ wins hβ hx =>
      wins fun c => hβ.2 _ (hx.ok.isBasis_basis _) (he z.1.1 _ hx c))

end QL.P03
