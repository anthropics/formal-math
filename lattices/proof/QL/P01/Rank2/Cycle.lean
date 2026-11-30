/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.RankTwo.Cycle
public import QL.P01.Rank2.Step
import QL.P01.Boot.Main
import QL.P01.ApproxInfima
import QL.Close.Vegas.Exists
import QL.P01.Boot.Params
import QL.P01.Weyl.Dim
import QL.P01.RankTwo.Base
import QL.P01.Exact.Certificates
import QL.P01.Boot.Slack
public import QL.P01.Rank2.Basic
import QL.P01.Rank2.Forms
import QL.P01.RankTwoOracle.Basic

/-! # The bootstrap argument for `N = 1`, `δ = 2` (Example 18.6) -/

public section

namespace QL.Rank2

open Shape Real Alg Finset Approx Boot Part3 Kit
open scoped ENNReal

/-! ### Shapes and numbers -/

/-- The shapes with a_δ = 0 are the `l ω_1`. -/
theorem isReduced_iff {ν : Shape 2} : ν.IsReduced ↔ ∃ l, ν = row l := by
  refine ⟨fun h => ⟨ν.mult 1, ?_⟩, fun ⟨l, e⟩ => e ▸ (isReduced_ω one_lt_two).smul l⟩
  have := ν.sum_mult_smul_ω
  rw [show Icc 1 2 = {1, 2} from rfl, sum_pair (by decide), h] at this
  simpa using this.symm

/-- `f(l ω_1) = l`. -/
theorem f_row (l : ℕ) : (row l).f = l := by simp [f_ω one_le_two, tg]

theorem mult_nu (m a : ℕ) : (nu m a).mult 2 = a := by simp [nu_eq, mult_ω]

theorem reduced_nu (m a : ℕ) : (nu m a).reduced = row (2 * (m - a)) := by
  ext i
  rw [reduced_apply, mult_nu, nu_eq]
  fin_cases i <;> simp

/-- `c(l) = O(1 + log l)`. -/
theorem exists_cErr_le : ∃ C : ℝ, ∀ l : ℕ, 1 ≤ l → cErr Const.Cc 1 2 l ≤ C * (1 + log l) := by
  refine ⟨4 * theta0 1 + Const.Cc * 4, fun l _ => ?_⟩
  have nonneg : 0 ≤ theta0 1 * log l := mul_nonneg (zero_le_two.trans (two_le_theta0 le_rfl)) (log_natCast_nonneg l)
  simp only [cErr, Nat.cast_ofNat]
  linarith

section Numbers

variable {η : ℝ} (P : Setting Const.boot 1 2 η) {A : ℝ}

theorem D_eq : P.D = 16 * P.M := by simp [Setting.D, tau]

theorem Astar_eq : P.Astar = η / 4 := by simp [Setting.Astar, tau]

/-- The exponent `m_c` of (16.3). -/
theorem mc_spec : 1 ≤ P.mc ∧ P.mc ≤ P.D ∧ P.c P.mc ≤ η * P.mc / 8 := by
  obtain ⟨c_le, le_mc⟩ := P.mc_bound Const.boot_good
  have := (P.large Const.boot_good).mc_le
  have := P.M_le_D
  exact ⟨le_trans (by norm_num) le_mc, by omega, c_le⟩

theorem c_eq (l : ℕ) : P.c l = errorTerm l := rfl

theorem B_eq {p : ℕ → ℝ} (hp : p 1 = 0) (A : ℝ) (i : ℕ) : P.B p A 1 i = B P.M A i := by
  simp [Setting.B, Setting.A', B, c_eq, tau, tg, hp]; ring

variable {P} (hA : η / 4 ≤ A)
include hA

private theorem nonneg (P : Setting Const.boot 1 2 η) : 0 ≤ A := by linarith [P.η_pos]

theorem B_nonneg (i : ℕ) : 0 ≤ B P.M A i := by
  have := nonneg hA P
  have := P.c_nonneg Const.boot_good P.M
  rw [B, ← c_eq P]
  positivity

/-- For `i ≤ M` the bounds of the given family are at most `B(i)`. -/
theorem le_B {i : ℕ} (hi : i ≤ P.M) : A * i + errorTerm i ≤ B P.M A i := by
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hi) (nonneg hA P)
  have : errorTerm i ≤ errorTerm P.M := P.c_mono Const.boot_good hi
  unfold B
  linarith

omit hA in
/-- `B(m - a) = B(m) - A a / 2`. -/
theorem B_sub {m a : ℕ} (h : a ≤ m) : B P.M A (m - a) = B P.M A m - A * a / 2 := by
  unfold B
  rw [Nat.cast_sub h]
  ring

/-- The left-hand side of (18.2), with `s_a^(1/2) = exp(Ω_a / 2)`, is at most `exp(B(m) - c_Q - 2)`, by Lemma 16.7. -/
theorem sum_le_exp [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {j : ℕ} (hM : P.M < 2 * j) (hD : 2 * j ≤ P.D)
    {Ω : ℕ → ℝ} (hΩ : ∀ a, 2 ≤ a → a ≤ 2 * j → Even a → Ω a / 2 ≤ B P.M A (2 * j) - A * a / 2 + cphi 1 / 2) :
    hypSum j (fun a => exp (Ω a / 2)) ≤ exp (B P.M A (2 * j) - P.cQ - 2) := by
  have le_M : 16 ≤ P.M := P.two_pow_le_M Const.boot_good
  have hε := Square.isEps_epsNear (δ := 2) (g := 1) (m := 2 * j) le_rfl (by omega)
  have weight_pos (α) := hε.wOf_pos (j := j) (α := α) (by omega)
  obtain ⟨renewal, -⟩ := Setting.renewal Const.boot_good (Astar_eq P ▸ hA) one_pos one_lt_two hM hD weight_pos
    (hε.weightBound one_pos one_lt_two (le_M.trans hM.le))
  rw [hypSum_eq (by omega), show B P.M A (2 * j) - P.cQ - 2 = -P.cQ - 2 + B P.M A (2 * j) by ring, exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right renewal (exp_pos _).le)
  rw [sum_Pset, sum_Pset, sum_mul]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨range, even⟩ := mem_filter.1 ha
  obtain ⟨two_le, le⟩ := mem_Icc.1 range
  have pos := weight_pos (row a) (mem_Pset.2 ⟨(part le).mem, row_ne_zero (by omega), by rwa [size_row]⟩)
  have decay : -(A * a / 2) ≤ -(A * a / 4) := by linarith [mul_nonneg (nonneg hA P) (Nat.cast_nonneg (α := ℝ) a)]
  rw [mul_assoc, ← exp_add, size_row, cols_row]
  gcongr
  linarith [hΩ a two_le le even, P.c_nonneg Const.boot_good a]

/-- Second stage, `l > D / 2`: the normalization of `𝒢(l)`, or of the product of `𝒢(l - 1)` and `𝒢(1)`, has a bound with
logarithm at most `A l / 2 + A M ≤ Ā l`, as `l ≥ 8 M` and, by Lemma 16.4, `A M / 4 ≥ 2 c(M) + 3`. -/
theorem top_le {l : ℕ} (hl : P.D < 2 * l) : 8 * P.M ≤ l ∧ B P.M A l + 3 ≤ A * l / 2 + A * P.M ∧
    B P.M A (l - 1) + (A + P.c 1) + 3 ≤ A * l / 2 + A * P.M ∧ A * l / 2 + A * P.M ≤ 3 / 4 * A * l := by
  have h8 : 8 * P.M ≤ l := by rw [D_eq] at hl; omega
  obtain ⟨two_c_le, three_le⟩ := Setting.two_c_le Const.boot_good (Astar_eq P ▸ hA)
  have c_le := P.c_mono Const.boot_good (show 1 ≤ P.M from P.M_pos)
  have M_le := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ P.M from mod_cast P.two_le_M Const.boot_good) (nonneg hA P)
  have l_le := mul_le_mul_of_nonneg_left (show (8 * P.M : ℝ) ≤ l from mod_cast h8) (nonneg hA P)
  rw [B_sub (by have := P.M_pos; omega)]
  simp only [B, ← c_eq P, Nat.cast_one]
  refine ⟨h8, ?_, ?_, ?_⟩ <;> linarith [P.c_nonneg Const.boot_good P.M]

omit hA in
/-- Second stage, `l ≤ D / 2`, `2 (l - a) > l`: the bound of the product with the new form on `L_(2(l-a))`,
without the term `c_φ`. -/
theorem new_le (P : Setting Const.boot 1 2 η) {l a : ℕ} (ha : a ≤ l) :
    3 / 4 * A * (2 * (l - a) : ℕ) + errorTerm (2 * (l - a)) ≤ 2 * (3 / 4 * A) * (l - a) + errorTerm (2 * l) := by
  have mono : errorTerm (2 * (l - a)) ≤ errorTerm (2 * l) := P.c_mono Const.boot_good (by omega)
  rw [Nat.cast_mul, Nat.cast_sub ha]
  push_cast
  linarith

/-- Second stage, `l ≤ D / 2`, `n = 2 (l - a) ≤ l`: the bound of the product with the given form on `L_n`, without
the term `c_φ`. -/
theorem given_le (P : Setting Const.boot 1 2 η) {l n : ℕ} (le : n ≤ l) : A * n + errorTerm n ≤ A * l + errorTerm l := by
  have A_nonneg := nonneg hA P
  have mono : errorTerm n ≤ errorTerm l := P.c_mono Const.boot_good le
  gcongr

/-- Second stage, `l ≤ D / 2`: both bounds, without `c_φ`, are at most `2 Ā l + c(2 l)`. -/
theorem both_le (P : Setting Const.boot 1 2 η) (l a : ℕ) :
    2 * (3 / 4 * A) * (l - a) + errorTerm (2 * l) ≤ 2 * (3 / 4 * A) * l + errorTerm (2 * l) ∧
      A * l + errorTerm l ≤ 2 * (3 / 4 * A) * l + errorTerm (2 * l) := by
  have mono : errorTerm l ≤ errorTerm (2 * l) := P.c_mono Const.boot_good (by omega)
  constructor
  · linarith [mul_nonneg (nonneg hA P) (Nat.cast_nonneg (α := ℝ) a)]
  · linarith [mul_nonneg (nonneg hA P) (Nat.cast_nonneg (α := ℝ) l)]

end Numbers

/-! ### Forms -/

variable {U : LatData (EN 0) (Fin 2)} {ν : Shape 2} {c : MForm (EN 0) (SST ν)} {Ω Ω' : ℝ}
  {l l' : List (Σ μ : Shape 2, MForm (EN 0) (SST μ))}

theorem HasBound.mono (h : HasBound U c Ω) (le : Ω ≤ Ω') : HasBound U c Ω' := ⟨h.maj, h.le.trans le⟩

variable (U) in
/-- Majorized forms whose bounds have logarithms that add up to at most `Ω`. -/
private def BoundsSum (l : List (Σ μ : Shape 2, MForm (EN 0) (SST μ))) (Ω : ℝ) : Prop :=
  (∀ x ∈ l, (U.weylN x.1).IsMajorized x.2) ∧ (l.map (·.2.logBound)).sum ≤ Ω

private theorem BoundsSum.append (h : BoundsSum U l Ω) (h' : BoundsSum U l' Ω') : BoundsSum U (l ++ l') (Ω + Ω') :=
  ⟨List.forall_mem_append.2 ⟨h.1, h'.1⟩, by simpa using add_le_add h.2 h'.2⟩

/-- First stage: a line of positive degree is a term of the canonical filtration, by Lemma 10.11 for `u = p_U`. -/
theorem isTerm_of_deg_pos (hU : U.lat.deg = 0) {W : U.lat.Saturated} (hW : moduleRank W.1 = 1)
    (h : 0 < U.lat.metric.degree W.1) :
    U.lat.IsTerm W := by
  have at_two : U.lat.degree.polygon 2 = 0 :=
    (congrArg _ (rk_lat U).symm).trans (U.lat.degree.polygon_top.trans hU)
  have rank : U.lat.degree.rk W = 1 := hW
  refine (U.lat.degree.isTerm_of_concave (rank ▸ one_pos)
    (by rw [rank, HermitianLattice.degree_rk_top, rk_lat]; exact one_lt_two) U.lat.degree.concave_polygon
    (fun _ => U.lat.degree.dmax_le_polygon) ?_).1
  rw [rank, U.lat.degree.polygon_zero, at_two, HermitianLattice.degree_deg]
  linarith

/-- The certificate: weak duality (Example 18.1) on `L_(m_c)` gives `deg W ≤ 3 η / 16` for every line `W`. -/
theorem deg_le_of_majorized [Apps] {η : ℝ} {mc : ℕ} (h0 : 1 ≤ mc) (hmc : errorTerm mc ≤ η * mc / 8)
    {c : MForm (EN 0) (SST (row mc))} (hc : HasBound U c (η / 4 * mc + errorTerm mc)) {W : U.lat.Saturated}
    (hW : moduleRank W.1 = 1) : U.lat.metric.degree W.1 ≤ 3 / 16 * η := by
  have v := onePlace
  obtain ⟨w, hw, rfl⟩ := exists_isPrimitive W hW
  obtain ⟨-, -, -, weak⟩ := (((majorizedForms U mc h0).2 c v hc.maj).duality w hw)
  refine le_of_mul_le_mul_left (a := (2 * mc : ℝ)) ?_ (by positivity)
  calc 2 * mc * U.lat.metric.degree (U.lat.line w).1 ≤ c.logBound := hw.line_eq ▸ weak
    _ ≤ η / 4 * mc + η * mc / 8 := hc.le.trans (by gcongr)
    _ = 2 * mc * (3 / 16 * η) := by ring

variable [Apps] [Pow2Rule] [Pow2Rule.Sound]
  {η : ℚ} {h : ParOk (2 ^ 0, 2, η)} {A : ℚ} {O C G C' : (kitOf U η).Tab (setting h).D}

/-- A factor of shape `0` is omitted. -/
private theorem BoundsSum.factor (h0 : 0 ≤ Ω) (hν : ν ≠ 0 → HasBound U (C.get ν) Ω) : BoundsSum U (C.factor ν) Ω := by
  unfold Tab.factor
  split_ifs with e
  exacts [⟨nofun, h0⟩, ⟨List.forall_mem_singleton.2 (hν e).maj, (add_zero _).trans_le (hν e).le⟩]

omit [Pow2Rule.Sound] in
private theorem BoundsSum.prod (e : Kit.shape (R := kitOf U η) l = ν) (hl : BoundsSum U l Ω) :
    HasBound U ((kitOf U η).product ν l) Ω :=
  have ⟨maj, bound⟩ := (product_spec U e).2 hl.1
  ⟨maj, bound.trans_le hl.2⟩

omit [Pow2Rule.Sound] in
private theorem isProduct (e : Kit.shape (R := kitOf U η) l = ν) : IsProduct l ((kitOf U η).product ν l) :=
  ((Plain.prod (R := kitOf U η) (J := Unit) fun _ => e).out ..).2 rfl

omit [Pow2Rule.Sound] in
private theorem BoundsSum.isProduct (e : Kit.shape (R := kitOf U η) l = ν) (hl : BoundsSum U l Ω) (hc : IsProduct l c) :
    HasBound U c Ω :=
  congrFun (((Plain.prod (R := kitOf U η) (J := Unit) fun _ => e).out ..).1 hc) () ▸ hl.prod e

private theorem factors_nu (l a : ℕ) :
    O.factors C (nu l a) = C.factor (row (2 * (l - a))) ++ O.factor (a • ω 2 2) := by
  rw [Tab.factors, mult_nu, reduced_nu]
  split_ifs with zero
  · obtain rfl : a = 0 := (mult_nu l a).symm.trans zero
    rw [nu_zero, zero_smul, show O.factor 0 = [] from ite_eq_left rfl, List.append_nil, Nat.sub_zero]
  · rfl

/-- The form on `Σ_a` that the first stage hands to the improvement procedure is the product of two copies of `𝒢(m - a)`
and the form on `(∧² U)^(⊗ a)`. -/
private theorem piece_row (m a : ℕ) :
    O.piece C G 1 m (row a) = G.factor (row (m - a)) ++ G.factor (row (m - a)) ++ O.factor (a • ω 2 2) := by
  have top : a • ω 2 2 = nu a a := by simp [nu_eq]
  have none : O.factors C 0 = [] := by simp [Tab.factors, Tab.factor, Shape.IsReduced]
  have unit : C.factor (row (2 * 0)) = [] := ite_eq_left (zero_smul ..)
  rw [Tab.piece, lamMinus_row, lamPlus_row, cols_row, top, factors_nu, Nat.sub_self]
  rw [none, unit, List.append_nil, List.nil_append, ← top]

private theorem get_set_row {i l : ℕ} (ne : i ≠ l) (c : (kitOf U η).Form (row i)) :
    (G.set (row i) c).get (row l) = G.get (row l) :=
  G.get_set_ne c fun e => ne (by simpa only [cols_row] using congrArg cols e)

private theorem factor_set_row {i l : ℕ} (ne : i ≠ l) (c : (kitOf U η).Form (row i)) :
    (G.set (row i) c).factor (row l) = G.factor (row l) := by
  rw [Tab.factor, Tab.factor, get_set_row ne]

private theorem get_set_row_self {l : ℕ} (h1 : 1 ≤ l) (hD : l ≤ (setting h).D) (c : (kitOf U η).Form (row l)) :
    (G.set (row l) c).get (row l) = c := G.get_set_self c (row_ne_zero h1) ((cols_row l).trans_le hD)

private theorem p_eq (hU : U.lat.deg = 0) {g : ℕ} (hg : g ≤ 2) : (modelOf U h).p (ends U) g = 0 := by
  have := polygonOf_start U hg
  rwa [show U.lat.slopeOfLattice = 0 from (div_eq_zero_iff.2 (.inl hU) : U.lat.deg / _ = 0), mul_zero] at this

omit [Pow2Rule.Sound] in
private theorem family_iff {p : ℕ → ℝ} (hp : p 1 = 0) {A : ℝ} {D : ℕ} {C : (kitOf U η).Tab D} : IsFamily U η A C ↔
    ∀ ν : Shape 2, ν.IsReduced → ν ≠ 0 → ν.cols ≤ D →
      HasBound U (C.get ν) (2 * ν.eval p + A * ν.f + errorTerm ν.cols) := by
  refine ⟨fun hC ν red ne le => ?_, fun hC l a b => ?_⟩
  · obtain ⟨l, rfl⟩ := isReduced_iff.1 red
    rw [cols_row] at le ⊢
    simpa [f_row, eval_ω_of_pos one_pos one_le_two, hp, -f_smul] using hC l (cols_row l ▸ cols_pos.2 ne) le
  · simpa [f_row, cols_row, eval_ω_of_pos one_pos one_le_two, hp, -f_smul, -cols_smul] using
      hC _ (isReduced_iff.2 ⟨l, rfl⟩) (row_ne_zero a) ((cols_row l).trans_le b)

/-- Such forms are a family that satisfies (Shape bound) for `A` and `p = 0`. -/
private theorem isFamily_iff (hU : U.lat.deg = 0) {A : ℝ} (hA : 0 ≤ A) : IsFamily U η A C ↔
    (modelOf U h).Family C ∧ (setting h).Slack ((modelOf U h).p (ends U)) ((modelOf U h).H O C) A :=
  (family_iff (p_eq hU one_le_two)).trans
    ⟨fun hC => ⟨fun ν a b c => (hC ν a b c).maj, hA, fun ν a b c => (Model.H_of_isReduced a).trans_le (hC ν a b c).le⟩,
      fun hC ν a b c => ⟨hC.1 ν a b c, (Model.H_of_isReduced a).ge.trans (hC.2.2 ν a b c)⟩⟩

variable (h) in
/-- The hypotheses of the example can be met, for every lattice of degree zero: at the start of Construction 17.15. -/
theorem exists_start (hU : U.lat.deg = 0) : ∃ A O C, Start (D := (setting h).D) U η A O C := by
  have rounds (l) (_ : 1 ≤ l) (le : l ≤ DOf (2 ^ 0) 2 η) :=
    le_sup (f := fun l => (U.weyl (l • ω 2 2)).seedRounds) (mem_Iic.2 le)
  have finite : (ones U η (DOf (2 ^ 0) 2 η)).events gauss ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (ones_events U rounds)
  obtain ⟨O, out⟩ := Alg.exists_out nonempty_gauss finite
  have hO := ones_sure U h O (out.mono fun _ _ _ => trivial)
  have I := (inv_approx U h hO).1
  refine ⟨_, O, _, hU, (Astar_eq (setting h)).ge.trans I.le, fun a b c => ⟨(hO a b c).1, ?_⟩,
    (isFamily_iff (O := O) hU I.slack.nonneg).2 ⟨I.family, I.slack⟩⟩
  simpa [show U.lat.degree.deg ⊤ = 0 from hU, -HermitianLattice.degree_deg] using (hO a b c).2

/-! ### The first stage -/

private theorem FirstForms.set {n l : ℕ} (f : FirstForms U η A (setting h).M O C G n) (hM : (setting h).M ≤ n)
    (hl : n < l) (c : (kitOf U η).Form (row l)) : FirstForms U η A (setting h).M O C (G.set (row l) c) n where
  bound i one le e := get_set_row (G := G) (show l ≠ i by omega) c ▸ f.bound i one le e
  low i le := (get_set_row (by omega) c).trans (f.low i le)
  odd i lt le e := by
    rw [factor_set_row (by omega), factor_set_row (by omega), get_set_row (by omega)]
    exact f.odd i lt le e
  even j lt le := by
    obtain ⟨c', cs, x, d⟩ := f.even j lt le
    rw [get_set_row (by omega)]
    exact ⟨c', cs, x, { d with pieces a he h2 ha := by rw [factor_set_row (by omega)]; exact d.pieces a he h2 ha }⟩

namespace Start

variable (I : Start U η A O C)
include I

private theorem inv : (modelOf U h).Inv O C (ends U) A := by
  obtain ⟨family, slack⟩ := (isFamily_iff (O := O) I.deg (nonneg I.le (setting h))).1 I.family
  refine ⟨⟨fun l a b => ⟨(I.ones l a b).maj, ?_⟩, family,
    mem_chainOf.2 ⟨U.hold ⊥, by simp, HermitianLattice.saturatedCut_bot⟩,
    mem_chainOf.2 ⟨U.hold ⊤, by simp, HermitianLattice.saturatedCut_top⟩, (Astar_eq (setting h)).trans_le I.le,
    slack⟩, ?_, ?_⟩
  · simpa [show U.lat.degree.deg ⊤ = 0 from I.deg, -HermitianLattice.degree_deg] using (I.ones l a b).le
  · simpa using ⟨U.lat.degree.isTerm_bot, U.lat.degree.isTerm_top⟩
  · exact ends_increasing U two_pos

/-- For odd `i > M`, the product of `𝒢(i - 1)` and `𝒢(1)`. -/
private theorem hasBound_odd {n i : ℕ} (f : FirstForms U η A (setting h).M O C G n) (lt : (setting h).M < i)
    (le : i ≤ n) (odd : Odd i) : HasBound U (G.get (row i)) (B (setting h).M A (i - 1) + (A + (setting h).c 1)) := by
  have M_pos := (setting h).M_pos
  have M_le := (setting h).M_le_D
  have product := f.odd i lt le odd
  obtain ⟨k, rfl⟩ := odd
  have last := BoundsSum.factor (C := G) (ν := row (2 * k)) (B_nonneg I.le _) fun _ =>
    f.bound _ (by omega) (by omega) (.inr (even_two_mul k))
  have one := BoundsSum.factor (C := G) (ν := row 1)
    (add_nonneg (nonneg I.le (setting h)) ((setting h).c_nonneg Const.boot_good 1)) fun _ =>
      f.low 1 M_pos ▸ (I.family 1 le_rfl (by omega)).mono (by simp [c_eq])
  exact (last.append one).isProduct (by rw [shape_append, shape_factor, shape_factor, ← add_smul]) product

omit I in
/-- The new entry `𝒢(n + 1)` is a product or an output of the improvement procedure. -/
private theorem succ {n : ℕ} (f : FirstForms U η A (setting h).M O C G n) (hM : (setting h).M ≤ n)
    (odd : Odd (n + 1) → IsProduct (G.factor (row n) ++ G.factor (row 1)) (G.get (row (n + 1))))
    (even : ∀ j, n + 1 = 2 * j → HasBound U (G.get (row (2 * j))) (B (setting h).M A (2 * j)) ∧
      ∃ c cs x, Descends U η A (setting h).M O G j c cs x (.inl (G.get (row (2 * j))))) :
    FirstForms U η A (setting h).M O C G (n + 1) where
  bound i one le e := by
    obtain rfl | lt := le.eq_or_lt
    · obtain ⟨j, hj⟩ := (e.resolve_left (by omega)).two_dvd
      exact hj ▸ (even j hj).1
    · exact f.bound i one (by omega) e
  low := f.low
  odd i lt le := le.eq_or_lt.elim (· ▸ odd) fun e => f.odd i lt (by omega)
  even j lt le := le.eq_or_lt.elim (fun e => (even j e.symm).2) fun e => f.even j lt (by omega)

variable {i : ℕ} (hM : (setting h).M ≤ 2 * i) (hD : 2 * (i + 1) ≤ (setting h).D)
include hM hD

variable (O C G i) in
/-- The forms on the `Σ_a` that the first stage hands to the improvement procedure for `m = 2 (i + 1)`. -/
private noncomputable abbrev pieceForms (α : Shape 2) : MForm (EN 0) (SST (nuOf 1 (2 * (i + 1)) α)) :=
  (kitOf U η).product (nuOf 1 (2 * (i + 1)) α) (O.piece C G 1 (2 * (i + 1)) α)

variable (f : FirstForms U η A (setting h).M O C G (2 * i + 1))
include f

omit hM in
/-- For even `a ≥ 2` the product of two copies of `𝒢(m - a)` and a form on `(∧² U)^(⊗ a)` is a majorized form on `Σ_a`
with `Ω_a / 2 ≤ B(m - a) + c_φ / 2`. -/
private theorem hasBound_piece {a : ℕ} (he : Even a) (h2 : 2 ≤ a) (ha : a ≤ 2 * (i + 1)) :
    HasBound U (pieceForms O C G i (row a)) (2 * (B (setting h).M A (2 * (i + 1) - a) + cphi 1 / 2)) := by
  have factor := BoundsSum.factor (C := G) (ν := row (2 * (i + 1) - a)) (B_nonneg I.le _) fun ne =>
    f.bound _ ((cols_pos.2 ne).trans_eq (cols_row _)) (by omega)
      (.inr ((Nat.even_sub ha).2 (iff_of_true (even_two_mul _) he)))
  have top := BoundsSum.factor (cphi_nonneg le_rfl) fun _ => I.ones a (by omega) (by omega)
  exact (BoundsSum.prod (O.shape_piece ..) (piece_row .. ▸ (factor.append factor).append top)).mono (le_of_eq (by ring))

/-- As `B(m - a) = B(m) - A a / 2`, the left-hand side of (18.2) is at most `exp(B(m) - c_Q - 2)`. -/
private theorem hypSum_le : hypSum (i + 1) (fun a => exp ((pieceForms O C G i (row a)).logBound / 2)) ≤
    exp (B (setting h).M A (2 * (i + 1)) - (setting h).cQ - 2) :=
  sum_le_exp I.le (by omega) hD fun a h2 ha he => by
    linarith [(I.hasBound_piece hD f he h2 ha).le, B_sub (P := setting h) (A := A) ha]

/-- The improvement procedure starts from the product of `𝒢(m - 2)` and the given form on `L_2`. -/
private theorem maj_start : (L U (2 * (i + 1))).IsMajorized (O.descIn C G (ends U) A 1 i).2.1 := by
  have le_M : 16 ≤ (setting h).M := (setting h).two_pow_le_M Const.boot_good
  have last := BoundsSum.factor (C := G) (ν := row (2 * i)) (B_nonneg I.le _) fun _ =>
    f.bound _ (by omega) (by omega) (.inr (even_two_mul i))
  have two := BoundsSum.factor (C := C) (ν := row 2) (le_max_left 0 _) fun _ =>
    (I.family 2 one_le_two (by omega)).mono (le_max_right ..)
  have given : BoundsSum U (O.factors C (row 2)) (max 0 (A * (2 : ℕ) + errorTerm 2)) := by
    rwa [Tab.factors, ite_eq_left (isReduced_iff.2 ⟨2, rfl⟩)]
  exact ((last.append given).prod (O.shape_next C G 1 i 2)).maj

omit hM hD f in
/-- The number that the improvement procedure is given is `≃ exp(B(m) - c_Q - 2)`. -/
private theorem near_scale :
    Near (O.descIn C G (ends U) A 1 i).2.2.2 (exp (B (setting h).M A (2 * (i + 1)) - (setting h).cQ - 2)) :=
  B_eq (setting h) (p_eq I.deg one_le_two) A _ ▸ I.inv.near one_lt_two _

/-- These data satisfy the hypothesis of the improvement procedure. -/
private theorem descOk : (modelOf U h).DescOk (O.descIn C G (ends U) A 1 i) := by
  have le_M : 16 ≤ (setting h).M := (setting h).two_pow_le_M Const.boot_good
  have eq_row (α : Pset 2 1 (i + 1)) : ∃ a, 2 ≤ a ∧ a ≤ 2 * (i + 1) ∧ Even a ∧ α.1 = row a := by
    obtain ⟨mem, ne, even⟩ := mem_Pset.1 α.2
    exact ⟨α.1.size, Nat.le_of_dvd (Nat.pos_of_ne_zero (mt size_eq_zero.1 ne)) even.two_dvd, size_le ⟨α, mem⟩, even,
      eq_row ⟨α, mem⟩⟩
  refine ⟨one_pos, one_lt_two, by change 4 ≤ 2 * (i + 1); omega, hD, I.maj_start hM hD f, fun α => ?_,
    I.near_scale.pow, ((le_of_eq ?_).trans (I.hypSum_le hM hD f)).trans I.near_scale.le⟩
  · obtain ⟨a, h2, ha, he, e⟩ := eq_row α
    change (modelOf U h).Maj (pieceForms O C G i α.1)
    rw [e]
    exact (I.hasBound_piece hD f he h2 ha).maj
  · rw [hypSum_eq (by omega), ← sum_coe_sort (Pset 2 1 (i + 1))]
    refine sum_congr rfl fun α _ => congrArg (fun x => _ * exp (x / 2)) ?_
    obtain ⟨a, -, -, -, e⟩ := eq_row α
    change (modelOf U h).lb (pieceForms O C G i α.1) = _
    rw [e, size_row]

/-- What the example says of the improvement procedure for `m = 2 (i + 1)`. -/
private theorem descends {o} (out : (descentCall U η (O.descIn C G (ends U) A 1 i)).Out ⊤ o) :
    ∃ c cs x, Descends U η A (setting h).M O G (i + 1) c cs x o :=
  ⟨_, pieceForms O C G i, _,
    { start := I.maj_start hM hD f
      pieces _ he h2 ha :=
        ⟨piece_row .. ▸ isProduct (O.shape_piece ..), I.hasBound_piece hD f he h2 ha, B_sub (P := setting h) ha⟩
      sum := I.hypSum_le hM hD f
      scale := I.near_scale (G := G)
      out }⟩

omit f

/-- A line `W` with `2 m deg W ≥ log x`, `x ≃ exp(B(m) - c_Q - 2)`, has positive degree, by (16.12). -/
private theorem deg_pos {W : U.lat.Saturated}
    (le_deg : log (O.descIn C G (ends U) A 1 i).2.2.2 ≤ 2 * (2 * (i + 1) : ℕ) * U.lat.metric.degree W.1) :
    0 < U.lat.metric.degree W.1 := by
  have c_lt : errorTerm (2 * (i + 1)) < B (setting h).M A (2 * (i + 1)) - (setting h).cQ - 2 := by
    simpa [B_eq (setting h) (p := 0) rfl, c_eq, tg] using Setting.ascent_W (p := 0) (g := 1) Const.boot_good
      ((Astar_eq (setting h)).trans_le I.le) (m := 2 * (i + 1)) (by omega) hD
  refine pos_of_mul_pos_right (a := (2 * (2 * (i + 1) : ℕ) : ℝ)) ?_ (by positivity)
  calc 0 ≤ errorTerm (2 * (i + 1)) := (setting h).c_nonneg Const.boot_good _
    _ < log (exp (B (setting h).M A (2 * (i + 1)) - (setting h).cQ - 2)) := by rwa [log_exp]
    _ ≤ log (O.descIn C G (ends U) A 1 i).2.2.2 := I.near_scale.le_log
    _ ≤ _ := le_deg

/-- The round for `m = 2 (i + 1)`: the product of `𝒢(m - 2)` and `𝒢(1)`; then the improvement procedure yields a form
`𝒢(m)` with logarithm of the bound at most `B(m)`, or a line of positive degree, which is a term of the canonical
filtration. -/
private theorem round (f : FirstForms U η A (setting h).M O C G (2 * i)) :
    Sure (fun q => (descentCall U η q).Out ⊤) (ascentStep O C ((kitOf U η).polygon (ends U)) A 1 i G)
      (Sum.elim (FirstForms U η A (setting h).M O C · (2 * (i + 1))) (FirstLine U η A (setting h).M O C)) := by
  have M_pos := (setting h).M_pos
  have f' : FirstForms U η A (setting h).M O C (O.fillOdd C G 1 i) (2 * i + 1) := by
    refine succ (f.set hM (Nat.lt_succ_self _) _) hM (fun _ => ?_) fun j e => by omega
    have one : O.factors C (ω 2 1) = G.factor (row 1) := by
      rw [Tab.factors, ite_eq_left (isReduced_ω one_lt_two), Tab.factor, Tab.factor, f.low 1 M_pos, row, one_smul]
    rw [Tab.fillOdd, factor_set_row (by omega), factor_set_row (by omega),
      get_set_row_self (by omega) (by omega), ← one]
    exact isProduct (one_smul ℕ (ω 2 1) ▸ O.shape_next C G 1 i 1)
  have B_eq := B_eq (setting h) (p_eq (h := h) I.deg one_le_two) A (2 * (i + 1))
  have near := I.inv.near one_lt_two (2 * (i + 1))
  refine (plain_ascentData ..).sure_bind (Sure.bind (fun _ out => out) ?_)
  have ok := I.descOk hM hD f'
  rintro (c | S) out <;> obtain ⟨c', cs, x, d⟩ := I.descends hM hD f' out
  · obtain ⟨maj, le⟩ := descentCall_sure U h _ _ out ok
    refine .pure (succ (n := 2 * i + 1) (f'.set (by omega) (Nat.lt_succ_self _) c) (by omega) (fun e => ?_)
      fun j e => ?_)
    · exact absurd e (by rw [Nat.odd_add_one]; simp)
    obtain rfl : j = i + 1 := by omega
    rw [get_set_row_self (by omega) hD c]
    refine ⟨⟨maj, (Setting.le_B_of_near near le).trans_eq B_eq⟩, c', cs, x, { d with pieces a he h2 ha := ?_ }⟩
    rw [factor_set_row (by omega)]
    exact d.pieces a he h2 ha
  · obtain ⟨rank, le_deg⟩ := descentCall_sure U h _ _ out ok
    have deg_pos : 0 < U.lat.metric.degree (U.lat.saturatedCut S).1 := I.deg_pos hM hD le_deg
    exact .pure ⟨⟨rank, deg_pos, isStep_iff.2 (isTerm_of_deg_pos I.deg rank deg_pos)⟩,
      i + 1, _, c', cs, x, by omega, hD, f', d⟩

omit hM hD

/-- The first stage: forms `𝒢(i)` with logarithms of the bounds at most `B(i)`, or a line of positive degree, which is a
term of the canonical filtration. -/
private theorem firstStage_sure : Sure ⊤ ((firstStage (setting h).M O C (ends U) A).subst (descentCall U η))
    (Sum.elim (FirstForms U η A (setting h).M O C · (setting h).D) (FirstLine U η A (setting h).M O C)) := by
  obtain ⟨b, hb⟩ := (setting h).even_M Const.boot_good
  obtain ⟨d, hd⟩ := (setting h).even_D
  have le := (setting h).M_le_D
  refine .subst (fun _ _ out => out) ((Plain.polygon ..).sure_bind (Sure.untilRange'
    (fun g G => if g = 1 then G = C else FirstForms U η A (setting h).M O C G (setting h).D) (by simp) ?_))
  rintro g _ _ G hG
  obtain rfl : g = 1 := by omega
  obtain rfl : G = _ := hG
  refine (Sure.untilRange' (fun i G' => FirstForms U η A (setting h).M O G G' (2 * i)) ?_
    fun i _ _ _ f => I.round (by omega) (by omega) f).mono ?_
  · rw [show 2 * ((setting h).M / 2) = (setting h).M by omega]
    exact ⟨fun i one low _ => (I.family i one (by omega)).mono (le_B I.le low),
      fun _ _ => rfl, fun _ _ _ => by omega, fun _ _ _ => by omega⟩
  · rintro (G' | S) out
    · simpa [show 2 * ((setting h).M / 2 + ((setting h).D / 2 - (setting h).M / 2)) = (setting h).D by omega]
        using out
    · exact out

/-! ### The second stage -/

/-- For `D / 2 < l ≤ D` the new form is the normalization of `𝒢(l)`; the logarithm of its bound is at most
`A l / 2 + A M`. -/
private theorem top (f : FirstForms U η A (setting h).M O C G (setting h).D) {l : ℕ} (lt : (setting h).D < 2 * l)
    (le : l ≤ (setting h).D) (e : C'.get (row l) = G.top.get (row l)) :
    (L U l).IsMajorized (C'.get (row l)) ∧ Top U η A (setting h).M G C' l := by
  have M_pos := (setting h).M_pos
  obtain ⟨large, even, odd, last⟩ := top_le (P := setting h) I.le lt
  have bound : HasBound U (G.get (row l)) (A * l / 2 + A * (setting h).M - 3) := by
    obtain he | ho := l.even_or_odd
    · exact (f.bound l (by omega) le (.inr he)).mono (by linarith)
    · exact (I.hasBound_odd f (by omega) le ho).mono (by linarith)
  have entry : C'.get (row l) = (G.get (row l)).normalization (ssForm _ U.T) := by
    have rows : G.rows (row l) = [⟨_, G.get (row l)⟩] := by
      have first : (row l).mult 1 = l := by simp [mult_ω]
      have second : (row l).mult 2 = 0 := by simp [mult_ω]
      have none : G.factor 0 = [] := ite_eq_left rfl
      rw [Tab.rows, show List.range' 1 2 = [1, 2] from rfl, List.flatMap_cons, List.flatMap_singleton]
      rw [first, second, zero_smul, none, List.append_nil]
      exact ite_eq_right (row_ne_zero (by omega))
    have single : Weyl.IsProduct [⟨_, G.get (row l)⟩] (G.get (row l)) := by constructor <;> simp
    rw [e, Tab.get_eq _ (row_ne_zero (by omega)) ((cols_row l).trans_le le), Tab.top,
      ite_eq_left ⟨isReduced_iff.2 ⟨l, rfl⟩, by rwa [cols_row]⟩, normal_eq, rows, product_eq U single]
  exact ⟨entry ▸ bound.maj.normalization.1, ((MForm.plain_normalizationText ..).out ..).2 entry,
    entry ▸ bound.maj.normalization.2, large, by linarith [bound.le], last⟩

variable (O C C') in
/-- The forms that the square-root step for `l` is given. -/
private noncomputable def given (l : ℕ) : Forms := fun μ =>
  (kitOf U η).product μ (O.factors (if l < μ.reduced.cols then C' else C) μ)

omit I in
/-- The second stage: the new form on `L_l` is that of part 1 of Construction 17.13 for `l > D / 2`, and an output of
the square-root step otherwise. -/
private theorem secondStage_reads : Sure ⊤ ((secondStage O C G).subst (rootCall U η)) fun C' =>
    (∀ l, (setting h).D < 2 * l → C'.get (row l) = G.top.get (row l)) ∧
      ∀ l, 0 < l → 2 * l ≤ (setting h).D → (rootRow U l (given O C C' l)).Out ⊤ (C'.get (row l)) := by
  let reads (n : ℕ) (C' : (kitOf U η).Tab (setting h).D) :=
    (∀ l, (setting h).D < 2 * l → C'.get (row l) = G.top.get (row l)) ∧
      ∀ l, n < l → 2 * l ≤ (setting h).D → (rootRow U l (given O C C' l)).Out ⊤ (C'.get (row l))
  have shapes := (modelOf U h).mem_shapes (setting h).D
  refine .subst (fun _ _ out => out) ((topRows_sure G shapes).bind fun _ e => ?_)
  subst e
  refine Sure.forDown reads ⟨fun _ _ => rfl, fun _ _ _ => by omega⟩ fun n lt C' hn => ?_
  refine (Sure.forEach (fun w => reads (if row (n + 1) ∈ w then n else n + 1)) (by rwa [ite_eq_right List.not_mem_nil])
    fun w ν _ C' e hw => ?_).mono
    fun C' out => by rwa [ite_eq_left (List.mem_filter.2 ⟨shapes _ ((cols_row _).trans_le (by omega)),
      decide_eq_true ⟨isReduced_iff.2 ⟨_, rfl⟩, cols_row _⟩⟩)] at out
  obtain ⟨reduced, cols_eq⟩ := of_filter_eq e
  obtain ⟨_, rfl⟩ := isReduced_iff.1 reduced
  obtain rfl := (cols_row _).symm.trans cols_eq
  refine .step_bind ((plain_rootIn ..).sure_bind (.bind (fun _ out => out) fun c out => .pure ?_))
  have same {l} (le : n < l) : given O C (C'.set (row (n + 1)) c) l = given O C C' l := funext fun μ => by
    unfold given
    split_ifs with lt
    exacts [congrArg _ (O.factors_set_ne C' c fun e => by rw [← e, cols_row] at lt; omega), rfl]
  rw [ite_eq_left (by simp)]
  refine ⟨fun l a => (get_set_row (by omega) c).trans (hw.1 l a), fun l a b => ?_⟩
  rw [same a]
  obtain rfl | ne := eq_or_ne (n + 1) l
  · rw [get_set_row_self (by omega) (by omega)]
    refine (congrArg (fun x => (Square.root U _ x).Out ⊤ c) (funext fun α => ?_)).mp out
    simp only [Tab.rootIn, given, cols_row]
  · rw [get_set_row ne]
    exact hw.2 l (by split_ifs <;> omega) b

omit I in
/-- The form on the lattice of shape `2 (l - a) ω_1 + a ω_2` is a product, with the new form on `L_(2(l-a))` if
`2 (l - a) > l`. -/
private theorem isProduct_given (l a : ℕ) :
    IsProduct ((if l < 2 * (l - a) then C' else C).factor (row (2 * (l - a))) ++ O.factor (a • ω 2 2))
      (given O C C' l (nu l a)) := by
  rw [given, factors_nu, reduced_nu, cols_row]
  exact isProduct ((congrArg _ (factors_nu l a)).symm.trans (Kit.shape_factors ..))

variable {l : ℕ} (hl : 2 * l ≤ (setting h).D)
  (new : ∀ n, l < n → n ≤ (setting h).D → HasBound U (C'.get (row n)) (3 / 4 * A * n + errorTerm n))
include hl new

/-- The bounds of these products in the two cases. -/
private theorem hasBound_given {a : ℕ} (ha : a ≤ l) : HasBound U (given O C C' l (nu l a))
    (if l < 2 * (l - a) then 2 * (3 / 4 * A) * (l - a) + errorTerm (2 * l) + cphi 1
      else A * l + errorTerm l + cphi 1) := by
  have A_nonneg := nonneg I.le (setting h)
  have err_nonneg : 0 ≤ errorTerm (2 * (l - a)) := (setting h).c_nonneg Const.boot_good _
  have top := BoundsSum.factor (cphi_nonneg le_rfl) fun ne =>
    I.ones a (Nat.pos_of_ne_zero (mt (by simp [·]) ne)) (by omega)
  have product := isProduct_given (O := O) (C := C) (C' := C') l a
  have shape (T : (kitOf U η).Tab (setting h).D) :
      Kit.shape (T.factor (row (2 * (l - a))) ++ O.factor (a • ω 2 2)) = nu l a := by
    rw [shape_append, shape_factor, shape_factor, nu_eq]
  split_ifs at product ⊢ with lt
  · have factor := BoundsSum.factor (by positivity) fun _ => new _ lt (by omega)
    exact ((factor.append top).isProduct (shape C') product).mono (add_le_add_left (new_le (setting h) ha) _)
  · have factor := BoundsSum.factor (ν := row (2 * (l - a))) (by positivity) fun ne =>
      I.family _ ((cols_pos.2 ne).trans_eq (cols_row _)) (by omega)
    exact ((factor.append top).isProduct (shape C) product).mono
      (add_le_add_left (given_le I.le (setting h) (not_lt.1 lt)) _)

/-- Both bounds are at most `2 Ā l + c(2 l) + c_φ`; so, by (18.1) and (16.2), the new form on `L_l`, `l ≤ D / 2`, has a
bound with logarithm at most `Ā l + c(l)`. -/
private theorem root (h1 : 1 ≤ l) (out : (rootRow U l (given O C C' l)).Out ⊤ (C'.get (row l))) :
    (L U l).IsMajorized (C'.get (row l)) ∧
      Root U η A O C C' l (given O C C' l) (2 * (3 / 4 * A) * l + errorTerm (2 * l) + cphi 1) := by
  let Ω (a : ℕ) : ℝ :=
    if l < 2 * (l - a) then 2 * (3 / 4 * A) * (l - a) + errorTerm (2 * l) + cphi 1 else A * l + errorTerm l + cphi 1
  have Ω_le (a) : Ω a ≤ 2 * (3 / 4 * A) * l + errorTerm (2 * l) + cphi 1 := by
    obtain ⟨first, second⟩ := both_le I.le (setting h) l a
    unfold Ω
    split_ifs <;> gcongr
  have answer := ((squareRoot U).root l _ Ω h1 fun a ha => I.hasBound_given hl new ha).1 _ out
  have max_le := Finset.sup'_le (Finset.nonempty_Iic (a := l)) Ω fun a _ => Ω_le a
  have c_root : errorTerm (2 * l) / 2 + cphi 1 / 2 + theta0 1 + zErr Const.Cz 2 l ≤ errorTerm l :=
    (setting h).c_root Const.boot_good h1
  exact ⟨answer.maj, fun a _ => isProduct_given l a, fun a ha => ⟨_, Ω_le a, I.hasBound_given hl new ha, rfl⟩, out,
    by linarith [answer.le], by linarith⟩

omit hl new

/-- The second stage: the new family satisfies (Shape bound) for `Ā = 3 A / 4`. -/
private theorem secondStage_sure (f : FirstForms U η A (setting h).M O C G (setting h).D) :
    Sure ⊤ ((secondStage O C G).subst (rootCall U η)) (SecondForms U η A (setting h).M O C G) := fun C' out => by
  obtain ⟨top, root⟩ := secondStage_reads C' out
  have family : IsFamily U η (3 / 4 * A) C' := fun l h1 hD => by
    induction hk : (setting h).D - l using Nat.strong_induction_on generalizing l with | _ k ih => ?_
    obtain hl | hl := lt_or_ge (setting h).D (2 * l)
    · obtain ⟨maj, -, increase, -, le, le'⟩ := I.top f hl hD (top l hl)
      exact ⟨maj, by linarith [(setting h).c_nonneg Const.boot_good l, c_eq (setting h) l]⟩
    · obtain ⟨maj, new⟩ := I.root hl (fun n lt le => ih _ (by omega) n (by omega) le rfl) h1 (root l h1 hl)
      exact ⟨maj, new.bound.1.trans new.bound.2⟩
  exact ⟨family, fun l lt le => (I.top f lt le (top l lt)).2,
    fun l h1 hl => ⟨_, (I.root hl (fun n lt => family n (by omega)) h1 (root l h1 hl)).2⟩⟩

/-! ### The certificate -/

omit I in
/-- The executions of the first stage within an outer iteration: the chain stays `0 ⊂ U` only if no line is found. -/
private theorem stageRounds_sure {W} (hW : 2 ≤ W.length) (start : W = ends U → Start U η A O C) :
    Sure (fun q => (descentCall U η q).Out ⊤) (loop (stageRound (setting h).M O C A) W) fun r =>
      2 ≤ r.1.length ∧ (r.1 = ends U → W = ends U ∧ FirstForms U η A (setting h).M O C r.2 (setting h).D) := by
  refine .loop (fun W' => W' = W ∨ 2 < W'.length) (.inl rfl) fun W' hW' => ?_
  have two_le : 2 ≤ W'.length := hW'.elim (· ▸ hW) le_of_lt
  have eq (e : W' = ends U) : W = ends U := (hW'.resolve_right (by simp [e])).symm.trans e
  refine Sure.bind (fun _ out => out) ?_
  rintro (G | Y) out
  · refine .pure ⟨two_le, fun e : W' = _ => ⟨eq e, ?_⟩⟩
    subst e
    exact (start (eq rfl)).firstStage_sure (.inl G) (out_subst.2 out)
  · exact .step_bind (.pure (.inr ((Nat.lt_succ_of_le two_le).trans_eq (List.orderedInsert_length ..).symm)))

/-- The certificate: if no line of positive degree has been found when the outer iterations end, the family satisfies
(Shape bound) for `η / 4` and `p = 0`, and `deg W ≤ 3 η / 16` for every line `W`. -/
private theorem cycles_sure : Sure ⊤ ((cycles (setting h).M η O C (ends U) A).subst (calls U η)) fun r =>
    r.1 = ends U → IsFamily U η (η / 4) r.2 ∧ ∀ W : U.lat.Saturated, moduleRank W.1 = 1 → U.lat.metric.degree W.1 ≤
      3 / 16 * η := by
  let ans : AllowedAnswers ((kitOf U η).descSig ⊞ (kitOf U η).rootSig) :=
    AllowedAnswers.add (fun q => (descentCall U η q).Out ⊤) fun q => (rootCall U η q).Out ⊤
  refine .subst (ans := ans)
    (fun | .inl q => Sure.tick_bind fun _ h => h | .inr q => Sure.tick_bind (.inl fun _ h => h))
    (.loop (fun s => 2 ≤ s.1.length ∧ (s.1 = ends U → Start U η s.2.1 O s.2.2)) ⟨le_rfl, fun _ => I⟩ ?_)
  rintro ⟨W, A, C⟩ ⟨hW, start⟩
  unfold outerRound
  rw [show η / (4 * tau 2) = η / 4 by simp [tau], show (1 - 1 / (4 * tau 2) : ℚ) = 3 / 4 by simp [tau]; norm_num]
  refine .step_bind ?_
  simp only [decide_eq_true_eq]
  split_ifs with hlt
  · refine (stageRounds_sure hW start).inl.bind fun r ⟨two_le, first⟩ => Sure.bind (fun _ out => out) fun C' out =>
      .step_bind <| .pure ⟨two_le, fun e => ⟨I.deg, by simp, I.ones, fun l a b => ?_⟩⟩
    have second := (start (first e).1).secondStage_sure (first e).2 C' (out_subst.2 (out_inr.1 out))
    refine (second.family l a b).mono ?_
    push_cast
    gcongr
    exact le_max_right _ _
  · refine .pure fun e => ?_
    have family : IsFamily U η (η / 4) C := (start e).le.antisymm (mod_cast not_lt.1 hlt) ▸ (start e).family
    obtain ⟨one_le, le_D, c_le⟩ := mc_spec (setting h)
    exact ⟨family, fun W hW => deg_le_of_majorized one_le c_le (family _ one_le le_D) hW⟩

/-! ### Termination -/

omit I in
/-- On the inputs of Proposition 17.9 the improvement procedure and the square-root step return. -/
private theorem answer_of_out : ∀ q a, ((∃ b, (calls U η q).Out ⊤ b) → (calls U η q).Out ⊤ a) → (modelOf U h).ans q a
  | .inl q, a, out => fun ok => by
    obtain ⟨b, returned⟩ := exists_out (RankTwo.nonempty_gaussTwo (par_for h).a₀) (ne_top_of_le_ne_top (by finiteness)
      ((input ok).descentOn_wp (par_for h) (τ := 1) (y := 1) fun _ => le_rfl))
    exact calls_sure U h (.inl q) a
      (out ⟨b, (), out_tick, returned.mono fun _ _ _ => trivial⟩) ok
  | .inr q, a, out => fun ok => by
    obtain ⟨b, returned⟩ := exists_out nonempty_gauss
      (ne_top_of_le_ne_top (by finiteness) (Square.root_events (rootInput ok)))
    exact calls_sure U h (.inr q) a (out ⟨b, (), out_tick, out_inl.2 (returned.mono fun _ _ _ => trivial)⟩) ok

/-- For Gaussian sampling oracles and correct rank-two oracles the first stage ends with probability one: it makes
boundedly many calls of the improvement procedure, on inputs as in Proposition 17.9. -/
private theorem first_ends :
    Ends (gaussTwo (par 0 2 η).a₀) ((firstStage (setting h).M O C (ends U) A).subst (descentCall U η)) := by
  obtain ⟨T, finite, call_le⟩ : ∃ T ≠ ⊤, ∀ q, (modelOf U h).DescIn A q → (descentCall U η q).events _ ≤ T :=
    ⟨_, by finiteness, (calls_events U h rfl rfl (nonneg I.le (setting h)) rfl).1⟩
  have asks := (Model.firstStage_spec Const.boot_good I.inv.toStageIn).asks
  have bound := (wp_subst_le_on ((gaussTwo _).good_top 1) (fun q _ => descentCall_sure U h q)
    (fun q hq => call_le q (asks q hq)) 0).trans
    (firstStage_spends (ans := (modelOf U h).descAns) (T := T) (τ := 1) ..).cost
  exact .of_events (bound.trans_lt (by rw [Algebra.algebraMap_self_apply]; finiteness))

/-- The same for the second stage and the square-root steps. -/
private theorem second_ends (out : ((firstStage (setting h).M O C (ends U) A).subst (descentCall U η)).Out ⊤ (.inl G)) :
    Ends gauss ((secondStage O C G).subst (rootCall U η)) := by
  obtain ⟨T, finite, call_le⟩ : ∃ T ≠ ⊤, ∀ q, (modelOf U h).RootOk q → (rootCall U η q).events gauss ≤ T :=
    ⟨_, by finiteness, (calls_events U h rfl rfl (nonneg I.le (setting h)) rfl).2.1⟩
  have forms : (modelOf U h).Forms (ends U) A G :=
    Sure.subst (descentCall_sure U h) (Model.firstStage_spec Const.boot_good I.inv.toStageIn).sure _ out
  have asks := (Model.secondStage_spec I.inv.toStageIn Const.boot_good forms).asks
  have D_pos : 1 ≤ (setting h).D := by linarith [(setting h).M_pos, (setting h).M_le_D]
  have bound := (wp_subst_le_on (gauss.good_top 1) (fun q _ => rootCall_sure U h q)
    (fun q hq => call_le q (asks q hq)) 0).trans
    (secondStage_spends (ans := (modelOf U h).rootAns) (T := T) (τ := 1) D_pos ..).cost
  exact .of_events (bound.trans_lt (by rw [Algebra.algebraMap_self_apply]; finiteness))

/-- There are finitely many outer iterations, whatever the improvement procedure and the square-root steps return. The
example prints no argument; this is the count in the proof of Theorem 17.16, for `δ = 2`. -/
private theorem cycles_finite :
    Ends (.on fun q a => (∃ b, (calls U η q).Out ⊤ b) → (calls U η q).Out ⊤ a)
      (cycles (setting h).M η O C (ends U) A) :=
  .of_events ((events_mono fun q a ⟨_, mem, ha⟩ => answer_of_out q a (mem a ha)).trans_lt
    ((I.inv.cycles_events Const.boot_good).trans_lt (by finiteness)))

/-- With the improvement procedure and the square-root steps carried out, the expected number of calls and rounds is
finite. -/
private theorem cycles_events_lt :
    ((cycles (setting h).M η O C (ends U) A).subst (calls U η)).events (gaussTwo (par 0 2 η).a₀) < ⊤ := by
  have call_le := (calls_events U h rfl rfl (nonneg I.le (setting h)) rfl).2.2
  have bound := I.inv.cycles_wp Const.boot_good (calls_sure U h) ((gaussTwo _).good_top 1) call_le
    (I.inv.counts_enter Const.boot_good (calls_sure U h)) (I.inv.counts_again Const.boot_good (calls_sure U h))
  exact bound.trans_lt (by finiteness)

/-- The same with Gauss reduction as the rank-two algorithm: its inputs have `r = Θ¹¹` and `e^(2ϰ) = Θ⁴`. -/
private theorem cycles_end_gauss :
    Ends gauss (((cycles (setting h).M η O C (ends U) A).subst (calls U η)).answer (RankTwo.rankTwo 0)) := by
  obtain ⟨n, rounds_le⟩ := exists_events_le (par 0 2 η)
  have six_le : 6 ≤ (par 0 2 η).a₀ := six_le_a₀ (par_for h)
  have asks : Asks ⊤ ((cycles (setting h).M η O C (ends U) A).subst (calls U η))
      ((par 0 2 η).Calls 0 (dimOf 0 2 η)) := by
    refine .subst (calls_sure U h) (I.inv.cycles_asks Const.boot_good) ?_
    rintro (q | q) hq
    · exact (Abides.tick_bind ⟨descentCall_sure U h q, descentCall_asks U h hq.1⟩).asks
    · exact (Abides.tick_bind (.inl ⟨rootCall_sure U h q, rootCall_asks U h hq⟩)).asks
  have answered := wp_answer_le (L := gauss) (p := 1) (τ := 1) (f := 0) (ans' := correct (par 0 2 η).a₀)
    (T := fun _ => n + 3) (ok := (par 0 2 η).IsQuery)
    (asks.of_top.mono fun | .inl _ => fun _ => trivial | .inr _ => id)
    (fun q _ => (RankTwo.base_sure (finrank_EN 0) q six_le).of_top) fun ⟨_, t, _, _, _, _⟩ ⟨r_eq, x_eq, _⟩ => by
      cases r_eq
      cases x_eq
      exact rounds_le t
  refine .of_events (answered.trans_lt ((wp_le_mul_events (c := 1 + (n + 3)) le_self_add ?_).trans_lt ?_))
  · rintro (q | q) -
    exacts [le_self_add, le_rfl]
  · exact ENNReal.mul_lt_top (by finiteness) I.cycles_events_lt

private theorem stages : Stages U η A (setting h).M O C where
  first := ⟨I.firstStage_sure, I.first_ends, fun _ out =>
    ⟨I.secondStage_sure (I.firstStage_sure _ out), I.second_ends out⟩⟩
  certificate := I.cycles_sure
  finite := ⟨I.cycles_finite, .of_events I.cycles_events_lt⟩
  gauss := I.cycles_end_gauss

end Start

/-- Example 18.6. -/
theorem bootstrap (hU : U.lat.deg = 0) (h0 : 0 < η) (h1 : η ≤ 1) : Bootstrap U η :=
  have h : ParOk (2 ^ 0, 2, η) := ⟨le_rfl, le_rfl, h0, h1⟩
  { shapes := ⟨fun _ => isReduced_iff, f_row⟩
    numbers := ⟨D_eq (setting h), exists_cErr_le⟩
    family _ _ _ := family_iff rfl
    stages _ _ _ I := Start.stages (h := h) I
    duality _ _ hm small hc _ := deg_le_of_majorized hm small hc
    exponent := mc_spec (setting h)
    start := exists_start h hU }

/-- Section 18. -/
theorem examples : Examples := fun U hU =>
  ⟨lines U hU, majorizedForms U, tensorSquare hU, squareRoot U, stepExamples hU, fun _ => bootstrap hU⟩

end QL.Rank2
