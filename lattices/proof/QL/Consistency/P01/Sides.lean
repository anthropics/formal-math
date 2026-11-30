/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.Methods
public import QLStatement.P01.Side.NTRU.UniqueSVP
public import QLStatement.P01.Side.PartOne
public import QLStatement.P01.Side.Range
public import QLStatement.P01.Lemmas.Descent.Programs
public import QLStatement.P01.Lemmas.Descent.Stages
public import QL.P01.ApproxAlgorithm
import QL.P01.Witness.Modules
import QL.P01.Witness.Schemes
import QL.Close.Vegas.Exists
import QL.P01.Decode.Trusted
import QL.Num.Logs.Basic
import Mathlib.Data.Int.Star

/-! # Paper 1: the inputs of the claims in the running text and of the stages of Section 17 exist -/

public section

namespace QL.Consistency

open Matrix Real Euclid ModuleLattices

/-- Section 26.3: the lattice `ℤ^m` with any target. -/
theorem exists_embedded {m : ℕ} (t : Fin m → ℚ) : ∃ x : Ball.Embedded, x.m = m ∧ HEq x.t t :=
  ⟨⟨m, m, 1, by simpa using .one, t⟩, rfl, .rfl⟩

/-- Definition 34.4 (ii). -/
theorem nonempty_sinesInput : Nonempty Pair.Sines.Input := ⟨⟨1, 1, 1, 1, 0, one_pos, one_pos, zero_le_one⟩⟩

/-- Section 31.6: `ℤ[i]` with the multiplication by `i`. -/
theorem exists_rankOneInstance : ∃ x : RankOne.Instance, x.a = 1 :=
  have valid : RankOne.Valid (a := 1) 1 !![0, -1; 1, 0] := ⟨.one, by decide, by
    decide⟩
  ⟨⟨1, _, _, _, _, valid, valid⟩, rfl⟩

/-- After Corollary 13.6: `R ⊕ w² R` is an instance of `γ`-uSVP if `w` is large. -/
theorem exists_isUSVP (a : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ Λ : ModuleLattice, Λ.n = 2 ^ a ∧ Λ.k = 2 ∧ IsUSVP Λ.n γ (spannedLattice Λ.b) := by
  obtain ⟨w, large⟩ := exists_nat_gt (√(2 ^ a : ℕ) * γ)
  have pos : 0 < w := Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) large)
  obtain ⟨Λ, hn, hk, covol_eq, short⟩ := exists_orthogonalSum a one_le_two ![1, w ^ 2]
    (Fin.forall_fin_two.2 ⟨one_pos, pow_pos pos 2⟩)
  obtain ⟨x, hx, norm_eq⟩ := short 0
  have nd_eq : normalizedDet (spannedLattice Λ.b) = w := by
    rw [normalizedDet, covol_eq, Λ.rk_lattice, Λ.rank, hn, hk]
    refine (congrArg (· ^ _) ?_).trans (pow_rpow_inv_natCast w.cast_nonneg (by positivity))
    simp [← pow_mul]
  refine ⟨Λ, hn, hk, x, hx, norm_ne_zero_iff.1 (by simp [norm_eq]), ?_⟩
  rw [nd_eq, norm_eq, hn, le_div_iff₀ hγ]
  simpa using large.le

/-- (Small ratio) is a bound as in «The range of parameters of Theorem C». -/
theorem rateBelow_of_lowRate {x : Numbers} {σs σe B₀ : ℝ} (h : x.LowRate σs σe B₀) :
    x.RateBelow σs σe (2 ^ (x.η : ℝ) * x.γ₀)⁻¹ := by
  have q_pos : (0 : ℝ) < x.q := mod_cast two_pos.trans_le x.two_le
  have k_pos : (0 : ℝ) < x.k := mod_cast x.one_le_d.trans (Nat.le_add_right ..)
  have γ_pos : (0 : ℝ) < x.γ₀ := mod_cast one_pos.trans x.one_lt
  have power : (x.q : ℝ) ^ (-(x.d : ℝ) / x.k) * x.q = (x.q : ℝ) ^ ((x.m : ℝ) / x.k) := by
    rw [← rpow_add_one q_pos.ne']
    congr 1
    field_simp
    simp
  have small := h.small
  rw [div_le_div_iff₀ q_pos (by positivity), power] at small
  rw [Numbers.RateBelow, le_inv_mul_iff₀ (by positivity)]
  linarith

/-- The hypotheses of `RangeSolved.range` on the numbers, for `d = m = 3`, `c = 1` and one `ε`, `B₀` in all degrees
`n ≥ 2^30`, whatever `γ₀` and `η` are. -/
theorem exists_rateBelow : ∃ σs σe B₀ ε : ℝ, 0 < ε ∧ ∀ γ₀ η : ℚ, 1 < γ₀ → 0 < η → η ≤ 1 → ∀ a ≥ 30, ∃ x : Numbers,
    (x.a, x.d, x.m, x.γ₀, x.η) = (a, 3, 3, γ₀, η) ∧ x.Widths σs σe B₀ ∧ log x.q ≤ 2 ^ (1 * a ^ 2) ∧
      (bitsOf x.ωsq).length ≤ 2 ^ (1 * a ^ 2) ∧ MLWE.LargeModulus x.n x.q 3 3 x.ω (MLWE.tZero x.n) ∧
        x.RateBelow σs σe (1 - ε) := by
  have large : (1 : ℝ) < 2 ^ ((1 / 10 : ℚ) : ℝ) * (137 / 100 : ℚ) :=
    one_lt_mul_of_le_of_lt (one_le_rpow one_le_two (by norm_num)) (by norm_num)
  let E := QL.KEM.errKey768
  refine ⟨E.σs, E.σe, E.B₀, _, sub_pos.2 (inv_lt_one_of_one_lt₀ large), fun γ₀ η one_lt pos le_one a ha => ?_⟩
  obtain ⟨x, -, -, -, -, -, -, -, -, numbers, short, -, rate, -⟩ := KEM.exists_rate ha
  obtain ⟨rfl, hd, hm, hγ, hη, hω⟩ : x.a = a ∧ x.d = 3 ∧ x.m = 3 ∧ x.γ₀ = 137 / 100 ∧ x.η = 1 / 10 ∧ x.ωsq = 1 := by
    simpa using numbers
  have room : 2 * x.a ≤ 1 * x.a ^ 2 := by nlinarith
  refine ⟨{ x with γ₀, η, one_lt, pos, le_one }, by simp [hd, hm], ⟨rate.pos, rate.ratio, rate.one_le⟩, ?_, ?_,
    by simpa only [hd, hm] using rate.large, ?_⟩
  · have modulus : x.q < 2 ^ (2 ^ x.a + 1) :=
      Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ short))
    have digits : 2 ^ x.a + 1 ≤ 2 ^ (1 * x.a ^ 2) :=
      Nat.pow_lt_pow_right one_lt_two (by omega)
    calc log x.q ≤ (2 ^ x.a + 1 : ℕ) := by logs [x.two_le]
      _ ≤ _ := mod_cast digits
  · exact le_trans (hω ▸ by decide) (Nat.pow_le_pow_right two_pos (show 60 ≤ 1 * x.a ^ 2 by omega))
  · rw [sub_sub_cancel, ← hγ, ← hη]
    exact rateBelow_of_lowRate rate.toLowRate

open Part3 Approx Shape in
/-- Proposition 17.14: the hypotheses of `TwoStages` hold at the start of Construction 17.15. -/
theorem exists_hasSlack [Apps] [Pow2Rule] [Pow2Rule.Sound] {k δ : ℕ} (U : LatData (EN k) (Fin δ)) {η : ℚ}
    (h : ParOk (2 ^ k, δ, η)) : ∃ (O C : (kitOf U η).Tab (setting h).D) (W : List U.Sub) (A : ℚ),
      U.hold ⊥ ∈ W ∧ U.hold ⊤ ∈ W ∧ (setting h).Astar ≤ A ∧ RankOneForms U η (setting h) O ∧
      HasSlack U η (setting h) O (U.lat.polygonOf (U.lat.satSet W)) A C := by
  have rounds (l) (_ : 1 ≤ l) (le : l ≤ DOf (2 ^ k) δ η) :=
    Finset.le_sup (f := fun l => (U.weyl (l • ω δ δ)).seedRounds) (Finset.mem_Iic.2 le)
  have finite : (ones U η (DOf (2 ^ k) δ η)).events gauss ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) (ones_events U rounds)
  obtain ⟨O, out⟩ := Alg.exists_out nonempty_gauss finite
  have filled := ones_sure U h O (out.mono fun _ _ _ => trivial)
  have start := (inv_approx U h filled).1
  exact ⟨O, _, ends U, _, by simp [ends], by simp [ends], start.le, filled, start.family, start.slack.nonneg,
    fun ν reduced ne le => (ite_eq_left reduced).trans_le
      ((Model.H_of_isReduced (X := modelOf U h) reduced).symm.trans_le (start.slack.le ν reduced ne le))⟩

/-- Lemma 19.5 and Corollary 19.6 in coordinates: the first square-root step for a lattice of rank one. -/
theorem exists_listed {k : ℕ} (L : LatData (EN (k + 1)) (Fin 1)) :
    ∃ x : Part3.Layers, x.l = 1 ∧ x.𝒮.Given x.a x.ρ .univ x.m := by
  have start := L.rankOneInv_zero
  have valid := start.valid k.succ_pos
  have given := start.given (L.tpow (2 ^ (k + 1 - (0 + 1))))
  set C := (L.tpow (2 ^ (k + 1 - (0 + 1)))).square _
  let C' : Filtered (EN (k + 1)) (Fin 1) (Fin 1) fun _ => Fin 1 :=
    ⟨C.symm, fun _ => C.L (), fun _ => C.lift (), fun _ => C.theta (), fun _ => C.compMat (), fun _ => C.ε (),
      fun _ => C.Z ()⟩
  have total (u : Fin 1 → Fin 1 → EN (k + 1)) : C'.total u = C.total fun _ => u 0 := by simp [Filtered.total_apply, C']
  have valid' : C'.Valid (L.tpow (2 ^ (k + 1 - (0 + 1)))).lat := by
    refine ⟨fun _ => inferInstance, fun u α => ?_, le_antisymm ?_ fun F mem => ?_, fun _ => valid.theta_inj (),
      fun _ => valid.ε_pos (), fun _ => valid.theta_val (), fun _ u => ?_, fun _ => valid.Z_sub (),
      fun _ => valid.normLe ()⟩
    · rw [total, Subsingleton.elim α 0]
      exact valid.comp_total _ ()
    · rintro _ ⟨u, rfl⟩
      exact valid.range_total.le ⟨_, (total u).symm⟩
    · obtain ⟨u, rfl⟩ := valid.range_total.ge mem
      exact ⟨fun _ => u (), total _⟩
    · exact (sub_self _).symm.subst (motive := (· ∈ _)) (zero_mem _)
  exact ⟨⟨k + 1, 0, 1, fun _ => 0, _, inferInstance, _, LatData.over _, C', valid', fun _ => _, fun _ => _, _⟩, rfl,
    given.one_le, fun _ _ => given.card_le () (by simp), fun _ _ => given.maj () (by simp),
    fun _ _ => given.le () (by simp)⟩

end QL.Consistency
