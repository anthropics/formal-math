/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Answers.Stop
import QL.P01.Weyl.Dim
import QL.P01.Boot.Params
import QL.P01.MLWE.Lattice
import QL.P01.Decode.Lattice.VJ
public import QL.P01.MLWE.Decode
public import QL.P01.Dense.Query
public import QLStatement.P01.Side.Rates
import QL.Analysis.Asymp.Tactic.Rules
import QL.P01.Claims.Dense
import QL.P01.Claims.Programs.WithOracle
import QL.P01.Claims.Programs.Performed
import QL.P01.Claims.Lattices.Examples
public import QLStatement.P01.Performs
import QL.Num.Logs.Basic
import QL.P01.Lemmas.LatticeOver

/-! # Ranks and dimensions

The number `m_*` (Section 9.6), lower bounds for the sampling instances (Remark 23.9), and the ranks of the queries in
Theorems B and C. -/

public section

namespace QL

namespace Alg

variable {S S' : Interface} {α β σ : Type} {t : Alg S α} {P : S.Query → Prop}

namespace Calls

theorem mono {P' : S.Query → Prop} (h : t.Calls P) (e : ∀ q, P q → P' q) : t.Calls P' :=
  fun a o => h a (o.mono fun q _ => mt (e q))

theorem ask {q : S.Query} (h : P q) : (Alg.ask q).Calls P := fun _ o => o h

theorem bind {k : α → Alg S β} (h : t.Calls P) : (t.bind k).Calls P := fun _ ⟨a, o, _⟩ => h a o

theorem bind_right {k : α → Alg S β} (h : ∀ a, (k a).Calls P) : (t.bind k).Calls P := fun b ⟨a, _, o⟩ => h a b o

theorem step_bind [Enc α] {l} {a : α} {k : α → Alg S β} (h : (k a).Calls P) : ((Alg.step l a).bind k).Calls P :=
  fun b ⟨_, o, o'⟩ => h b (out_step.1 o ▸ o')

theorem hosted_step_bind [Enc α] {l} {a : α} {k : α → Alg S' β} {g : Host S' S σ} {s : σ}
    (h : ((k a).hosted g s).Calls P) : (((Alg.step l a).bind k).hosted g s).Calls P := by
  rintro b ⟨_, ⟨_, ⟨_, -, rfl⟩, rfl⟩, o⟩
  exact h b o

theorem bind_value {a : α} {k : α → Alg S β} (value : t.Plain a) (h : (k a).Calls P) : (t.bind k).Calls P :=
  fun b ⟨_, o, o'⟩ => h b ((value.out ..).1 o ▸ o')

theorem loop {b : σ → Alg S (σ ⊕ α)} {s : σ} (h : (b s).Calls P) : (Alg.loop b s).Calls P := by
  rintro a ⟨s', r, o⟩
  rcases r.cases_head with rfl | ⟨_, o', -⟩
  exacts [h _ o, h _ o']

theorem retry {t : Alg S (Option α)} (h : t.Calls P) : (Alg.retry t).Calls P := fun _ o => h _ (out_retry.1 o)

theorem forEach {l : List β} {s : σ} {f : β → σ → Alg S σ} {x : β} (hx : x ∈ l) (h : ∀ s, (f x s).Calls P) :
    (Alg.forEach l s f).Calls P := fun a o =>
  Sure.forEach (fun u _ => x ∉ u) (by simp) (fun u y v s _ hu s' o => by
    simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨hu, fun e => h s s' (e ▸ o)⟩) a o hx

theorem forEachUntil {l : List β} {s : σ} {f : β → σ → Alg S (σ ⊕ α)} {x : β} (h : (f x s).Calls P) :
    (Alg.forEachUntil (x :: l) s f).Calls P := loop h.bind

theorem subst {P' : S'.Query → Prop} {h : ∀ q : S.Query, Alg S' (S.Answer q)} (ht : t.Calls P)
    (hh : ∀ q, P q → (h q).Calls P') :
    (t.subst h).Calls P' := fun a o => ht a ((out_subst.1 o).mono fun q x o hq => hh q hq x o)

theorem inl {P : (S ⊞ S').Query → Prop} (h : t.Calls fun q => P (.inl q)) : t.inl.Calls P :=
  h.subst fun _ => ask (S := S ⊞ S')

theorem inr {P : (S' ⊞ S).Query → Prop} (h : t.Calls fun q => P (.inr q)) : t.inr.Calls P :=
  h.subst fun _ => ask (S := S' ⊞ S)

theorem answer {t : Alg (S ⊞ S') α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)} (ht : t.Calls (Sum.elim P ⊥)) :
    (t.answer h).Calls P := ht.subst (S := S ⊞ S') fun | .inl _ => ask | .inr _ => False.elim

end Calls

end Alg

namespace Text

open Alg Approx Shape Real Finset Filter

/-! ## The number `m_*` -/

open ModuleLattices (samplingRank)

variable {C' β : ℝ} {C n k : ℕ}

section

/-- PAPER. Section 9.6, ranks: for `k ≤ log^(1/2) 2n` the bound in Theorem A (c) is `exp(C log² 2n) β^C`. -/
theorem bound_le_of_le_sqrt (hC : 2 ≤ C) (hn : 1 ≤ n) (hk : 1 ≤ k) (hβ : 0 ≤ β) (h : k ≤ √(log (2 * n))) :
    2 ^ (C * log (2 * n) ^ 2) * (samplingRank C n k * β) ^ C ≤
      exp ((C + 2 * C ^ 2) * log (2 * n) ^ 2) * β ^ C := by
  have hL := log_two_le_log_two_mul hn
  have hk2 : (k : ℝ) ^ 2 ≤ log (2 * n) := by logs
  have h3 : log (samplingRank C n k) ≤ 2 * C * log (2 * n) ^ 2 :=
    calc _ ≤ C * (k ^ 2 * log (2 * n) + (k ^ 2) ^ 2) := (log_mStar_le_mul hn).trans_eq (by ring)
      _ ≤ C * (log (2 * n) * log (2 * n) + log (2 * n) ^ 2) := by gcongr; exact (log_nonneg one_le_two).trans hL
      _ = _ := by ring
  have first : (2 : ℝ) ^ (C * log (2 * n) ^ 2) ≤ exp (C * log (2 * n) ^ 2) := by logs
  have second : (samplingRank C n k : ℝ) ^ C ≤ exp (2 * C ^ 2 * log (2 * n) ^ 2) := by
    logs [ModuleLattices.mStar_pos (C := C) (k := k) hn]
  rw [mul_pow, ← mul_assoc, add_mul, exp_add]
  gcongr

/-- PAPER. Section 9.6, ranks: for `k > n^(1/3)` we have `k⁴ > k n` and `m_* > 2^(kn)`. -/
theorem two_pow_lt_mStar (hC : 2 ≤ C) (hn : 1 ≤ n) (h : (n : ℝ) ^ (1 / 3 : ℝ) < k) :
    k * n < k ^ 4 ∧ 2 ^ (k * n) < samplingRank C n k := by
  have h2 : k * n < k ^ 4 := by logs
  exact ⟨h2, (Nat.pow_lt_pow_right one_lt_two (h2.trans_le (Nat.le_mul_of_pos_left _ (by omega)))).trans_le
    (Nat.le_mul_of_pos_left _ (by positivity))⟩

/-- PAPER. Section 9.6, ranks: for `k > n^(1/7)` we have `k⁸ > k n`, and the bounds `2^(C' log² m_*) β^C'` exceed
`2^(kn)`. -/
theorem two_pow_lt_quantum (hC : 2 ≤ C) (hn : 1 ≤ n) (hk : 1 ≤ k) (hC' : 1 ≤ C') (hβ : 2 ≤ β)
    (h : (n : ℝ) ^ (1 / 7 : ℝ) < k) :
    k * n < k ^ 8 ∧ 2 ^ (k * n) < 2 ^ (C' * log (samplingRank C n k) ^ 2) * β ^ C' := by
  have h2 : k * n < k ^ 8 := by logs
  have h3 : (k : ℝ) ^ 8 ≤ C' * log (samplingRank C n k) ^ 2 := by logs [(le_log_mStar hn hk hC).2]
  exact ⟨h2, by logs [(k * n : ℝ) < C' * log (samplingRank C n k) ^ 2]⟩

end

/-- PAPER. Section 9.6, ranks: `m_*` is polynomial in `n` if the rank is bounded. -/
theorem mStar_le_pow (C k₀ : ℕ) : ∃ c : ℕ, ∀ n k, 1 ≤ n → 1 ≤ k → k ≤ k₀ → samplingRank C n k ≤ (2 * n) ^ c := by
  refine ⟨C * k₀ ^ 2 + C * k₀ ^ 4, fun n k hn _ hk => (ModuleLattices.mStar_mono hn le_rfl le_rfl hk).trans ?_⟩
  rw [samplingRank, pow_add]
  gcongr
  omega

/-- PAPER. Section 9.6, ranks: for `n = 1` and `k ≥ 2` both kinds of bounds exceed `2^k`. -/
theorem two_pow_lt_of_one (hC : 2 ≤ C) (hC' : 1 ≤ C') (hβ : 2 ≤ β) (hk : 2 ≤ k) :
    2 ^ k < 2 ^ (C * log 2 ^ 2) * (samplingRank C 1 k * β) ^ C ∧
      2 ^ k < 2 ^ (C' * log (samplingRank C 1 k) ^ 2) * β ^ C' := by
  have h (x : ℝ) : ((1 : ℕ) : ℝ) ^ x < k := by
    rw [Nat.cast_one, one_rpow]
    exact_mod_cast hk
  have h1 := (two_pow_lt_mStar hC le_rfl (h _)).2
  have h2 := (two_pow_lt_quantum hC le_rfl (one_le_two.trans hk) hC' hβ (h _)).2
  rw [mul_one] at h1 h2
  exact ⟨by logs [h1], mod_cast h2⟩

private theorem polyLogIn_of_le {F : Filter ℕ} (hF : F ≤ atTop) {k : ℕ → ℕ} {T : ℕ → ℝ}
    (lo : ∀ n, 1 ≤ n → 2 ^ (k n : ℝ) ≤ T n) (h : QuasiPoly F T) : PolyLogIn F k := h.imp fun c h => by
  filter_upwards [h, hF (eventually_ge_atTop 1)] with n h hn
  exact (rpow_le_rpow_left_iff one_lt_two).1 ((lo n hn).trans h)

/-- If `k ≤ log^O(1) n`, then `log m_* ≤ log^O(1) n`. -/
private theorem log_mStar_le_pow {F : Filter ℕ} (hF : F ≤ atTop) {k : ℕ → ℕ} {c : ℕ}
    (h : ∀ᶠ n in F, (k n : ℝ) ≤ log n ^ c) : ∀ᶠ n in F, log (samplingRank C n (k n)) ≤ log n ^ (4 * c + 2) := by
  asymp [fun n => log_mStar_le_mul (C := C) (k := k n) (n := n)]

/-- PAPER. Section 9.6, ranks: the factor `2^(C log² 2n) m_*^C` of the bound in Theorem A (c) is quasi-polynomial in `n`
if and only if `k ≤ log^O(1) n`. The filter `F` may be `atTop`, or its trace on the powers of two. -/
theorem quasiPoly_classical_iff {F : Filter ℕ} (hF : F ≤ atTop) (hC : 2 ≤ C) {k : ℕ → ℕ} (hk : ∀ n, 1 ≤ k n) :
    QuasiPoly F (fun n => 2 ^ (C * log (2 * n) ^ 2) * (samplingRank C n (k n) : ℝ) ^ C) ↔ PolyLogIn F k := by
  refine ⟨polyLogIn_of_le hF fun n hn => ?_, fun ⟨c, h⟩ => ⟨4 * c + 3, ?_⟩⟩
  · have le_log : k n ≤ log (samplingRank C n (k n)) := by logs [(le_log_mStar hn (hk n) hC).2, hk n]
    calc (2 : ℝ) ^ (k n : ℝ) ≤ 1 * (samplingRank C n (k n) : ℝ) ^ C := by logs
      _ ≤ _ := by gcongr; exact one_le_rpow one_le_two (by positivity)
  · asymp [log_mStar_le_pow (C := C) hF h, ModuleLattices.mStar_pos]

/-- PAPER. Section 9.6, ranks, and the introduction to Section 9: the same for the factors `2^(C' log² m_*)` of the
bounds for the quantum algorithms. -/
theorem quasiPoly_quantum_iff {F : Filter ℕ} (hF : F ≤ atTop) (hC : 2 ≤ C) (hC' : 1 ≤ C') {k : ℕ → ℕ}
    (hk : ∀ n, 1 ≤ k n) : QuasiPoly F (fun n => 2 ^ (C' * log (samplingRank C n (k n)) ^ 2)) ↔ PolyLogIn F k := by
  refine ⟨polyLogIn_of_le hF fun n hn => ?_, fun ⟨c, h⟩ => ⟨8 * c + 3, ?_⟩⟩
  · have le_log : k n ≤ log (samplingRank C n (k n)) := by logs [(le_log_mStar hn (hk n) hC).2, hk n]
    exact rpow_le_rpow_of_exponent_le one_le_two (by logs [hk n])
  · asymp [fun n => log_mStar_le_mul (C := C) (k := k n) (n := n)]

/-- PAPER. Section 9.6, ranks: `T(m, β) ≥ 2^(log² m)`, for the function `T` of (1.1). -/
theorem two_rpow_le_time {m β : ℕ} (CT : ℕ) (hm : 1 ≤ m) (hβ : 2 ≤ β) : 2 ^ (logb 2 m ^ 2) ≤ IntLat.TT CT m β := by
  have h2 : 0 ≤ logb 2 (logb 2 (4 * m)) := logb_nonneg one_lt_two (by logs)
  logs [IntLat.TT]

/-- PAPER. Section 9.6, ranks: a constant `C'` for which `2^(C' log² m_*) β^C'` bounds `T(m_*, β)` is at least `1`. -/
theorem one_le_of_time_le {CT : ℕ} (hC : 2 ≤ C) (h : ∀ a k β : ℕ, 1 ≤ k → 2 ≤ β →
    IntLat.TT CT (samplingRank C (2 ^ a) k) β ≤ 2 ^ (C' * log (samplingRank C (2 ^ a) k) ^ 2) *
      (β : ℝ) ^ C') : 1 ≤ C' := by
  by_contra! lt
  obtain ⟨a, ha⟩ := exists_nat_gt (2 / (1 - C'))
  have hn : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have pos := ModuleLattices.mStar_pos (C := C) (k := 1) hn
  have natural : (2 : ℝ) ^ (log (samplingRank C (2 ^ a) 1) ^ 2) ≤ 2 ^ (logb 2 (samplingRank C (2 ^ a) 1) ^ 2) := by logs
  have h1 := (natural.trans (two_rpow_le_time CT pos le_rfl)).trans (h a 1 2 le_rfl le_rfl)
  rw [Nat.cast_ofNat, ← rpow_add two_pos, rpow_le_rpow_left_iff one_lt_two] at h1
  have h2 := (le_log_mStar hn le_rfl hC).1
  have h3 := (le_log_mStar hn le_rfl hC).2
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', log_pow] at h2
  rw [div_lt_iff₀ (by linarith)] at ha
  push_cast at h2 h3
  generalize log (samplingRank C (2 ^ a) 1) = M at *
  have h4 : a / 2 ≤ M ^ 2 := by nlinarith [log_two_gt_d9, a.cast_nonneg (α := ℝ)]
  nlinarith

/-! ## Shapes and dimensions: the Overview on Proposition 21.14, Remark 23.9 -/

theorem OfDim.mono {p p' : ℕ → Prop} (h : ∀ d, p d → p' d) : ∀ q, OfDim p q → OfDim p' q
  | .inl _ => h _
  | .inr _ => id

/-- PAPER. Overview (integral forms), on Proposition 21.14: `λ = 2ν` occurs among the shapes of the square-root step for
`ν`; for the consequence see `Boot.Setting.add_and_root`. -/
theorem exists_shape_eq_add_self {δ : ℕ} (ν : Shape δ) : ∃ α : Path ν ν, α.shape = ν + ν := by
  let α : Path ν ν := ⟨top ν, semistandard_top ν, fun i hi => ν.antitone.add (by
    simpa using (dominant_zero_iff.2 (rfl : top ν = top ν)).2 i hi)⟩
  exact ⟨α, DFunLike.coe_injective (by rw [α.coe_shape, wt_top]; rfl)⟩

section Rule

variable [Part3.Apps] [Pow2Rule]

/-- PAPER. Remark 23.9: `D ≥ M ≥ e^(c_Q) = Θ²²`, `Θ ≥ 2^(δ²) a₀` and `a₀ ≥ (17 N)⁴`; `c_Q = 22 log Θ` is Definition
22.2. -/
theorem le_DOf_chain [Pow2Rule.Sound] {N δ : ℕ} {η : ℚ} (h : ParOk (N, δ, η)) : let Θ := thetaOf N δ (DOf N δ η)
    MOf N δ η ≤ DOf N δ η ∧ exp (22 * log (Θ : ℚ)) ≤ MOf N δ η ∧ exp (22 * log (Θ : ℚ)) = Θ ^ 22 ∧
      2 ^ δ ^ 2 * RankTwo.a0 N ≤ Θ ∧ (17 * N) ^ 4 ≤ RankTwo.a0 N := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast h.1
  have hΘ := near_thetaOf h.1 h.2.1 (four_le_DOf h)
  refine ⟨le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) (setting h).M_le_D, ?_, ?_, ?_, ?_⟩
  · refine (le_log_iff_exp_le (near_MOf h).pos).1 ?_
    have := (setting h).bigL_le_log_M Const.boot_good
    change (setting h).cQ ≤ log (setting h).M
    linarith [(setting h).sq_le_bigL, (setting h).four_le_sq, (setting h).cQ_nonneg]
  · rw [Rat.cast_natCast, show (22 : ℝ) = (22 : ℕ) by norm_num, exp_nat_mul, exp_log hΘ.pos]
  · exact_mod_cast Const.two_pow_mul_le_theta h.1 h.2.1 (four_le_DOf h) (RankTwo.near_a0 h.1) hΘ
  · have six : (6 : ℝ) ≤ Const.Ca := mod_cast Const.six_le_Ca
    have near : Const.Ca * Theta0 N N ^ 4 ≤ RankTwo.a0 N := (RankTwo.near_a0 h.1).le
    have bound : (17 * N : ℝ) ^ 4 ≤ RankTwo.a0 N :=
      calc (17 * N : ℝ) ^ 4 ≤ 6 * (13 * N) ^ 4 := by nlinarith [pow_pos (one_pos.trans_le hN) 4]
        _ ≤ Const.Ca * Theta0 N N ^ 4 := by gcongr; exact le_Theta0 hN hN
        _ ≤ _ := near
    exact_mod_cast bound

/-- PAPER. Remark 23.9, first sentence: the bound `N (2D + 1)^(δ(δ-1)/2)` for the dimensions, whose exponent is the
number of entries below the diagonal, the coordinates on the open cell of the variety of complete flags; for the
dimension of this variety see `Text.hilbert_flagCone`. -/
theorem dim_le [Pow2Rule.Sound] {l δ : ℕ} (U : LatData (EN l) (Fin δ)) {η : ℚ} (h : ParOk (2 ^ l, δ, η)) :
    (approx U η).Asks ⊤ (Sum.elim (OnInstance (2 ^ l * (2 * DOf (2 ^ l) δ η + 1) ^ (δ * (δ - 1) / 2))) ⊤) ∧
      #{p : Fin δ × Fin δ | p.2 < p.1} = δ * (δ - 1) / 2 := by
  refine ⟨(approx_asks U h).mono fun | .inl _ => id | .inr _ => fun _ => trivial, ?_⟩
  have := card_product_filter_lt (s := (univ : Finset (Fin δ)ᵒᵈ))
  rw [Nat.choose_two_right, card_univ, Fintype.card_orderDual, Fintype.card_fin] at this
  exact this

section Even

variable {N k : ℕ} {η : ℚ}


/-- PAPER. Remark 23.9, for `δ = 2k`: `D ≥ 2^(88 k²) (17 N)^88`. -/
theorem pow_mul_pow_le_DOf [Pow2Rule.Sound] (h : ParOk (N, 2 * k, η)) :
    2 ^ (88 * k ^ 2) * (17 * N) ^ 88 ≤ DOf N (2 * k) η := by
  obtain ⟨le_D, le_M, exp_eq, le_Θ, le_a⟩ := le_DOf_chain h
  rw [exp_eq] at le_M
  have chain : ((2 : ℚ) ^ (2 * k) ^ 2 * (17 * N) ^ 4) ^ 22 ≤ DOf N (2 * k) η :=
    calc _ ≤ (thetaOf N (2 * k) (DOf N (2 * k) η) : ℚ) ^ 22 :=
          pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left le_a (by positivity)).trans le_Θ) 22
      _ ≤ MOf N (2 * k) η := mod_cast le_M
      _ ≤ _ := mod_cast le_D
  rw [mul_pow, ← pow_mul, ← pow_mul, show (2 * k) ^ 2 * 22 = 88 * k ^ 2 by ring] at chain
  exact_mod_cast chain

/-- PAPER. Remark 23.9, for `δ = 2k` and `n = 2N`: `D ≥ 2k n^52`. -/
theorem mul_pow_le_DOf [Pow2Rule.Sound] (h : ParOk (N, 2 * k, η)) :
    2 * k * (2 * N) ^ 52 ≤ DOf N (2 * k) η := by
  have rank : 2 * k ≤ 2 ^ (88 * k ^ 2) := (2 * k).lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by nlinarith))
  have degree : (2 * N) ^ 52 ≤ (17 * N) ^ 88 := (Nat.pow_le_pow_left (by omega) 52).trans
    (Nat.pow_le_pow_right (Nat.mul_pos (by norm_num) h.1) (by norm_num))
  exact (Nat.mul_le_mul rank degree).trans (pow_mul_pow_le_DOf h)

/-- Remark 23.9, the inequalities of the last sentence: `N rk L_(D,k) > (D / 2k)^(k²) ≥ n^(52 k²)`. -/
theorem pow_lt_dim [Pow2Rule.Sound] (h : ParOk (N, 2 * k, η)) :
    (DOf N (2 * k) η / (2 * k) : ℚ) ^ k ^ 2 < N * dimV (DOf N (2 * k) η • ω (2 * k) k) ∧
    ((2 * N) ^ (52 * k ^ 2) : ℚ) ≤ (DOf N (2 * k) η / (2 * k) : ℚ) ^ k ^ 2 := by
  have hk : 1 ≤ k := by have : 2 ≤ 2 * k := h.2.1; omega
  have hN : (1 : ℚ) ≤ N := by exact_mod_cast h.1
  refine ⟨lt_of_lt_of_le ?_ (le_mul_of_one_le_left (by positivity) hN), ?_⟩
  · generalize DOf N (2 * k) η = D
    have h1 : #{a : Fin (2 * k) | a.1 < k} = k := by simp [Fin.card_filter_val_lt]; omega
    have h2 : #{b : Fin (2 * k) | k ≤ b.1} = k := by
      have := card_filter_add_card_filter_not (s := univ) fun a : Fin (2 * k) => a.1 < k
      simp only [h1, not_lt, Finset.card_fin] at this
      omega
    calc _ < (1 + D / (2 * k) : ℚ) ^ k ^ 2 := pow_lt_pow_left₀ (by linarith) (by positivity) (by positivity)
      _ = ∏ a : Fin (2 * k) with a.1 < k, ∏ b : Fin (2 * k) with k ≤ b.1, (1 + D / (2 * k) : ℚ) := by
        simp only [prod_const, h1, h2, ← pow_mul, sq]
      _ ≤ _ := by
        rw [dimV_smul_ω]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun a ha =>
          prod_le_prod₀ (fun _ _ => by positivity) fun b hb => ?_
        have h3 : (a : ℚ) < b := by exact_mod_cast (mem_filter.1 ha).2.trans_le (mem_filter.1 hb).2
        have h4 : (b : ℚ) < 2 * k := by exact_mod_cast b.2
        gcongr
        linarith [a.1.cast_nonneg (α := ℚ)]
  · rw [pow_mul]
    gcongr
    rw [le_div_iff₀' (by positivity)]
    exact_mod_cast mul_pow_le_DOf h

end Even

section Calls

variable {l δ : ℕ} (U : LatData (EN l) (Fin δ)) {η : ℚ}

/-- The square-root step for `ν` calls the sampling oracle for the lattice `L_(2ν)`. -/
theorem root_calls (ν : Shape δ) (c : ∀ α : Path ν ν, MForm (EN l) (SST α.shape)) :
    (Square.root U ν c).Calls (OfDim (· = 2 ^ l * dimV (ν + ν))) := by
  obtain ⟨α, e⟩ := exists_shape_eq_add_self ν
  refine .bind_value (Square.plain_rootText U) <| .step_bind <| .step_bind <| .step_bind <| .bind <| .bind <| .bind <|
    .forEach (x := α) (by simp) fun _ => .step_bind <| .bind <|
      .bind_value (Test.plain_instText ..) (.retry (.bind (.ask ?_)))
  exact (NLat.roundInst_D ..).trans (by rw [← dimV_eq_card, e])

variable {g : ℕ}

/-- In every terminating execution of the second stage the square-root step for the shape `(D/2) ω_g` is executed, and
it calls the sampling oracle on an instance of dimension `N rk L_(D,g)`. -/
theorem secondStage_calls [Pow2Rule.Sound] (h : ParOk (2 ^ l, δ, η)) (h0 : 0 < g) (hg : g < δ)
    (O C G : (kitOf U η).Tab (DOf (2 ^ l) δ η)) :
    (secondStage O C G).Calls (fun q => q.1 = (DOf (2 ^ l) δ η / 2) • ω δ g) ∧
      (∀ q : (kitOf U η).rootSig.Query, q.1 = (DOf (2 ^ l) δ η / 2) • ω δ g →
        (rootCall U η q).Calls (OfDim (· = 2 ^ l * dimV (DOf (2 ^ l) δ η • ω δ g)))) := by
  have h4 := four_le_DOf h
  obtain ⟨m, hm⟩ : Even (DOf (2 ^ l) δ η) := (setting h).even_D
  refine ⟨.bind_right fun _ => .forEach (x := DOf (2 ^ l) δ η / 2) (by simp; omega) fun _ =>
    .forEach (x := (DOf (2 ^ l) δ η / 2) • ω δ g) (List.mem_filter.2 ⟨mem_list.2 ?_, ?_⟩) fun _ =>
      .step_bind (.bind_value (plain_rootIn ..) (.bind (.ask rfl))),
      fun q e => (root_calls U q.1 _).mono (OfDim.mono ?_)⟩
  · rw [cols_smul, cols_ω h0 hg.le]; omega
  · simp [(isReduced_ω hg).smul, cols_ω h0 hg.le]
  · rw [e, ← add_smul, show DOf (2 ^ l) δ η / 2 + DOf (2 ^ l) δ η / 2 = DOf (2 ^ l) δ η by omega]
    exact fun _ => id

/-- Approx executes the second stage at least once. -/
theorem approx_calls [Pow2Rule.Sound] (h : ParOk (2 ^ l, δ, η)) (h0 : 0 < g) (hg : g < δ) :
    (approx U η).Calls (Sum.elim (OfDim (· = 2 ^ l * dimV (DOf (2 ^ l) δ η • ω δ g))) ⊥) := by
  refine .step_bind <| .bind_value (Test.plain_scale ..) <| .bind_value (plain_slackText ..) <| .bind_right fun O =>
    .bind_value (plain_initText ..) <|
    .bind (.subst (P := Sum.elim ⊥ fun q => q.1 = (DOf (2 ^ l) δ η / 2) • ω δ g) (.loop ?_) ?_)
  · have : η / (4 * tau δ) < startOf U (U.lat.denScale U.T) := by
      have := (setting h).Astar_lt_one.trans_le ((le_max_left _ _).trans (near_startOf U (U.lat.denScale U.T)).le)
      rw [← cast_astar] at this
      exact_mod_cast this
    refine .step_bind ?_
    rw [ite_eq_left (decide_eq_true this)]
    exact .bind_right fun _ => .bind (.inr (secondStage_calls U h h0 hg ..).1)
  · rintro (q | q) hq
    exacts [hq.elim, .bind_right fun _ => .inl ((secondStage_calls U h h0 hg O O O).2 q hq)]

end Calls

/-- PAPER. Remark 23.9, last sentence, for `δ = 2k`, `N = 2^l` and `n = 2N`: in every terminating execution of the
second stage the square-root step for the shape `(D/2) ω_k` is executed, and it calls the sampling oracle on an instance
of dimension `N rk L_(D,k) > (D / 2k)^(k²) ≥ n^(52 k²)`. -/
theorem secondStage_dim [Pow2Rule.Sound] {l k : ℕ} (U : LatData (EN l) (Fin (2 * k))) {η : ℚ}
    (h : ParOk (2 ^ l, 2 * k, η)) {D : ℕ} (hD : D = DOf (2 ^ l) (2 * k) η) (O C G : (kitOf U η).Tab D) :
    (secondStage O C G).Calls (fun q => q.1 = (D / 2) • ω (2 * k) k) ∧
      (∀ q : (kitOf U η).rootSig.Query, q.1 = (D / 2) • ω (2 * k) k →
        (rootCall U η q).Calls (OfDim (· = 2 ^ l * dimV (D • ω (2 * k) k)))) ∧
      (D / (2 * k) : ℚ) ^ k ^ 2 < (2 ^ l : ℕ) * dimV (D • ω (2 * k) k) ∧
      ((2 * (2 ^ l : ℕ)) ^ (52 * k ^ 2) : ℚ) ≤ (D / (2 * k) : ℚ) ^ k ^ 2 := by
  subst hD
  have hk : 2 ≤ 2 * k := h.2.1
  have calls := secondStage_calls U h (g := k) (by omega) (by omega) O C G
  exact ⟨calls.1, calls.2, pow_lt_dim h⟩

/-- On a lattice of rank `2k` over `𝒪_N`, Approx calls the sampling oracle on an instance of dimension
greater than `n^(52 k²)`, `n = 2N`. -/
theorem approxN_calls [Pow2Rule.Sound] {l k : ℕ} (U : LatData (EN l) (Fin (2 * k))) {η : ℚ}
    (h : ParOk (2 ^ l, 2 * k, η)) :
    (approxN l (2 * k) U η).Calls (OfDim ((2 * 2 ^ l) ^ (52 * k ^ 2) < ·)) := by
  have hk : 2 ≤ 2 * k := h.2.1
  refine (Calls.answer (approx_calls U h (g := k) (by omega) (by omega))).mono (OfDim.mono ?_)
  rintro _ rfl
  exact_mod_cast (pow_lt_dim h).2.trans_lt (pow_lt_dim h).1

end Rule

/-- Find over `𝒪_N` executes Approx at least once if `δ ≥ 2`. -/
theorem find_calls_of [Part3.Apps] {l δ : ℕ} {β : Type} [Enc β] (U : LatData (EN l) (Fin δ)) (tr : Span l δ → β)
    (hδ : 2 ≤ δ) {ap} {P : SamplingAndCoins.Query → Prop} (h : ∀ V, (ap V (1 / 2 ^ l)).Calls P) :
    (U.find tr ap).Calls P := by
  have calls : (U.findCalls tr).Calls (S := SamplingAndCoins ⊞ approxSig l δ) (Sum.elim ⊥ ⊤) := by
    refine .step_bind ?_
    rw [ite_eq_right (by omega)]
    refine .bind_right fun _ => .retry (.bind (.loop (.step_bind ?_)))
    split
    · next empty => exact (Echelon.proper_ne_nil hδ (List.head?_eq_none_iff.1 empty)).elim
    · exact .bind_right fun _ => .bind (.ask trivial)
  exact calls.subst fun | .inl _ => False.elim | .inr V => fun _ => .bind_right fun _ => h V

/-- PAPER. The Overview (Limitations), Sections 9.6 and 12.5 (Parameter sets), from Remark 23.9: on a query of ring
degree `n ≥ 2` and rank `k` Find calls the sampling oracle in dimension greater than `n^(52 k²)`. -/
theorem find_calls [Part3.Apps] {x : FiltQuery} (h : x.Valid) (hk : 1 ≤ x.k) (hn : 2 ≤ x.n) :
    (x.find approxN).Calls (OfDim (x.n ^ (52 * x.k ^ 2) < ·)) := by
  obtain ⟨a, ha⟩ := h.pow_two
  have e : 2 * 2 ^ halfLog x.n = x.n := by
    obtain _ | a := a
    · omega
    · rw [ha, two_pow_halfLog, pow_succ]; omega
  have e' : Given.overRank x.r x.n = 2 * x.k := by
    rw [Given.overRank, h.rank_eq]
    exact Nat.div_eq_of_eq_mul_left (by positivity) (by nlinarith)
  refine .bind_right fun _ => find_calls_of _ _ (by omega) ?_
  generalize Given.overRank x.r x.n = δ at e'
  subst e'
  intro V
  simpa only [e] using approxN_calls V ⟨Nat.one_le_two_pow, by dsimp only; omega, inv_pow_pos_le _⟩

set_option exponentiation.threshold 10400 in
/-- PAPER. Section 9.6 and Section 12.5, parameter sets: `n = 256` and rank `5`, `n^(52 · 5²) = 2^10400`. -/
theorem find_calls_five [Part3.Apps] {x : FiltQuery} (h : x.Valid) (hk : x.k = 5) (hn : x.n = 256) :
    (x.find approxN).Calls (OfDim (2 ^ 10400 < ·)) := by
  have := find_calls h (by omega) (by omega)
  rwa [hk, hn, show 256 ^ (52 * 5 ^ 2) = 2 ^ 10400 from (pow_mul 2 8 _).symm] at this

/-! ## The queries in Theorems B and C -/

/-- Construction 11.13 asks the query `X`, of ring degree `n` and rank `k + 1`. -/
theorem decode_calls {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n k r J : ℕ}
    {q : Given r} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} {τ : Fin r → ℚ} {ϱ : ℝ} {R : ℚ}
    (hq : q.Realizes b Λ ζ) (hΛ : Euclid.IsModLat n k Λ ζ) (hϱ : 0 < ϱ) (hR : ϱ ^ 2 = R) (hJ : 1 ≤ J) :
    (decode n q τ R J).Calls fun x => x.Valid ∧ x.n = n ∧ x.k = k + 1 := by
  have H := hq.decodeData hΛ hJ hϱ hR
  have := H.neZero
  have := (passed_zero (τ := τ) H).query H (Nat.zero_le _)
  refine .bind ?_
  rw [decodeLoop, List.range_succ_eq_map]
  exact .step_bind (.forEachUntil (.step_bind (.bind (.bind (.ask ⟨this.1.1, this.2 rfl⟩)))))

section
open MLWE

variable [radiusTask.Method] (x : ModuleLattices.Numbers) (A : Matrix (Fin x.m) (Fin x.d) (NegacyclicMod x.n x.q))
  (u : Fin x.m → NegacyclicMod x.n x.q)

private theorem radius_pos : 0 < √(radiusTask.run (x.q, x.d, x.m, x.ωsq, x.γ₀, x.η) : ℚ) :=
  have radius := Common.Search.Method.spec (A := radiusTask) _ trivial x rfl
  (mul_pos_iff_of_pos_left (one_pos.trans x.numbers.one_lt_cast)).1 ((mul_pos (exp_pos _)
    (lamq_pos (two_pos.trans_le x.two_le).ne' (one_pos.trans_le x.numbers.one_le))).trans_le radius.1)

/-- The algorithm of Theorem C (a) asks a query of rank `d + m + 1`. -/
private theorem listDecode_calls :
    (listDecode A u x.ωsq x.γ₀ x.η).Calls fun y => y.Valid ∧ y.n = x.n ∧ y.k = x.k + 1 := by
  have : NeZero x.q := ⟨(two_pos.trans_le x.two_le).ne'⟩
  have h := x.numbers
  rintro _ ⟨J, hJ, R, hR, B, hB, X, hX, t, ht, y, hy, -⟩
  rw [Alg.out_step] at hR hB hX ht
  rw [sure_searchJ h.one_lt J hJ, hX, hB] at hy
  have pos : 0 < √R := hR ▸ radius_pos x
  exact decode_calls (realizes_givenA A h.ne_zero h.sq) (isModLat_latA (NeZero.ne _) h.ne_zero A) pos
    (sq_sqrt (sqrt_pos.1 pos).le) (one_le_leastJ h.one_lt_cast) y hy

/-- PAPER. Section 9.6 and Section 12.5, parameter sets: the algorithm of Theorem C (a) computes the canonical
filtration of a module lattice of rank `d + m + 1`. -/
theorem samples_calls (p : ModuleLattices.Samples) : p.text.Calls fun y => y.Valid ∧ y.n = p.1.n ∧ y.k = p.1.k + 1 :=
  .bind (listDecode_calls p.1 _ _)

private theorem listDecode_asks {ans : AllowedAnswers filtSig}
    (correct : ∀ y Y, ans y Y → ModuleLattices.filtrationProblem.IsInstance y →
      ModuleLattices.filtrationProblem.IsSolution y Y) :
    (listDecode A u x.ωsq x.γ₀ x.η).Asks ans (IsDecodingQuery x.n x.k (leastListIndex x.γ₀)) := by
  have : NeZero x.q := ⟨(two_pos.trans_le x.two_le).ne'⟩
  have h := x.numbers
  have radius := radius_pos x
  have asks : (listDecode A u x.ωsq x.γ₀ x.η).Asks filtAns (IsDecodingQuery x.n x.k (leastListIndex x.γ₀)) :=
    asks_searchJ.bind fun _ o => .step_bind ((sure_searchJ h.one_lt _ o).symm ▸
      solutions_asks h.ne_zero h.sq radius (sq_sqrt (sqrt_pos.1 radius).le) (one_le_leastJ h.one_lt_cast))
  exact fun y asked => asks y ((mono_of_asked (ans' := filtAns) fun z asked Y answer =>
    have ⟨valid, pos, _⟩ := asks z asked
    (ModuleLattices.sol_iff valid).1 (correct z Y answer ⟨valid, pos⟩)).2 y asked)

/-- PAPER. Section 9.5, dependence of the statements: `Λ_A`, of ring degree `n` and rank `k`, is not a query of the
algorithm of Theorem C (a). -/
theorem listDecode_asks_other {ans : AllowedAnswers filtSig}
    (correct : ∀ y Y, ans y Y → ModuleLattices.filtrationProblem.IsInstance y →
      ModuleLattices.filtrationProblem.IsSolution y Y) :
    (listDecode A u x.ωsq x.γ₀ x.η).Asks ans fun y => ¬(y.n = x.n ∧ y.k = x.k) := by
  rintro y asked ⟨degree, rank⟩
  obtain ⟨-, larger⟩ | ⟨l, pos, -, smaller, -⟩ := (listDecode_asks x A u correct y asked).2.2
  · omega
  · exact (Nat.div_lt_self Nat.one_le_two_pow (Nat.one_lt_two_pow (by omega))).ne (smaller.symm.trans degree)

/-- PAPER. After Remark 12.11: in Corollary 12.10 the canonical filtrations are those of module lattices of rank
`c' d + 1` and, in smaller ring degrees, at most `2J - 1`. -/
theorem samples_asks_rates (p : ModuleLattices.Samples) {c : ℕ} (hc : 2 ≤ c) (hm : p.1.m = (c - 1) * p.1.d)
    {ans : AllowedAnswers filtSig}
    (correct : ∀ y Y, ans y Y → ModuleLattices.filtrationProblem.IsInstance y →
      ModuleLattices.filtrationProblem.IsSolution y Y) :
    p.text.Asks ans fun y => ModuleLattices.filtrationProblem.IsInstance y ∧
      (y.n = p.1.n ∧ y.k = c * p.1.d + 1 ∨ y.n < p.1.n ∧ y.k ≤ 2 * leastListIndex p.1.γ₀ - 1) := by
  refine ((listDecode_asks p.1 _ _ correct).mono fun y hy =>
    ⟨⟨hy.1, hy.2.1⟩, hy.2.2.imp (.imp_right fun rank => ?_) ?_⟩).bind fun _ _ => .pure
  · rw [rank, ModuleLattices.Numbers.k, hm, add_comm p.1.d, ← add_one_mul, Nat.sub_add_cancel (by omega)]
  · rintro ⟨l, pos, -, degree, rank⟩
    exact ⟨degree ▸ Nat.div_lt_self Nat.one_le_two_pow (Nat.one_lt_two_pow (by omega)), rank⟩

/-- PAPER. Section 9.6 and Section 12.5, parameter sets, for `n = 256` and `d = m = 2`: the algorithm of Theorem C (a)
asks a query of rank `5`, on which Find calls the sampling oracle on an instance of dimension greater than `2^10400`. -/
theorem samples_find_calls [Part3.Apps] (p : ModuleLattices.Samples) (hn : p.1.n = 256) (hd : p.1.d = 2)
    (hm : p.1.m = 2) :
    p.text.Calls fun y => y.k = 5 ∧ y.Valid ∧ (y.find approxN).Calls (OfDim (2 ^ 10400 < ·)) :=
  (samples_calls p).mono fun y ⟨hy, degree, rank⟩ =>
    have five : y.k = 5 := by rw [rank, ModuleLattices.Numbers.k, hd, hm]
    ⟨five, hy, find_calls_five hy five (degree.trans hn)⟩

end

open Euclid

private theorem out_and {S : Interface} {ans : AllowedAnswers S} {ok : S.Query → Prop} {α : Type} {t : Alg S α} {a : α}
    (h : t.Asks ans ok) :
    t.Out ans a → t.Out (fun q x => ans q x ∧ ok q) a :=
  (mono_of_asked_both fun q asked _ _ answer => ⟨answer, h q asked⟩).1 a

private theorem hosted_decode_calls {n r : ℕ} {q : Given r} {τ : Fin r → ℚ} {R : ℚ} {P : FiltQuery → Prop}
    {g : Host filtSig trySig Unit}
    (first : (g ⟨n / 2 ^ 0, _, ((q.kannan n τ (R / (1 : ℕ))).pow (2 ^ 0)).sub ⊤⟩ ()).Calls P) :
    ((decode n q τ R 1).hosted g ()).Calls P := by
  rw [decode, decodeBy, decodeLoop, List.range_succ_eq_map]
  refine .bind (.hosted_step_bind ?_)
  repeat first | exact first | apply Calls.loop | apply Calls.hosted_step_bind | apply Calls.bind

private theorem tryFiltration_calls {N x} {P : FiltQuery → Prop} (hN : 0 < N) (h : P x) :
    (tryFiltration N x).Calls P := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  repeat first | exact Calls.ask (S := trySig) h | apply Calls.loop | apply Calls.bind

/-- In every execution, the decoder in the algorithm of Theorem B (d) has the canonical filtration of a module lattice
of ring degree `n` and rank `k + 1` computed. -/
theorem decoder_calls [lam0Task.Method] {x : DgsQuery} (hx : x.Valid) {l} (t) :
    (x.decoder (l := l) t).Calls fun y => y.Valid ∧ y.n = x.n ∧ y.k = x.k + 1 := by
  have pos := hx.eps_pos
  have small := hx.eps_le
  have execs_pos : 0 < x.execs := Nat.clog_pos one_lt_two <| Nat.lt_ceil.2 <| by
    rw [missBound, Nat.cast_one, lt_div_iff₀ (by positivity)]
    nlinarith
  obtain ⟨_, _, H⟩ := hx.decodeData
  have := H.neZero
  refine .bind_right fun τ =>
    .bind (.bind (.bind (hosted_decode_calls (.bind (tryFiltration_calls execs_pos ?_)))))
  exact ((passed_zero (τ := τ) H).query H (Nat.zero_le _)).imp And.left (· rfl)

/-- The algorithm of Theorem B (b) returns no vectors without executing the algorithm of Theorem B (d) on a module
lattice of ring degree `n` and of a rank between `1` and `k`. -/
theorem sivp_draws [denseTask.Method] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {n k r : ℕ} {q : Given r} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes b Λ ζ)
    (hΛ : IsModLat n k Λ ζ) (hk : 1 ≤ k) (l : List (Fin r → ℤ)) :
    ¬(sivp n q).Out (tryAns.add fun (x : DgsQuery) _ => ¬(x.Valid ∧ x.n = n ∧ 1 ≤ x.k ∧ x.k ≤ k)) (some l) :=
  fun o => by
  have top : ∀ y a, (tryAns.add (S' := dgsSig) fun (x : DgsQuery) _ => ¬(x.Valid ∧ x.n = n ∧ 1 ≤ x.k ∧ x.k ≤ k)) y a →
      (tryAns.add (⊤ : AllowedAnswers dgsSig)) y a
    | .inl _, _, h => h
    | .inr _, _, _ => trivial
  have len := (sivp_sure hq hΛ _ (o.mono top) l rfl).1
  replace o : (sivp n q).Out (tryAns.add fun (x : DgsQuery) _ => ¬x.n = n) (some l) :=
    (out_and (fun y hy => sivp_asks hq hΛ hk y (hy.mono top)) o).mono fun
      | .inl _, _, h => h.1
      | .inr _, _, h => fun e => h.1 ⟨h.2.1, e, h.2.1.pos, h.2.2.2⟩
  obtain ⟨Y, -, ps, -, rest⟩ := out_andThen.1 o
  obtain ⟨ls, o, e⟩ := out_andThen.1 rest
  replace o := out_mapTry o
  cases o with
  | nil =>
    obtain ⟨_, ⟨_, r, o⟩, ⟨⟩⟩ := e
    rcases r.cases_head with rfl | ⟨_, ⟨⟩, -⟩
    cases o
    exact (Nat.mul_pos hk hΛ.pos).ne ((hq.valid hΛ).rank_eq ▸ len)
  | cons o _ =>
    obtain ⟨_, ⟨_, -, rfl⟩, _ | l', o', _, -, e'⟩ := o
    · cases e'
    obtain ⟨_, -, z, o, e⟩ := out_tries (out_inr.1 o')
    generalize 12 * _ = N at o
    cases N with
    | zero =>
      obtain ⟨_, r, o⟩ := o
      rcases r.cases_head with rfl | ⟨_, ⟨⟩, -⟩
      cases o
      cases e
    | succ N =>
      rw [List.replicate_succ] at o
      exact Calls.forEachUntil (S := dgsSig) (P := fun x => x.n = n)
        (.bind (.ask (S := dgsSig) (P := fun x => x.n = n) rfl)) _
        (o.mono fun _ _ h => h)

/-- The algorithm of Theorem B (c) returns no vector without having the canonical filtration of a module lattice of ring
degree `n` and of a rank between `2` and `k + 1` computed. -/
theorem cvp_embeds [denseTask.Method] [halfGapTask.Method] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {n k r : ℕ} {q : Given r} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}
    (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) (hk : 1 ≤ k) (t : Fin r → ℚ) (y) :
    ¬(cvp n q t).Out (AllowedAnswers.add (S' := dgsSig)
      (fun x a => tryAns x a ∧ ¬(x.Valid ∧ x.n = n ∧ 2 ≤ x.k ∧ x.k ≤ k + 1)) ⊤) (some y) := fun o => by
  obtain ⟨_, first, o⟩ := out_andThen.1 o
  obtain rfl := out_first (fun _ _ h => h.1) first
  obtain ⟨_, formed, o⟩ := o
  obtain rfl := out_formTerms formed
  obtain ⟨D, levels, -⟩ := out_andThen.1 o
  replace levels := termOuts_of levels
  have len_pos : 0 < (termPairs (filtrationOf q.G)).length :=
    length_termPairs (hq.map_filtration hΛ.isLat) ▸ hΛ.isLat.len_pos (hΛ.ne_bot hk)
  have level := (List.forall₂_iff_get.1 levels).2 0 len_pos (levels.length_eq ▸ len_pos)
  have reps_pos : 0 < reps (r / n) := Nat.clog_pos one_lt_two (by omega)
  have asks := asks_tried (N := reps (r / n)) (quotLevel_abides t hq hΛ (List.getElem?_eq_getElem len_pos)).asks
  have calls p : ((quotLevel n q t p).attempted (tryFiltration (reps (r / n)))).Calls ⊤ :=
    .bind (.hosted_step_bind (.hosted_step_bind (.hosted_step_bind (.hosted_step_bind
      (.bind (hosted_decode_calls (.bind (tryFiltration_calls reps_pos trivial))))))))
  exact calls _ _ ((out_and (fun y o => asks y (o.mono fun _ _ => And.left)) (out_inl.1 level)).mono
    fun _ _ h _ => h.1.2 h.2)

open ModuleLattices (filtrationProblem IsDgsInput)

/-- PAPER. The Overview (Two algorithms for ideals) and the end of Section 11.2: in Theorem B (b), (c), (d) for `k = 1`
some sampling instances have dimension greater than `n^(52 · 2²) = n^208`. A filtration is answered by "failure" or by
the canonical filtration (`right`); (b) returns nothing without a query to (d) that `decodes`, and (c) nothing without a
query that `finds`. -/
theorem rank_one_calls [Part3.Apps] [lam0Task.Method] [denseTask.Method] [halfGapTask.Method] {F : Type}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n r : ℕ} {q : Given r} {b : Fin r → F}
    {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n 1 Λ ζ) (hn : 2 ≤ n) :
    let right : AllowedAnswers trySig :=
      fun x o => filtrationProblem.IsInstance x → ∀ Y ∈ o, filtrationProblem.IsSolution x Y
    let finds (y : FiltQuery) := y.Valid ∧ (y.find approxN).Calls (OfDim (n ^ 208 < ·))
    let decodes (x : DgsQuery) := ∀ l t, (x.decoder (l := l) t).Calls finds
    (∀ l, ¬(sivp n q).Out (right.add fun x _ => ¬decodes x) (some l)) ∧
    (∀ t y, ¬(cvp n q t).Out (AllowedAnswers.add (S' := dgsSig) (fun x o => right x o ∧ ¬finds x) ⊤) (some y)) ∧
    ∀ x, IsDgsInput x → x.n = n → x.r = n → decodes x := by
  intro right finds decodes
  have find (y : FiltQuery) (valid : y.Valid) (degree : y.n = n) (rank : y.k = 2) : finds y :=
    ⟨valid, by simpa [degree, rank] using find_calls valid (by omega) (by omega)⟩
  have decoder (x : DgsQuery) (valid : x.Valid) (degree : x.n = n) (rank : x.k = 1) : decodes x :=
    fun _ t => (decoder_calls valid t).mono fun y ⟨valid', degree', rank'⟩ => find y valid' (by omega) (by omega)
  refine ⟨fun l o => ?_, fun t y o => ?_, fun x input degree rank => decoder x (isDgsInput_iff.1 input) degree ?_⟩
  · have known := out_tryAns (P := ⊤) (a := fun x _ => ¬decodes x) (sivp_asks hq hΛ le_rfl)
      (o.mono fun | .inl _, _, h => ⟨h, trivial⟩ | .inr _, _, h => h)
    refine sivp_draws hq hΛ le_rfl l (known.mono ?_)
    rintro (x | x) a h
    · exact h.1
    · exact fun ⟨valid, degree, _, _⟩ => h (decoder x valid degree (by omega))
  · refine cvp_embeds hq hΛ le_rfl t y ((out_tryAns (cvp_asks t hq hΛ le_rfl) o).mono ?_)
    rintro (x | x) a h
    · exact ⟨h.1, fun ⟨valid, degree, _, _⟩ => h.2 (find x valid degree (by omega))⟩
    · exact h
  · rw [DgsQuery.k, degree, rank, Nat.div_self (by omega)]

/-- PAPER. Section 13.3, "Terms and quotients", first item: the terms and the quotients of the canonical filtration are
given by `poly(β)` bits. That they are module lattices is `ModuleLattices.terms_isModLat`. -/
theorem exists_bitlen_terms_le : ∃ C : ℕ, ∀ x Y, filtrationProblem.IsInstance x → filtrationProblem.IsSolution x Y →
    ∀ W ∈ Y, leafCount (x.q.onTerm W, x.q.over W) ≤ (leafCount x + 2) ^ C := by
  let Γ : Ctx := ⟨{x : FiltQuery // x.Valid}, fun x => enc x.1, fun x => leafCount x.1⟩
  have query : Poly Γ fun x => x.1 := ⟨.inp, .sz⟩
  obtain ⟨_, bound, small⟩ := Small.termsQuotients (FiltQuery.poly_q query) fun x => x.2.posDef
  obtain ⟨C, le⟩ := bound.exists_le
  exact ⟨C, fun x Y hx sol W hW =>
    (small ⟨x, hx.1⟩ _ ⟨W, (ModuleLattices.sol_iff hx.1).1 sol ▸ hW, rfl⟩).trans (le ⟨x, hx.1⟩)⟩

/-- PAPER. After Lemma 11.5, representation of sublattices: the terms of the canonical filtration, in Hermite normal
form, are given by `poly(β)` bits. A lattice is a module lattice of ring degree `1`. -/
theorem exists_bitlen_term_le : ∃ C : ℕ, ∀ x Y, filtrationProblem.IsInstance x → filtrationProblem.IsSolution x Y →
    ∀ W ∈ Y, leafCount W ≤ (leafCount x + 2) ^ C := by
  let Γ : Ctx := ⟨{x : FiltQuery // x.Valid}, fun x => enc x.1, fun x => leafCount x.1⟩
  have query : Poly Γ fun x => x.1 := ⟨.inp, .sz⟩
  obtain ⟨_, bound, small⟩ := Small.filtrationOf (Given.poly_G (FiltQuery.poly_q query)) fun x => x.2.posDef
  obtain ⟨C, le⟩ := bound.exists_le
  exact ⟨C, fun x Y hx sol W hW =>
    (leafCount_le_of_mem hW).trans ((small ⟨x, hx.1⟩ Y ((ModuleLattices.sol_iff hx.1).1 sol)).trans (le ⟨x, hx.1⟩))⟩

/-- PAPER. Text after Theorem B, part (a), and Section 11.2, «Ideals», for `k = 1`: Find is executed only on module
lattices of ring degree at most `n` and rank at most `k_*`. -/
theorem decodeBelow_calls_within [gapTask.Method] {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {n k r : ℕ} {q : Given r} {b : Fin r → F} {Λ : Submodule ℤ F} {ζ : F ≃ₗᵢ[ℝ] F}
    (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) (hk : 1 ≤ k) {γ : ℚ} (hγ : 1 < γ) (t : Fin r → ℚ) :
    (decodeBelow n q t γ).Asks (fun x Y => filtrationProblem.IsInstance x → filtrationProblem.IsSolution x Y)
      fun y => filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ decodingRank k γ := by
  intro y asked
  have within := decodeBelow_within (τ := t) hq hΛ hγ hk
  have call := within y ((mono_of_asked ?_).2 y asked)
  · exact ⟨⟨call.1, call.2.1⟩, call.2.2⟩
  · exact fun z asked _ answer =>
      (ModuleLattices.sol_iff (within z asked).1).1 (answer ⟨(within z asked).1, (within z asked).2.1⟩)

/-- PAPER. Text after Theorem B, by Theorem A (c): on a module lattice of ring degree at most `n` and rank at most `k`,
Find calls the oracle of (Sampler) on sampling instances of dimension at most `m_*`. -/
theorem exists_find_asks : ∃ C : ℕ, ∀ [Part3.Apps] (n k : ℕ) (x : FiltQuery) (h : x.Valid), 1 ≤ x.k → x.n ≤ n →
    x.k ≤ k → (x.find approxN).Asks ⊤ (OnInstance (ModuleLattices.samplingRank C n k)) :=
  ⟨_, fun _ _ _ h pos degree rank => (FiltQuery.Within.findsOn ⟨h, pos, degree, rank⟩).2⟩

/-- PAPER. Text after Theorem B, parts (b), (c), (d): Find is executed only on module lattices of ring degree at most
`n` and rank at most `k_* = k + 1` (`within`), by the algorithm itself or by the decoder of part (d). A filtration is
answered by "failure" or by the canonical filtration (`right`). -/
theorem calls_within [lam0Task.Method] [denseTask.Method] [halfGapTask.Method] {F : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n k r : ℕ} {q : Given r} {b : Fin r → F} {Λ : Submodule ℤ F}
    {ζ : F ≃ₗᵢ[ℝ] F} (hq : q.Realizes b Λ ζ) (hΛ : IsModLat n k Λ ζ) (hk : 1 ≤ k) :
    let right : AllowedAnswers trySig :=
      fun x o => filtrationProblem.IsInstance x → ∀ Y ∈ o, filtrationProblem.IsSolution x Y
    let within (y : FiltQuery) := filtrationProblem.IsInstance y ∧ y.n ≤ n ∧ y.k ≤ k + 1
    let decodes (x : DgsQuery) := ∀ l t, (x.decoder (l := l) t).Asks right within
    (sivp n q).Asks (right.add ⊤) (Sum.elim within decodes) ∧
    (∀ t, (cvp n q t).Asks (right.add ⊤) (Sum.elim within decodes)) ∧
    ∀ x, IsDgsInput x → x.n ≤ n → x.r / x.n ≤ k → decodes x := by
  intro right within decodes
  have known {y} (hy : FiltQuery.Within n (k + 1) y) (o) (answer : right y o) : tryAns y o :=
    fun Y hY => (ModuleLattices.sol_iff hy.1).1 (answer ⟨hy.1, hy.2.1⟩ Y hY)
  have inside {y} (hy : FiltQuery.Within n (k + 1) y) : within y := ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩
  have decoder {x} (hx : DgsQuery.Within x n k) : decodes x := fun _ t y asked => inside (hx.decoder_asks t y
    ((mono_of_asked fun z asked => known (hx.decoder_asks t z asked)).2 y asked))
  have both {α : Type} {t : Alg Both α} (asks : t.Asks (tryAns.add ⊤) (Both.Within n k)) :
      t.Asks (right.add ⊤) (Sum.elim within decodes) := fun y asked => by
    have call := asks y ((mono_of_asked (ans' := tryAns.add ⊤) ?_).2 y asked)
    · obtain y | y := y
      exacts [inside call, decoder call]
    · rintro (z | z) asked
      exacts [known (asks _ asked), fun _ => id]
  exact ⟨both (sivp_asks hq hΛ hk), fun t => both (cvp_asks t hq hΛ hk),
    fun x input degree rank => decoder ⟨isDgsInput_iff.1 input, degree, rank⟩⟩

end Text

end QL
