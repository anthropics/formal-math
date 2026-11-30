/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P03
public import QL.P03.Levels.Lwe
import QL.Papers.P03Basic
import QL.P03.OneConstant
import QL.P03.Side.PartTwo
import QL.P03.Sivp.FromSvp
import QL.P03.Sivp.FromSis
import QL.P03.Limits.Equivalence
import QL.Num.Logs.Basic

/-! # Paper 3, Sections 14 to 18: the minimal statements follow from the end theorems -/

public section

namespace QL.P03

open QL.Common Real

/-- The algorithms of Theorem B and Remark 18.7 in all forms. -/
private theorem exists_B {ξ : ℝ} (hξ : ξ ∈ Set.Ico (1 : ℝ) 2) : ∃ c : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
    ∃ A A' : Both, ∀ (a : LweArgs) (n : ℕ) (V : Common.QuantumCircuit 𝒢.Gate), a.Broken V →
      let solves (A : Both) := A.AllSolve (a.scale n) a V ((n * a.m / a.δ) ^ c) (SIVP n (a.factor cB n)) n
      (a.InRange ξ cB n cB → solves A) ∧ (a.InRange' ξ cB n cB → solves A') := by
  obtain ⟨i, level⟩ := exists_isLevel hξ.2
  refine ⟨2 * eB i, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨r, s, d, powers⟩ := exists_sivpFromLWE_level 𝒢.Gate i
  obtain ⟨_, _, _, r', t, d', moduli⟩ := exists_allModuli_level 𝒢.Gate i
  obtain ⟨_, _, _, _, -, -, -, powers⟩ := (powers ξ hξ.1 level).oneConstant hξ.1
  obtain ⟨_, _, _, -, -, moduli⟩ := (moduli ξ hξ.1 level).oneConstant hξ.1
  refine ⟨.made r s d, .made r' t d', fun a n V broken => ⟨fun range φ => ?_, fun range φ => ?_⟩⟩
  · obtain ⟨_, solves⟩ := powers φ
    exact (solves a n V range broken).1
  · obtain ⟨_, -, solves⟩ := moduli φ
    exact (solves a n V range broken).1

theorem theorem_B_detailed : Theorem_B_detailed := fun ξ hξ =>
  have ⟨c, all⟩ := exists_B hξ
  ⟨cB, by decide, c, fun 𝒢 standard =>
    have ⟨A, A', solves⟩ := all 𝒢 standard
    ⟨A.forms, A'.forms, fun k m q p n α δ solver V two_le attacks =>
      have ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
      have ⟨powers, moduli⟩ := solves ⟨k, m, q, p, α, δ, solver⟩ n V broken
      ⟨fun l power noise rank => (powers ⟨valid, two_le, l, power, noise, rank⟩).forms,
        fun noise rank => (moduli ⟨valid, two_le, noise, rank⟩).forms⟩⟩⟩

section
variable {a : LweArgs} {ξ : ℝ} {B C n : ℕ} (valid : LweArgs.Valid a) (two_le : 2 ≤ n) (pos : 1 ≤ B) (le : B ≤ C)
include valid two_le pos le

omit valid two_le pos in
private theorem bigQ_le : a.bigQ B n ≤ a.bigQ C n := by
  unfold LweArgs.bigQ
  gcongr

/-- A larger constant makes the range of ranks smaller. -/
private theorem rank_le (hξ : 0 ≤ ξ) {x : ℝ} (hx : 0 ≤ x) :
    ξ * (x / logb 2 (a.bigQ C n / a.α) - C * √n) ≤ ξ * (x / logb 2 (a.bigQ B n / a.α) - B * √n) := by
  have ⟨α_pos, α_lt⟩ := valid.α_mem
  have one_le := valid.one_le_bigQ two_le (C := B) (mod_cast pos)
  have lg_pos : 0 < logb 2 (a.bigQ B n / a.α) := logb_pos one_lt_two ((one_lt_div α_pos).2 (α_lt.trans_le one_le))
  have lg_le : logb 2 (a.bigQ B n / a.α) ≤ logb 2 (a.bigQ C n / a.α) :=
    logb_le_logb_of_le one_lt_two (by positivity) (by gcongr; exact bigQ_le le)
  gcongr

omit two_le pos in
private theorem sub_factor : (SIVP n (a.factor C n)).Sub (SIVP n (a.factor B n)) := by
  have := valid.α_mem.1
  refine sub_SIVP ?_
  unfold LweArgs.factor
  gcongr

end

theorem theorem_B : Theorem_B := by
  intro ξ hξ
  obtain ⟨c, all⟩ := exists_B hξ
  have pos : 1 ≤ cB := by decide
  refine ⟨max cB c, le_max_of_le_left pos, fun 𝒢 standard => ?_⟩
  obtain ⟨A, _, solves⟩ := all 𝒢 standard
  refine ⟨A.R₀, A.e₀, fun k m l p n α δ solver V two_le noise rank attacks => ?_⟩
  obtain ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
  let a : LweArgs := ⟨k, m, 2 ^ l, p, α, δ, solver⟩
  have range : a.InRange ξ cB n cB := ⟨valid, two_le, l, rfl, (bigQ_le (a := a) (le_max_left ..)).trans noise,
    rank.trans (rank_le (a := a) valid two_le pos (le_max_left ..) (zero_le_one.trans hξ.1) (by positivity))⟩
  exact ((solves a n V broken).1 range).byCalls (sub_factor (a := a) valid (le_max_left ..))
    (LweArgs.Valid.pow_le (a := a) valid two_le (le_max_right ..))

theorem overview_moduli : Overview_moduli := by
  intro ξ hξ
  obtain ⟨c, all⟩ := exists_B hξ
  have pos : 1 ≤ cB := by decide
  refine ⟨max cB c, le_max_of_le_left pos, fun 𝒢 standard => ?_⟩
  obtain ⟨_, A, solves⟩ := all 𝒢 standard
  refine ⟨A.R₀, A.e₀, fun k m q p n α δ solver V two_le noise rank attacks => ?_⟩
  obtain ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
  let a : LweArgs := ⟨k, m, q, p, α, δ, solver⟩
  have noise : n * a.bigQ cB n ≤ a.α * a.q :=
    (mul_le_mul_of_nonneg_left (bigQ_le (le_max_left ..)) n.cast_nonneg).trans noise
  have ratio : (1 : ℝ) ≤ q / n := by
    have one_le := LweArgs.Valid.one_le_bigQ (a := a) valid two_le (C := cB) (mod_cast pos)
    have lt := (LweArgs.Valid.α_mem (a := a) valid).2
    exact (one_le_div (by positivity)).2 (((le_mul_of_one_le_right n.cast_nonneg one_le).trans noise).trans
      (mul_le_of_le_one_left q.cast_nonneg lt.le))
  exact ((solves a n V broken).2 ⟨valid, two_le, noise, rank.trans (rank_le (a := a) valid two_le pos (le_max_left ..)
    (zero_le_one.trans hξ.1) (mul_nonneg k.cast_nonneg (logb_nonneg one_lt_two ratio)))⟩).byCalls
      (sub_factor (a := a) valid (le_max_left ..)) (LweArgs.Valid.pow_le (a := a) valid two_le (le_max_right ..))

/-- The algorithm also solves an easier problem, within a larger bound for the number of calls. -/
private theorem TiedForms.Solves.of_sub {𝒢 : GateSet} {X I : Type} {O : I → Type} [Enc X] [Enc I] [∀ x, Enc (O x)]
    {A : TiedForms} {u n : ℕ} {a : X} {V : Common.QuantumCircuit 𝒢.Gate} {Q Q' : ℝ} {S S' : Search I O}
    (h : A.Solves u a V Q S n) (easier : S'.Sub S) (le : Q ≤ Q') : A.Solves u a V Q' S' n := fun x hx =>
  have ⟨μ, ⟨calls, imitates⟩, wins, finds⟩ := h x (easier x hx).1
  ⟨μ, ⟨calls.mono le, imitates⟩, wins.trans (easier.wins_le hx _),
    QuantumTime.mono finds le_rfl (fun _ => .imp fun y => .imp_right ((easier x hx).2 y)) le_rfl⟩

/-- Both sets of hypotheses in `Theorem_B_asymptotic` imply those of Theorem B, for `ξ` close to `2`. -/
private theorem exists_inRange {ε B : ℝ} (pos : 0 < ε) (le_one : ε ≤ 1) (hB : 1 ≤ B) (c : ℕ) :
    ∀ᶠ C : ℕ in Filter.atTop, ∀ (a : LweArgs) (l n : ℕ), a.Valid → a.q = 2 ^ l → C ≤ n → a.PolyBounded c n →
      C * n ^ (5 / 2 : ℝ) * log n ≤ a.α * a.q ∧ n ≤ (2 - ε) * (a.k * l / (lgInv a.α + 5 / 2 * logb 2 n)) ∨
        n ^ C ≤ 1 / a.α ∧ n ^ C ≤ a.α * a.q ∧ n ≤ (2 - ε) * (a.k * l / lgInv a.α) → a.InRange (2 - ε / 16) B n := by
  obtain ⟨n₀, table⟩ := Filter.eventually_atTop.1 (LweArgs.eventually_inRange hB c.cast_nonneg pos le_one)
  have large (x : ℝ) : ∀ᶠ C : ℕ in Filter.atTop, x ≤ C := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [Filter.eventually_ge_atTop n₀, Filter.eventually_ge_atTop 6, large (B * (2 * c + 1)),
    large ((8 * cSlack / (ε / 2)) ^ 2), large (48 / (ε / 2))]
    with C late six factor slack ratio a l n valid power le poly h
  have two_le : 2 ≤ n := by omega
  have le' : (C : ℝ) ≤ n := mod_cast le
  obtain ⟨modulus, rank⟩ | ⟨noise, modulus, rank⟩ := h
  · refine table n (late.trans le) a l _ valid power poly (by linarith) (le_trans ?_ modulus) rank
    refine (LweArgs.bigQ_le_log valid hB poly two_le).trans ?_
    have : B * √(2 * c + 1) ≤ C := le_trans (by gcongr; logs) factor
    rw [mul_right_comm]
    gcongr
  · have lg (x : ℝ) (hx : (n : ℝ) ^ C ≤ x) : C * logb 2 n ≤ logb 2 x := by
      rw [← logb_pow]
      exact logb_le_logb_of_le one_lt_two (by positivity) hx
    have lg_nonneg : 0 ≤ logb 2 n := logb_nonneg one_lt_two (mod_cast one_le_two.trans two_le)
    refine (LweArgs.inRange_of_largeLogs (η := ε / 2) valid power hB c.cast_nonneg (by positivity) (by linarith)
      (by linarith) two_le (max_le (factor.trans le') (slack.trans le')) poly
      ⟨le_trans (by gcongr) (lg _ (mod_cast noise)), le_trans (by gcongr; exact_mod_cast six) (lg _ (mod_cast modulus))⟩
      (rank.trans_eq ?_)).1
    rw [rankStar, power, Nat.cast_pow, logb_pow, Nat.cast_ofNat, logb_self_eq_one one_lt_two]
    ring

theorem theorem_B_asymptotic : Theorem_B_asymptotic := by
  rintro ε ⟨pos, le_one⟩
  obtain ⟨i, level⟩ := exists_isLevel (ξ := 2 - ε / 16) (by linarith)
  have one_le : (1 : ℝ) ≤ cB := mod_cast (by decide : 1 ≤ cB)
  choose constant large using fun c => ((exists_inRange pos le_one one_le c).and
    ((Filter.eventually_ge_atTop 2).and ((Filter.eventually_ge_atTop (cB * (2 * c + 1))).and
      (Filter.eventually_ge_atTop ((2 * c + 1) * (2 * eB i)))))).exists
  refine ⟨constant, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨r, s, d, solves⟩ := exists_sivpFromLWE_level 𝒢.Gate i
  obtain ⟨_, _, _, _, -, -, -, solves⟩ := solves _ (by linarith) level
  obtain ⟨_, calls⟩ := solves .templates
  obtain ⟨_, solves⟩ := solves .compiled
  refine ⟨(Both.made r s d).forms,
    fun c k m l p n α δ solver V le samples success attacks h => ?_⟩
  obtain ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
  obtain ⟨range, two, factor, exponent⟩ := large c
  generalize constant c = C at *
  let a : LweArgs := ⟨k, m, 2 ^ l, p, α, δ, solver⟩
  have poly : a.PolyBounded c n := ⟨mod_cast samples, mod_cast success⟩
  have inRange := range a l n valid rfl le poly h
  have one_le_n : (1 : ℝ) ≤ n := mod_cast one_le_two.trans (two.trans le)
  have easier : (SIVP n (C * √(log n) * n ^ (5 / 4 : ℝ) * α ^ (-1 / 2 : ℝ))).Sub (SIVP n (a.factor cB n)) := by
    refine sub_SIVP ((LweArgs.factor_le_log (a := a) valid one_le poly (two.trans le)).trans ?_)
    have α_pos : (0 : ℝ) < α := mod_cast valid.2.2.2.1
    have root_le : √(2 * c + 1 : ℝ) ≤ 2 * c + 1 := by logs
    have : cB * √(2 * c + 1 : ℝ) ≤ C := (mul_le_mul_of_nonneg_left root_le (by positivity)).trans (mod_cast factor)
    rw [sqrt_mul (by positivity), ← mul_assoc]
    gcongr
  have fewer : (n * m / δ : ℝ) ^ (2 * eB i) ≤ n ^ C := by
    have δ_pos : (0 : ℝ) < δ := mod_cast valid.2.2.2.2.2.1
    have base : (n * m / δ : ℝ) ≤ n ^ (2 * c + 1) := by
      rw [div_eq_mul_one_div, show (n : ℝ) ^ (2 * c + 1) = n * n ^ c * n ^ c by ring]
      gcongr
      exacts [mod_cast samples, mod_cast success]
    exact (pow_le_pow_left₀ (by positivity) base _).trans (pow_mul (n : ℝ) .. ▸ pow_le_pow_right₀ one_le_n exponent)
  exact ((calls a n V inRange broken).1.forms (solves a n V inRange broken).1).of_sub easier fewer

private theorem transference_eq : Transference = TransferUpTo := rfl

/-- The two forms of an algorithm as in Definition 15.2, with a larger exponent. -/
private theorem TransfersWithin.forms {𝒢 : GateSet} {C d c nb : ℕ} {R : Both} {a : LweArgs} {A H : ℝ} {T T'}
    {V : Common.QuantumCircuit 𝒢.Gate} (h : @TransfersWithin 𝒢.Gate _ _ _ .templates C d R a nb A H T)
    (h' : @TransfersWithin 𝒢.Gate _ _ _ .compiled C d R a nb A H T') (valid : a.Valid) (test : a.solver = false)
    (broken : a.Broken V) (hc : d ≤ c) (x : TransQ) (pos : 1 ≤ x.1) (le : x.1 ≤ nb)
    (basis : HasIndependentColumns x.2.1) (level : 0 < x.2.2) :
    let task := TransferUpTo (C * nb * √(a.ell nb) / a.α) (C * √(nb * a.ell nb)) A H nb
    ∃ μ, R.forms.Returns (a.scale nb) ((a, nb), x) V ((nb * a.m / a.δ) ^ c) μ ∧ (task.IsInstance x →
      1 / 2 ≤ task.wins x μ ∧ FindsInTime (Y := Option _) R.forms.P R.forms.e (a.scale nb) (((a, nb), x), V)
        (∃ y ∈ ·, task.IsSolution x y) (1 / 2)) := by
  obtain ⟨-, m_pos, -, -, -, δ_pos, δ_le⟩ := valid
  have more : (nb * a.m / a.δ : ℝ) ^ d ≤ (nb * a.m / a.δ : ℝ) ^ c := by
    refine pow_le_pow_right₀ ((one_le_div (mod_cast δ_pos)).2 (le_trans (b := 1) (mod_cast δ_le) ?_)) hc
    exact_mod_cast Nat.mul_pos (pos.trans le) m_pos
  have ⟨solves, halts⟩ := h V test broken
  have ⟨solves', halts'⟩ := h' V test broken
  have ⟨μ, _, returns⟩ := (halts x pos le basis level).1
  have ⟨_, _, returns'⟩ := (halts' x pos le basis level).1
  have ⟨⟨calls, imitates⟩, _⟩ := returns.forms returns'
  refine ⟨μ, ⟨calls.mono more, imitates⟩, fun inst => ?_⟩
  have ⟨_, wins, again⟩ := solves x inst
  have ⟨_, wins', again'⟩ := solves' x inst
  have ⟨both, finds⟩ := again.forms again'
  exact ⟨both.1.unique calls ▸ wins, (finds _).mono le_rfl le_rfl wins'⟩

theorem theorem_16_3 : Theorem_16_3 := by
  unfold Theorem_16_3
  rw [transference_eq]
  obtain ⟨i, level⟩ := exists_isLevel one_lt_two
  refine ⟨cLv, max (2 * eLv) (2 * eB i), fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨r, s, d, _, -, powers⟩ := exists_transferFromLWE 𝒢.Gate
  obtain ⟨r', t, d', _, _, _, moduli⟩ := exists_allModuli_level 𝒢.Gate i
  obtain ⟨_, _, _, -, -, moduli⟩ := moduli 1 le_rfl level
  obtain ⟨_, powersCalls⟩ := powers .templates
  obtain ⟨_, moduliCalls, -⟩ := moduli .templates
  obtain ⟨_, powers⟩ := powers .compiled
  obtain ⟨_, moduli, -⟩ := moduli .compiled
  refine ⟨(Both.made r s d).forms, (Both.made r' t d').forms, fun k m q p nb α δ V large attacks => ?_⟩
  obtain ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
  replace large : nLv ≤ nb := le_trans (by decide) large
  exact ⟨fun l power lt => (powersCalls ⟨k, m, q, p, α, δ, false⟩ l nb valid power large lt).forms
      (powers ⟨k, m, q, p, α, δ, false⟩ l nb valid power large lt) valid rfl broken (le_max_left ..),
    fun lt => (moduliCalls ⟨k, m, q, p, α, δ, false⟩ nb valid large lt).forms
      (moduli ⟨k, m, q, p, α, δ, false⟩ nb valid large lt) valid rfl broken (le_max_right ..)⟩

theorem theorem_18_6 : Theorem_18_6 := by
  rintro ξ ⟨one_le, lt⟩
  obtain ⟨i, level⟩ := exists_isLevel lt
  obtain ⟨s, solves⟩ := exists_sivpByTransfer_level i
  obtain ⟨untold, _, _, -, solves⟩ := (solves ξ one_le level).oneConstant one_le le_rfl
  refine ⟨_, s.oalg, untold, fun nb hnb g hg g' hg' A H a floor hH 𝒪 h𝒪 n pos le hA B basis =>
    (solves nb hnb g g' hg hg' A H a ?_ hH 𝒪 h𝒪 n pos le hA B basis).1⟩
  cases a <;> exact floor

/-- The algorithms of Proposition 16.5 in all forms. -/
private theorem exists_minimaAll {𝒢 : GateSet} (standard : 𝒢.Standard) : ∃ A A' : Both,
    ∀ (a : LweArgs) (l n : ℕ) (V : Common.QuantumCircuit 𝒢.Gate), let γ := cMin * n ^ (3 / 2 : ℝ) * a.ell n / a.α
      a.Valid → a.q = 2 ^ l → cMin ≤ n → cMin * n * √(a.ell n) ≤ a.α * a.q →
      n * logb 2 (cMin * n * √(a.ell n) / a.α) ≤ a.k * l → a.Broken V →
      A.AllSolve (a.scale n) a V ((n * a.m / a.δ) ^ cMin) (MinimaFiltration n γ) n ∧
        A'.AllSolve (a.scale n) a V ((n * a.m / a.δ) ^ cMin) (SVP n γ) n := by
  have := standard.turned
  obtain ⟨r, s, d, minima⟩ := exists_minimaFromLWE 𝒢.Gate
  obtain ⟨r', t, d', shortest⟩ := exists_svpFromLWE 𝒢.Gate
  obtain ⟨_, _, -, -, minima⟩ := minima.oneConstant (by decide) (by decide) (by decide)
  obtain ⟨_, _, -, -, shortest⟩ := shortest.oneConstant (by decide) (by decide) (by decide)
  refine ⟨.made r s d, .made r' t d', fun a l n V valid power large noise rank broken => ⟨fun φ => ?_, fun φ => ?_⟩⟩
  · obtain ⟨_, solves⟩ := minima φ
    exact (solves a l n V valid power large noise rank broken).1
  · obtain ⟨_, solves⟩ := shortest φ
    exact (solves a l n V valid power large noise rank broken).1

theorem proposition_16_5_detailed : Proposition_16_5_detailed := ⟨cMin, cMin, fun _ standard =>
  have ⟨A, A', solves⟩ := exists_minimaAll standard
  ⟨A.forms, A'.forms, fun k m l p n α δ solver V large noise rank attacks =>
    have ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
    (solves ⟨k, m, 2 ^ l, p, α, δ, solver⟩ l n V valid rfl large noise rank broken).imp (·.forms) (·.forms)⟩⟩

theorem proposition_16_5 : Proposition_16_5 := ⟨cMin, fun _ standard =>
  have ⟨A, _, solves⟩ := exists_minimaAll standard
  ⟨A.R₀, A.e₀, fun k m l p n α δ solver V large noise rank attacks =>
    have ⟨valid, broken⟩ := attacksLWE_iff.1 attacks
    (solves ⟨k, m, 2 ^ l, p, α, δ, solver⟩ l n V valid rfl large noise rank broken).1.byCalls (.refl _) le_rfl⟩⟩

theorem corollary_18_9_detailed : Corollary_18_9_detailed := by
  obtain ⟨e₁, sizes₁⟩ := exists_svpSizes
  obtain ⟨e₂, sizes₂⟩ := SvpDom.exists_sizes
  refine ⟨max cSivpSvp (e₂ * e₁), fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨r, s, d, _, _, _, _, _, -, -, solves⟩ := exists_sivpFromSVP 𝒢.Gate e₁ e₂ sizes₁ sizes₂
  refine ⟨(Both.made r s d).forms, fun n γ V large one_le solver B basis => ?_⟩
  obtain ⟨_, templates⟩ := solves .templates
  obtain ⟨_, compiled⟩ := solves .compiled
  obtain ⟨μ, wins, returns⟩ := (templates n γ V large one_le solver B basis).1
  obtain ⟨_, wins', finds, _, calls, near⟩ := (compiled n γ V large one_le solver B basis).1
  have same := (calls_of_coherent calls).unique (calls_of_coherent returns)
  exact ⟨μ, calls_of_coherent returns, imitates_of_near finds (same ▸ near), wins,
    FindsInTime.mono (finds _) le_rfl le_rfl wins'⟩

theorem corollary_18_9 : Corollary_18_9 := by
  obtain ⟨e₁, sizes₁⟩ := exists_svpSizes
  obtain ⟨e₂, sizes₂⟩ := SvpDom.exists_sizes
  exact ⟨_, fun 𝒢 standard => have := standard.turned; exists_sivpFromSVP_plain 𝒢.Gate e₁ e₂ sizes₁ sizes₂⟩

/-- The algorithm of Corollary 18.10 (b) in all forms. -/
private theorem exists_fromSIS {ξ : ℝ} (hξ : ξ ∈ Set.Ico (1 : ℝ) 2) : ∃ c : ℕ, ∀ 𝒢 : GateSet, 𝒢.Standard →
    ∃ A : Both, ∀ (k m q n : ℕ) (β : ℝ) (α δ : ℚ) (V : Common.QuantumCircuit 𝒢.Gate), SolvesSIS k m q β α δ V →
      (sisArgs cSis k m q α δ).InRange ξ cB n cB → A.AllSolve (n + m + ⌈1 / δ⌉₊) (k, m, q, α, δ) V ((n * m / δ) ^ c)
        (SIVP n ((5 * cB : ℕ) * n ^ (5 / 4 : ℝ) * √(log (n * m / δ) * β))) n := by
  obtain ⟨i, level⟩ := exists_isLevel hξ.2
  refine ⟨8 * eB i, fun 𝒢 standard => ?_⟩
  have := standard.turned
  obtain ⟨r, s, d, reduces⟩ := exists_sivpFromSIS 𝒢.Gate i
  obtain ⟨_, _, _, _, -, -, -, reduces⟩ := reduces ξ hξ.1 level
  refine ⟨.made r s d, fun k m q n β α δ V solves range φ => ?_⟩
  obtain ⟨_, reduces⟩ := reduces φ
  exact (reduces k m q n β α δ V solves (range.of_oneConstant (zero_le_one.trans hξ.1) (by decide))).1

theorem corollary_18_10_detailed : Corollary_18_10_detailed := by
  refine ⟨cSis, by decide, fun 𝒢 standard => ?_, fun ξ hξ => ?_⟩
  · have := standard.turned
    obtain ⟨s, C, D, S, time, tells⟩ := exists_distinguisherFromSIS (G := 𝒢.Gate)
    exact ⟨D, S, ⟨_, _, time⟩, fun k m q β α δ V solves =>
      have ⟨bit, broken, law, formed, copied, once, _⟩ := tells k m q β α δ V solves
      ⟨law, attacksLWE_iff.2 ⟨SolvesSIS.valid_args solves, broken⟩, bit, formed, once, copied⟩⟩
  obtain ⟨c, all⟩ := exists_fromSIS hξ
  refine ⟨cB, by decide, 5 * cB, c, fun 𝒢 standard => ?_⟩
  obtain ⟨A, reduces⟩ := all 𝒢 standard
  exact ⟨A.forms, fun k m l n β α δ V solves hn noise rank =>
    (reduces k m _ n β α δ V solves ⟨SolvesSIS.valid_args solves, hn, l, rfl, noise, rank⟩).forms⟩

theorem corollary_18_10 : Corollary_18_10 := by
  refine ⟨cSis, by decide, fun 𝒢 standard => ?_, fun ξ hξ => ?_⟩
  · have := standard.turned
    obtain ⟨s, C, D, S, time, tells⟩ := exists_distinguisherFromSIS (G := 𝒢.Gate)
    exact ⟨D, ⟨_, _, time⟩, fun k m q β α δ V solves =>
      have ⟨bit, broken, _⟩ := tells k m q β α δ V solves
      ⟨attacksLWE_iff.2 ⟨SolvesSIS.valid_args solves, broken⟩, bit⟩⟩
  obtain ⟨c, all⟩ := exists_fromSIS hξ
  have pos : 1 ≤ cB := by decide
  have le : cB ≤ max (5 * cB) c := le_max_of_le_left (by omega)
  refine ⟨max (5 * cB) c, pos.trans le, fun 𝒢 standard => ?_⟩
  obtain ⟨A, reduces⟩ := all 𝒢 standard
  refine ⟨A.R₀, A.e₀, fun k m l n β α δ V solves hn noise rank => ?_⟩
  have valid := SolvesSIS.valid_args solves
  have base : (1 : ℝ) ≤ n * m / δ := by
    obtain ⟨-, hm, -, -, δ_pos, δ_le, -⟩ := solves
    exact (one_le_div (mod_cast δ_pos)).2 (le_trans (b := 1) (mod_cast δ_le) (mod_cast Nat.mul_pos (by omega) hm))
  exact (reduces k m _ n β α δ V solves ⟨valid, hn, l, rfl, (bigQ_le le).trans noise,
    rank.trans (rank_le valid hn pos le (zero_le_one.trans hξ.1) (by positivity))⟩).byCalls
      (sub_SIVP (by gcongr; exact le_max_left ..)) (pow_le_pow_right₀ base (le_max_right ..))

end QL.P03
