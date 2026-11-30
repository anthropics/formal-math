/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Long.Closings.Given
import QL.P01.SharpEnds.Close
public import QL.P01.Sharp.Circuit.Two
import QL.Analysis.Asymp.Tactic.Rules
public import QL.P01.Part1.Remarks
public import QLStatement.P01.Abstract
import QL.Machine.Runs.Halting
import QL.P01.Claims.Numbers.Radii
public import QL.P01.Part1.Intro.Programs
import QL.Num.Logs.Basic

/-! # Claims in the running text of Sections 31 and 38 -/

public section

namespace QL.Sharp

open Matrix QL.Pair Filter Real
open scoped Pointwise Topology

/-! ## Section 31.1 -/

/-- PAPER. (31.1): `T₀(m, β) = β^C₃`. -/
theorem T_zero (C m β : ℕ) : Iso.T C 0 m β = β ^ C := by
  simp [Iso.T]

/-- PAPER. Section 31.1: `T₁(m, β) = m^(2 lg m) β^C₃`. -/
theorem T_one (C m β : ℕ) : Iso.T C 1 m β = (m : ℝ) ^ (2 * logb 2 m) * β ^ C := by
  simp [Iso.T]

/-- PAPER. Section 31.1: `T_m(m, β) = m^(4 lg m) β^C₃`. -/
theorem T_self (C β : ℕ) {m : ℕ} (hm : 1 ≤ m) : Iso.T C m m β = (m : ℝ) ^ (4 * logb 2 m) * β ^ C := by
  rw [T_of_pos hm, mul_rpow (by positivity) (by positivity), ← rpow_add (by positivity)]
  ring_nf

/-- PAPER. Section 31: for `u ≤ c lg m` the bound of Theorem 31.5 is of the form `m^O(log m) β^C`. -/
theorem ordersSteps_le (c C : ℕ) {u m : ℕ} (β : ℕ) (hm : 2 ≤ m) (hu : u ≤ c * logb 2 m) :
    Iso.T C 1 m β + 2 ^ (u * (u + 1) / 2) * (u : ℝ) ^ (3 * logb 2 m) * (m : ℝ) ^ (5 / 2 * logb 2 m) * Iso.T C 0 m β ≤
      (m : ℝ) ^ ((c ^ 2 + 4 * c + 7) * logb 2 m) * β ^ C := by
  have lg_le : logb 2 m ≤ m := by logs
  have c_le : (c : ℝ) ≤ m ^ c := by logs [c.lt_two_pow_self]
  have flags : (2 : ℝ) ^ (u * (u + 1) / 2) ≤ (m : ℝ) ^ ((c ^ 2 + c) * logb 2 m) := by
    logs [(u : ℝ) * (u + 1) ≤ c * logb 2 m * (c * logb 2 m + logb 2 m)]
  have powers : (u : ℝ) ^ (3 * logb 2 m) ≤ (m : ℝ) ^ ((3 * c + 3) * logb 2 m) := by logs [(u : ℝ) ≤ m ^ (c + 1)]
  rw [T_one, T_zero, ← add_mul]
  gcongr
  logs

/-- The abstract: the case `u ≤ lg m` of Theorem 31.5. -/
theorem _root_.QL.Iso.ModuleIsometries.smallModules [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method]
    [Exchange.Numbering] [Lagrange.Program] {P C} (h : Iso.ModuleIsometries P C) : Iso.SmallModules P C := by
  obtain ⟨books, h⟩ := h
  refine ⟨books, fun u a q hu hm small form form' root root' hε => ?_⟩
  have two_le : 2 ≤ q.m := by
    by_contra! lt
    have zero m (lt : m < 2) : logb 2 (m : ℕ) = 0 := by interval_cases m <;> simp
    linarith [Nat.one_le_cast (α := ℝ).2 hu, zero _ lt]
  refine Five.SolvesAs.mono (h u a q hu hm form form' root root' hε) (fun β _ _ => ?_) (fun _ _ => le_rfl) ?_ ?_
  · rw [Nat.cast_pow, Nat.cast_two]
    exact (ordersSteps_le 1 C β two_le (by simpa using small)).trans_eq (by norm_num)
  · exact fun _ => And.left
  · rintro y ⟨_, -, -, cosets⟩ ⟨g, isometry⟩
    obtain ⟨p, -⟩ := cosets g isometry
    exact List.ne_nil_of_length_pos p.1.pos

/-- PAPER. Section 31.5: the bound of Theorem 31.5 is of the form `m^O(log m) β^C` only if `u = O(log m)`. -/
theorem le_of_ordersSteps_le (c' : ℕ) : ∃ c : ℕ, ∀ C u m β : ℕ, 2 ≤ m → 1 ≤ β →
    Iso.T C 1 m β + 2 ^ (u * (u + 1) / 2) * (u : ℝ) ^ (3 * logb 2 m) * (m : ℝ) ^ (5 / 2 * logb 2 m) * Iso.T C 0 m β ≤
      (m : ℝ) ^ (c' * logb 2 m) * β ^ C → u ≤ c * logb 2 m := by
  refine ⟨2 * c', fun C u m β hm hβ h => ?_⟩
  obtain rfl | hu := u.eq_zero_or_pos
  · logs
  rw [T_one, T_zero, ← add_mul, mul_le_mul_iff_left₀ (by positivity)] at h
  replace h : (2 : ℝ) ^ (u * (u + 1) / 2) ≤ (m : ℝ) ^ (c' * logb 2 m) := by logs
  have half : 2 * (u * (u + 1) / 2) = u * (u + 1) := Nat.two_mul_div_two_of_even u.even_mul_succ_self
  replace h : (u : ℝ) * (u + 1) ≤ 2 * c' * logb 2 m ^ 2 := by logs
  logs [Nat.le_self_pow two_ne_zero (2 * c')]

section Width

open IntLat Iso

/-- The least width that (Width for radius `1/√2`) allows in rank `m`. -/
@[expose] noncomputable def widthHalf (m : ℕ) (ε : ℝ) : ℝ := (√m + √(28 * log (2 / ε))) / √(4 * π)

/-- For `Σ = s²` the conditions of Corollaries 38.4 and 1.5 say that `s` is at least `widthHalf`, `leastWidth`. -/
theorem halfCond_scalar {m : ℕ} (hm : 1 ≤ m) {s ε : ℝ} (hs : 0 < s) :
    (HalfCond (s ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) ε ↔ widthHalf m ε ≤ s) ∧
      (Sampler.WidthCond (s ^ 2 • (1 : Matrix (Fin m) (Fin m) ℝ)) ε ↔ Part1.leastWidth m ε ≤ s) := by
  have : NeZero m := ⟨by omega⟩
  constructor <;> exact (Sampler.scalar_le_iff hs (by positivity)).trans (by rw [Fintype.card_fin]; rfl)

/-- `Σ = s²` with `s ≥ 6 max(m, log(1/ε))^(1/2)` meets the conditions of Corollaries 1.5 and 38.4 on the width. -/
private theorem isWide_scalar {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {σ ε : ℚ} (hm : 1 ≤ m) (hG : Matrix.PosDef G)
    (hε : SmallEps ε) (wide : 36 * max (m : ℝ) (log (1 / ε)) ≤ σ) :
    IsWide G (σ • 1) ε ∧ IsWideFor G (σ • 1) ε √(4 * π) := by
  have pos : (0 : ℝ) < σ := lt_of_lt_of_le (by positivity) wide
  have ε_pos : (0 : ℝ) < ε := mod_cast hε.1
  have ε_le : (ε : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 hε.2
  have width_le : 3 * (√m + √(log (1 / ε))) ≤ √σ := by
    have rank : √m ≤ √σ / 6 := by logs
    have error : √(log (1 / ε)) ≤ √σ / 6 := by logs
    linarith
  obtain ⟨least, least'⟩ := Text.leastWidth_le ε_pos ε_le m
  obtain ⟨⟨-, half⟩, -, old⟩ := halfCond_scalar (ε := ε) hm (sqrt_pos.2 pos)
  set Sg : Matrix (Fin m) (Fin m) ℚ := σ • 1 with hSg
  have scalar : √σ ^ 2 • 1 = Sg.map ((↑) : ℚ → ℝ) := by
    ext i j
    by_cases e : i = j <;> simp [hSg, sq_sqrt pos.le, e]
  rw [scalar] at half old
  have positive : 0 < σ := mod_cast pos
  have form : (ratM G).PosDef := hG.map_intCast
  have definite : (ratM G * Sg).PosDef := by simpa [hSg] using form.smul positive
  refine ⟨⟨definite, old (least.trans (le_trans ?_ width_le))⟩, definite, half (least'.trans width_le)⟩
  gcongr
  norm_num

/-- The abstract, from Corollary 1.5. -/
theorem _root_.QL.IntLat.CorSampler.samplesFromWidth [Means] [Elimination] {A₀ A₁ N e₀ e}
    (h : CorSampler A₀ A₁ N e₀ e) : SamplesFromWidth A₀ A₁ N e₀ e := fun m hm G hG =>
  (h.1.choose_spec m hm G hG).2.mono (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) fun χ short =>
    ⟨h.2.1 m G χ hG short, fun ε c _ hε wide =>
      h.2.2.2 m hm G χ ε _ c ⟨hG, short, hε.1, hε.2⟩ (isWide_scalar hm hG hε wide).1⟩

/-- The same from Corollary 38.4. -/
theorem _root_.QL.Iso.SharpSampler.samplesFromWidth [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {A₀ A₁ C e}
    (h : SharpSampler C e A₀ A₁) : SamplesFromWidth A₀ A₁ (T C 1) e C := fun m hm G hG =>
  (h.1.choose_spec m hm G hG).2.mono (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) fun χ short =>
    ⟨h.2.1 m G χ hG short, fun ε c _ hε wide =>
      (h.2.2.choose_spec m hm G χ ε _ c ⟨hG, short, hε.1, hε.2⟩ (isWide_scalar hm hG hε wide).2).2⟩

end Width

open IntLat in
/-- PAPER. Corollary 38.4, part (b), last sentence. The past consists of `χ` and the results of the earlier executions
of `𝒜₁`. -/
theorem _root_.QL.Iso.SharpSampler.conditionally [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] {A₀ A₁ C e}
    (h : Iso.SharpSampler C e A₀ A₁) {m : ℕ} (hm : 1 ≤ m) {G : Matrix (Fin m) (Fin m) ℤ} {ε Sg c}
    (wide : IsWideFor G Sg ε √(4 * π)) {H : Type} (past : PMF H) {χ : H → Matrix (Fin m) (Fin m) ℤ}
    (ok : ∀ x, IsInput G (χ x) ε) :
    Program.NearAfter A₁ past (G, ε, Sg, c) (fun x => (G, χ x, ε, Sg, c)) (Iso.T C 1 m) id (gaussProb G Sg c) ε :=
  .of_near past fun x => (h.2.2.choose_spec m hm G (χ x) ε Sg c (ok x) wide).2

/-- PAPER. Table 31.1, caption: if `β` is bounded by a fixed polynomial in `m`, then `T_k(m, β) < T(m, β)` for
`k ≤ m + 1` and all sufficiently large `m`, whatever the constants. -/
theorem T_lt (C C' a : ℕ) : ∀ᶠ m : ℕ in atTop, ∀ k ≤ m + 1, ∀ β : ℕ, 2 ≤ β → β ≤ m ^ a →
    Iso.T C k m β < IntLat.TT C' m β := by
  have room : ∀ᶠ m : ℕ in atTop, ∀ β : ℕ, 2 ≤ β → ((2 * m : ℕ) * m : ℝ) ^ (2 * logb 2 m) * (m ^ a : ℕ) ^ C <
      (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) * β ^ C' := by asymp
  filter_upwards [room, eventually_ge_atTop 1] with m room hm k hk β hβ hβ'
  calc _ ≤ Iso.T C (2 * m) m (m ^ a) := T_mono le_rfl (by omega) le_rfl hβ' (by omega)
    _ < _ := (T_of_pos (by omega)).trans_lt (room β hβ)

/-- PAPER. Section 31.5: for `k - 1 ≥ m/C'` the leading term `4 lg m` of the exponent is not improved. -/
theorem le_T (C : ℕ) {C' : ℝ} (hC : 1 ≤ C') {k m β : ℕ} (hm : 1 ≤ m) (hk : m / C' ≤ k - 1) :
    (m : ℝ) ^ (4 * logb 2 m - 2 * logb 2 C') * β ^ C ≤ Iso.T C k m β := by
  have pos : 0 < m / C' := by positivity
  rw [T_of_pos (by exact_mod_cast (by linarith : (1 : ℝ) ≤ k))]
  logs [m / C' ≤ k]

section
open QL.Adjoint QL.Four

attribute [local instance] Sixteenth.printed in
/-- PAPER. Section 31.5. The list decoder up to distance `1/2` for a form `2 b`, `m = 1024` and `R₁ = 12 m` executes,
for lattices `J` of rank `m + 1`, the circuit of Theorem 37.14 with the parameters of `q` and with `k'`; it is the one
over Theorem 37.13. For these parameters and every input `x` the circuits over Theorems 32.16 and 37.13 prepare about
`2^601` and `2^551` copies of the class state, whatever the outcomes are, and the bounds `𝖲` are about `2^630` and
`2^635`; «about» is within a factor `4/3`. -/
theorem copies_1024 [Means] [Sines] [∀ r ν, (smithTask r ν).Method] {m : ℕ} (hm : m = 1024) (β : ℕ) (ε : ℚ)
    (G W : Matrix (Fin m) (Fin m) ℤ) (t : Fin m → ℚ) :
    let About (N e : ℕ) := 3 * 2 ^ e < 4 * N ∧ 3 * N < 4 * 2 ^ e
    let Prepares (R : Trial (List (Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ))) (e : ℕ) :=
      ∃ N : ℕ, About N e ∧ N ≤ R.circuit.least Stab.prepName ∧ R.circuit.count Stab.prepName ≤ N
    let k := kForm ((2 : ℤ) • G)
    let k' := kNext k m
    let R := radius (1 / 2) ((12 * m) ^ 2)
    let β' := unitsBits (m + 1) (Decoder.instBits m β)
    listDecoder β k ε (1 / 2) ((12 * m) ^ 2) ((2 : ℤ) • G) W t =
      Ball.listTrial ((2 : ℤ) • G) W t (unitsRuns R β' k') ε (1 / 2) ((12 * m) ^ 2) ∧
    ∀ J χ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
      let q := unitsQuery R J χ
      let μ_b := 2 * k' * (m + 1)
      (∀ K, unitsRuns R β' k' K J χ = .knowing q.given fun x => Decoder.executions K
        ((splittingTrial (muSum q.D q.μ q.Rsq) (x.query q.par).L ((x.query q.par).secondTrial β' k')).map
          fun l => (spans l).map toInt).keeping) ∧
      (∀ x : GenInput (m + 1) (Fin (m + 1)), Prepares ((x.query q.par).generatorsTrial β') 601 ∧
        Prepares ((x.query q.par).secondTrial β' k') 551) ∧
      About (sz (m + 1) q.D q.μ q.Rsq) 630 ∧ About (sz₂ (q.D - μ_b) μ_b (dd (m + 1) q.Rsq) (kap q.Rsq)) 635 := by
  intro About Prepares k k' R β'
  refine ⟨rfl, fun J χ => ?_⟩
  intro q μ_b
  have rank : k' = 2 := by simp [k', k, kForm_two_smul, kNext, hm]
  have first (x : GenInput (m + 1) (Fin (m + 1))) := (x.query q.par).copies_generatorsTrial β'
  have second (x : GenInput (m + 1) (Fin (m + 1))) :=
    GenQuery.copies_secondTrial (fun _ => isGate_phaseGate) (x.query q.par) β' k'
  refine ⟨fun K => ?_, fun x => ⟨⟨_, ?_, (first x).le_least, (first x).count_le⟩,
    _, ?_, (second x).le_least, (second x).count_le⟩, ?_, ?_⟩
  · have used : UseSecond k' (m + 1) q.D q.Rsq := by
      simp only [q, unitsQuery, R, rank, hm]
      decide +kernel
    have chosen (x : GenInput (m + 1) (Fin (m + 1))) : (x.query q.par).decompositionTrial β' k' =
        splittingTrial (muSum q.D q.μ q.Rsq) (x.query q.par).L ((x.query q.par).secondTrial β' k') :=
      congrArg (splittingTrial _ _) (ite_eq_left used)
    simp only [← chosen]
    rfl
  all_goals
    simp only [About, GenInput.query, μ_b, q, unitsQuery, R, rank, hm]
    decide +kernel

end

/-! ## After Corollary 38.4: the least widths `s` that the two conditions allow for `Σ = s²` -/

/-- The first is the weaker condition for fixed `ε` and large `m`, … -/
theorem widthHalf_lt (ε : ℝ) : ∀ᶠ m : ℕ in atTop, widthHalf m ε < Part1.leastWidth m ε := by
  have large : ∀ᶠ m : ℕ in atTop, 3 * √(28 * log (2 / ε)) < √m := by asymp
  filter_upwards [large] with m hm
  calc _ < √m / √(2 * π) := by logs [widthHalf]
    _ ≤ _ := by unfold Part1.leastWidth; gcongr; exact le_add_of_nonneg_right (sqrt_nonneg _)

/-- … and the stronger one for fixed `m` and small `ε`. -/
theorem leastWidth_lt (m : ℕ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, Part1.leastWidth m ε < widthHalf m ε := by
  have ht : Tendsto (fun ε : ℝ => log (2 / ε)) (𝓝[>] 0) atTop :=
    tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop two_pos)
  filter_upwards [ht.eventually_gt_atTop (4 * m + 3), self_mem_nhdsWithin] with ε h (h0 : 0 < ε)
  have log_le : log (8 / ε) ≤ 2 * log (2 / ε) := by logs
  calc _ ≤ (√(log (2 / ε)) / 2 + 3 * √(log (2 / ε))) / √(2 * π) := by unfold Part1.leastWidth; gcongr <;> logs
    _ = 7 / 2 * √(log (2 / ε)) / √(2 * π) := by ring
    _ < √(28 * log (2 / ε)) / √(4 * π) := by logs
    _ ≤ _ := by unfold widthHalf; gcongr; exact le_add_of_nonneg_left (sqrt_nonneg _)

end QL.Sharp
