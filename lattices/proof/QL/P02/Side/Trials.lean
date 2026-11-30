/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Sis.Trial
import QL.P02.CoinsTime.Solve
import QL.P02.Side.Outline
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Sections 1 and 8: claims of the running text on the trials for SIS -/

public section

namespace QL.P02

open Real
open Common hiding latticeOf HasIndependentColumns

variable {n m q : ℕ} {ε : ℝ}

/-! ## Sets without a given difference, for every oracle -/

/-- Every nonempty basis occurs in a pair with numbers as in Proposition 7.2, apart from the bound for `q`. -/
private theorem exists_numbers [NeZero q] (hn : 2 ≤ n) (hm : 1 ≤ m) {B : List (QVec n)} (hB : Indep B) (ne : B ≠ []) :
    ∃ ε b η, (combScheme n (fun _ : Fin m => q) 1).Numbers B 1 ε 1 b 2 η 1 1 := by
  have pos : (0 : ℝ) < 1 / (10 ^ 5 * n ^ 3 * m ^ 2) := by positivity
  obtain ⟨η, le_η, η_le⟩ := exists_rat_btwn (lt_two_mul_self (etaZ_pos pos))
  obtain ⟨b, hb⟩ := exists_rat_gt (max (√n) (maxGramSchmidtNorm (fam B)))
  have root_le : √n ≤ b := ((le_max_left ..).trans_lt hb).le
  have b_pos : (0 : ℝ) < b := lt_of_lt_of_le (by positivity) root_le
  refine ⟨_, b, η, Params.numbers ⟨hn, hm, one_pos, le_rfl, pos, le_rfl, le_rfl, by rwa [one_mul],
    sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩, le_η.le, η_le.le⟩ ⟨ne, hB, ?_⟩⟩
  rw [Rat.cast_one, div_le_one (by positivity)]
  linarith [le_max_right (√n) (maxGramSchmidtNorm (fam B))]

/-- The constant of Sections 1 and 8. -/
private noncomputable def outsideConst : ℝ := 1 - (1 + exp (-π * (9 / 2)))⁻¹

private theorem outsideConst_pos : 0 < outsideConst :=
  sub_pos.2 (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (exp_pos _)))

section
variable [NeZero m] [NeZero q] {β σ : ℝ} {B : List (QVec n)} {v : Vec (Fin n)} {X : Set (Vec (Fin n))}

private theorem mul_succ_le_hit (𝒪 : SisOrc n m q) (hn : 2 ≤ n) (hβ : 1 ≤ β) (hB : Indep B) (hε : ε ∈ Set.Ioo 0 1)
    (hv : v ∈ latL B) (ne : v ≠ 0) (short : √2 * integerSmoothing ε * ‖v‖ ≤ σ) (free : ∀ x ∈ X, x + v ∉ X) :
    outsideConst * (combScheme n (fun _ => q) 1).succ B (combRun B (unitStep β 𝒪)) σ ≤
      (combScheme n (fun _ => q) 1).hit B (combRun B (unitStep β 𝒪)) σ Xᶜ := by
  set S := combScheme n (fun _ : Fin m => q) 1
  set run := combRun B (unitStep β 𝒪)
  have third : 1 / 3 ≤ integerSmoothing ε := third_le_etaZ hε.1 hε.2
  have hσ : 0 < σ := lt_of_lt_of_le (by logs) short
  have ratio : (‖v‖ / σ) ^ 2 ≤ 9 / 2 := by logs
  have nonempty : B ≠ [] := by
    rintro rfl
    exact ne (by simpa [latL, spannedLattice] using hv)
  obtain ⟨_, _, _, numbers⟩ := exists_numbers (m := m) (q := q) hn NeZero.one_le hB nonempty
  have inside := hit_unitStep_le_div (𝒪 := 𝒪) numbers hβ hσ hv ne ratio free
  have either : S.succ B run σ ≤ S.hit B run σ X + S.hit B run σ Xᶜ := by
    rw [Scheme.succ, ← Scheme.map_o_raw, PMF.pr_map]
    refine (PMF.pr_mono _ fun w hw => ?_).trans (PMF.pr_union_le ..)
    obtain ⟨z, e⟩ := Option.ne_none_iff_exists'.1 hw
    exact (em _).imp (fun mem => ⟨z, e, mem⟩) fun notMem => ⟨z, e, notMem⟩
  rw [outsideConst, sub_mul, one_mul, ← div_eq_inv_mul]
  linarith

omit [NeZero m] [NeZero q] in
/-- GUARD. Reading of `unitRecord`: it only adds the query and the answer to the step. -/
theorem map_unitRecord [NeZero m] [NeZero q] (𝒪 : SisOrc n m q) (a) :
    (unitRecord β 𝒪 a).map (·.2) = unitStep β 𝒪 a := by
  simp only [unitRecord, unitStep, unitKernel, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map]

private theorem mul_pr_le_pr_outside (𝒪 : SisOrc n m q) (hn : 2 ≤ n) (hβ : 1 ≤ β) (hB : Indep B) (hε : ε ∈ Set.Ioo 0 1)
    (hv : v ∈ latL B) (ne : v ≠ 0) (short : integerSmoothing ε * ‖v‖ ≤ σ / √2) (free : ∀ x ∈ X, x + v ∉ X)
    (query answer) :
    let S := combScheme n (fun _ : Fin m => q) 1
    let law := S.raw B (combRun B (unitRecord β 𝒪)) σ
    outsideConst * law.prob {w | w.o.1 = (query, answer) ∧ w.o.2 ≠ none} ≤
      law.prob {w | w.o.1 = (query, answer) ∧ ∃ z, w.o.2 = some z ∧ toSpace (S.comb z w.y) ∉ X} := by
  intro S law
  let only : SisOrc n m q := fun A => (𝒪 A).map fun o => if (A, o) = (query, answer) then o else none
  have step (a) : unitStep β only a = (unitRecord β 𝒪 a).map fun r => if r.1 = (query, answer) then r.2 else none := by
    simp only [unitRecord, unitStep, unitKernel, only, Bind.bind, Pure.pure, PMF.map_bind, PMF.pure_map, PMF.bind_map,
      Function.comp_def]
    congr! 9
    split_ifs <;> rfl
  have runs : S.raw B (combRun B (unitStep β only)) σ =
      law.map fun w => ⟨w.y, w.y', if w.o.1 = (query, answer) then w.o.2 else none⟩ := by
    simp only [law, Scheme.raw_eq_bind, combRun, step, PMF.map_bind, PMF.map_comp, Function.comp_def]
  have bound := mul_succ_le_hit only hn hβ hB hε hv ne
    (by rwa [mul_assoc, ← le_div_iff₀' (by positivity)]) free
  rw [Scheme.succ, ← Scheme.map_o_raw, Scheme.hit, runs, PMF.pr_map, PMF.pr_map, PMF.pr_map] at bound
  convert bound using 3 <;> ext w <;> by_cases e : w.o.1 = (query, answer) <;> simp [e, S]

end

/-- PAPER. P02 Section 8, before Lemma 8.1: for every oracle, every width `σ ≥ √2 η_ε(ℤ) ‖v‖` and every set `𝒳` that
contains no two vectors with difference `v`, the vector `u` of Algorithm 8.4 lies outside `𝒳` with a conditional
probability, given `𝔟 = 0` and `χ = 1`, that is at least a positive absolute constant. Here `v` is any nonzero vector of
the lattice. -/
theorem le_hit_compl : ∃ c > (0 : ℝ), ∀ (n m q : ℕ) [NeZero m] [NeZero q] (𝒪 : SisOrc n m q) (β ε σ : ℝ)
    (B : List (QVec n)) (v : Vec (Fin n)) (X : Set (Vec (Fin n))), 2 ≤ n → 1 ≤ β → Indep B → ε ∈ Set.Ioo 0 1 →
    v ∈ latL B → v ≠ 0 → √2 * integerSmoothing ε * ‖v‖ ≤ σ → (∀ x ∈ X, x + v ∉ X) →
    let S := combScheme n (fun _ : Fin m => q) 1
    let law := S.raw B (combRun B (unitStep β 𝒪)) σ
    c * law.prob {w | w.o ≠ none} ≤ law.prob {w | ∃ z, w.o = some z ∧ toSpace (S.comb z w.y) ∉ X} := by
  refine ⟨_, outsideConst_pos, fun n m q _ _ 𝒪 β ε σ B v X hn hβ hB hε hv ne short free => ?_⟩
  have bound := mul_succ_le_hit 𝒪 hn hβ hB hε hv ne short free
  rwa [Scheme.succ, ← Scheme.map_o_raw, PMF.pr_map] at bound

/-- PAPER. P02 Section 1.3, "The closest vector problem": in Algorithm 8.4 at a width `σ ≥ √2 η_ε(ℤ) ‖v‖`, conditioned
on the query, the answer, `𝔟 = 0` and `χ = 1`, the vector `u` lies outside a given set that contains no two vectors with
difference `v` with a probability that is at least a positive constant. -/
theorem le_pr_outside : ∃ c > (0 : ℝ), ∀ (n m q : ℕ) [NeZero m] [NeZero q] (𝒪 : SisOrc n m q) (β ε σ : ℝ)
    (B : List (QVec n)) (v : Vec (Fin n)) (X : Set (Vec (Fin n))), 2 ≤ n → 1 ≤ β → Indep B → ε ∈ Set.Ioo 0 1 →
    v ∈ latL B → v ≠ 0 → integerSmoothing ε * ‖v‖ ≤ σ / √2 → (∀ x ∈ X, x + v ∉ X) → ∀ query answer,
    let S := combScheme n (fun _ : Fin m => q) 1
    let law := S.raw B (combRun B (unitRecord β 𝒪)) σ
    c * law.prob {w | w.o.1 = (query, answer) ∧ w.o.2 ≠ none} ≤
      law.prob {w | w.o.1 = (query, answer) ∧ ∃ z, w.o.2 = some z ∧ toSpace (S.comb z w.y) ∉ X} :=
  ⟨_, outsideConst_pos, fun _ _ _ _ _ 𝒪 _ _ _ _ _ _ => mul_pr_le_pr_outside 𝒪⟩

end QL.P02
