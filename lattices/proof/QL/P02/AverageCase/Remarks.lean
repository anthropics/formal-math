/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.AverageCase.Average
import QL.P02.PartOne.End
import QL.P02.Cut.Text
import QL.Algo.Lattice.Basis.Solve
import QL.P02.CoinsTime.Sis
import QL.P02.PartOne.Time
import QL.Algo.Lattice.Basis.Poly
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic
import QL.Comb.Sequence
import QL.Lattice.Smoothing.Bounds
import QL.Run.Texts.BriskCosts

/-! # Paper 2, Part 1: claims in the running text -/

public section

namespace QL.P02

open Euclid Module Real Submodule Matrix Common End

/-! ## The vectors of Theorem A -/

/-- The factor for `δ ≥ p / 2` is at most twice the factor for `p`. -/
theorem factor_le_two {y p δ : ℝ} {n bsq : ℕ} {c : ℝ} (hc : 0 ≤ c) (hy : 2 ≤ y) (hp : 0 < p) (hp' : p ≤ 1) (hδ : 0 < δ)
    (le : p ≤ 2 * δ) : c * √bsq * √(n * logb 2 (y / δ)) ≤ 2 * c * √bsq * √(n * logb 2 (y / p)) := by
  have logb_le : logb 2 (y / δ) ≤ 4 * logb 2 (y / p) := by logs
  grw [logb_le]
  logs [1 ≤ logb 2 (y / p)]

/-- The same for the bounds in terms of `η_ε`, where `ε` falls with `p`. -/
theorem covers_two {y p δ : ℝ} {n C : ℕ} {B : RatMatrix n n} {v} {r t : ℝ} (h : Covers B (C * √r * √t) ((δ / y) ^ C) v)
    (hy : 2 ≤ y) (hp : 0 < p) (hp' : p ≤ 1) (le : p ≤ 2 * δ) : Covers B (2 * C * √r * √t) ((p / y) ^ (2 * C)) v := by
  intro L' sub ne x hx
  have eta_le : smoothingParameter ((δ / y) ^ C) L' ≤ smoothingParameter ((p / y) ^ (2 * C)) L' :=
    eta_anti ((isLat_latP B).mono sub) (by positivity) (by logs)
  exact spanLe_mono' _ (mul_le_mul (by logs) eta_le (eta_nonneg ..) (by positivity)) (h L' sub ne x hx)

/-- P02, after Definition 1.2. -/
theorem minimaSolve : MinimaSolve := by
  refine fun n γ B v hγ hB h => ⟨fun σ ordered => ?_, fun S hS => sap_of_shortest hS h⟩
  have sorted : (MinimaFiltration n γ).IsSolution B (v ∘ σ) := by
    refine ⟨⟨fun i => h.1.1 _, h.1.2.comp _ σ.injective⟩, fun x hx => span_mono ?_ (h.2 x hx)⟩
    rintro _ ⟨i, short, rfl⟩
    exact ⟨σ.symm i, by simpa using short, by simp⟩
  exact ⟨smp_of_monotone (zero_le_one.trans hγ) hB sorted ordered, sivp_of_minima (zero_le_one.trans hγ) hB sorted,
    fun i first => svp_of_minima hB sorted i fun j => ordered (Fin.le_def.2 (first ▸ Nat.zero_le _))⟩

/-- P02, after Theorem A. -/
theorem coversLine : CoversLine := by
  intro n B c ε v hε h x hx
  obtain rfl | ne := eq_or_ne x 0
  · exact zero_mem _
  · have line := h _ ((span_singleton_le_iff_mem ..).2 hx) (by simpa using ne) x (mem_span_singleton_self x)
    rwa [eta_line ne, ← mul_assoc] at line

/-- P02 Remark 3.11. -/
theorem agreesWithCanonical : AgreesWithCanonical := fun _ _ _ _ _ h =>
  ⟨below h, fun _ => isGreatest_below h, ⟨_, _, isCanonical_term h, range_below h⟩,
    fun _ hε _ => smoothTerm_between hε.1 hε.2 h⟩

/-! ## Parameters for Corollary 9.1 -/

/-- `m = 2 a n ⌈lg n⌉ + 6` -/
private def classCols (a n : ℕ) : ℕ := 2 * (a * Nat.clog 2 n * n) + 6

/-- `q = 2^(a ⌈lg n⌉)` -/
private def classModulus (a n : ℕ) : ℕ := 2 ^ (a * Nat.clog 2 n)

private theorem mul_classModulus_pow_le (a n : ℕ) :
    4 * classCols a n * classModulus a n ^ n ≤ 2 ^ (classCols a n - 1) := by
  unfold classCols classModulus
  rw [← pow_mul]
  generalize a * Nat.clog 2 n * n = k
  logs [2 * k + 6 - 1 = 2 * k + 5, k + 3 ≤ 2 ^ (k + 2)]

section
variable {a n : ℕ} (hn : 2 ≤ n)
include hn

private theorem classModulus_le : classModulus a n ≤ n ^ (2 * a) := by logs [classModulus]

variable (ha : 1 ≤ a)
include ha

private theorem classCols_le : classCols a n ≤ 5 * (a * Nat.clog 2 n * n) := by logs [classCols]

/-- The approximation factor is `O(γ n log n)`. -/
private theorem sqrt_classCols_mul_logb_le {c : ℕ} {γ δ : ℝ} (pos : 0 < γ) (hγ : γ ≤ n ^ c) (hδ : 0 < δ)
    (hδ' : 1 / δ ≤ n ^ c) : √(classCols a n * n * logb 2 (n * classCols a n * γ / δ)) ≤
      10 * a * (5 + 2 * c + 2 * a) * (n * logb 2 n) := by
  have cols_pos : 0 < classCols a n := by logs [classCols]
  have logb_le : logb 2 (n * classCols a n * γ / δ) ≤ (5 + 2 * c + 2 * a) * logb 2 n := by logs [classCols]
  have cols_le : classCols a n ≤ 10 * a * (n * logb 2 n) := by logs [classCols_le hn ha]
  grw [logb_le, cols_le]
  logs

end

/-- The modulus is large enough for `a = 2 C + 2 c + 8`. -/
private theorem le_classModulus {n : ℕ} (hn : 2 ≤ n) (C c : ℕ) :
    C * n ^ c * (5 * (2 * C + 2 * c + 8) * (Nat.clog 2 n * n)) ≤ classModulus (2 * C + 2 * c + 8) n := by
  have constant_le : C * (5 * (2 * C + 2 * c + 8)) ≤ 2 ^ (2 * C + c + 6) :=
    calc _ ≤ (C + 1) * (64 * ((C + 1) * (c + 1))) := by logs
      _ ≤ _ := by logs [C + 1 ≤ 2 ^ C, c + 1 ≤ 2 ^ c]
  logs [classModulus]

/-- P02, after Corollary 9.1. -/
theorem classParameters : ClassParameters := by
  intro C c
  obtain ⟨a, ha⟩ : ∃ a, a = 2 * C + 2 * c + 8 := ⟨_, rfl⟩
  have a_pos : 1 ≤ a := by omega
  have le_constant : 10 * a ≤ (C + 1) * (10 * a * (5 + 2 * c + 2 * a)) := by logs
  refine ⟨(C + 1) * (10 * a * (5 + 2 * c + 2 * a)), fun n γ δ hn one_le hγ pos le_one hδ => ?_⟩
  have γ_pos : (0 : ℝ) < γ := mod_cast one_pos.trans_le one_le
  have γ_le : (γ : ℝ) ≤ n ^ c := mod_cast hγ
  have exponent_ne : a * Nat.clog 2 n ≠ 0 := (Nat.mul_pos a_pos (Nat.clog_pos one_lt_two hn)).ne'
  refine ⟨classCols a n, classModulus a n, ⟨hn, Nat.le_add_left .. |>.trans' (by norm_num),
    Nat.le_self_pow exponent_ne 2, .pow_left _ (by norm_num), mul_classModulus_pow_le a n, one_le, pos, le_one⟩, ?_,
      ?_, ?_, ?_⟩
  · have root_le : √(classCols a n * n * logb 2 n) ≤ 5 * a * (Nat.clog 2 n * n) := by logs [classCols_le hn a_pos]
    grw [γ_le, root_le]
    exact_mod_cast ha ▸ le_classModulus hn C c
  · logs [classCols_le hn a_pos]
  · exact (classModulus_le hn).trans (Nat.pow_le_pow_right (by omega) (by omega))
  · grw [sqrt_classCols_mul_logb_le hn a_pos γ_pos γ_le (mod_cast pos) (mod_cast hδ)]
    logs

/-! ## Module-SIS with fewer rows; trivial solutions -/

/-- P02, after Theorem 10.2. -/
theorem fewerRows : FewerRows := by
  intro N d' e m q _ β 𝒪
  let append (p : (Fin m → Fin d' → Fin N → ZMod q) × (Fin m → Fin e → Fin N → ZMod q)) (i : Fin m) :=
    Fin.append (p.1 i) (p.2 i)
  have bijective : append.Bijective :=
    ((Equiv.arrowProdEquivProdArrow ..).symm.trans (.piCongrRight fun _ => Fin.appendEquiv d' e)).bijective
  rw [RandomFunction.success_eq_ex, RandomFunction.success_eq_ex, ← PMF.map_uniform_of_bijective bijective,
    PMF.ex_map_eq, PMF.uniform_prod, PMF.HasEx.ex_bind]
  refine PMF.ex_le_ex fun a _ => ?_
  rw [PMF.ex_map_eq, Search.wins, PMF.pr_bind]
  refine PMF.ex_le_ex fun w _ => PMF.pr_mono _ fun o ⟨z, hz, ne, solves, short⟩ => ⟨z, hz, ne, fun k => ?_, short⟩
  simpa [append] using solves (.castAdd e k)

/-- P02, after Theorem 11.1. -/
theorem trivialSIS : TrivialSIS := by
  intro n m q β A j hq le
  have residue : (fun l => ((Pi.single j (q : ℤ) : Fin m → ℤ) l : ZMod q)) = 0 := by
    funext l
    by_cases e : l = j <;> simp [e]
  refine ⟨by simpa [Pi.single_apply] using le, fun e => ?_, by rw [residue, mulVec_zero]⟩
  simpa [show q ≠ 0 by omega] using congrFun e j

/-! ## Parameters for Corollary 11.2 -/

private theorem exists_least_modulus (n : ℕ) : ∃ q, IsLeast {q : ℕ | 2 ≤ q ∧ 2 * ⌈2 * n * logb 2 q⌉₊ ≤ q ^ 2} q := by
  have ceil_le : ⌈2 * n * logb 2 ((4 * n + 2 : ℕ) : ℝ)⌉₊ ≤ 2 * n * (4 * n + 2) := by logs
  exact ⟨_, Nat.sInf_mem ⟨4 * n + 2, by omega, by nlinarith⟩, fun _ => Nat.sInf_le⟩

section
variable {n : ℕ} (hn : 2 ≤ n)
include hn

/-- The number `⌈5 √(n lg n)⌉` is among the admissible moduli. -/
private theorem two_mul_ceil_le_sq :
    2 * ⌈2 * n * logb 2 ⌈5 * √(n * logb 2 n)⌉₊⌉₊ ≤ ⌈5 * √(n * logb 2 n)⌉₊ ^ 2 := by
  have one_le : 1 ≤ logb 2 n := one_le_logb_natCast hn
  have logb_le : logb 2 ⌈5 * √(n * logb 2 n)⌉₊ ≤ 4 * logb 2 n := by logs
  have ceil_le : ⌈2 * n * logb 2 ⌈5 * √(n * logb 2 n)⌉₊⌉₊ ≤ 9 * (n * logb 2 n) := by
    grw [logb_le]
    logs
  have le_sq : 18 * (n * logb 2 n) ≤ ⌈5 * √(n * logb 2 n)⌉₊ ^ 2 := by
    clear logb_le ceil_le
    logs
  num

/-- The factor of Corollary 11.2 is `O(n log n)`. -/
private theorem ajtai_factor_le {m c : ℕ} {δ ω : ℝ} (m_pos : 0 < m) (hm : (m : ℝ) ≤ 18 * (n * logb 2 n)) (pos : 0 < δ)
    (hδ : 1 / δ ≤ n ^ c) (hω : 1 / 2 ≤ ω) : √(n * m * logb 2 (n * m / δ) / ω) ≤ 6 * √(c + 8) * (n * logb 2 n) := by
  have logb_le : logb 2 (n * m / δ) ≤ (c + 8) * logb 2 n := by logs
  grw [logb_le]
  logs

end

/-- P02, after Corollary 11.2. -/
theorem ajtaiParameters : AjtaiParameters := by
  refine ⟨exists_least_modulus, fun n q m hn ⟨⟨hq, two_mul_le⟩, least⟩ hm => ?_⟩
  rw [← hm] at two_mul_le
  have le_m : 2 * n * logb 2 q ≤ m := hm ▸ Nat.le_ceil _
  have mul_le_m : 2 * n ≤ m := by logs
  have one_le : 1 ≤ √(n * logb 2 n) := by logs [one_le_logb_natCast hn]
  have lower : 2 * n * logb 2 n ≤ q ^ 2 := by logs
  have upper : q ≤ 6 * √(n * logb 2 n) := by num [least ⟨Nat.lt_ceil.2 (by num), two_mul_ceil_le_sq hn⟩]
  refine ⟨sqrt_le_iff.2 ⟨by positivity, lower⟩, upper, by omega, by omega, fun A => ?_, fun c δ pos hδ => ?_⟩
  · have : NeZero q := ⟨by omega⟩
    have card_lt : q ^ n < 2 ^ m := by logs
    obtain ⟨x, y, ne, collide⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun x : Fin m → Bool => A *ᵥ fun j => ((x j).toNat : ZMod q)) (by simpa using card_lt)
    exact ⟨(x, y), ne, collide⟩
  · have sq_le : q ^ 2 ≤ 36 * (n * logb 2 n) := by logs
    exact ajtai_factor_le hn (by omega) (by num) pos hδ (by logs)

/-! ## An unknown success probability of the oracle -/

open Alg

section
variable {n k m q bsq j₀ : ℕ} {p : ℝ}

theorem SisNumbers.half_pow (h : SisNumbers n m q bsq 1) (j : ℕ) : SisNumbers n m q bsq (2⁻¹ ^ j) :=
  { h with pos := by positivity, le_one := pow_le_one₀ (by norm_num) (by norm_num) }

/-- Whatever holds of the results of all runs holds of the members of the list of results. -/
private theorem sure_mapA {S : Interface} {α β : Type} {l : List α} {f : α → Alg S (Option β)} {P : β → Prop}
    (h : ∀ x, (f x).Sure ⊤ fun o => ∀ v ∈ o, P v) : (mapA l f).Sure ⊤ fun y => ∀ v ∈ y.filterMap id, P v :=
  (Sure.mapA_forall fun x _ => h x).mono fun _ all v hv => have ⟨o, ho, e⟩ := List.mem_filterMap.1 hv; all.2 o ho v e

/-- Some `δ = 2^(-j)` lies in `[p / 2, p]`. -/
private theorem exists_index (h : 2⁻¹ ^ j₀ ≤ p) (h' : p ≤ 1) :
    ∃ j ∈ List.range (j₀ + 1), ((2⁻¹ ^ j : ℚ) : ℝ) ≤ p ∧ p ≤ 2 * (2⁻¹ ^ j : ℚ) := by
  simp only [List.mem_range, Nat.lt_succ_iff]
  push_cast
  refine Nat.exists_le_and_of_step h (by linarith [pow_zero (2⁻¹ : ℝ)]) fun j _ minimal => ?_
  rw [pow_succ]
  linarith

/-- The greedy algorithm keeps what holds of a family among the vectors `S`. -/
private theorem minima_covers_greedy {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) {S : List (QVec n)}
    {v : Fin n → QVec n} (mem : ∀ u ∈ S, toSpace u ∈ Common.latticeOf B) (sub : ∀ i, v i ∈ S) {γ c ε : ℝ}
    (minima : (MinimaFiltration n γ).IsSolution B v) (covers : Covers B c ε v) :
    (MinimaFiltration n γ).IsSolution B (toFn (greedy S)) ∧ Covers B c ε (toFn (greedy S)) := by
  have approx : ApproxMinima (Common.latticeOf B) γ (fam (greedy S)) :=
    approxMinima_greedy (isLat_latP B) mem fun x hx => spanLe_le_of_mem sub _ (minima.2 x hx)
  obtain ⟨-, -, -, spanLe_greedy⟩ := greedy_spec S
  refine ⟨approx.sol hB, fun L' le ne x hx => (spanLe_toFn (approx.toIsFull.length_eq hB) _).ge ?_⟩
  exact (spanLe_greedy _).ge (spanLe_le_of_mem sub _ (covers L' le ne x hx))

/-- The greedy algorithm after a run `t` only maps the output of `t`. -/
private theorem prob_bind_greedy {S : Interface} {L : Laws S} {α β : Type} {t : Alg S α} {f : α → List (QVec n)}
    {g : List (QVec n) → β} {P : β → Prop} :
    (t.bind fun y => (compute (greedyText (f y))).bind fun T => .pure (g T)).prob L P =
      t.prob L fun y => P (g (greedy (f y))) :=
  congrArg (wp _ 0 _) (funext fun _ => (out_greedyText.2 rfl).computed.prob_bind ..)

variable [NeZero q]

/-- P02 Section 1.2, for part (a): the success probability. -/
theorem prob_unknownMinima {𝒪 : SisOrc n m q} (h : SisNumbers n m q bsq 1)
    (e : p = 𝒪.success (SIS n m q √bsq) (uniformLaw _)) (hp : 2⁻¹ ^ j₀ ≤ p) {B : RatMatrix n n}
    (hB : Common.HasIndependentColumns B) :
    (unknownMinima n m q bsq j₀ B).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec)
      (fun o => ¬∃ v ∈ o, (MinimaFiltration n (2 * cA * √bsq * √(n * logb 2 (n * m / p)))).IsSolution B v ∧
        Covers B (2 * cA * √bsq * √n) ((p / (n * m)) ^ (2 * cA)) v) ≤ .ofReal (2⁻¹ ^ (n + 2)) := by
  have le_one : p ≤ 1 := e ▸ RandomFunction.success_le_one ..
  have pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have two_le : (2 : ℝ) ≤ n * m := mod_cast Nat.mul_le_mul h.two_le h.one_le
  obtain ⟨j, hj, lower, upper⟩ := exists_index hp le_one
  have good_run := prob_thmA₁ (h.half_pow j) (e ▸ lower) hB
  refine prob_bind_greedy.trans_le (le_trans (prob_mono ?_) (prob_mapA_one hj (prob_step_bind.trans_le good_run)))
  rintro y out fails ⟨_, hv, v, rfl, minima, covers⟩
  have found := sure_mapA (fun j => .step_bind (k := (thmA₁ n m q bsq · B)) (sure_thmA₁ (h.half_pow j) hB)) y
    (out.mono fun _ _ _ => trivial)
  refine fails ⟨_, rfl, minima_covers_greedy hB (fun u hu => ?_) (fun i => ?_)
    (minima_mono minima (factor_le_two cA.cast_nonneg two_le pos le_one (by positivity) upper))
    (covers_two covers two_le pos le_one upper)⟩
  · obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    exact found w hw i
  · exact List.mem_flatMap.2 ⟨v, List.mem_filterMap.2 ⟨_, hv, rfl⟩, List.mem_ofFn.2 ⟨i, rfl⟩⟩

/-- P02 Section 1.2, for part (b): the success probability. -/
theorem prob_unknownClosest [NeZero m] {𝒪 : SisOrc (k + 1) m q} (h : SisNumbers (k + 1) m q bsq 1)
    (e : p = 𝒪.success (SIS (k + 1) m q √bsq) (uniformLaw _)) (hp : 2⁻¹ ^ j₀ ≤ p) {x : RatMatrix k k × QVec k}
    (hx : Common.HasIndependentColumns x.1) :
    (unknownClosest k m q bsq j₀ x).prob (askLaws (fun _ => sisBd m bsq) 𝒪.spec) (fun o => ¬∃ v ∈ o,
      (CVP k (2 * cA * √bsq * √((k + 1 : ℕ) * logb 2 ((k + 1 : ℕ) * m * √bsq / p)))).IsSolution x v) ≤
        .ofReal (2⁻¹ ^ (k + 3)) := by
  have le_one : p ≤ 1 := e ▸ RandomFunction.success_le_one ..
  have pos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have two_le : (2 : ℝ) ≤ (k + 1 : ℕ) * m * √bsq := by logs [h.two_le, h.one_le_bsq]
  obtain ⟨j, hj, lower, upper⟩ := exists_index hp le_one
  have good_run := prob_thmA₂ (h.half_pow j) (e ▸ lower) hx
  refine (prob_bind_step _).trans_le (le_trans (prob_mono ?_) (prob_mapA_one hj (prob_step_bind.trans_le good_run)))
  rintro y out fails ⟨_, hv, v, rfl, close⟩
  have found := sure_mapA (fun j => .step_bind (k := (thmA₂ k m q bsq · x)) (sure_thmA₂ (h.half_pow j) hx)) y
    (out.mono fun _ _ _ => trivial)
  obtain ⟨w, hw, mem, closer⟩ := exists_closest_list x.2 (List.mem_filterMap.2 ⟨_, hv, rfl⟩ : v ∈ y.filterMap id)
  exact fails ⟨w, hw, found w mem,
    closer.trans (CVP.sol_mono (factor_le_two cA.cast_nonneg two_le pos le_one (by positivity) upper) close).2⟩

end

/-! ## Running times -/

private theorem ceil_le {j j₀ : ℕ} (h : j ∈ List.range (j₀ + 1)) : ⌈1 / (2⁻¹ : ℚ) ^ j⌉₊ ≤ 2 ^ j₀ :=
  Nat.ceil_le.2 (by simpa using pow_le_pow_right₀ one_le_two (Nat.le_of_lt_succ (List.mem_range.1 h)))

section
variable {Γ : Ctx} {n m q bsq j₀ : Γ.ι → ℕ} [∀ i, NeZero (q i)]

private theorem poly_half_pow (hj : PolyU Γ j₀) :
    Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (j₀ i + 1)) fun x => (2⁻¹ : ℚ) ^ x.2.1 := by poly

variable (hn : PolyU Γ n) (hm : PolyU Γ m) (hq : Poly Γ q) (hb : Poly Γ bsq) (hj : PolyU Γ j₀)
  (hj' : PBd Γ fun i => 2 ^ j₀ i)
include hn hm hq hb hj hj'

theorem fast_unknownMinima {B : ∀ i, RatMatrix (n i) (n i)} (hB : Poly Γ B)
    (h : ∀ i, SisNumbers (n i) (m i) (q i) (bsq i) 1) (basis : ∀ i, Common.HasIndependentColumns (B i)) :
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => unknownMinima (n i) (m i) (q i) (bsq i) (j₀ i) (B i) := by
  refine .of_brisk (.bind (.mapA (by poly) (.step_let (poly_half_pow hj) (fast_thmA₁ (by poly) (by poly) (by poly) .var
    (hj'.weaken.weaken.of_le fun x => x.2.2 ▸ ceil_le x.1.2.2) (by poly) (by poly)
    (fun x => x.2.2 ▸ (h _).half_pow _) fun _ => basis _).brisk)) (.bind
    (brisk_greedyText (.list_flatMap (.list_filterMap .var .var) ?_)).compute
    (.pure (poly_toFn hn.weaken⁺ .var).some))) (readable_sis hm hb)
  exact Poly.var.values.congr fun _ => List.ofFn_eq_map.symm

theorem fast_unknownClosest [∀ i, NeZero (m i)] {x : ∀ i, RatMatrix (n i) (n i) × QVec (n i)} (hx : Poly Γ x)
    (hb' : PBd Γ fun i => (bsq i).sqrt) (h : ∀ i, SisNumbers (n i + 1) (m i) (q i) (bsq i) 1)
    (basis : ∀ i, Common.HasIndependentColumns (x i).1) :
    Fast Γ (fun i _ => sisBd (m i) (bsq i)) fun i => unknownClosest (n i) (m i) (q i) (bsq i) (j₀ i) (x i) := by
  exact .of_brisk (.bind (.mapA (by poly) (.step_let (poly_half_pow hj) (fast_thmA₂ (by poly) (by poly) (by poly) .var
    (hj'.weaken.weaken.of_le fun x => x.2.2 ▸ ceil_le x.1.2.2) (by poly) (by poly) hb'.weaken⁺
    (fun x => x.2.2 ▸ (h _).half_pow _) fun _ => basis _).brisk)) (by poly)) (readable_sis hm hb)

end

/-! ## The trusted machine -/

private theorem poly_two_pow {Γ : Ctx} {j : Γ.ι → ℕ} (hj : Poly Γ j) (small : PBd Γ fun i => 2 ^ j i) :
    Poly Γ fun i => 2 ^ j i :=
  (Poly.const 2).nat_pow (.of_bd hj (small.of_le fun _ => Nat.lt_two_pow_self.le))

/-- The programs carry out `unknownMinima`, `unknownClosest`. -/
@[expose] def CarriesUnknown (P₁ P₂ : PolyOracleProgram) : Prop := ∀ (n m q bsq j₀ : ℕ) [NeZero m] [NeZero q],
  (SisNumbers n m q bsq 1 → ∀ B, Common.HasIndependentColumns B →
    Carries P₁ (m + 2 ^ j₀) ((n, m, q, bsq, j₀), B) (fun _ => sisBd m bsq) (unknownMinima n m q bsq j₀ B)) ∧
  (SisNumbers (n + 1) m q bsq 1 → ∀ x : RatMatrix n n × QVec n, Common.HasIndependentColumns x.1 →
    Carries P₂ (m + 2 ^ j₀ + ⌈√bsq⌉₊) ((n + 1, m, q, bsq, j₀), x) (fun _ => sisBd m bsq)
      (unknownClosest n m q bsq j₀ x))

/-- The field `binf` of `Idx` holds `j₀`. -/
theorem exists_carriesUnknown : ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), CarriesUnknown s₁.oalg s₂.oalg := by
  obtain ⟨s₁, carries₁, -⟩ := exists_findsMinima (κ := Idx fun n m q bsq _ _ => SisNumbers n m q bsq 1)
    (n := (·.n))
    (u := fun k => k.m + 2 ^ k.binf) (a := fun k => (k.n, k.m, k.q, k.bsq, k.binf)) (inst := fun _ _ => True)
    (t := fun k => unknownMinima k.n k.m k.q k.bsq k.binf) (bd := fun k _ => sisBd k.m k.bsq)
    (found := fun h => h.snd.fst.nat_add (poly_two_pow h.snd.snd.snd.snd (pbd_untold.of_le fun _ => le_add_self)))
    fun ⟨hu, ha, hB⟩ => by
      refine fast_unknownMinima hB.un_dim (.of_le (by poly) hu fun _ => ?_) (by poly) (by poly)
        (.of_le (by poly) hu fun i => ?_) (hu.bd.of_le fun _ => ?_) hB (fun i => i.1.holds) fun i => i.2.2.1
      exacts [Nat.le_add_right .., Nat.lt_two_pow_self.le.trans (Nat.le_add_left ..), Nat.le_add_left ..]
  obtain ⟨s₂, carries₂, -⟩ := exists_findsClosest
    (κ := Idx fun n m q bsq _ _ => SisNumbers (n + 1) m q bsq 1)
    (n := (·.n)) (u := fun k => k.m + 2 ^ k.binf + ⌈√k.bsq⌉₊) (a := fun k => (k.n + 1, k.m, k.q, k.bsq, k.binf))
    (t := fun k => unknownClosest k.n k.m k.q k.bsq k.binf) (bd := fun k _ => sisBd k.m k.bsq)
    (found := fun h => (h.snd.fst.nat_add (poly_two_pow h.snd.snd.snd.snd
      (pbd_untold.of_le fun _ => le_add_self.trans le_self_add))).nat_add (poly_ceil_sqrt h.snd.snd.snd.fst))
    fun ⟨hu, ha, hx⟩ => by
      refine fast_unknownClosest hx.fst.un_dim (.of_le (by poly) hu fun _ => ?_) (by poly) (by poly)
        (.of_le (by poly) hu fun i => ?_) (hu.bd.of_le fun i => ?_) hx (hu.bd.of_le fun i => ?_)
        (fun i => i.1.holds) fun i => i.2.2
      · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
      · linarith [i.1.binf.lt_two_pow_self, Nat.zero_le ⌈√i.1.bsq⌉₊, Nat.zero_le i.1.m]
      · exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
      · exact (Nat.cast_le.1 (nat_sqrt_le_real_sqrt.trans (Nat.le_ceil _))).trans (Nat.le_add_left ..)
  exact ⟨s₁, s₂, fun n m q bsq j₀ _ _ => ⟨fun h B hB => carries₁ ⟨n, m, q, bsq, j₀, 1, h⟩ B hB trivial,
    fun h => carries₂ ⟨n, m, q, bsq, j₀, 1, h⟩⟩⟩

theorem CarriesUnknown.unknownSuccess {P₁ P₂ : PolyOracleProgram} (carries : CarriesUnknown P₁ P₂)
    (untold : P₁.Untold ∧ P₂.Untold) : UnknownSuccess cA P₁ P₂ := by
  refine ⟨fun n m q bsq j₀ _ 𝒪 hn hm hq hb le hp => ?_, inferInstance, inferInstance,
    fun n m q bsq j₀ _ _ hb => ⟨fun hn le B hB => ?_, fun hn le x hx => ?_⟩⟩
  rotate_left
  · exact ((carries n m q bsq j₀).1 ⟨hn, NeZero.one_le, hb, one_pos, le_rfl, le⟩ B hB).executes
  · exact ((carries n m q bsq j₀).2 ⟨Nat.succ_le_succ hn, NeZero.one_le, hb, one_pos, le_rfl, le⟩ x hx).executes
  have : NeZero m := ⟨by omega⟩
  have h : SisNumbers n m q bsq 1 := ⟨hn, hm, hb, one_pos, le_rfl, le⟩
  refine ⟨findsMinima_of_carries untold.1 (fun B hB _ => (carries n m q bsq j₀).1 h B hB) 𝒪 _ _ _ (by positivity)
    fun B hB _ => (prob_unknownMinima h rfl hp hB).trans (ofReal_half_pow_le (by omega)), ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact findsClosest_of_carries untold.2 ((carries k m q bsq j₀).2 h) 𝒪 _ _ (by positivity) fun x hx =>
    (prob_unknownClosest h rfl hp hx).trans (ofReal_half_pow_le (by omega))

/-- P02, after Theorem A, with the programs as data. -/
theorem exists_unknownSuccess : ∃ᵈ (s₁ : MadeAfter) (s₂ : MadeAfter), UnknownSuccess cA s₁.oalg s₂.oalg :=
  have ⟨s₁, s₂, carries⟩ := exists_carriesUnknown
  ⟨s₁, s₂, carries.unknownSuccess ⟨rfl, rfl⟩⟩

/-! ## The laws of the outputs -/

section
variable {n m q bsq j₀ : ℕ} [NeZero q] {δ : ℚ}

theorem exists_dist_thmA₁ (h : SisNumbers n m q bsq δ) {B : RatMatrix n n} (hB : Common.HasIndependentColumns B)
    (𝒪 : SisOrc n m q) : ∃ μ, (thmA₁ n m q bsq δ B).Dist (askLaws (fun _ => sisBd m bsq) 𝒪.spec) μ :=
  have ⟨_, _, events⟩ := (fast_thmA₁ (Γ := .of Unit) (.un_const m) (.const q) (.const bsq) (.const δ) (.const _)
    (.un_const n) (.const B) (fun _ => h) fun _ => hB).events
  exists_dist_ask (events ()) 𝒪

theorem exists_dist_thmA₂ [NeZero m] (h : SisNumbers (n + 1) m q bsq δ) {x : RatMatrix n n × QVec n}
    (hx : Common.HasIndependentColumns x.1) (𝒪 : SisOrc (n + 1) m q) :
    ∃ μ, (thmA₂ n m q bsq δ x).Dist (askLaws (fun _ => sisBd m bsq) 𝒪.spec) μ :=
  have ⟨_, _, events⟩ := (fast_thmA₂ (Γ := .of Unit) (.un_const m) (.const q) (.const bsq) (.const δ) (.const _)
    (.un_const n) (.const x) (.const _) (fun _ => h) fun _ => hx).events
  exists_dist_ask (events ()) 𝒪

/-- The greedy algorithm is applied to the outputs of independent runs. -/
theorem dist_unknownMinima {B : RatMatrix n n} {L} {μ : ℕ → PMF _}
    (runs : ∀ j, (thmA₁ n m q bsq (2⁻¹ ^ j) B).Dist L (μ j)) :
    (unknownMinima n m q bsq j₀ B).Dist L (((List.range (j₀ + 1)).mapM μ).map fun y =>
      some (toFn (greedy ((y.filterMap id).flatMap List.ofFn)))) :=
  (Law.mapA fun j _ => .step_bind (k := (thmA₁ n m q bsq · B)) (runs j)).bind fun _ _ =>
    (out_greedyText.2 rfl).computed.dist_bind (.pure _)

/-- A closest one is chosen among the outputs of independent runs. -/
theorem dist_unknownClosest [NeZero m] {x : RatMatrix n n × QVec n} {L} {μ : ℕ → PMF _}
    (runs : ∀ j, (thmA₂ n m q bsq (2⁻¹ ^ j) x).Dist L (μ j)) : (unknownClosest n m q bsq j₀ x).Dist L
      (((List.range (j₀ + 1)).mapM μ).map fun y => Common.closest x.2 (y.filterMap id)) :=
  (Law.mapA fun j _ => .step_bind (k := (thmA₂ n m q bsq · x)) (runs j)).map_step _

end

end QL.P02
