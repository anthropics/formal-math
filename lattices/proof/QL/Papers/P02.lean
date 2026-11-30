/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P02
public import QLStatement.Base.Model.Access
public import PaperDefs.Common.Circuits
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Math.Ring
public import QLStatement.Base.Registers.Residues
import QL.P02.PartOne.End
import QL.P02.PartOne.ModuleEnd
import QL.P02.AverageCvp
import QL.P02.Side.Shortest
import QL.P02.Tower.End

/-! # Paper 2, Part 1: the statements of `PaperDefs/P02` and `PaperDetails/P02` -/

public section

namespace QL.P02

open Common End

section
variable {α I : Type} {O : I → Type} [Enc α] [Enc I] [∀ x, Enc (O x)] {P : PolyOracleProgram} {u n : ℕ} {a : α}
  {𝒪 : RandomFunction I O} {γ c ε e : ℝ}

private theorem of_minima (h : FindsMinima P u a 𝒪 n γ e) :
    UntoldSolves P u a 𝒪 (MinimaFiltration n γ) (1 - e) :=
  ⟨h.1, fun B hB => by
    have runs := h.2 B hB trivial
    simp only [and_true] at runs
    exact runs⟩

private theorem of_covers (h : FindsMinima P u a 𝒪 n γ e (Covers · c ε)) :
    UntoldSolves P u a 𝒪 (AllSublattices n γ c ε) (1 - e) := ⟨h.1, fun B hB => h.2 B hB trivial⟩

end

theorem statement_minimaFiltrationSolves : Statement_minimaFiltrationSolves := minimaSolve

theorem remark_3_11 : Remark_3_11 := fun _ => agreesWithCanonical _

private theorem reducesToSIS {P₁ P₂ : PolyOracleProgram} (h : End.TheoremA cA P₁ P₂) : ReducesToSIS cA P₁ P₂ :=
  fun n m q βsq _ δ hn hm hq hβ δ₀ δ₁ large =>
    have parts 𝒪 := h.reduces n m q βsq δ 𝒪 hn hm hq hβ δ₀ δ₁ large
    have ⟨_, time₁, time₂⟩ := parts fun _ => .pure none
    ⟨fun 𝒪 success => have ⟨minima, closest⟩ := (parts 𝒪).1 success
      ⟨of_covers minima, ⟨minima.1, h.filtration n m q βsq δ 𝒪 hn hm hq hβ δ₀ δ₁ large success⟩, closest⟩,
      fun B hB => (time₁ B hB).halts,
      fun x hx => (time₂ x hx).halts⟩

theorem theorem_A_detailed : Theorem_A_detailed :=
  have ⟨s₁, s₂, h⟩ := exists_theoremA
  ⟨cA, s₁.oalg, s₂.oalg, reducesToSIS h⟩

theorem theorem_A : Theorem_A :=
  have ⟨C, P₁, P₂, h⟩ := theorem_A_detailed
  ⟨C, P₁, P₂, fun n m q βsq _ δ hn hm hq hβ δ₀ δ₁ large =>
    (h n m q βsq δ hn hm hq hβ δ₀ δ₁ large).imp_left fun parts 𝒪 success =>
      ⟨(parts 𝒪 success).1.2, (parts 𝒪 success).2.2.2⟩⟩

theorem abstract_SIS_detailed : Abstract_SIS_detailed :=
  have ⟨s₁, s₂, s₃, _, _, h⟩ := exists_searchFromSis
  ⟨cA, s₁.oalg, s₂.oalg, s₃.oalg, fun n m q βsq _ δ 𝒪 hn hm _ hβ δ₀ δ₁ large =>
    (h n m q βsq δ hn hm hβ δ₀ δ₁ large).1 𝒪⟩

theorem abstract_SIS : Abstract_SIS :=
  have ⟨C, P₁, P₂, P₃, h⟩ := abstract_SIS_detailed
  ⟨C, P₁, P₂, P₃, fun n m q βsq _ δ 𝒪 hn hm hq hβ δ₀ δ₁ large success =>
    have ⟨svp, smp, sivp, sap⟩ := h n m q βsq δ 𝒪 hn hm hq hβ δ₀ δ₁ large success
    ⟨svp.2, smp.2, sivp.2, sap.2⟩⟩

theorem remark_A : Remark_A := by
  obtain ⟨s₁, s₂, carries⟩ := exists_carriesA
  obtain ⟨_, good⟩ := Five.exists_bounds
  obtain ⟨s, closest, _⟩ := exists_closestFromMinima good
  obtain ⟨t₁, t₂, repeats⟩ := exists_carriesUnknown
  obtain ⟨unknown, -⟩ := repeats.unknownSuccess ⟨rfl, rfl⟩
  refine ⟨cA, s₁.oalg, s₂.oalg, reducesToSIS (carries.theoremA ⟨rfl, rfl⟩), s.oalg, t₁.oalg, t₂.oalg,
    fun n m q βsq _ 𝒪 hn hm hq hβ large => ⟨fun δ δ₀ δ₁ => closest n m q βsq δ 𝒪 hn hm hq hβ δ₀ δ₁ large, fun j₀ =>
      ⟨fun B hB => ?_, fun x hx => ?_,
        fun success => (unknown n m q βsq j₀ 𝒪 hn hm hq hβ large success).imp_left of_covers⟩⟩⟩
  all_goals
    have : NeZero m := ⟨by omega⟩
    have h : SisNumbers n m q βsq 1 := ⟨hn, hm, hβ, one_pos, le_rfl, large⟩
    have inverse (j : ℕ) : ⌈1 / (2⁻¹ ^ j : ℚ)⌉₊ = 2 ^ j := by
      rw [inv_pow, one_div, inv_inv]
      exact_mod_cast Nat.ceil_natCast (R := ℚ) (2 ^ j)
  · choose μ dist using fun j => exists_dist_thmA₁ (h.half_pow j) hB 𝒪
    refine ⟨μ, fun j => inverse j ▸ ((carries n m q βsq _).1 (h.half_pow j) B hB).law fun _ hν =>
      hν.eq_of_dist (dist j), ((repeats n m q βsq j₀).1 h B hB).law fun _ hν => ?_⟩
    refine (hν.eq_of_dist (dist_unknownMinima dist)).trans ?_
    simp only [greedy_eq]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    choose μ dist using fun j => exists_dist_thmA₂ (h.half_pow j) hx 𝒪
    exact ⟨μ, fun j => inverse j ▸ ((carries k m q βsq _).2 (h.half_pow j) x hx).law fun _ hν =>
      hν.eq_of_dist (dist j), ((repeats k m q βsq j₀).2 h x hx).law fun _ hν =>
        hν.eq_of_dist (dist_unknownClosest dist)⟩

theorem remark_8_6 : Remark_8_6 :=
  have ⟨s₁, s₂, h⟩ := exists_theoremA
  ⟨cA, s₁.oalg, s₂.oalg, reducesToSIS h, fun n m q βsq _ δ hn hm hq hβ δ₀ δ₁ large =>
    have ⟨_, time₁, time₂⟩ := h.reduces n m q βsq δ (fun _ => .pure none) hn hm hq hβ δ₀ δ₁ large
    have ⟨minima, closest⟩ := h.stateful n m q βsq δ hn hm hq hβ δ₀ δ₁ large
    ⟨⟨s₁.untold, fun B hB => ⟨(time₁ B hB).halts, fun κ input gives K hK => minima B hB κ input gives K hK.1⟩⟩,
      s₂.untold, fun x hx => ⟨(time₂ x hx).halts, fun κ input gives K hK => closest x hx κ input gives K hK.1⟩⟩⟩

/-- The last claim of Corollary 9.1: `β ≤ 3 γ √m`, and Theorem A applies. -/
private theorem of_class {P₁ P₂ : PolyOracleProgram} (A : ReducesToSIS cA P₁ P₂) {n m q : ℕ} [NeZero q] {γ δ : ℚ} {𝒪}
    (h : ClassNumbers n m q γ δ) (large : cClass * γ * √(m * n * Real.logb 2 n) ≤ q)
    (success : δ ≤ RandomFunction.success 𝒪 (SIS n m q √⌊9 * γ ^ 2 * m⌋₊) (uniformLaw _)) :
    UntoldFind P₁ P₂ (m + ⌈1 / δ⌉₊) (m + ⌈1 / δ⌉₊ + ⌈√⌊9 * γ ^ 2 * m⌋₊⌉₊) (n, m, q, ⌊9 * γ ^ 2 * m⌋₊, δ) 𝒪 n
      (cClass * γ * √(m * n * Real.logb 2 (n * m * γ / δ))) :=
  have ⟨minima, _, closest⟩ := (A n m q _ δ h.two_le_n h.one_le_m h.two_le_q (one_le_bsq h) h.pos h.le_one
    (sisNumbers_of_class h large).le_q).1 𝒪 success
  ⟨⟨minima.1, fun B hB => (minima.2 B hB).imp fun μ found => found.trans
      (μ.pr_mono fun _ ⟨v, hv, sol, _⟩ => ⟨v, hv, minima_mono sol (factors_le h).1⟩)⟩,
    FindsClosest.mono closest (factors_le h).2⟩

private theorem fromSolverFor {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    {A : ∀ m, ℝ → Search (I m) fun _ => V m} {r} {P₁ P₂ P Q₁ Q₂ : PolyOracleProgram} (thmA : ReducesToSIS cA P₁ P₂)
    (h : WorstCase A r cClass P Q₁ Q₂) : FromSolverFor cClass P₁ P₂ A := by
  refine ⟨P, Q₁, Q₂, fun n m q _ γ 𝒪 hn hm hq coprime room hγ solves => ?_⟩
  have numbers : ClassNumbers n m q γ (1 / 2) := ⟨hn, hm, hq, coprime, room, hγ, by norm_num, by norm_num⟩
  obtain ⟨⟨𝒪', runs, success⟩, finds⟩ := (h.1 n m q γ numbers).2 𝒪 solves
  refine ⟨𝒪', runs, success, fun large => ⟨?_, of_minima (finds large).1, (finds large).2⟩⟩
  convert of_class thmA numbers large (by simpa using success) using 1 <;> norm_num [div_div_eq_mul_div]

theorem corollary_9_1ab_detailed : Corollary_9_1ab_detailed :=
  have ⟨t₁, t₂, thmA⟩ := exists_theoremA
  have ⟨s₁, s₂, h⟩ := exists_averageCase
  ⟨cA, t₁.oalg, t₂.oalg, reducesToSIS thmA, cClass, s₁.oalg, s₂.oalg,
    fun n m q _ γ δ hn hm hq coprime room hγ δ₀ δ₁ =>
      have numbers : ClassNumbers n m q γ δ := ⟨hn, hm, hq, coprime, room, hγ, δ₀, δ₁⟩
      have ⟨first, last, oracles⟩ := h.1 n m q γ δ numbers
      ⟨first, last, fun 𝒪 short => have ⟨success, finds⟩ := oracles 𝒪 short
        ⟨success, fun large =>
          ⟨of_class (reducesToSIS thmA) numbers large success, of_minima (finds large).1, (finds large).2⟩⟩⟩⟩

theorem corollary_9_1ab : Corollary_9_1ab :=
  have ⟨_, _, _, _, C, Q₁, Q₂, h⟩ := corollary_9_1ab_detailed
  ⟨C, Q₁, Q₂, fun n m q _ γ δ hn hm hq coprime room hγ δ₀ δ₁ =>
    have ⟨first, last, oracles⟩ := h n m q γ δ hn hm hq coprime room hγ δ₀ δ₁
    ⟨first, last, fun 𝒪 short => (oracles 𝒪 short).imp_right fun finds large =>
      (finds large).2.imp And.right And.right⟩⟩

theorem corollary_9_1c_detailed : Corollary_9_1c_detailed :=
  have ⟨t₁, t₂, thmA⟩ := exists_theoremA
  have thmA := reducesToSIS thmA
  have ⟨_, _, _, svp⟩ := exists_worstSVP
  have ⟨_, _, _, sivp⟩ := exists_worstSIVP
  have ⟨_, _, _, smp⟩ := exists_worstSMP
  have ⟨_, _, _, sap⟩ := exists_worstSAP
  have ⟨_, _, _, cvp⟩ := exists_worstCVP
  ⟨cA, t₁.oalg, t₂.oalg, thmA, cClass, fromSolverFor thmA svp, fromSolverFor thmA sivp, fromSolverFor thmA smp,
    fromSolverFor thmA sap, fromSolverFor thmA cvp⟩

private theorem solverYieldsSIS {I V : ℕ → Type} [∀ m, Enc (I m)] [∀ m, Enc (V m)]
    {A : ∀ m, ℝ → Search (I m) fun _ => V m} {C : ℕ} {P₁ P₂ : PolyOracleProgram} (h : FromSolverFor C P₁ P₂ A) :
    SolverYieldsSIS C A :=
  have ⟨P, Q₁, Q₂, h⟩ := h
  ⟨P, Q₁, Q₂, fun n m q _ γ 𝒪 hn hm hq coprime room hγ solves =>
    have ⟨𝒪', runs, success, finds⟩ := h n m q γ 𝒪 hn hm hq coprime room hγ solves
    ⟨⟨𝒪', runs, success⟩, fun large => (finds large).2.imp And.right And.right⟩⟩

theorem corollary_9_1c : Corollary_9_1c :=
  have ⟨_, _, _, _, C, svp, sivp, smp, sap, cvp⟩ := corollary_9_1c_detailed
  ⟨C, solverYieldsSIS svp, solverYieldsSIS sivp, solverYieldsSIS smp, solverYieldsSIS sap, solverYieldsSIS cvp⟩

theorem corollary_9_1_parameters : Corollary_9_1_parameters := fun C c =>
  (classParameters C c).imp fun _ h n γ δ hn hγ le δ₀ δ₁ le' =>
    have ⟨m, q, numbers, rest⟩ := h n γ δ hn hγ le δ₀ δ₁ le'
    ⟨m, q, numbers.one_le_m, numbers.two_le_q, numbers.coprime, numbers.le, rest⟩

theorem theorem_10_2_detailed : Theorem_10_2_detailed :=
  have ⟨s, h⟩ := exists_modules
  ⟨cMod, s.oalg, fun a d m q βsq _ δ 𝒪 hn hm hq hβ δ₀ δ₁ large success =>
    have finds := h.1 a d m q βsq δ 𝒪 hn hm hq hβ δ₀ δ₁ large success
    ⟨finds.1, fun B hB => finds.2 B hB.1 hB.2⟩⟩

theorem theorem_10_2 : Theorem_10_2 :=
  have ⟨C, P, h⟩ := theorem_10_2_detailed
  ⟨C, P, fun a d m q βsq _ δ 𝒪 hn hm hq hβ δ₀ δ₁ large success =>
    (h a d m q βsq δ 𝒪 hn hm hq hβ δ₀ δ₁ large success).2⟩

theorem theorem_11_1_detailed : Theorem_11_1_detailed :=
  have ⟨_, _, T₁, T₂⟩ := exists_towers
  have ⟨s₁, s₂, h⟩ := exists_smallStopped T₁ T₂
  ⟨cSmall, s₁.oalg, s₂.oalg, fun n m q βsq βinf _ δ 𝒪 hn hm hq h₁ h₂ h₃ δ₀ δ₁ success =>
    have ⟨minima, closest⟩ := h.1 n m q βsq βinf δ 𝒪 hn hm hq h₁ h₂ h₃ δ₀ δ₁ success
    ⟨of_minima minima, closest⟩⟩

theorem theorem_11_1 : Theorem_11_1 :=
  have ⟨C, P₁, P₂, h⟩ := theorem_11_1_detailed
  ⟨C, P₁, P₂, fun n m q βsq βinf _ δ 𝒪 hn hm hq h₁ h₂ h₃ δ₀ δ₁ success =>
    (h n m q βsq βinf δ 𝒪 hn hm hq h₁ h₂ h₃ δ₀ δ₁ success).imp And.right And.right⟩

theorem corollary_11_2_detailed : Corollary_11_2_detailed :=
  have ⟨_, _, T₁, T₂⟩ := exists_towers
  have ⟨s₁, s₂, h⟩ := exists_collisions T₁ T₂
  ⟨cSmall, s₁.oalg, s₂.oalg, fun n m q _ δ 𝒪 hn hm hq lt δ₀ δ₁ success =>
    have ⟨minima, closest⟩ := h.1 n m q δ 𝒪 hn hm hq lt δ₀ δ₁ success
    ⟨of_minima minima, closest⟩⟩

theorem corollary_11_2 : Corollary_11_2 :=
  have ⟨C, P₁, P₂, h⟩ := corollary_11_2_detailed
  ⟨C, P₁, P₂, fun n m q _ δ 𝒪 hn hm hq lt δ₀ δ₁ success =>
    (h n m q δ 𝒪 hn hm hq lt δ₀ δ₁ success).imp And.right And.right⟩

theorem corollary_11_2_parameters : Corollary_11_2_parameters := by
  refine ⟨6, fun c => ⟨⌈6 * √(c + 8)⌉₊, fun n hn => ?_⟩⟩
  obtain ⟨q, least⟩ := ajtaiParameters.1 n
  obtain ⟨lower, upper, two_le, lt, collisions, factor⟩ := ajtaiParameters.2 n q _ hn least rfl
  have nonneg : 0 ≤ n * Real.logb 2 n := mul_nonneg n.cast_nonneg (Real.logb_nonneg one_lt_two (mod_cast by omega))
  exact ⟨q, _, least, rfl, (Real.sqrt_le_sqrt (by linarith)).trans lower, mod_cast upper, two_le, lt,
    fun A _ => collisions A, fun δ pos le =>
      (factor c δ pos le).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) nonneg)⟩

/-- The hypothesis on the oracle in Theorem A can be met. -/
example {n m q βsq : ℕ} [NeZero q] (room : q ^ n < 2 ^ m) (hβ : m ≤ βsq) :
    ∃ 𝒪, RandomFunction.success 𝒪 (SIS n m q √βsq) (uniformLaw _) = 1 := sisOracleExists n m q βsq room hβ

/-- So can those in Corollary 9.1 (b) and Corollary 11.2. -/
example {n m q : ℕ} [NeZero q] (hm : 1 ≤ m) (room : q ^ n < 2 ^ m) :
    (∃ 𝒪, RandomFunction.success 𝒪 (ShortInKernel n m q 1) (uniformLaw _) = 1) ∧
      ∃ 𝒪, RandomFunction.success 𝒪 (Collision n m q) (uniformLaw _) = 1 :=
  ⟨solversExist.perp n m q 1 hm le_rfl, solversExist.collisions n m q room⟩

end QL.P02
