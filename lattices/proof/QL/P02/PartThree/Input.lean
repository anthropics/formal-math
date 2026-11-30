/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Party.Untold
public import QL.P02.PartThree.Sub
import QL.P02.QFinite.Lift
public import QL.P02.Solutions
import QL.Quantum.Texts.Close.Gates
import QL.Text.Alg.Runs.History
import QL.Lattice.Smoothing.Closure
import QL.Prob.Test.Solvers
import QL.Num.Logs.Basic
public import QL.P02.QWords
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2, Part 3: the numbers `ε` and `ε̃`, Sub for a given solver or distinguisher, and the closings -/

public section

namespace QL.P02

open Alg Common Real Euclid End
open scoped ENNReal

variable {G : Type} [Gates G]

/-- The constant `C'` of Theorem 18.1. -/
@[expose] def constC' : ℕ := 1005 * largeC + 24

theorem le_constC' : (24 : ℝ) ≤ constC' := mod_cast Nat.le_add_left ..

/-- Proof of Theorem C: `h ≤ C ln (4m/δ) ln (2/α)`, with `C = 3`. -/
theorem lenH_le {m : ℕ} {α δ : ℝ} (hm : 1 ≤ m) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    lenH m δ α ≤ 3 * log (4 * m / δ) * log (2 / α) := by
  have le_A : 1.386 ≤ log (4 * m / δ) := by logs
  have le_B : 0.693 ≤ log (2 / α) := by logs
  calc lenH m δ α ≤ 3 / 2 * log (2 / α) + log (4 * m / δ) / 2 := by logs [lenH, alphaUp, 1 ≤ log (4 * m / (δ * α))]
    _ ≤ _ := by
      generalize log (4 * m / δ) = A, log (2 / α) = B at *
      logs

theorem smoothTerm_mono_eps {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ε ε' : ℝ} (h₀ : 0 ≤ ε)
    (le : ε ≤ ε') (X : Submodule ℤ F) (s : ℝ) : smoothTerm ε X s ≤ smoothTerm ε' X s :=
  sSup_le_sSup fun _ h => ⟨h.1, h.2.mono_eps h₀ le⟩

theorem failure_mem {n c k : ℕ} (hn : 2 ≤ n) (hc : 2 ≤ c) : 0 < failure c k n ∧ failure c k n < 1 := by
  logs [failure]

@[poly] theorem poly_failure {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) (c k : ℕ) :
    Poly Γ fun i => failure c k (n i) := by
  poly [failure]

namespace End.Lwe

attribute [fields] P02.End.encLwe

variable (I : Lwe) (n : ℕ) (ε₁ : ℚ)

/-- The number `n m ln (2/α) / δ`. -/
@[expose] noncomputable def base : ℝ := n * I.m * log (2 / I.α) / I.δ

/-- The numbers of Sub for a distinguisher. -/
noncomputable abbrev par : Par := ⟨I.k, I.m, I.q, I.p, I.α, I.δ, I.epsQ n, ε₁⟩

/-- For a solver, `m` and `δ` are replaced by `m' = m + ⌈C ln (2/δ)⌉`, up to rounding, and `δ' = 0.8 δ` (Lemma 20.3). -/
noncomputable abbrev parSolver : Par :=
  ⟨I.k, I.m + solverCount I.δ, I.q, digitsOf (10 ^ 6) (I.m + solverCount I.δ) I.α I.p, I.α, 0.8 * I.δ, I.epsQ n, ε₁⟩

/-- The circuit is well formed and has at least `k` and at least `p` input qubits. -/
structure Reads (C : Common.QuantumCircuit G) : Prop where
  wf : C.WellFormed
  k_le : I.k ≤ C.inputQubits
  p_le : I.p ≤ C.inputQubits

/-- The numbers that `n m ln (2/α) / δ` bounds. -/
structure BaseBounds : Prop where
  le_base : 1.386 ≤ I.base n
  n_le : n ≤ 1.45 * I.base n
  m_le : I.m ≤ I.base n
  inv_le : 1 / I.δ ≤ I.base n
  log_le : 2 * log (2 / I.α) ≤ I.base n

theorem eps_eq (c : ℕ) : I.eps c n = (I.base n ^ c)⁻¹ := by rw [eps, base, ← inv_pow, inv_div]

variable {I n ε₁}

namespace Numbers

variable (h : I.Numbers n)
include h

@[sign] theorem α_pos : (0 : ℝ) < I.α := mod_cast h.α_mem.1

theorem α_lt : (I.α : ℝ) < 1 := mod_cast h.α_mem.2

@[sign] theorem δ_pos : (0 : ℝ) < I.δ := mod_cast h.δ_mem.1

theorem δ_le : (I.δ : ℝ) ≤ 1 := mod_cast h.δ_mem.2

@[sign] theorem n_pos : (0 : ℝ) < n := mod_cast two_pos.trans_le h.two_le

theorem le_log_div : 0.693 ≤ log (2 / I.α) := by logs [h.α_lt]

theorem base_bounds : I.BaseBounds n := by
  constructor <;> logs [base, h.le_log_div, h.two_le, h.m_pos, h.δ_le]

theorem le_log_base : 0.25 ≤ log (I.base n) := by logs [h.base_bounds.le_base]

theorem base_pos : 0 < I.base n := by linarith [h.base_bounds.le_base]

theorem epsQ_mem : (I.base n ^ constC)⁻¹ ≤ I.epsQ n ∧ I.epsQ n ≤ 1.5 * (I.base n ^ constC)⁻¹ := by
  have le_L := h.le_log_div
  obtain ⟨lower, upper⟩ := abs_le.1 (app_spec (log (2 / I.α)) 16)
  rw [epsQ, base]
  push_cast
  generalize (QL.app (log (2 / I.α)) 16 : ℝ) = y at *
  generalize log (2 / I.α) = L at *
  logs [constC, h.m_pos, y - 2⁻¹ ^ 16 ≤ L, L ≤ (1 + 0.0001) * (y - 2⁻¹ ^ 16)]

@[sign] theorem epsQ_pos : 0 < I.epsQ n :=
  mod_cast (inv_pos.2 (pow_pos h.base_pos _)).trans_le h.epsQ_mem.1

theorem inv_epsQ_le : (I.epsQ n : ℝ)⁻¹ ≤ I.base n ^ constC :=
  (inv_le_comm₀ (pow_pos h.base_pos _) (mod_cast h.epsQ_pos)).1 h.epsQ_mem.1

/-- The upper bound of Convention 21.1 holds, also after the passage from a solver to a distinguisher. -/
theorem eps_le {m' : ℕ} {δ' : ℚ} (hm' : 1 ≤ m') (le : m' ≤ I.m + 2 * (solverC * log (2 / I.δ)))
    (hδ' : 0.8 * I.δ ≤ δ' ∧ δ' ≤ 1) : 1.5 * I.eps constC n ≤ epsMax n m' δ' I.α := by
  obtain ⟨le_base, n_le, m_le, inv_le, log_le⟩ := h.base_bounds
  set x := I.base n
  have δ'_pos : (0 : ℝ) < δ' := by logs
  have δ'_le : (δ' : ℝ) ≤ 1 := mod_cast hδ'.2
  have one_le : 1 ≤ lenH m' δ' I.α := one_le_lenH hm' h.α_pos h.α_lt δ'_pos δ'_le
  have m'_le : (m' : ℝ) ≤ 80001 * x := by logs [solverC, log (2 / I.δ) ≤ 2 * (1 / I.δ)]
  have len_le : lenH m' δ' I.α ≤ 3 * (4 * (80001 * x) * (1.25 * x)) * (x / 2) := by
    refine (lenH_le hm' h.α_pos h.α_lt δ'_pos δ'_le).trans ?_
    gcongr
    exacts [by linarith [h.le_log_div], (log_le_self (by positivity)).trans (by logs), by linarith]
  rw [eps_eq, epsMax, varpi, constC]
  change 1.5 * (x ^ 1000)⁻¹ ≤ _
  logs

/-- `1/ε` is polynomially bounded in `m/δ`, `n` and the size of `α`. -/
theorem ceil_inv_epsQ_le : ⌈(I.epsQ n)⁻¹⌉₊ ≤ (n * I.ratio * (leafCount I.α + 1)) ^ constC := by
  have le_α : (2 ^ leafCount I.α : ℝ)⁻¹ ≤ I.α := inv_two_pow_le_of_leafCount h.α_mem.1 le_rfl
  have log_le : log (2 / I.α) ≤ leafCount I.α + 1 := by logs
  have ratio_le : (I.m / I.δ : ℝ) ≤ I.ratio := mod_cast Nat.le_ceil (I.m / I.δ)
  exact Nat.ceil_le.2 (by logs [h.inv_epsQ_le, base, h.m_pos, h.two_le, h.le_log_div])

theorem eps_mem : 0 < I.eps constC n ∧ I.eps constC n ≤ I.epsQ n ∧ 2 / 3 * (I.epsQ n : ℝ) ≤ I.eps constC n := by
  rw [eps_eq]
  exact ⟨inv_pos.2 (pow_pos h.base_pos _), h.epsQ_mem.1, by linarith [h.epsQ_mem.2]⟩

/-- The hypotheses of Proposition 22.2 hold for every `ε̃` in its window. -/
theorem nums {m' : ℕ} {δ' ε : ℚ} (hm : 1 ≤ m') (le : m' ≤ I.m + 2 * (solverC * log (2 / I.δ)))
    (hδ : 0.8 * I.δ ≤ δ' ∧ δ' ≤ 1) (window : (ε : ℝ) ∈ Set.Icc (I.eps constC n) (1.5 * I.eps constC n))
    (hε : 0 < ε₁ ∧ ε₁ < 1) : Nums n m' I.q I.α δ' ε ε₁ where
  m_pos := hm
  two_le := h.two_le
  q_ge := h.q_ge
  α_pos := h.α_pos
  α_lt := h.α_lt
  δ_pos := mod_cast (by linarith [h.δ_mem.1, hδ.1] : 0 < δ')
  δ_le := mod_cast hδ.2
  rate := h.rate
  ε_pos := h.eps_mem.1.trans_le window.1
  ε_le := window.2.trans (h.eps_le hm le hδ)
  ε₁_pos := mod_cast hε.1
  ε₁_lt := mod_cast hε.2

theorem ok (hε : 0 < ε₁ ∧ ε₁ < 1) : (I.par n ε₁).Ok n := by
  have count_nonneg := (Nat.cast_nonneg _).trans (solverCount_mem h.δ_mem.1 h.δ_mem.2).2
  exact ⟨h.nums h.m_pos (by linarith) ⟨by linarith [h.δ_mem.1], h.δ_mem.2⟩
    (I.eps_eq .. ▸ h.epsQ_mem) hε, h.le_k⟩

theorem okSolver (hε : 0 < ε₁ ∧ ε₁ < 1) : (I.parSolver n ε₁).Ok n := by
  have m_le : ((I.m + solverCount I.δ : ℕ) : ℝ) ≤ I.m + 2 * (solverC * log (2 / I.δ)) := by
    push_cast
    linarith [(solverCount_mem h.δ_mem.1 h.δ_mem.2).2]
  exact ⟨h.nums (δ' := 0.8 * I.δ) (le_add_right h.m_pos) m_le ⟨le_rfl, by linarith [h.δ_mem.2]⟩
    (I.eps_eq .. ▸ h.epsQ_mem) hε, h.le_k⟩

/-- The facts on `ε̃` do not depend on `ε₁`. -/
theorem okHalf : (I.par n (1 / 2)).Ok n := h.ok (by norm_num)

/-- The logarithm of `c / ε̃`, if `c` is at most a power of the base. -/
private theorem log_div_epsQ_le {c : ℝ} {j : ℕ} (pos : 0 < c) (le : c ≤ I.base n ^ j) :
    log (c / I.epsQ n) ≤ (j + 1000) * log (I.base n) := by
  logs [h.inv_epsQ_le, h.epsQ_pos, h.base_pos, constC]

theorem etaZ_le : integerSmoothing (I.epsQ n) ≤ 40 * √(logb 2 (I.base n)) := by
  have le_base := h.base_bounds.le_base
  have log_le := h.log_div_epsQ_le (c := 2.001) (j := 3) (by norm_num) (by logs)
  calc integerSmoothing (I.epsQ n) ≤ √(log (2.001 / I.epsQ n) / π) :=
        (etaZ_mem h.okHalf.ε_pos (h.okHalf.ε_small.trans (by norm_num))).2
    _ ≤ √(40 ^ 2 * logb 2 (I.base n)) := sqrt_le_sqrt (by logs)
    _ = _ := by rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

/-- The hypothesis on `n` of Theorem 18.1 implies that of Proposition 22.2 (b) on admissible pairs, where
`b ≤ n + 1`. -/
theorem pairLarge (big : I.Large constC' n) {x : List (QVec n) × ℚ} (hx : PairOk x) : PairLarge (I.epsQ n) x := by
  obtain ⟨le_base, n_le, -⟩ := h.base_bounds
  set ϱ := (stepRho (I.epsQ n) x.2 : ℝ)
  have d_pos : (0 : ℝ) < x.2 := mod_cast hx.2
  have le_ϱ : 2 * (integerSmoothing (I.epsQ n) * x.2) ≤ ϱ := (h.okHalf.rho_mem hx.2).1
  have d_le : 2 * x.2 ≤ ϱ :=
    calc (2 * x.2 : ℝ) ≤ 2 * (integerSmoothing (I.epsQ n) * x.2) := by logs [h.okHalf.one_le_etaZ]
      _ ≤ ϱ := le_ϱ
  have gs_le : maxGramSchmidtNorm (fam x.1) ≤ √2 ^ n * x.2 := hx.1.bounded.le.trans (by logs)
  have ratio_nonneg : 0 ≤ maxGramSchmidtNorm (fam x.1) / ϱ := div_nonneg (maxGramSchmidtNorm_nonneg _) (by linarith)
  have ratio_le : maxGramSchmidtNorm (fam x.1) / ϱ ≤ 2 ^ n := by logs
  have bits_le : logb 2 (4 + maxGramSchmidtNorm (fam x.1) / ϱ) ≤ (n + 1 : ℕ) := by logs [h.two_le]
  have succ_le : ((n + 1 : ℕ) : ℝ) ≤ I.base n ^ 5 := by logs [((n + 1 : ℕ) : ℝ) ≤ 3.6 * I.base n]
  have log_le := h.log_div_epsQ_le (logb_pos one_lt_two (by linarith)) (bits_le.trans succ_le)
  calc _ ≤ largeC * (((5 : ℕ) + 1000) * log (I.base n)) := by gcongr
    _ ≤ constC' * log (I.base n) := by logs [constC']
    _ ≤ n := big

theorem three_le (big : I.Large constC' n) : 3 ≤ n := by
  logs [le_constC', h.le_log_base, show constC' * log (I.base n) ≤ n from big]

end Numbers

end End.Lwe

/-! ## The three forms in which the circuit is given -/

namespace End.Form

variable {C : Common.QuantumCircuit G} (f : Form C) [Gates.Matrices G] [Gates.Lawful G] (wf : C.WellFormed)

/-- The circuit as a box. -/
@[expose] noncomputable def box (E : HEnv := .trivial) : HBox C.inputQubits C.outputQubits :=
  match f with
  | calls σ | copies σ => C.boxM wf σ E
  | given => C.box wf C.blank E

theorem test_box {I : Type} [Enc I] {E} : (f.box wf E).test I = f.test := by
  cases f
  exacts [C.test_boxM wf _ _, C.test_box wf _, C.test_boxM wf _ _]

theorem orc_box {I O : Type} [Enc I] [Enc O] {E} : (f.box wf E).orc I (fun _ => O) = f.orc := by
  cases f
  exacts [C.orc_boxM wf _ _ _, C.orc_box wf _ _, C.orc_boxM wf _ _ _]

theorem law_box {E} : (f.box wf E).law = f.law := by
  cases f
  exacts [funext (C.law_boxM wf _ · E), funext (C.law_box wf · E), funext (C.law_boxM wf _ · E)]

omit [Gates.Matrices G] [Gates.Lawful G] in
theorem loss_le {ε : ℝ} (h : 0 ≤ ε) : f.loss ε ≤ ε := by
  cases f
  exacts [h, le_rfl, h]

end End.Form

section
variable {I : Lwe} {C : Common.QuantumCircuit G} {f : Form C}

theorem End.Lwe.reads_of_fits (wf : C.WellFormed) (hm : 1 ≤ I.m) {y : I.In} (h : (bitsOf y).length ≤ C.inputQubits) :
    I.Reads C := by
  have parts : leafCount y = leafCount y.1 + leafCount y.2 := rfl
  have whole : leafCount y ≤ (bitsOf y).length := leafCount_le_length_bitsOf y
  have row_le : leafCount (y.1 ⟨0, hm⟩) ≤ leafCount y.1 := leafCount_apply_le (f := y.1) ⟨0, hm⟩
  have k_lt : I.k < leafCount (y.1 ⟨0, hm⟩) := by
    simpa only [Enumeration.card_fin] using card_lt_leafCount (y.1 ⟨0, hm⟩)
  have entry_le : leafCount (y.2 ⟨0, hm⟩) ≤ leafCount y.2 := leafCount_apply_le y.2 ⟨0, hm⟩
  have entry_eq : leafCount (y.2 ⟨0, hm⟩) = leafCount (2 ^ I.p) + leafCount ((y.2 ⟨0, hm⟩).cast : ℤ) := rfl
  have p_lt : I.p < leafCount (2 ^ I.p) := (Nat.pow_lt_pow_iff_right one_lt_two).1 (lt_two_pow_leafCount _)
  exact ⟨wf, by omega, by omega⟩

variable [Gates.Matrices G] [Gates.Lawful G]

/-- A distinguisher has so many input qubits. -/
theorem End.Lwe.Distinguishes.reads (h : I.Distinguishes f.test) (wf : C.WellFormed) (hm : 1 ≤ I.m) (hδ : 0 < I.δ) :
    I.Reads C := by
  by_contra no
  have long (y : I.In) : ¬(bitsOf y).length ≤ C.inputQubits := fun le => no (Lwe.reads_of_fits wf hm le)
  have never (ν) : (f.test : RandomFunction I.In _).accepts ν = 0 := by
    simp [← f.test_box wf (E := .trivial), RandomFunction.accepts_eq_ex, HBox.test, long, PMF.real, PMF.expectation]
  exact absurd h (by simpa [Lwe.Distinguishes, RandomFunction.signedAdvantage, never] using hδ)

/-- So does a solver. -/
theorem End.Lwe.Given.reads (h : I.Given C f) {n : ℕ} (hI : I.Numbers n) : I.Reads C := by
  obtain ⟨wf, h⟩ := h
  cases e : I.solver <;> rw [e] at h
  · exact Lwe.Distinguishes.reads h wf hI.m_pos hI.δ_mem.1
  by_contra no
  have long (y : I.In) : ¬(bitsOf y).length ≤ C.inputQubits := fun le => no (Lwe.reads_of_fits wf hI.m_pos le)
  refine absurd h ?_
  simpa [← f.orc_box wf (E := .trivial), Lwe.Solves, RandomFunction.finds_eq_ex, HBox.orc, long, PMF.real,
    PMF.expectation] using hI.δ_mem.1

end

theorem likely_of_pr_le {γ : Type} {μ : PMF (Option γ)} {good : γ → Prop} {r : ℝ}
    (h : μ.prob {o | ¬∃ y ∈ o, good y} ≤ r) : Likely (1 - r) good μ :=
  sub_le_comm.1 ((μ.pr_compl {o | ∃ y ∈ o, good y}).ge.trans h)

/-- `μ` is within statistical distance `η` of a distribution with the property `P`. -/
@[expose] def UpTo {γ : Type} (η : ℝ) (P : PMF γ → Prop) (μ : PMF γ) : Prop := ∃ ν, P ν ∧ μ.totalVariation ν ≤ η

/-- A quarter of the error bound pays for the distance. -/
theorem UpTo.pr_le {γ : Type} {η r : ℝ} {P : PMF γ → Prop} {μ} (h : UpTo η P μ) (small : η ≤ r / 4) {R : γ → Prop}
    (le : ∀ ν, P ν → ν.prob {y | R y} ≤ 3 / 4 * r) : μ.prob {y | R y} ≤ r :=
  have ⟨ν, hν, near⟩ := h
  (μ.pr_le_add_tv ν _).trans (by linarith [le ν hν])

theorem UpTo.likely {γ : Type} {η r : ℝ} {P : PMF (Option γ) → Prop} {μ} (h : UpTo η P μ) (small : η ≤ r / 4)
    {good : γ → Prop} (le : ∀ ν, P ν → ν.prob {o | ¬∃ y ∈ o, good y} ≤ 3 / 4 * r) : Likely (1 - r) good μ :=
  likely_of_pr_le (h.pr_le small le)

theorem half_pow_add_two (n : ℕ) : (2⁻¹ : ℝ) ^ (n + 2) ≤ 2⁻¹ ^ n / 4 := le_of_eq (by ring)

section
variable {Γ : Ctx} {n a o : Γ.ι → ℕ} {I : Γ.ι → Lwe} {ε₁ : Γ.ι → ℚ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]

/-- The numbers are given; `k`, `p` and `m/δ` are polynomially bounded. -/
structure LweCtx (Γ : Ctx) (n : Γ.ι → ℕ) (I : Γ.ι → Lwe) : Prop where
  hn : PolyU Γ n
  hI : Poly Γ fun i => (I i).numbers
  hk : PBd Γ fun i => (I i).k
  hp : PBd Γ fun i => (I i).p
  ratio : PBd Γ fun i => (I i).ratio
  num : ∀ i, (I i).Numbers (n i)

local_rules [le, weaken] LweCtx

namespace LweCtx

variable (h : LweCtx Γ n I)
include h

theorem α : Poly Γ fun i => (I i).α := h.hI.snd.snd.snd.snd.fst

theorem δ : Poly Γ fun i => (I i).δ := h.hI.snd.snd.snd.snd.snd

theorem m : PolyU Γ fun i => (I i).m := by
  refine .of_bd h.hI.snd.fst (h.ratio.of_le fun i => Nat.cast_le (α := ℚ).1 ?_)
  exact (le_div_self (by positivity) (h.num i).δ_mem.1 (h.num i).δ_mem.2).trans (Nat.le_ceil _)

theorem eps : Poly Γ fun i => (I i).epsQ (n i) := by
  have hα := h.α
  have hδ := h.δ
  have bound : PLog Γ fun i => (2 / (I i).α : ℝ) := by poly
  have approx : PolyA Γ fun i => QL.app (log (2 / (I i).α : ℝ)) :=
    ((PolyA.ofNat 2).div (.invRat hα)).log (fun i => (div_pos two_pos (h.num i).α_pos).ne') bound
  poly [Lwe.epsQ, constC, h.m, Poly.approx approx (.const (UnaryNumber.mk 16))]

variable (hε : Poly Γ ε₁) (mem : ∀ i, 0 < ε₁ i ∧ ε₁ i < 1)
include hε mem

theorem par : Par.Given Γ n fun i => (I i).par (n i) (ε₁ i) where
  hn := h.hn
  hk := .of_bd h.hI.fst h.hk
  hm := h.m
  hq := h.hI.snd.snd.fst
  hp := .of_bd h.hI.snd.snd.snd.fst h.hp
  hα := h.α
  hδ := h.δ
  hε := h.eps
  hε₁ := hε
  inv := (((h.hn.bd.mul h.ratio).mul (h.α.leafCount.add (.const 1))).pow constC).of_le fun i =>
    (h.num i).ceil_inv_epsQ_le
  nums i := ((h.num i).ok (mem i)).toNums

/-- The number `N` of Lemma 20.3 is at hand. -/
private theorem realized_of [Rounding] [Rounding.Fast] [HMode] [Phase] [Among] [Turns] [Turns.Built]
    (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (solver : Poly Γ fun i => (I i).solver)
    {t : ∀ i, Alg (subSig (n i)) (γ i)} (ht : Caller Γ t) (hN : PolyU Γ fun i => solverCount (I i).δ) :
    Realized Γ a o (fun i => (I i).subP (ε₁ i) (t i)) fun i β μ =>
      (bif (I i).solver then (I i).Solves (β.orc _ _) else (I i).Distinguishes (β.test _)) →
      ∃ O, SubLaw (I i).α ((I i).epsQ (n i)) (ε₁ i) (correctAns ((I i).epsQ (n i)) (6 * n i / (I i).α)) O ∧
        (t i).Dist (.one O) μ := by
  have P := h.par hε mem
  have hm := P.hm.un_add hN
  have P' : Par.Given Γ n fun i => (I i).parSolver (n i) (ε₁ i) :=
    { P with hm := hm, hp := polyU_digitsOf _ hm P.hα P.hp, hδ := (Poly.const 0.8).rat_mul P.hδ,
             nums := fun i => ((h.num i).okSolver (mem i)).toNums }
  obtain ⟨a', T, hT, builds, law⟩ := exists_solver_unit hΓ ha ho P.hk P.hm hN P.hq P.hp P'.hp P.hα
  obtain ⟨c, viaSolver⟩ := ht.realized_written hΓ P' (fun i => (h.num i).le_k) hT builds [20, 3, 0]
  obtain ⟨c', viaTest⟩ := ht.realized hΓ P (fun i => (h.num i).le_k) ha ho
  refine ⟨fun i => c i + c' i, .cases solver.eq_true ?_ ?_⟩
  · refine (((viaSolver.calls fun _ => le_self_add).le Ctx.Le.refl.sub).text fun x _ _ _ => ?_).imp
      fun ⟨i, solver⟩ β μ answered given => answered ?_
    · simp only [Lwe.subP, x.2, ite_true]
      exact id
    have num := h.num i
    have count := (solverCount_mem num.δ_mem.1 num.δ_mem.2).1
    rw [solver] at given
    exact (law i _ β _ num.α_mem.1 num.α_mem.2 num.δ_pos num.δ_le count (le_max_left ..)
      (le_digitsOf (m := (I i).m) num.α_mem.1 num.δ_pos num.δ_le count) given).trans_eq' (by simp)
  · refine (((viaTest.calls fun _ => le_add_self).le Ctx.Le.refl.sub).text fun x _ _ _ => ?_).imp
      fun x β μ answered given => answered ?_
    · simp only [Lwe.subP, x.2]
      exact id
    rwa [Bool.eq_false_iff.2 x.2] at given

/-- The calls to Sub are answered with the given solver or distinguisher. -/
theorem realized [Rounding] [Rounding.Fast] [HMode] [Phase] [Among] [Turns] [Turns.Built] (hΓ : (QCtx.of Γ).Ok)
    (ha : PolyU Γ a) (ho : PolyU Γ o) (solver : Poly Γ fun i => (I i).solver) {t : ∀ i, Alg (subSig (n i)) (γ i)}
    (ht : Caller Γ t) :
    Realized Γ a o (fun i => (I i).subP (ε₁ i) (t i)) fun i β μ =>
      (bif (I i).solver then (I i).Solves (β.orc _ _) else (I i).Distinguishes (β.test _)) →
      ∃ O, SubLaw (I i).α ((I i).epsQ (n i)) (ε₁ i) (correctAns ((I i).epsQ (n i)) (6 * n i / (I i).α)) O ∧
        (t i).Dist (.one O) μ :=
  have hN := polyU_solverCount h.δ fun i => (h.num i).δ_mem
  .share hN fun count => h.weaken.realized_of hε.weaken (mem ·.1) (hΓ.extPar ..) ha.weaken ho.weaken solver.weaken
    (ht.keeping hN) count

end LweCtx

end

theorem Picks.allowed_bits : Picks.Allowed constC where
  eps I n h := I.eps_eq n constC ▸ h.epsQ_mem
  rho _ _ := stepRho_mem
  scale ε s pos le hs := (sideScale_mem pos le hs).2
  count _ := solverCount_mem
  test := changeCos_cosLast
  alpha m γ hm hγ := by
    have ⟨lower, upper⟩ := gapAlpha_mem hm hγ
    exact ⟨(div_le_iff₀ (by positivity)).1 lower, (le_div_iff₀ (by positivity)).1 upper⟩

/-! ## Closings -/

variable {ι : Type} {u : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {n : ι → ℕ} {I : ι → Lwe}

variable {C : ι → Common.QuantumCircuit G}

/-- The program is told `u` and given `x` and the numbers of input and output qubits of the circuit. -/
abbrev boxCtx (u : ι → ℕ) (x : ∀ i, α i) (C : ι → Common.QuantumCircuit G) : Ctx :=
  told u fun i => (x i, unary (C i).inputQubits, unary (C i).outputQubits)

/-- What is known in `boxCtx`. -/
structure BoxGiven (Γ : Ctx) (u : Γ.ι → ℕ) {α : Γ.ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i)
    (C : Γ.ι → Common.QuantumCircuit G) : Prop where
  ok : (QCtx.of Γ).Ok
  told : PolyU Γ u
  input : Poly Γ x
  inputs : PolyU Γ fun i => (C i).inputQubits
  outputs : PolyU Γ fun i => (C i).outputQubits

theorem boxCtx_given : BoxGiven (boxCtx u x C) u x C :=
  have h : Poly (boxCtx u x C) fun i => (UnaryNumber.mk (u i), x i, unary (C i).inputQubits,
      unary (C i).outputQubits) := .given
  ⟨.of (Poly.un_leafCount h) .sz, h.fst, h.snd.fst, .of_unary h.snd.snd.fst, .of_unary h.snd.snd.snd⟩

private theorem le_boxCtx [Enc G] {β : ι → Type} [∀ i, Enc (β i)] {y : ∀ i, β i} (hu : PolyU (.given y) u)
    (hx : Poly (.given y) x) (hC : Poly (.given y) C) : (Ctx.given y).Le (boxCtx u x C) fun i => i :=
  Poly.le_given (hu.mk (hx.mk ((Poly.unary hC.circuit_a).mk (.unary hC.circuit_o))))

theorem Lwe.poly_numbers {Γ : Ctx} {I : Γ.ι → Lwe} (hI : Poly Γ I) : Poly Γ fun i => (I i).numbers :=
  (hI.of_enc (b := fun i => ((I i).solver, (I i).numbers)) fun _ => rfl).snd

theorem lweCtx_box (num : ∀ i, (I i).Numbers (n i)) (reads : ∀ i, (I i).Reads (C i))
    (hn : PolyU (boxCtx (fun i => (I i).ratio) x C) n) (hI : Poly (boxCtx (fun i => (I i).ratio) x C) I) :
    LweCtx (boxCtx (fun i => (I i).ratio) x C) n I :=
  have inputs := boxCtx_given.inputs.bd
  ⟨hn, Lwe.poly_numbers hI, inputs.of_le fun i => (reads i).k_le, inputs.of_le fun i => (reads i).p_le,
    boxCtx_given.told.bd, num⟩

theorem lweCtx_told (num : ∀ i, (I i).Numbers (n i)) (hn : PolyU (told (fun i => (I i).ratio + (I i).k + (I i).p) x) n)
    (hI : Poly (told (fun i => (I i).ratio + (I i).k + (I i).p) x) fun i => (I i).numbers) :
    LweCtx (told (fun i => (I i).ratio + (I i).k + (I i).p) x) n I :=
  have hu : PolyU (told (fun i => (I i).ratio + (I i).k + (I i).p) x) fun i => (I i).ratio + (I i).k + (I i).p :=
    (Poly.given (x := fun i => (UnaryNumber.mk ((I i).ratio + (I i).k + (I i).p), x i))).fst
  ⟨hn, hI, hu.bd.of_le fun _ => by omega, hu.bd.of_le fun _ => by omega, hu.bd.of_le fun _ => by omega, num⟩

theorem Lwe.poly_ratio {Γ : Ctx} {I : Γ.ι → Lwe} (hI : Poly Γ I) : Poly Γ fun i => (I i).ratio := by
  poly [Lwe.ratio, Lwe.poly_m hI, Lwe.poly_δ hI]

theorem Lwe.poly_bound {Γ : Ctx} {I : Γ.ι → Lwe} (hI : Poly Γ fun i => (I i).numbers) :
    Poly Γ fun i => (I i).ratio + (I i).k + (I i).p := by
  poly [Lwe.ratio, hI.fst, hI.snd.fst, hI.snd.snd.snd.fst, hI.snd.snd.snd.snd.snd]

variable [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)]

theorem End.Form.access_after [Gates.Matrices G] [Enc G] {α γ : Type} [Enc α] [Enc γ] {C : Common.QuantumCircuit G}
    {P : QProg} {g u} {x : α} {Φ : PMF (Option γ) → Prop} (finds : Ticker.FindsBeside g u x) :
    (f : Form C) → f.access P u x Φ → f.access (P.after g) u x Φ
  | .calls _, h => PolyOracleProgram.RunsTemplates.after (finds.at _) h
  | .given, h => PolyQuantumProgram.Returns.after (finds.at _) h
  | .copies _, h => PolyOracleProgram.Runs.after (finds.at _) h

/-! The closings of Part 3 get `Letters G`, `Equipped G` and the words for the rotations and phase shifts from the kit
(`Kit.Fits.turned`); their templates touch the given circuit through calls only (`HMode.plain`), and over `G` they
have no gate `t` (`Phase.none`). -/

section
variable [Gates.Matrices G] [Gates.Lawful G] [Enc G] [Letters G] [Gates.Equipped G] {C : ι → Common.QuantumCircuit G}
  {τ : Turns} {W} (worded : @Turns.Worded (HMode.plain.gates G) .none τ (Letters.env G) W)
include worded

/-- CLOSING: the three programs; only the one on the machine makes an error. -/
theorem Realized.exists_prog_loss {A : Turns → ∀ i, Printed (Option (γ i))} {Ψ}
    (h : ∀ [HMode] [Phase] [Among] [τ : Turns] [Turns.Built],
      Realized (boxCtx u x C) (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) (A τ) Ψ)
    (wf : ∀ i, (C i).WellFormed) {L : ι → ℕ} (hL : PolyU (boxCtx u x C) L)
    (found : Poly (.given x) x → Poly (.given x) u := by exact fun _ => by poly) :
    ∃ᵈ s : MadeBoxAfter, ∀ i, s.prog.Obeys (T := ⟨τ, .machine⟩) (2⁻¹ ^ L i) (C i) (u i) (x i) (A · i) ∧
      ∀ (f : Form (C i)) Φ, (∀ E μ, UpTo (f.loss (2⁻¹ ^ L i)) (Ψ i (f.box (wf i) E)) μ → Φ μ) →
        f.access s.prog (u i) (x i) Φ := by
  obtain ⟨guest, finds⟩ := exists_ticker_beside (found .given)
  have g : Poly (told u fun i => (x i, C i)) fun i => (UnaryNumber.mk (u i), x i, C i) := .given
  have φ := le_boxCtx (u := u) (x := x) (C := C) g.fst g.snd.fst g.snd.snd
  obtain ⟨Q, hQ⟩ : ∃ᵈ Q : MadeQ, ∀ i, Q.qalg.FollowsOver (2⁻¹ ^ L i) (C i) (u i) (x i, C i) (A .machine i) ∧
      ∀ Φ : _ → Prop, (∀ μ, UpTo (2⁻¹ ^ L i) (Ψ i ((C i).box (wf i) (C i).blank)) μ → Φ μ) →
        Q.qalg.Returns (u i) (x i, C i) Φ := by
    let callsOnly := HMode.plain
    obtain ⟨_, t, H⟩ := @h _ _ _ .machine _
    obtain ⟨Q, hQ⟩ := (HFast.le H.fast φ).weaken.exists_runner_over (.gates .plain G) .none HMode.le_over (hL.le φ)
      (.const 1) g.snd.snd wf
    refine ⟨Q, fun i => ⟨(hQ i).2 _ (H.follows i), fun Φ hΦ => ?_⟩⟩
    obtain ⟨μ, within, run⟩ := (hQ i).1
    obtain ⟨ν, hν, good⟩ := H.exists_law i ((C i).box (wf i) (C i).blank) trivial
    exact run Φ (hΦ μ ⟨ν, good, mod_cast within.tv_le (H.fast.wf i) hν⟩)
  let callsAndGates := HMode.plain.gates G
  let withoutT := Phase.none
  let E := Letters.env G
  let among := Among.only E
  obtain ⟨_, t, H⟩ := @h _ _ _ τ worded.built
  obtain ⟨c, hc, ht⟩ := H.fast.bounded
  obtain ⟨P, e, hP⟩ := ht.exists_callerM G (E := E)
  obtain ⟨d, -, hd⟩ := hc.exists_le_base 0
  obtain ⟨R, hR⟩ := (HFast.le ht φ).exists_sent (E := E) (.const 1) (Density.poly_gates g.snd.snd) g.snd.snd.circuit_w
    g.snd.snd.circuit_w fun _ => le_rfl
  have templates i (D : Common.QuantumCircuit G) (hD : D.WellFormed) (ha : D.inputQubits = (C i).inputQubits)
      (ho : D.outputQubits = (C i).outputQubits) :=
    QL.Follows.templates G (E := E) (P := A τ i) (T := t i) hD (ha ▸ ho ▸ H.follows i) rfl
  suffices access : ∀ i (f : Form (C i)) Φ, (∀ E μ, UpTo (f.loss (2⁻¹ ^ L i)) (Ψ i (f.box (wf i) E)) μ → Φ μ) →
      f.access (MadeBox.prog ((P, e + d), Q, R)) (u i) (x i) Φ by
    have halts i f := access i f ⊤ fun _ _ _ => trivial
    refine ⟨(guest, (P, e + d), Q, R), fun i => ⟨⟨QProg.untold_after .., fun D hD ha ho =>
      .after ((finds i).at _) ?_ (halts i (.calls (C i).blank.state)).runs.halts,
      (hQ i).1.after ((finds i).at _) (halts i .given), .after ((finds i).at _) ((hR i).2 _ fun D hD ha ho => ?_)
        (halts i (.copies (C i).blank.state)).halts⟩, fun f Φ hΦ => Form.access_after (finds i) f (access i f Φ hΦ)⟩⟩
    · obtain ⟨script, out, printed, shown⟩ := templates i D hD ha ho
      exact ⟨script, printed, out, fun κ input given => ((hP i).1 κ input given).mono
        fun l y _ run result => ⟨y, Behavior.to_loose (shown _ _ _ run), result⟩⟩
    · obtain ⟨script, out, printed, shown⟩ := templates i D hD ha ho
      exact ⟨script, out, printed, fun _ _ _ => shown _ _ _⟩
  intro i f Φ hΦ
  have exact σ (hΦ : ∀ μ, UpTo 0 (Ψ i ((C i).boxM (wf i) σ E)) μ → Φ μ) μ
      (law : (t i).Below (holeLaws ((C i).boxM (wf i) σ E)) μ) : Φ μ :=
    have ⟨ν, hν, good⟩ := H.exists_law i ((C i).boxM (wf i) σ E) rfl
    hΦ μ ⟨ν, good, by simp [law.eq fun f => (hν f).le]⟩
  rcases f with σ | _ | σ
  · have run := ((hP i).2 _ (wf i) rfl rfl σ).1 Φ (exact σ (hΦ E))
    have total := QuantumCircuit.total_specM (wf i) σ G
    set y := (x i, unary (C i).inputQubits, unary (C i).outputQubits)
    have size_le : leafCount y ≤ (bitsOf y).length := leafCount_le_length_bitsOf y
    refine ⟨run.runs.mono (fun _ => .rfl) (fun _ h => ⟨h.1, h.2.1, h.2.2 (H.kind i)⟩) le_rfl fun _ => id, run.calls.mono
      ?_, run.size.mono ?_⟩
    · have pos : 0 < leafCount y := BinaryTree.size_pos _
      have input : (BinaryTree.ofUnary (u i)).size + leafCount y < 2 ^ 0 * ((bitsOf y).length + u i + 2) := by
        rw [BinaryTree.size_ofUnary]
        omega
      exact (one_mul _).trans_le <|
        (hd i _ (by omega) input).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..))
    · calc 1 * (leafCount y + u i + 2) ^ e ≤ ((bitsOf y).length + u i + 2) ^ e := by rw [one_mul]; gcongr
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..)
  · exact (hQ i).2 Φ (hΦ _)
  · have same : (wf i).speltAs.box σ.2 le_rfl E = (C i).boxM (wf i) σ E :=
      congrArg ((C i).boxM (wf i) · E) (Common.QuantumCircuit.padded_self σ)
    exact (((hR i).1 G _ (wf i).speltAs σ.1 σ.2).2 Φ (same ▸ exact σ (hΦ E))).2 (H.kind i)

/-- The same with one bound for the error. -/
theorem Realized.exists_prog {A : Turns → ∀ i, Printed (Option (γ i))} {Ψ}
    (h : ∀ [HMode] [Phase] [Among] [τ : Turns] [Turns.Built],
      Realized (boxCtx u x C) (fun i => (C i).inputQubits) (fun i => (C i).outputQubits) (A τ) Ψ)
    (wf : ∀ i, (C i).WellFormed) {L : ι → ℕ} (hL : PolyU (boxCtx u x C) L)
    (found : Poly (.given x) x → Poly (.given x) u := by exact fun _ => by poly) :
    ∃ᵈ s : MadeBoxAfter, ∀ i, s.prog.Obeys (T := ⟨τ, .machine⟩) (2⁻¹ ^ L i) (C i) (u i) (x i) (A · i) ∧
      ∀ (f : Form (C i)) Φ, (∀ E μ, UpTo (2⁻¹ ^ L i) (Ψ i (f.box (wf i) E)) μ → Φ μ) →
        f.access s.prog (u i) (x i) Φ := by
  obtain ⟨s, H⟩ := Realized.exists_prog_loss worded h wf hL found
  exact ⟨s, fun i => ⟨(H i).1, fun f Φ hΦ => (H i).2 f Φ fun E μ ⟨ν, law, near⟩ =>
    hΦ E μ ⟨ν, law, near.trans (f.loss_le (by positivity))⟩⟩⟩

end

variable {t : ∀ i, Alg (subSig (n i)) (Option (γ i))}

/-- An algorithm that calls Sub, with classical procedures `s` and the distinguisher as an oracle. -/
theorem LweCtx.exists_oalg (h : LweCtx (told u x) n I) (c k : ℕ) (hc : 2 ≤ c) (ht : Caller (told u x) t)
    {s : ∀ {n} (J : Job n), Alg J.Sig (Answer n)} (hs : ∀ {Γ : Ctx} {n : Γ.ι → ℕ} {J : ∀ i, Job (n i)}, Job.Given Γ J →
      Brisk Γ (fun _ => finAns) fun i => s (J i))
    (classical : ∀ i y, PairOk (n := n i) y → (s (((I i).par (n i) (failure c k (n i))).step y)).Asks ⊤ (·.isLeft))
    (found : Poly (.given x) x → Poly (.given x) u) :
    ∃ᵈ R : MadeAfter, ∀ i, let P := (I i).par (n i) (failure c k (n i))
      R.oalg.Executes (u i) (x i) (fun _ => 8) ((t i).subst (S' := Ask (I i).In fun _ => Bool) fun y =>
        (s (P.step y)).subst viaAsk) ∧
      ∀ (T : Test _ _ _ P.p) (good : γ i → Prop) (r : ℝ), 0 ≤ r → (∀ O, P.RunsAsk s T O →
        ((t i).prob (.one O) fun o => ¬∃ y ∈ o, good y) ≤ .ofReal (3 / 4 * r)) →
      R.oalg.Runs (u i) (x i) T.spec ⊤ ⊤ (Likely (1 - r) good) := by
  have given := h.par (poly_failure h.hn c k) fun i => failure_mem (h.num i).two_le hc
  obtain ⟨fast, H⟩ := ht.withAsk given (s := fun _ => s) (hs (given.step fun i => (h.num i).le_k)) classical
  obtain ⟨R, hR⟩ := (Fast.of_brisk fast (P := fun _ _ => True) ⟨.const (UnaryNumber.mk 8), PolyDec.bool⟩).exists_untold
    (found .given)
  refine ⟨R, fun i => ⟨fun κ input given => ((hR i).executes κ input given).mono fun _ y _ run out =>
    ⟨y, Behavior.to_loose (Par.shown_classical (Display.starts_ask ..) run), out⟩,
    fun T good r hr le => (hR i).law fun μ hμ => likely_of_pr_le ?_⟩⟩
  obtain ⟨O, hO, le'⟩ := H i T
  exact (hμ.pr_le (by positivity) ((le' _).trans (le O hO))).trans (by linarith)

end QL.P02
