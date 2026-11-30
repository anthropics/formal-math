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
import QL.Given.Programs.Bridge
import QL.Papers.QuantumStep
import QL.P02.PartThree.Classical
import QL.P02.Iterate.Bits
import QL.P02.PartThree.Replace
import QL.P02.PartThree.Inner.Step
import QL.P02.QKit
import QL.P02.Side.Shortest
import QL.Quantum.Built.Tables
import QL.Prob.Test.Solvers

/-! # Paper 2, Part 3: the statements of `PaperDefs/P02` and `PaperDetails/P02` -/

public section

namespace QL.P02

open Common End

section
variable {𝒢 : GateSet} {D : Common.QuantumCircuit 𝒢.Gate}

/-- The three programs. -/
private def algorithm (P : QProg) : QuantumAlgorithm :=
  ⟨P.given.prog, 7 * P.given.timeExponent, P.device, P.calls.alg, P.calls.exponent⟩

/-- The three forms; with advice, the circuit is called or it is given. -/
private def form (called : Bool) : Option D.State → Form D
  | none => .given
  | some σ => bif called then .calls σ else .copies σ

private theorem test_form {I : Type} [Enc I] (called) (σ : Option D.State) :
    (form called σ).test (I := I) = asDecider D σ := by
  cases called <;> cases σ <;> rfl

private theorem orc_form {I O : Type} [Enc I] [Enc O] (called) (σ : Option D.State) :
    (form called σ).orc (I := I) (O := O) = asSolver D σ := by
  cases called <;> cases σ <;> rfl

private theorem given_form {k m q p : ℕ} [NeZero q] {α δ : ℚ} {solver} {σ : Option D.State} (wf : D.WellFormed)
    (h : AttacksLWE solver k m q p α δ (outputLaw D σ)) (called) :
    Lwe.Given ⟨solver, k, m, q, p, α, δ⟩ D (form called σ) := by
  simp only [AttacksLWE, RandomFunction.testAdvantage_test] at h
  cases solver <;> cases called <;> cases σ <;> exact ⟨wf, h⟩

/-- The input is written as in the end theorems. -/
private theorem runs_of_enc {α α' γ I : Type} {O : I → Type} [Enc α] [Enc α'] [Enc γ] [Enc I] [∀ x, Enc (O x)]
    {P : PolyOracleProgram} {u : ℕ} {x : α} {x' : α'} {L : OracleClass I O} {ok Q} {Φ : PMF (Option γ) → Prop}
    (h : P.Runs u x L ok Q Φ) (same : enc x = enc x') : P.Runs u x' L ok Q Φ :=
  ⟨fun κ input given => h.halts κ input (given.of_enc same.symm), h.total,
    fun κ input given => h.calls κ input (given.of_enc same.symm),
    fun κ input given => h.output κ input (given.of_enc same.symm)⟩

private theorem finds_of_access {α α' γ : Type} [Enc α] [Enc α'] [Enc γ] [Enc.Injective γ] {P : QProg} {u : ℕ} {x : α}
    {x' : α'} {good good' : γ → Prop} {p : ℝ} {σ : Option D.State}
    (h : ∀ called, P.Untold ∧ (form called σ).access P u x (Likely p good)) (same : enc x = enc x')
    (imp : ∀ y, good y → good' y) : (algorithm P).Finds u x' D good' p σ := by
  have pair : enc (x, D) = enc (x', D) := congrArg (BinaryTree.cons · _) same
  obtain ⟨⟨-, called⟩, untold, h⟩ := And.intro (h true) (h false)
  cases σ with
  | none =>
    have time := (Common.qtime_of_untold untold.2.1 h).mono le_rfl imp le_rfl
    have words : wordsOf (x, D) = wordsOf (x', D) := congrArg (fun v : BinaryTree => wordsOf v) pair
    have length : bitSize (x, D) = bitSize (x', D) := congrArg (fun v : BinaryTree => bitSize v) pair
    rw [QuantumTime, words, length] at time
    simpa only [QuantumAlgorithm.Finds, algorithm, QuantumTime, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using time
  | some σ =>
    have weaker μ (likely : Likely p good μ) : Likely p good' μ :=
      likely.trans (μ.pr_mono fun _ ⟨y, hy, right⟩ => ⟨y, hy, imp y right⟩)
    have triple : enc (x, unary D.inputQubits, unary D.outputQubits) =
        enc (x', unary D.inputQubits, unary D.outputQubits) := congrArg (BinaryTree.cons · _) same
    have length : (bitsOf (x, unary D.inputQubits, unary D.outputQubits)).length =
        bitSize (x', unary D.inputQubits, unary D.outputQubits) := congrArg (fun v : BinaryTree => bitSize v) triple
    obtain ⟨runs, calls, size⟩ := called
    have := h.total
    exact ⟨untold.2.2, (runs_of_enc h pair).mono (fun _ => .rfl) (fun _ _ => trivial) le_rfl weaker, untold.1,
      (runs_of_enc runs triple).imp weaker, fun κ input given => length ▸ calls κ input (given.of_enc triple.symm),
      fun κ input given => length ▸ size κ input (given.of_enc triple.symm)⟩

/-- The program that has circuits run on copies of the advice. -/
private theorem solvesWithCircuit {α I γ : Type} [Enc α] [Enc I] [Enc γ] {Q : QuantumAlgorithm} {u : ℕ} {a : α}
    {A : Search I fun _ => γ} {good : I → γ → Prop} {p : ℝ} {σ : D.State}
    (h : ∀ x, A.IsInstance x → Q.Finds u (a, x) D (good x) p (some σ))
    (imp : ∀ x y, good x y → A.IsSolution x y := by exact fun _ _ => id) : SolvesWithCircuit Q.control u a D σ A p :=
  fun x hx => (h x hx).2.1.imp fun μ likely =>
    likely.trans (μ.pr_mono fun _ ⟨y, hy, right⟩ => ⟨y, hy, imp x y right⟩)

end

private theorem numbers {n k m q p : ℕ} [NeZero q] {α δ : ℚ} {solver} (h : AdmissibleNumbers n k m q α δ) :
    Lwe.Numbers ⟨solver, k, m, q, p, α, δ⟩ n :=
  have ⟨hn, hk, hm, hq, α₀, α₁, δ₀, δ₁, rate⟩ := h
  ⟨hn, hk, hm, hq, ⟨α₀, α₁⟩, ⟨δ₀, δ₁⟩, rate⟩

private theorem basisBetween {n c c' : ℕ} {I : Lwe} {B : RatMatrix n n} {s : ℚ} {U} (h : Between I c c' B s U) :
    (BasisBetween n (I.eps c n) (c' * √n / I.α)).IsSolution (B, s) U := by
  obtain ⟨free, le, primitive, lower, upper⟩ := h
  rw [latOf_eq] at le primitive lower upper
  rw [← div_mul_eq_mul_div] at upper
  exact ⟨free_iff.1 free, ⟨le, primitive⟩, lower, upper⟩

private theorem isFullList {n c c' : ℕ} {I : Lwe} {B : RatMatrix n n} {s : ℚ} {y} (h : BetweenShort I c c' B s y) :
    IsFullList (spannedLattice (points y.1)) y.2 ∧ ∀ i, ‖points y.2 i‖ ≤ c' * n / I.α * s := by
  obtain ⟨between, free, length, short⟩ := h
  have rank := (free_iff.1 between.1).isBasis.latticeRank_eq
  rw [latOf_eq] at short
  exact ⟨⟨free_iff.1 free, fun i => (short _ (List.getElem_mem _)).1, length.trans rank.symm⟩,
    fun i => (short _ (List.getElem_mem _)).2⟩

private theorem reducesToLWE : ReducesToLWE constC := fun 𝒢 standard => by
  obtain ⟨kit, fits⟩ := standard.exists_kit
  obtain ⟨s, _, _, _, _, _, _, -, h⟩ := @exists_theoremC .bits Rounding.fast_bits kit 𝒢 fits
  refine ⟨algorithm s.prog, fun n k m q p _ α δ solver D σ B admissible wf solves basis => ?_⟩
  exact finds_of_access (fun called => (h n _ B D _ (numbers admissible) (given_form wf solves called) basis).imp_left
    And.left) rfl fun v all => ⟨⟨all.2.2.2, all.2.1⟩, all.2.2.1⟩

theorem theorem_C_detailed : Theorem_C_detailed := ⟨_, reducesToLWE⟩

private theorem theoremCWith {C : ℕ} (h : ReducesToLWE C) : TheoremCWith C := fun 𝒢 standard =>
  have ⟨Q, finds⟩ := h 𝒢 standard
  ⟨Q.control, fun n k m q p _ α δ solver D σ admissible wf solves => solvesWithCircuit
    (finds n k m q p α δ solver D (some σ) · admissible wf solves) fun _ _ => And.left⟩

theorem theorem_C : Theorem_C := theorem_C_detailed.imp fun _ => theoremCWith

open Real Five in
/-- The algorithm of Theorem C, with its vectors ordered by their norms, solves `SMP`. -/
private theorem exists_smpFromLwe [Rounding] [Rounding.Fast] (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ P : QProg, ∀ (n) (I : Lwe) (B : RatMatrix n n) (C : Common.QuantumCircuit 𝒢.Gate) (f : Form C),
      I.Numbers n → I.Given C f → HasIndependentColumns B → P.Untold ∧ f.access P I.ratio (I, B) (Likely
        (1 - 2⁻¹ ^ n) ((SMP n (constC * n * √(logb 2 (n * I.m * log (2 / I.α) / I.δ)) / I.α)).IsSolution B)) := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (fun z : InstC G => z.I.ratio) (fun z => (z.I, z.B)) (·.C)
  have hx : Poly Γ fun z : InstC G => (z.I, z.B) := boxCtx_given.input
  have hB : Poly Γ InstC.B := hx.snd
  have hI : LweCtx Γ InstC.n InstC.I := lweCtx_box (·.num) (·.reads) hB.un_dim hx.fst
  obtain ⟨ok, -, -, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  have real [HMode] [Phase] [Among] [Turns] [Turns.Built] :=
    (hI.realized_spans (poly_failure hI.hn 9 4) (fun z => failure_mem z.num.two_le (by norm_num)) ok ha ho
      (Lwe.poly_solver hx.fst) hB (·.basis)).imp fun _ does => (does.step (f := fun _ y => y.map sorted) [1, 2, 1]
        (.option_map .var (poly_sorted hI.hn.weaken.weaken .var))).imp (R' := ⊤) (fun _ _ _ => id) fun _ _ _ => trivial
  obtain ⟨s, H⟩ := Realized.exists_prog worded (A := fun _ (z : InstC G) =>
    (z.I.subP (failure 9 4 z.n) (scalesOn z.B)).within fun t => t.bind fun o => .step [1, 2, 1] (o.map sorted))
    real (·.reads.wf) (hI.hn.un_add (.const (UnaryNumber.mk 2))) fun h => Lwe.poly_ratio h.fst
  refine ⟨s.prog, fun n I B C f h g hB => ?_⟩
  obtain ⟨obeys, closed⟩ := H ⟨n, I, B, C, h, hB, g.reads h⟩
  refine ⟨obeys.1, closed f _ fun _ μ near => near.likely (half_pow_add_two n) ?_⟩
  rintro _ ⟨ν, spans, rfl⟩
  rw [f.orc_box, f.test_box] at spans
  refine (PMF.pr_map ..).trans_le ((PMF.pr_mono _ fun _ => mt ?_).trans
    ((spans g.2 _ fun _ all => all.2.2.2).trans_eq (total_failure h.two_le)))
  rintro ⟨v, rfl, sol⟩
  have := h.α_mem.1
  exact ⟨_, rfl, smp_of_minima (by positivity) hB sol⟩

theorem abstract_LWE_detailed : Abstract_LWE_detailed := by
  refine ⟨constC, fun 𝒢 standard => ?_⟩
  obtain ⟨kit, fits⟩ := standard.exists_kit
  obtain ⟨s, _, _, _, _, _, _, -, svp⟩ := @exists_svpFromLwe .bits Rounding.fast_bits kit 𝒢 fits
  obtain ⟨P, smp⟩ := @exists_smpFromLwe .bits Rounding.fast_bits kit 𝒢 fits
  refine ⟨algorithm s.prog, algorithm P, fun n k m q p _ α δ solver D σ B admissible wf solves basis => ⟨?_, ?_⟩⟩
  · exact finds_of_access (fun called => (svp n _ B D _ (numbers admissible) (given_form wf solves called)
      basis).imp_left And.left) rfl fun _ => id
  · have := (numbers (p := p) (solver := solver) admissible).α_mem.1
    exact finds_of_access (fun called => smp n _ B D _ (numbers admissible) (given_form wf solves called) basis) rfl
      fun v sol => ⟨sol, (sub_SIVP_SMP (by positivity) B basis).2 v sol⟩

theorem abstract_LWE : Abstract_LWE := abstract_LWE_detailed.imp fun _ h 𝒢 standard =>
  have ⟨Q, _, finds⟩ := h 𝒢 standard
  ⟨Q.control, fun n k m q p _ α δ solver D σ admissible wf solves => solvesWithCircuit fun B basis =>
    (finds n k m q p α δ solver D (some σ) B admissible wf solves basis).1⟩

private theorem findsSublatticeBetween : FindsSublatticeBetween constC constC' := by
  refine ⟨Nat.le_add_left 1 (1005 * largeC + 23), reducesToLWE, fun 𝒢 standard => ?_⟩
  obtain ⟨kit, fits⟩ := standard.exists_kit
  obtain ⟨s, _, _, _, _, _, _, -, h⟩ := @exists_sides .bits Rounding.fast_bits kit 𝒢 fits
  refine ⟨algorithm s.prog, fun n k m q p _ α δ solver D σ B s admissible wf solves basis pos large => ?_⟩
  have finds called := h n _ B s D _ (numbers admissible) (given_form wf solves called) basis pos
  refine finds_of_access (fun called => And.intro (finds called).1.1 ((finds called).2 large)) rfl ?_
  rintro ⟨U, V⟩ right
  have between := basisBetween right.1
  have ⟨full, short⟩ := isFullList right
  exact ⟨between, full, short⟩

theorem theorem_18_1_detailed : Theorem_18_1_detailed := ⟨_, _, findsSublatticeBetween⟩

theorem theorem_18_1 : Theorem_18_1 :=
  have ⟨C, C', one, thmC, h⟩ := theorem_18_1_detailed
  ⟨C, C', one, theoremCWith thmC, fun 𝒢 standard =>
    have ⟨Q, finds⟩ := h 𝒢 standard
    ⟨Q.control, fun n k m q p _ α δ solver D σ admissible large wf solves (B, s) ⟨basis, pos⟩ =>
      (finds n k m q p α δ solver D (some σ) B s admissible wf solves basis pos large).2.1.imp fun μ likely =>
        likely.trans (μ.pr_mono fun _ ⟨(U, V), mem, between, full, short⟩ => ⟨(U, V), mem, between,
          full.card.trans ((finrank_span_eq_card (between.1.restrict_scalars' ℤ)).trans (Fintype.card_fin _)),
          full.indep, fun i => ⟨full.mem i, short i⟩⟩)⟩⟩

open Real in
/-- The proofs bound the factors on GapSVP with natural logarithms. -/
private theorem sqrt_log_le {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) : √(a * log x) ≤ √(a * logb 2 x) := by
  gcongr
  exact le_div_self (log_nonneg hx) (log_pos one_lt_two) (log_two_lt_d9.le.trans (by norm_num))

open Real in
private theorem factor_le_logb {a b m n : ℝ} (h : a * √(m * log m) ≤ b * √(log n)) :
    a * √(m * logb 2 m) ≤ b * √(logb 2 n) := by
  have pos := (log_pos one_lt_two).le
  rw [logb, logb, ← mul_div_assoc, sqrt_div' _ pos, sqrt_div' _ pos, ← mul_div_assoc, ← mul_div_assoc]
  gcongr

theorem corollary_18_2_detailed : Corollary_18_2_detailed := by
  obtain ⟨degree, size⟩ := exists_gap_size
  have ends (𝒢 : GateSet) (standard : 𝒢.Standard) := standard.exists_kit.elim fun kit fits =>
    (@exists_searchToDecision_of_size .bits Rounding.fast_bits kit 𝒢 fits).imp fun _ h => h _ size
  refine ⟨10 ^ 6, degree, fun 𝒢 standard => ?_, fun c => ?_⟩
  · obtain ⟨s, ⟨_, _, _, _, _, _, -, h⟩, -⟩ := ends 𝒢 standard
    refine ⟨algorithm s.prog, fun n m γ D σ B ⟨hn, hm, γ₁, γ₂, small⟩ wf solves basis => ?_⟩
    exact finds_of_access (fun called => (h n m γ B D (form called σ)
      ⟨hn, hm, ⟨γ₁, γ₂⟩, small, wf, by rwa [test_form]⟩ basis).imp_left And.left) rfl fun _ sol => minima_mono sol <| by
        gcongr _ * ?_ * _
        exact sqrt_log_le m.cast_nonneg (mod_cast (by omega : 1 ≤ m))
  · obtain ⟨_, -, linear⟩ := ends _ GateSet.standard_machine
    obtain ⟨n₀, M, M', h⟩ := linear c
    refine ⟨n₀, M, max M M', fun n hn => ?_⟩
    obtain ⟨le_m, m_le, factor, small⟩ := h n hn
    refine ⟨m_le.trans (by gcongr; exact le_max_left ..), (factor_le_logb factor).trans ?_, fun γ γ₁ γ₂ =>
      ⟨hn, le_m, γ₁, small γ γ₁ γ₂⟩⟩
    gcongr
    exact le_max_right ..

open Real in
/-- One multiple of `n` serves as the number `m` of Corollary 18.2 for all `n ≥ 2`. -/
private theorem exists_gapMultiple (C c : ℕ) : ∃ M M' : ℕ, ∀ n ≥ 2, let m := M * n
    C * n * √(m * logb 2 m) ≤ M' * n ^ (3 / 2 : ℝ) * √(logb 2 n) ∧
      ∀ γ : ℚ, 1 ≤ γ → γ ≤ n ^ c → GapNumbersAdmissible n m γ :=
  ⟨4 * (c + 2) + 313, _, fun n hn => ⟨factor_le_logb (gap_factor_le C hn (by nlinarith) le_rfl), fun γ γ₁ γ₂ =>
    ⟨hn, max_le (by nlinarith) (by nlinarith), γ₁, gap_conditions hn (by nlinarith) (by nlinarith) γ₁ γ₂⟩⟩⟩

theorem corollary_18_2 : Corollary_18_2 :=
  have ⟨C, degree, h, _⟩ := corollary_18_2_detailed
  ⟨C, degree, fun 𝒢 standard =>
    have ⟨Q, finds⟩ := h 𝒢 standard
    ⟨Q.control, fun n m γ D σ admissible wf solves =>
      solvesWithCircuit (finds n m γ D (some σ) · admissible wf solves)⟩,
    exists_gapMultiple C⟩

theorem abstract_GapSVP_detailed : Abstract_GapSVP_detailed := by
  obtain ⟨degree, size⟩ := exists_gap_size
  refine ⟨degree, fun 𝒢 standard => ?_⟩
  obtain ⟨kit, fits⟩ := standard.exists_kit
  obtain ⟨s, h⟩ := @exists_svpFromGap_of_size .bits Rounding.fast_bits kit 𝒢 fits
  obtain ⟨_, _, _, _, _, _, -, h⟩ := h degree size
  refine ⟨algorithm s.prog, fun c => ?_⟩
  obtain ⟨n₀, M₀, M, h⟩ := h c
  refine ⟨n₀, M₀, M, fun n hn => ⟨(h n hn).1, fun γ D σ B γ₁ γ₂ wf solves basis => ?_⟩⟩
  exact finds_of_access (fun called => ((h n hn).2 γ B D (form called σ) γ₁ γ₂ wf (by rwa [test_form]) basis).imp_left
    And.left) rfl <| (sub_SVP (by
      gcongr _ * ?_ * _
      simpa using sqrt_log_le zero_le_one (mod_cast one_le_two.trans hn)) B basis).2

theorem abstract_GapSVP : Abstract_GapSVP := by
  obtain ⟨degree, size⟩ := exists_gap_size
  refine ⟨degree, fun 𝒢 standard => ?_⟩
  obtain ⟨kit, fits⟩ := standard.exists_kit
  obtain ⟨s, h⟩ := @exists_svpFromGap_of_ok .bits Rounding.fast_bits kit 𝒢 fits
  obtain ⟨_, _, _, _, _, _, -, h⟩ := h degree size
  refine ⟨(algorithm s.prog).control, fun c => ?_⟩
  obtain ⟨M, M', multiple⟩ := exists_gapMultiple (10 ^ 6) c
  refine ⟨M, M', fun n hn γ D σ γ₁ γ₂ wf solves => solvesWithCircuit fun B basis => ?_⟩
  obtain ⟨factor, admissible⟩ := multiple n hn
  obtain ⟨-, le_m, -, γ_le, small⟩ := admissible γ γ₁ γ₂
  refine finds_of_access (fun called => (h n _ γ _ B D (form called (some σ)) ⟨hn, le_m, ⟨γ₁, γ_le⟩, small⟩
    (mul_le_mul_of_nonneg_right (.trans ?_ factor) (mod_cast zero_le_one.trans γ₁)) wf (by rwa [test_form])
      basis).imp_left And.left) rfl fun _ => id
  gcongr _ * ?_
  exact sqrt_log_le (Nat.cast_nonneg _) (mod_cast (by omega : 1 ≤ M * n))

theorem theorem_19_6 : Theorem_19_6 := quantumStep

theorem proposition_23_1_detailed : Proposition_23_1_detailed := by
  obtain ⟨s, s', untold, _, _, -, h⟩ := @exists_classical .bits Rounding.fast_bits
  refine ⟨_, _, 24, s.oalg, s'.oalg, findsSublatticeBetween, untold.1, untold.2,
    fun n k m q p _ α δ T admissible large wide test B basis => ?_⟩
  obtain ⟨one, -, all⟩ := h n ⟨false, k, m, q, p, α, δ⟩ B (numbers admissible) large wide basis
  replace test := test.trans_eq (T.testAdvantage_test ..)
  refine ⟨fun s pos => ?_, runs_of_enc (all T test) rfl⟩
  have found := ((one s pos).2 T test).imp (Φ' := Likely (1 - 2⁻¹ ^ n)
    ((BasisBetween n (smoothingError constC n m α δ) (constC' * √n / α)).IsSolution (B, s))) fun μ likely =>
      likely.trans (μ.pr_mono fun _ ⟨U, hU, between⟩ =>
        ⟨U, hU, basisBetween (I := ⟨false, k, m, q, p, α, δ⟩) between⟩)
  exact runs_of_enc found rfl

theorem proposition_23_1a : Proposition_23_1a :=
  have ⟨C, C', _, P, _, between, _, _, classical⟩ := proposition_23_1_detailed
  ⟨C, C', P, between.1, theoremCWith between.2.1,
    fun n k m q p _ α δ T admissible large wide test (B, s) ⟨basis, pos⟩ =>
    (classical n k m q p α δ (.ofTest T) admissible large wide (by rwa [RandomFunction.test_ofTest]) B basis).1 s pos⟩

private theorem decodesDual_iff {d r l : ℕ} {B : RatMatrix d r} {s : ℚ} {𝒪} : DecodesDual B s l 𝒪 ↔ Decodes B s l 𝒪 :=
  ⟨fun ⟨basis, pos, fine, succ⟩ => ⟨basis, pos, fine, succ⟩, fun h => ⟨h.basis, h.pos, h.fine, h.succ⟩⟩

theorem remark_23_2a : Remark_23_2a := fun 𝒢 standard => by
  obtain ⟨kit, fits⟩ := standard.exists_kit
  obtain ⟨s, _, _, _, _, h⟩ := exists_shortFromCircuit kit 𝒢 fits
  refine ⟨algorithm s.prog, fun d r B s l D σ hr wf given => ?_⟩
  exact finds_of_access (fun called => (h d r B s l D (form called σ) hr wf
    (decodesDual_iff.1 (by rwa [orc_form]))).imp_left And.left) rfl fun _ => id

private theorem likely_all {n c c' : ℕ} {I : Lwe} {B : RatMatrix n n} (μ)
    (h : Likely (1 - 2⁻¹ ^ n) (SpansWithin I c c' B) μ) : Likely (1 - 2⁻¹ ^ n) (fun v => (AllSublattices n
      (c' * n * √(Real.logb 2 (n * I.m * Real.log (2 / I.α) / I.δ)) / I.α) (c' * n / I.α) (I.eps c n)).IsSolution B v ∧
        (SmoothingFiltration n (I.eps c n) (c' * n / I.α)).IsSolution B v) μ :=
  h.trans (μ.pr_mono fun _ ⟨v, hv, all⟩ => ⟨v, hv, ⟨all.2.2.2, all.2.1⟩, all.2.2.1⟩)

theorem remark_23_2b : Remark_23_2b := by
  refine ⟨_, reducesToLWE, fun R c hc => ⟨fun solves => ?_, fun solves => ?_⟩⟩
  · obtain ⟨s, h⟩ := @exists_classicalC c .bits Rounding.fast_bits R hc
    obtain ⟨untold, _, _, _, -, -, h⟩ := h fun d r B s l 𝒪 given => solves d r B s l 𝒪 (decodesDual_iff.2 given)
    refine ⟨s.oalg, untold, fun n k m q p _ α δ T B admissible wide test basis => ?_⟩
    have found := ((h n ⟨false, k, m, q, p, α, δ⟩ B (numbers admissible) wide basis).2 T
      (test.trans_eq (T.testAdvantage_test ..))).imp likely_all
    exact runs_of_enc found rfl
  · obtain ⟨s, h⟩ := @exists_classicalCircuits c .bits Rounding.fast_bits R hc
    obtain ⟨untold, _, _, _, _, -, -, -, h⟩ := h fun d r B s l D wf given =>
      runs_of_enc (solves d r B s l D.coins D.C wf (decodesDual_iff.2 given)) rfl
    refine ⟨s.oalg, untold, fun n k m q p _ α δ coins D B admissible wide test basis => ?_⟩
    have found := PolyOracleProgram.Runs.imp
      ((h n ⟨false, k, m, q, p, α, δ⟩ B ⟨coins, D⟩ (numbers admissible) wide basis).2
        (test.trans_eq (RandomFunction.testAdvantage_test ..))) likely_all
    exact runs_of_enc found rfl

/-! ## The hypotheses can be met -/

/-- Theorems C and 18.1 and Proposition 23.1, for large `n`; the advice `|0⟩⟨0|` is no advice. -/
example {𝒢 : GateSet} (standard : 𝒢.Standard) (C' n : ℕ) (hn : 16 ≤ n) (large : (14 * C') ^ 2 ≤ n) :
    ∃ (k m q p : ℕ) (_ : NeZero q) (α δ : ℚ) (D : Common.QuantumCircuit 𝒢.Gate), AdmissibleNumbers n k m q α δ ∧
      D.WellFormed ∧ AttacksLWE false k m q p α δ (D.lawWithState D.blank.state) ∧
      C' * Real.log (n * m * Real.log (2 / α) / δ) ≤ n ∧ √2 ^ n ≤ q := by
  obtain ⟨⟨_, k, m, q, p, α, δ⟩, D, rfl, h, given, wide, all⟩ := exists_given standard hn
  refine ⟨k, m, q, p, ‹_›, α, δ, D, ⟨h.two_le, h.le_k, h.m_pos, h.q_ge, h.α_mem.1, h.α_mem.2, h.δ_mem.1, h.δ_mem.2,
    h.rate⟩, given.1, ?_, all C' large, wide⟩
  rw [QuantumCircuit.lawWithState_blank]
  exact given.2.trans_eq (RandomFunction.testAdvantage_test ..).symm

/-- Corollary 18.2. -/
example {𝒢 : GateSet} (standard : 𝒢.Standard) (degree n : ℕ) (hn : 2 ≤ n) :
    ∃ (m : ℕ) (D : Common.QuantumCircuit 𝒢.Gate), GapNumbersAdmissible n m 1 ∧ D.WellFormed ∧
      SolvesGapSVP degree m 1 (D.deciderWithState D.blank.state) :=
  have ⟨m, D, h⟩ := exists_gapGiven standard degree 0 n hn le_rfl (by simp)
  ⟨m, D, ⟨h.two_le, h.le_m, h.γ_mem.1, h.γ_mem.2, h.small⟩, h.wf,
    by rw [QuantumCircuit.deciderWithState, QuantumCircuit.lawWithState_blank]; exact h.solves⟩

/-- Problem 23.2: every basis of rank at least `8` belongs to an instance. -/
example {d : ℕ} {B : List (QVec d)} (h : Indep B) (rank : 8 ≤ B.length) :
    ∃ s l 𝒪, DecodesDual (rowsOf B).transpose s l 𝒪 :=
  have ⟨s, l, _, given⟩ := exists_decodes h rank
  ⟨s, l, _, decodesDual_iff.2 given⟩

/-- The same with a circuit over the gate set. -/
example {𝒢 : GateSet} (standard : 𝒢.Standard) {d : ℕ} {B : List (QVec d)} (h : Indep B) (rank : 8 ≤ B.length) :
    ∃ (s : ℚ) (l : ℕ) (D : Common.QuantumCircuit 𝒢.Gate),
      D.WellFormed ∧ DecodesDual (rowsOf B).transpose s l (asSolver D none) := by
  obtain ⟨s, l, f, given⟩ := exists_decodes h rank
  have := standard.kitted
  obtain ⟨D, wf, law⟩ := Common.QuantumCircuit.exists_orc 𝒢.Gate f
  exact ⟨s, l, D, wf, decodesDual_iff.2 ((show asSolver D none = _ from law) ▸ given)⟩

/-- A standard set of gates exists. -/
theorem _root_.QL.standardGatesExist : StandardGatesExist := ⟨_, GateSet.standard_machine⟩

end QL.P02
