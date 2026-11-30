/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Iterate.Short
import QL.P02.Q.Step
import QL.P02.Decoder.Estimate
import QL.P02.Cut.Dilation

/-! # Paper 2, Sections 21 and 22 as printed: exact real arithmetic and exact samples

The bounds `pr E t P ≤ x` are not vacuous: the algorithms of these sections terminate with probability one. -/

public section

namespace QL.P02

open Euclid Real Submodule MeasureTheory Alg

variable {n k m q p r : ℕ}

theorem lifts_exact_factor (h : ℝ) : Lifts (upper ((unifSeg h).map exp)) (unifSeg h)
    (fun φ μ => μ ∈ Set.Icc 0 h ∧ |log φ - μ| ≤ 0 ∧ 1 ≤ φ ∧ φ ≤ (1 + 0) * exp h) 0 := by
  intro f g hg _ le
  have measurable : Measurable fun φ => g (log φ) := hg.comp measurable_log
  have log_mem : ∀ᵐ φ ∂(unifSeg h).map exp, log φ ∈ Set.Icc 0 h ∧ φ ∈ Set.Icc 1 (exp h) :=
    (ae_map_iff measurable_exp.aemeasurable ((measurable_log measurableSet_Icc).inter measurableSet_Icc)).2
      (Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Icc).mono fun x hx =>
        ⟨by simpa using hx, one_le_exp hx.1, exp_le_exp.2 hx.2⟩) _)
  rw [ENNReal.ofReal_zero, add_zero]
  refine (upper_le measurable (log_mem.mono fun φ hφ => le φ _ ⟨hφ.1, by simp, by simpa using hφ.2⟩)).trans_eq ?_
  rw [lintegral_map measurable measurable_exp]
  simp

theorem lifts_exact_noise (χ : ℝ) :
    Lifts (upper (gaussianMeasure ℝ χ)) (gaussianMeasure ℝ χ) (fun e' e => |e' - e| ≤ 0 * (χ + |e|)) 0 := by
  intro f g hg _ le
  rw [ENNReal.ofReal_zero, add_zero]
  exact upper_le hg (.of_forall fun e => le e e (by simp))

theorem law_of_upper {S : Interface} {E : Fn S} {A : Type} {t : Alg S A} {ν : PMF A}
    (h : t.wp E 0 = @upper A ⊤ (@PMF.toMeasure A ⊤ ν)) : Law E t ν := fun f => by
  let : MeasurableSpace A := ⊤
  rw [h, upper_eq measurable_from_top, ← PMF.lex_eq_lintegral]

section
attribute [local instance] callSets
variable [NeZero q] (B : List (QVec n)) (T : Test k m q p)

instance (ν x) : IsProbabilityMeasure (callMeasure B T ν x) := by
  cases x <;> simp only [callMeasure]
  case factor h =>
    split_ifs with pos
    · have := isProbabilityMeasure_unifSeg pos
      exact ⟨by rw [Measure.map_apply measurable_exp .univ]; simp⟩
    · infer_instance
  all_goals infer_instance

variable {B T} in
/-- The procedures `c x` draw exact samples. -/
theorem good_exactly {S : Interface} {E : Fn S} {ans ν k'} (hE : Upper E ans)
    {c : ∀ x, Alg S ((callSig ℝ n k m q p B.length).Answer x)}
    (value : ∀ x, (∀ σ, x ≠ .sample σ) → (c x).wp E 0 = upper (callMeasure B T ν x)) :
    Draws.Good ⟨fun h => c (.factor h), fun χ => c (.noise χ), c .bit, c .rerand, fun y => c (.run y)⟩ k' E ans T
      0 where
  upper := hE
  factor h pos := by
    rw [value (.factor h) nofun, callMeasure, ite_eq_left pos]
    exact lifts_exact_factor h
  noise χ _ := value (.noise χ) nofun ▸ lifts_exact_noise χ
  bit := ⟨_, law_of_upper (value .bit nofun), by simp⟩
  rerand := ⟨_, law_of_upper (value .rerand nofun), by simp [Rerand.Near, Rerand.map_read_uniformLaw]⟩
  run y := law_of_upper (value (.run y) nofun)

theorem upper_idealFn : Upper (idealFn B T) ⊤ := by
  let : ∀ x, MeasurableSpace ((idealSig n k m q p B.length).Answer x) := Sum.rec callSets fun _ => ⊤
  let μ : ∀ x, Measure ((idealSig n k m q p B.length).Answer x) :=
    Sum.rec (callMeasure B T fun _ => .pure 0) fun ν => @PMF.toMeasure _ ⊤ ν
  have : ∀ x, IsProbabilityMeasure (μ x) := Sum.rec (fun _ => inferInstanceAs (IsProbabilityMeasure (callMeasure ..)))
    fun _ => @PMF.toMeasure.isProbabilityMeasure _ ⊤ _
  have same : idealFn B T = fun x => upper (μ x) := funext fun x => by cases x <;> rfl
  exact same ▸ @Alg.Upper.of_measures _ ⊤ _ μ this fun _ => .of_forall fun _ => trivial

theorem good_idealDraws {k' : ℕ} : idealDraws.Good k' (idealFn B T) ⊤ T 0 :=
  good_exactly (upper_idealFn B T) (c := fun x => (call x).inl) fun _ _ => rfl

end

/-- The exact numbers of Section 21 have no rounding error. -/
theorem good_exact {α δ : ℝ} (h : 0 ≤ lenH m δ α) : (Arith.exact n m α δ).Good n m α δ 0 where
  χ_le := le_rfl
  le_χ := by simp [Arith.exact]
  h := by simp [Arith.exact]
  τ := by simp [Arith.exact, Within]
  s := by simp [Arith.exact, Above]
  start t ht := ⟨one_le_sqrt.2 ((one_le_div (by linarith [ht.1])).2 (by linarith [ht.2])), by simp [Arith.exact]⟩
  top := ⟨one_le_exp h, by simp [Arith.exact]⟩
  path := by simp [Arith.exact, Above]
  batches _ _ _ := .ceil _
  size _ _ _ := .ceil _
  tries _ := ⟨le_rfl, Nat.le_mul_of_pos_left _ two_pos⟩

/-- PAPER. P02 Algorithm 21.7: the number `I` of stages is the printed one. -/
theorem stages_eq {n k' q : ℕ} (P : Setup ℝ n k' q) (h : Indep P.B) {ϱ : ℝ}
    (h₀ : 0 < maxGramSchmidtNorm (fam P.B) * P.d ϱ 0) :
    (P.stages ϱ : ℤ) = max 0 ⌈logb 4 (2.1 * maxGramSchmidtNorm (fam P.B) * P.d ϱ 0)⌉ := by
  have pos : 0 < 2.1 * maxGramSchmidtNorm (fam P.B) * P.d ϱ 0 := by rw [mul_assoc]; positivity
  rw [max_comm, ← Int.toNat_eq_max, Int.ceil_toNat, Nat.cast_inj]
  refine eq_of_forall_ge_iff fun j => ?_
  rw [Setup.stages_le_iff h (pos_of_mul_pos_right h₀ (maxGramSchmidtNorm_nonneg _)).le, Nat.ceil_le,
    logb_le_iff_le_rpow (by norm_num) pos, rpow_natCast]
  rfl

/-- The printed numbers of Algorithm 22.1 satisfy the hypothesis of `ideal_short`. -/
theorem good_printed {I : Iter ℝ n} (hI : I.Ok k m q) : (I.printed m q).Good k m q 0 := by
  have near : (I.reals m q).Near k m q 0 := ⟨{ hI with }, le_rfl, hI.ε_pos.le,
    good_exact (zero_le_one.trans hI.one_le_lenH), by simp [Above, Iter.reals], by simp [Above, Iter.reals],
    by simp [Within, Iter.reals, Iter.exactUp_eq]⟩
  obtain ⟨x, greatest⟩ := near.exists_isGreatest_drawn
  exact ⟨{ near with }, ⟨x, greatest, greatest.csSup_eq.ge, greatest.csSup_eq.le.trans (by omega)⟩, .ceil _, .ceil _⟩

/-- PAPER. P02 (22.1) holds whenever `n ≥ C ln (b/ε)`, for `C = 100`. -/
theorem large_printed {n k m q} {I : Iter ℝ n} (hI : I.Ok k m q) (h : 100 * log (I.bits / I.ε) ≤ n) :
    (I.printed m q).Large :=
  have : NeZero q := ⟨(two_pos.trans_le hI.q_ge).ne'⟩
  (good_printed hI).large h

/-- PAPER. P02 Algorithm 21.7: decoders with the output laws of `Dec_ω` exist. As circuits of Lemma 19.4:
`Setup.exists_decoderUnit`. -/
theorem exists_decoders [Enc ℝ] {n k m q p} [NeZero q] (I : Iter ℝ n) (T : Test k m q p) :
    ∃ (Z : ℕ → ℝ → Omega ℝ n k m q → ℕ)
    (U : ∀ l ϱ ω, Decoder I.B.length l (Fin (Z l ϱ ω))), ∀ l ϱ ω, (U l ϱ ω).law = (I.setup q).decLaw T l ϱ ω := by
  have finite l ϱ ω c : ((I.setup q).decLaw T l ϱ ω c).support.Finite := by
    obtain ⟨μ, -, finite, law_eq⟩ := (I.setup q).dist_decode T l ϱ ω c
    rw [← law_eq, PMF.support_map]
    exact finite.image _
  choose Z U law_eq using fun l ϱ ω => exists_decoder _ (finite l ϱ ω)
  exact ⟨Z, U, law_eq⟩

/-- PAPER. P02 Algorithm 21.9, Proposition 21.10: `P.failure` is the failure probability at the width `s(ϱ)` (Definition
19.3) of every decoder with the output law of `Dec_ω`. -/
theorem Setup.failure_eq {K : Type} [Field K] [LinearOrder K] [Emb K] [FloorRing K] [Enc K] {k' l : ℕ}
    (P : Setup K n k' q) {T : Test k m q p} {ϱ : K}
    {ω : Omega K n k m q} {Z : Type} [Fintype Z] [DecidableEq Z] {U : Decoder P.B.length l Z}
    (h : U.law = P.decLaw T l ϱ ω) : P.failure T l ϱ ω = 1 - U.success (fam P.B) (re (P.s ϱ)) := by
  rw [Decoder.success, h]
  rfl

section
variable {I : Iter ℝ n} (T : Test k m q p) {Z : ℕ → ℝ → Omega ℝ n k m q → Type} [∀ l ϱ ω, Fintype (Z l ϱ ω)]
  [∀ l ϱ ω, DecidableEq (Z l ϱ ω)] {U : ∀ l ϱ ω, Decoder I.B.length l (Z l ϱ ω)}

theorem quantum_idealGauss [Enc ℝ] [NeZero q] (hU : ∀ l ϱ ω, (U l ϱ ω).law = (I.setup q).decLaw T l ϱ ω) :
    (idealGauss U).Quantum (idealFn I.B T) T := fun l ϱ ω => ⟨_, _, _, U l ϱ ω, hU .., fun _ _ =>
  ⟨_, law_of_upper rfl, fun _ _ _ _ => Decoder.nearQ_self ..⟩⟩

/-- The bounds of Proposition 22.2 for exact numbers (`good_printed`) and samples. -/
theorem ideal_short [Enc ℝ] [Minimal] [NeZero q] (hI : I.Good k m q 0) :
    I.Holds idealDraws (idealGauss U) (idealFn I.B T) T :=
  have close : (idealGauss U).Close (idealFn I.B T) (0 * 0.001 ^ n) :=
    ⟨fun _ _ _ _ => ⟨_, law_of_upper rfl, by simp⟩, fun _ => ⟨_, law_of_upper rfl, by simp⟩⟩
  Iter.Ready.holds ⟨hI, good_idealDraws _ T, by simp [Precise], close⟩

end

/-! ## Termination -/

attribute [local instance] callSets in
/-- The algorithm of Proposition 22.2 terminates with probability one; for those of Section 21 this is a part of
`Chances.Except`. -/
theorem ideal_short_ends [Enc ℝ] [Minimal] [NeZero q] (T : Test k m q p) (I : Iter ℝ n)
    {Z : ℕ → ℝ → Omega ℝ n k m q → Type}
    [∀ l ϱ ω, Fintype (Z l ϱ ω)] [∀ l ϱ ω, DecidableEq (Z l ϱ ω)] (U : ∀ l ϱ ω, Decoder I.B.length l (Z l ϱ ω)) :
    Ends (idealFn I.B T) (I.short idealDraws (idealGauss U)) := by
  refine (Iter.finitary_short (by constructor <;> intros <;> exact .ask _) (fun _ => .ask _) (fun _ _ => .ask _)
    fun _ _ _ _ _ _ => .ask _).ends (upper_idealFn ..).good ?_
  have real x : upper (callMeasure I.B T (fun _ => .pure 0) x) (fun _ => 1) = 1 :=
    (upper_eq measurable_const).trans (lintegral_one.trans measure_univ)
  exact Sum.rec (fun x => (real x).ge) fun _ => (law_of_upper rfl).ends

/-- PAPER. P02 Proposition 22.2, the probabilities, for the algorithm as printed: (a), (b) with `C = 100`, where the
test is arbitrary. The decoders `U` have the laws of `Dec_ω`; for small `n` the minima are found by any method. -/
theorem short_exact [Enc ℝ] [Minimal] [NeZero q] (I : Iter ℝ n) (T : Test k m q p)
    {Z : ℕ → ℝ → Omega ℝ n k m q → Type} [∀ l ϱ ω, Fintype (Z l ϱ ω)] [∀ l ϱ ω, DecidableEq (Z l ϱ ω)]
    (U : ∀ l ϱ ω, Decoder I.B.length l (Z l ϱ ω)) (ok : I.Ok k m q) :
    let J := I.printed m q
    (∀ l ϱ ω, (U l ϱ ω).law = (J.setup q).decLaw T l ϱ ω) →
    (IsDist T I.α I.δ → (idealChances I.B T).Except (J.short idealDraws (idealGauss U)) I.ε₁ I.Right) ∧
      (100 * log (I.bits / I.ε) ≤ n → ¬IsSmooth I.ε (√(2 * n) * I.ϱ / I.α) (latL I.B) →
        (idealChances I.B T).pr (J.short idealDraws (idealGauss U)) {o | ∃ V, o = some (.inl V)} ≤ 8⁻¹ ^ n) := by
  classical
  intro _ laws
  have value {α} (t : Alg _ α) A : (idealChances I.B T).pr t A = (pr (idealFn I.B T) t (· ∈ A)).toReal :=
    congrArg ENNReal.toReal ((congrFun (mean_eq_wp ..) _).trans (congrArg _ (funext fun a => Set.indicator_apply ..)))
  have holds := ideal_short (I := I.printed m q) T (U := U) (good_printed ok)
  have ends : Ends (idealFn I.B T) _ := ideal_short_ends T (I.printed m q) U
  refine ⟨fun hT => ⟨?_, (value ..).trans_le (ENNReal.toReal_le_of_le_ofReal ok.ε₁_pos.le ?_)⟩, fun large rough =>
    (value ..).trans_le (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)⟩
  · rw [value, ENNReal.toReal_eq_one_iff]
    exact (prob_le_one (hE := upper_idealFn ..)).antisymm (by simpa [Alg.pr_def] using! ends)
  · exact (holds.alg (fun _ => quantum_idealGauss (I := I.printed m q) T laws) hT).trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left ok.ε₁_pos.le (by norm_num)))
  · exact (holds.sound large I.ε (mul_le_of_le_one_left ok.ε_pos.le (by norm_num)) rough).1.trans
      (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (by positivity) (by norm_num)))

end QL.P02
