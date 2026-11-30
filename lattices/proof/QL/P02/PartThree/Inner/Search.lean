/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.PartThree.Text
import QL.P02.Iterate.Ideal
import QL.Text.Alg.Law.Chance
import QL.P02.Iterate.Bits
import QL.P02.Decoder.Coupling
import QL.Num.Logs.Basic
import QL.Lattice.Smoothing.Bounds

/-! # Paper 2: Lemma 21.8, Propositions 21.10 and 21.12, and Proposition B.2 for them, in the trusted terms -/

public section

namespace QL.P02

open Euclid Real Alg MeasureTheory

variable {n k m q p b j : ℕ} [NeZero q] {X : Submodule ℤ (Vec (Fin n))} {O : Over X k q} {T : Test k m q p} {ε : ℝ}

/-! ## From the bounds `pr` to the trusted probabilities -/

section
variable {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Emb K] [Enc K] {P : Setup K n O.k' q}
  {W : Execution K n k m q p P.B.length} {c η : ℝ} {ok : K → K → Prop}

/-- The error `η` is small enough, also for the paths of NearOrthogonal. -/
private structure Setup.Sharp (P : Setup K n O.k' q) (m p : ℕ) (ε c η : ℝ) (ok : K → K → Prop) : Prop
    extends P.Good O m ε η where
  precise : Precise η ε 0 p
  paths σ₀ σ' : ok σ₀ σ' → ∃ H, 0 ≤ H ∧ Precise η ε H p ∧ (1 + η) * exp (η * H) ≤ c ∧
    ∀ u, IsSeg X (re σ₀) (vecK u) → ∀ b, re (P.pathLen σ₀ σ' (P.factor u b)) ≤ H

/-- The executions `W law` are valued by `E`, with samples within the error `η`. -/
private structure Valued (P : Setup K n O.k' q) (T : Test k m q p) (W : Execution K n k m q p P.B.length) (η : ℝ)
    (law) (E : Fn (callSig K n k m q p P.B.length)) (ans : AllowedAnswers _) :
      Prop extends Draws.calls.Good O.k' E ans T η where
  le {α} (t : Alg _ α) A {x} : 0 ≤ x → pr E t (· ∈ A) ≤ .ofReal x → (W law).pr t A ≤ x
  error l ϱ : ∃ ν, Law E (call (.error l (P.s ϱ))) ν ∧
    (0 < ϱ → Fine (fam P.B) l n (1 / re (P.s ϱ)) → ν.totalVariation (gridGaussian (fam P.B) l (re (P.s ϱ))) ≤
      η * 0.001 ^ n)
  sampler : ∀ ν, law = (fun _ => ν) → SamplesIn O.Y ν → IsSampler E ans O.Y (call <| .sample ·) ν
  total {α} {t : Alg _ α} : Finitary t → (W law).pr t .univ = 1

private theorem Setup.Sharp.searches (hP : P.Sharp m p ε c η ok) (h : ∀ law, ∃ E ans, Valued P T W η law E ans) :
    P.Searches T W ε c ok := by
  refine ⟨fun law l ϱ _ _ _ i _ => ?_, fun hT => ⟨fun law ϱ p₀ l e mem acc ϱ_pos p_pos p_lt short => ?_,
    fun law l ϱ ε₀ f₀ N₁ i mem acc => ?_, fun σ₀ σ' ratio law u ε₀ stuck wide ε₀_pos ε₀_le mem acc => ?_⟩⟩
  · obtain ⟨_, _, h⟩ := h law
    obtain ⟨_, error, close⟩ := h.error l ϱ
    exact ⟨h.le _ _ (exp_pos _).le (pr_round_failure h.upper h.run hP.toGood i.pos error (close i.pos i.fine) i.large),
      exp_le_fifth (re_pos.2 i.ε₀_mem.1) i.f₀_mem.1 i.many⟩
  all_goals
    obtain ⟨E, ans, h⟩ := h fun _ => law
    have calls : (Draws.calls : Draws (callSig K n k m q p P.B.length) K k m q p).All Finitary := by
      constructor <;> intros <;> exact .ask _
    have ready {H} (precise : Precise η ε H p) (nonneg : 0 ≤ H) : P.Ready O .calls _ law E ans T ε η H :=
      ⟨hP.toGood, h.toGood, h.sampler law rfl mem, precise, nonneg⟩
  · have short' : (normSq (gptQ P.B l e) : K) ≤ P.d ϱ 0 ^ 2 := by
      rw [← re_le_re, re_normSq, map_pow, ← vecK_toK (K := K)]
      exact pow_le_pow_left₀ (norm_nonneg _) short 2
    exact ⟨h.total (by walk [finitary_drawOmega calls, P.finitary_decode]), h.le _ _
      (by positivity [re_pos.2 p_pos]) (pr_decode (ready hP.precise le_rfl) ϱ_pos p_pos p_lt acc short')⟩
  · obtain ⟨_, error, close⟩ := h.error l ϱ
    have ends := h.total (t := P.roundCalls m p l ϱ ε₀ N₁) (finitary_round calls (fun _ => .ask _) P (.ask _) ..)
    have nonneg := (re_pos.2 i.ε₀_mem.1).le
    have either := pr_round (ready hP.precise le_rfl) i.pos acc error (close i.pos i.fine) i.large i.ε₀_mem.1
      i.ε₀_mem.2 i.many
    have smooth := pr_round_of_isSmooth (ready hP.precise le_rfl) i.pos acc error (close i.pos i.fine) i.large
      i.ε₀_mem.1 i.ε₀_mem.2 i.many hT
    refine ⟨⟨ends, h.le _ _ nonneg ((prob_mono (hE := h.upper) ?_).trans either)⟩,
      fun hX => ⟨ends, h.le _ _ nonneg ((prob_mono (hE := h.upper) ?_).trans (smooth hX))⟩⟩
    · rintro (ω | x) -
      exacts [id, mt fun found => ⟨found.2.1, found.1⟩]
    · rintro _ - bad ⟨ω, rfl, rare⟩
      exact bad rare
  · obtain ⟨H, nonneg, precise, factor, short⟩ := hP.paths σ₀ σ' ratio
    exact ⟨h.total (finitary_direction calls (fun _ => .ask _) P ..), h.le _ _ (re_pos.2 ε₀_pos).le
      (pr_direction (ready precise nonneg) ε₀_pos ε₀_le (short u stuck.1) factor acc hT stuck wide)⟩

end

/-- PAPER. P02, after Algorithm 21.7: the output of `Dec_ω` has the law by which its failure probability is defined. -/
theorem decoderLaw {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K] {n k k' m q p} (P : Setup K n k' q)
    (T : Test k m q p) (l ϱ ω c) :
    ((P.decode p l ϱ ω c).bind fun y => .pure y.1).Distributed (.fresh T.law) (P.decLaw T l ϱ ω c) :=
  have ⟨_, dist, _, output⟩ := P.dist_decode T l ϱ ω c
  output ▸ (dist.map _).distributed

/-! ## Exact samples -/

section
attribute [local instance] callSets

variable (B : List (QVec n)) (T : Test k m q p)

variable (law : History (callSig ℝ n k m q p B.length) → ℝ → PMF (QVec n))

/-- The values of the calls. -/
private noncomputable def exactValue : Fn (callSig ℝ n k m q p B.length) :=
  fun x f => ⨆ h, upper (callMeasure B T (law h) x) f

/-- The answers of the sampler. -/
private def sampled : AllowedAnswers (callSig ℝ n k m q p B.length)
  | .sample σ => fun z => ∃ h, z ∈ (law h σ).support
  | _ => ⊤

private theorem upper_exactValue : Upper (exactValue B T law) (sampled B law) :=
  .iSup fun h => Alg.Upper.of_measures _ fun
  | .sample σ => by
    rw [ae_iff, callMeasure, @PMF.toMeasure_apply_eq_zero_iff _ ⊤ _ _ trivial, Set.disjoint_left]
    exact fun _ hz out => out ⟨h, hz⟩
  | .factor _ | .noise _ | .bit | .rerand | .run _ | .error .. => .of_forall fun _ => trivial

variable {B T law}

private theorem wp_call {x ν} (same : ∀ h, callMeasure B T (law h) x = ν) :
    (call x).wp (exactValue B T law) 0 = upper ν := by
  funext f
  exact (iSup_congr fun h => congrArg (upper · f) (same h)).trans iSup_const

private theorem ends_call (x) : Ends (exactValue B T law) (call x) :=
  ((iSup_congr fun _ => (upper_eq measurable_const).trans (lintegral_one.trans measure_univ)).trans iSup_const).ge

private theorem good_calls {k'} : Draws.calls.Good k' (exactValue B T law) (sampled B law) T 0 :=
  good_exactly (ν := law []) (upper_exactValue ..) (c := call) fun x other => wp_call fun _ => by
    cases x <;> first | rfl | exact absurd rfl (other _)

private theorem exact_valued [Enc ℝ] (P : Setup ℝ n O.k' q) (law) :
    Valued P T (drawnExactly P.B T) 0 law (exactValue P.B T law) (sampled P.B law) := by
  classical
  have value {α} (t : Alg _ α) A : (drawnExactly P.B T law).pr t A = (pr (exactValue P.B T law) t (· ∈ A)).toReal :=
    congrArg ENNReal.toReal
      ((congrFun (mean_eq_wp ..) _).trans (congrArg _ (funext fun a => Set.indicator_apply ..)))
  refine ⟨good_calls, fun t A _ hx le => (value t A).trans_le (ENNReal.toReal_le_of_le_ofReal hx le),
    fun l ϱ => ⟨_, law_of_upper (wp_call fun _ => rfl), by simp⟩, ?_, fun {_ t} ends => ?_⟩
  · rintro ν rfl mem
    exact ⟨fun σ => law_of_upper (wp_call fun _ => rfl), fun σ z ⟨_, hz⟩ => mem σ z hz⟩
  · have upper := upper_exactValue P.B T law
    rw [value, ENNReal.toReal_eq_one_iff]
    exact prob_le_one.antisymm (by simpa [Alg.pr_def] using! ends.ends upper.good ends_call)

end

omit [NeZero q] in
private theorem Setup.Ok.good_exact {P : Setup ℝ n O.k' q} (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) :
    P.Good O m ε 0 :=
  have len := one_le_lenH ok.m_pos ok.α_pos ok.α_lt ok.δ_pos ok.δ_le
  ⟨ok, le_rfl, ok.ε_pos.le, exact ▸ P02.good_exact (zero_le_one.trans len)⟩

/-- The results of Section 21 with exact numbers and samples. -/
private theorem exactSearch [Enc ℝ] {P : Setup ℝ n O.k' q} (T : Test k m q p)
    (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) : P.Searches T (drawnExactly P.B T) ε 1 ⊤ := by
  have good := ok.good_exact exact
  have sharp : P.Sharp m p ε 1 0 ⊤ :=
    { good with
      precise := by simp [Precise]
      paths σ₀ σ' _ := ⟨(1 + 0) * log (max 1 (σ' / σ₀)), by positivity [log_nonneg (le_max_left 1 (σ' / σ₀))],
        by simp [Precise], by simp,
        fun _ seg => good.pathLen_le seg (le_max_left ..) ((div_le_iff₀ seg.pos).1 (le_max_right ..))⟩ }
  exact sharp.searches fun _ => ⟨_, _, exact_valued _ _⟩

/-- PAPER. P02 Lemma 21.8, as printed. -/
theorem decodesOrSticks_exact [Enc ℝ] {n k m q p} [NeZero q] {X} {O : Over X k q} {P : Setup ℝ n O.k' q}
    {T : Test k m q p} {ε} (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) (hT : IsDist T P.α P.δ) :
    P.DecodesOrSticks T (drawnExactly P.B T) :=
  ((exactSearch T ok exact).2 hT).1

/-- PAPER. P02 Proposition 21.10 (a), as printed. -/
theorem testsDecoder_exact [Enc ℝ] {n k m q p} [NeZero q] {X} {O : Over X k q} {P : Setup ℝ n O.k' q}
    {T : Test k m q p} {ε} (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) (hT : IsDist T P.α P.δ) :
    P.TestsDecoder T (drawnExactly P.B T) ε :=
  ((exactSearch T ok exact).2 hT).2.1

/-- PAPER. P02 Proposition 21.10 (b), as printed: the test is arbitrary. -/
theorem testsSoundly_exact [Enc ℝ] {n k m q p} [NeZero q] {X} {O : Over X k q} {P : Setup ℝ n O.k' q}
    (T : Test k m q p) {ε} (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) :
    P.TestsSoundly T (drawnExactly P.B T) :=
  (exactSearch T ok exact).1

/-- PAPER. P02 Proposition 21.12, as printed. -/
theorem findsDirection_exact [Enc ℝ] {n k m q p} [NeZero q] {X} {O : Over X k q} {P : Setup ℝ n O.k' q}
    {T : Test k m q p} {ε} (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) (hT : IsDist T P.α P.δ) (σ₀ σ' : ℝ) :
    P.FindsDirection T (drawnExactly P.B T) ε 1 σ₀ σ' :=
  ((exactSearch T ok exact).2 hT).2.2 σ₀ σ' trivial

/-- PAPER. P02 Section 21: the hypothesis of Lemma 21.5 holds if the sampler is accurate. Given the triples `𝔠 j` of the
`N` copies of a batch, with `c` score matrices each, the probability of an event `A` exceeds that for independent score
matrices of accepting experiments by at most `1/8`. -/
theorem batch_exact [Enc ℝ] {n k m q p N c t} [NeZero q] {X} {O : Over X k q} {P : Setup ℝ n O.k' q} (T : Test k m q p)
    {ε} (ok : P.Ok O m ε) {law I} (mem : SamplesIn O.Y law) (acc : Accurate O.Y law I (vecCount m N c t))
    (ht : Nat.clog 2 (32 * (N * c)) ≤ t) (F : Fam ℝ n) (φ : Fin N → ℝ) (𝔠 : Fin N → Conf n)
    (triple : ∀ j, (𝔠 j).Valid X ∧ ‖(𝔠 j).u‖ ≤ 1 ∧ (𝔠 j).σ ∈ I ∧ φ j * F.σ₀ = (𝔠 j).σ ∧ F.χ (φ j) = (𝔠 j).χ ∧
      vecK (F.offset (φ j)) = (𝔠 j).offset) {A : Set (Fin N → Fin c → EMat n)} (hA : MeasurableSet A) :
    (drawnExactly P.B T fun _ => law).pr (mapA (List.ofFn φ) fun φ =>
      rep c (acceptedScore .calls (call <| .sample ·) P.lab (2 * π) t (φ * F.σ₀) (F.χ φ) (F.offset φ)))
      {l | ∀ Ξ, l = List.ofFn (fun j => List.ofFn (Ξ j)) → Ξ ∈ A} ≤
      (Measure.pi fun j => Measure.pi fun _ => accLaw O T (𝔠 j)).real A + 1 / 8 := by
  classical
  have valued := exact_valued (T := T) P fun _ => law
  have near (j) : P02.Near (2 * 0) (φ j * F.σ₀) (F.χ (φ j)) (F.offset (φ j)) (𝔠 j) (𝔠 j).offset := by
    obtain ⟨valid, short, -, width, noise, offset⟩ := triple j
    refine ⟨valid.σ_pos, valid.χ_pos, .of_abs_log_sub_le (width ▸ valid.σ_pos) valid.σ_pos ?_,
      .of_abs_log_sub_le (noise ▸ valid.χ_pos) valid.χ_pos ?_, short, 0, by simp, by simp [offset]⟩
    · simp [width]
    · simp [noise]
  have coupled := lifts_scores_exact valued.toGood (valued.sampler law rfl mem) le_rfl acc ok.m_pos
    (fun j => (triple j).2.2.2.1.symm ▸ (triple j).2.2.1) near (fun _ => rfl) ht ok.lab rfl rfl
  refine valued.le _ _ (by positivity) ((coupled _ (A.indicator 1) (measurable_one.indicator hA)
    (fun _ => by split <;> simp) ?_).trans ?_)
  · rintro _ Ξ ⟨Ξ', rfl, same⟩
    obtain rfl : Ξ' = Ξ := funext₂ same
    split
    · rename_i event
      rw [Set.indicator_of_mem (event _ rfl), Pi.one_apply]
    · exact zero_le
  · rw [lintegral_indicator_one hA, ENNReal.ofReal_add measureReal_nonneg (by norm_num), ofReal_measureReal]
    gcongr
    norm_num

/-- PAPER. P02 Algorithm 21.9: if the output is not `e`, some `i < I` has `‖e - ξ_(i+1)‖ > d_(i+1)`, and the least one
gives a segment. The sampler returns vectors of `Y`. -/
theorem exists_far_exact [Enc ℝ] {n k m q p l} {X} {O : Over X k q} {P : Setup ℝ n O.k' q} {ε ϱ p₀ : ℝ}
    (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ) (hϱ : 0 < ϱ) {e : Coefficients P.B.length}
    (he : ‖toSpace (gptQ P.B l e)‖ ≤ P.d ϱ 0) :
    let x : Fin n → ℝ := toK (gptQ P.B l e)
    ((P.drawOmega .calls (call <| .sample ·) ϱ p₀).bind fun ω =>
      (P.decode p l ϱ ω (Ket.residueOf (2 ^ l) e)).subst (call <| .run ·)).Sure (S := callSig ℝ n k m q p P.B.length)
      (fun | .sample _ => (toSpace · ∈ O.Y) | _ => ⊤) fun y => y.1 ≠ e →
        (∃ i < P.stages ϱ, P.Far ϱ x y.2 i) ∧ IsSeg X (P.segment ϱ x y.2).1 (vecK (P.segment ϱ x y.2).2) := by
  rintro x y ⟨ω, drawn, decoded⟩ ne
  obtain ⟨len, mem⟩ := sure_drawOmega (Y := O.Y) _ (fun _ _ out => out_ask.1 out) P ϱ p₀ ω drawn
  have short : P.Short l ϱ e := (re_normSq (K := ℝ) _).trans_le (pow_le_pow_left₀ (norm_nonneg _) he 2)
  have found := (ok.good_exact exact).sure_decode hϱ len mem short y
    ((out_subst.1 decoded).mono fun _ _ _ => trivial) ne
  exact ⟨found.1, found.2.1⟩

/-- PAPER. P02 Proposition 21.10: part (b) holds for every distribution of `ω`. Steps 2 and 3 of TestDecoder follow an
arbitrary procedure `draw`. -/
theorem testsSoundly_of_draw [Enc ℝ] {n k m q p l N₁} [NeZero q] {X} {O : Over X k q} {P : Setup ℝ n O.k' q}
    (T : Test k m q p) {ε ϱ ε₀ f₀ : ℝ} (ok : P.Ok O m ε) (exact : P.A = .exact n m P.α P.δ)
    (input : P.RoundInput l ϱ ε₀ f₀ N₁) (law) (draw : Alg (callSig ℝ n k m q p P.B.length) (Omega ℝ n k m q)) :
    (drawnExactly P.B T law).pr (draw.bind fun ω => (forEachUntil (List.replicate N₁ ()) () fun _ _ =>
      (call (.error l (P.s ϱ))).bind (P.trial .calls l ϱ ω)).bind fun r => .step [21, 9, 3] (r.map (fun _ => ω) id))
      {y | ∃ ω, y = .inl ω ∧ f₀ < P.failure T l ϱ ω} ≤ exp (-f₀ * N₁ / 2) :=
  have valued := exact_valued (T := T) P law
  have ⟨_, error, close⟩ := valued.error l ϱ
  valued.le _ _ (exp_pos _).le (pr_failure_of_draw valued.upper valued.run (ok.good_exact exact) input.pos error
    (close input.pos input.fine) input.large draw)

/-! ## Finite precision -/

variable {P : Setup ℚ n O.k' q} {μ : Lots PMF k m q P.B.length}

omit [NeZero q] in
/-- Proposition B.2: a bound in the printed quantities is large enough for Section 21. -/
theorem Setup.Ok.enough (h : P.Ok O m ε) (large : 300 * (n + p + logb 2 (m / (P.δ * ε * P.α)) + b) ≤ j) :
    Enough p n ε b j := by
  have ε_pos := h.ε_pos
  have exact := Conv.exact (α := P.α) (δ := P.δ) h.m_pos h.n_ge (mod_cast h.α_pos) (mod_cast h.α_lt)
    (mod_cast h.δ_pos) (mod_cast h.δ_le) h.ε_pos h.ε_le
  have inv_le : ε⁻¹ ≤ m / (P.δ * ε * P.α) := by logs [h.m_pos, h.α_pos, h.α_lt, h.δ_pos, h.δ_le]
  have one_le : 1 ≤ ε⁻¹ := by logs [exact.eps_le_small]
  clear exact
  generalize m / (P.δ * ε * P.α) = x at *
  have digits : ((⌈ε⁻¹⌉₊ + (b + 1)).size : ℝ) ≤ logb 2 x + b + 3 := by
    have succ_le : (b : ℝ) + 1 ≤ 2 ^ b := mod_cast Nat.lt_two_pow_self
    have one_le_pow : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    have sum_le : ((⌈ε⁻¹⌉₊ + (b + 1) : ℕ) : ℝ) ≤ ε⁻¹ * 2 ^ (b + 2) := by
      grw [Nat.cast_add, Nat.ceil_lt_add_one (by positivity), Nat.cast_succ, pow_add]
      linarith [le_mul_of_one_le_right (inv_pos.2 ε_pos).le one_le_pow,
        le_mul_of_one_le_left (zero_le_one.trans one_le_pow) one_le]
    logs [(Real.size_bounds (⌈ε⁻¹⌉₊ + (b + 1))).2]
  refine ⟨(⌈ε⁻¹⌉₊ : ℚ)⁻¹, by positivity, ?_, ?_⟩
  · push_cast
    exact inv_le_of_inv_le₀ ε_pos (Nat.le_ceil _)
  · rw [precFor, inv_inv, Nat.ceil_natCast]
    num [large, h.n_ge, logb_nonneg one_lt_two (one_le.trans inv_le)]

/-- One error bound `η` covers the changes; the factor `2` is that of P02, proof of Proposition B.2, where the widths of
NearOrthogonal lie in `[σ₀, 2 max {e^h σ₀, σ⁺}]`. -/
private theorem Setup.Finite.sharp (h : P.Finite μ ε p b j) : ∃ η, 3 * 2⁻¹ ^ j ≤ η ∧ 2⁻¹ ^ j ≤ η * 0.001 ^ n ∧
    P.Sharp m p ε 2 η fun σ₀ σ' => σ' ≤ 2 ^ b * σ₀ := by
  obtain ⟨ε', pos, le_ε, prec⟩ := h.large
  obtain ⟨η, le', err, η_le', precise'⟩ := exists_error pos prec
  have β_pos : (0 : ℝ) < 2⁻¹ ^ j := by positivity
  have inv_pos : 0 < ε⁻¹ := inv_pos.2 h.ε_pos
  have inv_le : ε⁻¹ ≤ (ε' : ℝ)⁻¹ := inv_anti₀ (mod_cast pos) le_ε
  have le : (ε⁻¹ + 3) * 2⁻¹ ^ j ≤ η := le'.trans' (by gcongr)
  have η_le : η ≤ ε := η_le'.trans le_ε
  have η_nonneg : 0 ≤ η := le.trans' (by positivity)
  have precise (H' : ℝ) (nonneg : 0 ≤ H') (le : H' ≤ (b + 1 : ℕ)) : Precise η ε H' p :=
    le_trans (by gcongr) (precise' H' nonneg le)
  have exact := Conv.exact (α := P.α) (δ := P.δ) h.m_pos h.n_ge (mod_cast h.α_pos) (mod_cast h.α_lt)
    (mod_cast h.δ_pos) (mod_cast h.δ_le) h.ε_pos h.ε_le
  have η_small : η ≤ 1 / 10 ^ 5 := η_le.trans exact.eps_le_small
  have good : P.Good O m ε η := ⟨h.toOk, η_nonneg, η_le, h.real.good exact.α_pos exact.one_le_lenH
    (le.trans' (by gcongr ?_ * _; linarith [exact.lenH_le_inv])) (by linarith)⟩
  have precise_path : Precise η ε (b + 1 : ℕ) p := precise _ (by positivity) le_rfl
  have small := precise_path.mul_le η_nonneg ((le_inv_comm₀ (by norm_num) h.ε_pos).2
    (exact.eps_le_small.trans (by norm_num))) (by positivity)
  refine ⟨η, by nlinarith, err, good, precise 0 le_rfl (by positivity),
    fun σ₀ σ' size => ⟨_, by positivity, precise_path, ?_, fun u seg x => ?_⟩⟩
  · grw [exp_le_one_add_two_mul (by positivity) (by linarith), small, η_small]
    norm_num
  · refine (good.pathLen_le (σ' := σ') seg (one_le_pow₀ one_le_two (n := b))
      (by simp only [re_rat]; exact_mod_cast size) x).trans ?_
    rw [log_pow]
    push_cast at small ⊢
    nlinarith [log_two_lt_one, b.cast_nonneg (α := ℝ), mul_nonneg η_nonneg (b.cast_nonneg (α := ℝ))]

private theorem finite_valued (h : P.Finite μ ε p b j) {η : ℝ} (le : 3 * 2⁻¹ ^ j ≤ η) (err : 2⁻¹ ^ j ≤ η * 0.001 ^ n)
    (law) : ∃ E ans, Valued P T (drawnBy μ T) η law E ans := by
  let L : Laws (callSig ℚ n k m q p P.B.length) := fun x => .range fun h => callLaw μ T (law h) x
  have fixed x {ν} (same : ∀ h, callLaw μ T (law h) x = ν) : Law (L.fn 0) (call x) ν :=
    Law.ask (Set.range_eq_singleton same)
  have draws : Draws.calls.Good O.k' (L.fn 0) L.ans T η :=
    h.lots.good (upper_laws _) (fun _ => fixed _ fun _ => rfl) (fun _ => fixed _ fun _ => rfl)
      (fixed _ fun _ => rfl) (fixed _ fun _ => rfl) (fun _ => fixed _ fun _ => rfl) le
  refine ⟨L.fn 0, L.ans, draws, fun t A _ hx => chance_le (L := L) (fun _ _ => ⟨_, rfl⟩) hx,
    fun l ϱ => ⟨_, fixed _ fun _ => rfl, fun pos fine => le_trans ?_ err⟩, ?_, (·.chance_univ _)⟩
  · have α_pos : (0 : ℝ) < P.α := mod_cast h.α_pos
    have n_pos : (0 : ℝ) < n := mod_cast h.n_ge.trans_lt' (by norm_num)
    have s_pos : 0 < re (P.s ϱ) := (h.real.s ϱ pos).1.trans_lt' (by positivity [re_pos.2 pos])
    exact gLaw_fam h.indep l _ ▸ h.lots.onG l _ ((wideG_iff h.indep).2 ⟨re_pos.1 s_pos, fine⟩)
  · rintro ν rfl mem
    refine ⟨fun σ => fixed (.sample σ) fun _ => rfl, ?_⟩
    rintro σ z ⟨_, ⟨_, rfl⟩, hz⟩
    exact mem σ z hz

/-- Proposition B.2 for Lemma 21.8 and Propositions 21.10 and 21.12. -/
theorem finiteSearch (T : Test k m q p) (h : P.Finite μ ε p b j) :
    P.Searches T (drawnBy μ T) ε 2 fun σ₀ σ' => σ' ≤ 2 ^ b * σ₀ :=
  have ⟨_, le, err, sharp⟩ := h.sharp; sharp.searches (finite_valued h le err)

/-- The size of `(σ₀, σ⁺)` is a bound `b` as in `finiteSearch`. -/
theorem le_two_pow_leafCount_mul {σ₀ : ℚ} (σ' : ℚ) (pos : 0 < σ₀) : σ' ≤ 2 ^ leafCount (σ₀, σ') * σ₀ :=
  calc σ' ≤ 2 ^ leafCount σ' := (le_abs_self _).trans (rat_abs_lt_two_pow_leafCount _).le
    _ = 2 ^ (leafCount σ₀ + leafCount σ') * (2 ^ leafCount σ₀)⁻¹ := by rw [pow_add]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (inv_two_pow_le_of_leafCount pos le_rfl) (by positivity)

/-- Proposition B.2: the number `p₁` for Iterate is bounded in the printed quantities. -/
theorem Job.Ok.precOf_le {R : Par} {B : List (QVec n)} {ϱ : ℚ} (h : (R.job B ϱ).Ok) :
    precOf R.p R.ε ϱ B ≤ 300 * (n + R.p + logb 2 (R.m / (R.δ * R.ε * R.α)) + leafCount (B, ϱ)) := by
  have nums : Nums n R.m R.q R.α R.δ R.ε R.ε₁ := h.toNums
  have ϱ_pos : (0 : ℝ) < ϱ := mod_cast h.ϱ_pos
  have inv_le : (R.ε : ℝ)⁻¹ ≤ R.m / (R.δ * R.ε * R.α) := by
    logs [nums.m_pos, nums.α_pos, nums.α_lt, nums.δ_pos, nums.δ_le, nums.ε_pos]
  have large : 10 ^ 5 ≤ (R.ε : ℝ)⁻¹ := nums.le_inv_ε
  have gs_le : maxGramSchmidtNorm (fam B) ≤ 2 ^ (2 * leafCount B) := maxGramSchmidtNorm_le_of_norm_le
    (by positivity) fun i =>
    (Common.norm_pt_le_leafCount B[i]).trans
      (by gcongr; exacts [one_le_two, leafCount_le_of_mem (List.getElem_mem _)])
  have inv_ϱ_le : (2 ^ leafCount ϱ : ℝ)⁻¹ ≤ ϱ := inv_two_pow_le_of_leafCount h.ϱ_pos le_rfl
  have ratio_lt : (32 + 2 * gsMaxSq B / ϱ ^ 2 : ℚ) + 1 ≤ (2 : ℝ) ^ (4 * leafCount (B, ϱ) + 7) := by
    have ratio_le : maxGramSchmidtNorm (fam B) / ϱ ≤ 2 ^ (2 * leafCount (B, ϱ)) := by
      rw [show leafCount (B, ϱ) = leafCount B + leafCount ϱ from rfl]
      logs
    push_cast
    rw [Indep.gsMaxSq_eq (B := B) h.indep, mul_div_assoc, ← div_pow]
    logs [0 ≤ maxGramSchmidtNorm (fam B) / ϱ]
  have size_le : ⌈32 + 2 * gsMaxSq B / ϱ ^ 2⌉₊.size ≤ 4 * leafCount (B, ϱ) + 7 := by
    have gs_nonneg : 0 ≤ gsMaxSq B := Rat.cast_nonneg (K := ℝ).1 (h.indep.gsMaxSq_eq ▸ sq_nonneg _)
    rw [Nat.size_le, ← Nat.cast_lt (α := ℚ)]
    refine (Nat.ceil_lt_add_one (by positivity [gs_nonneg])).trans_le ?_
    exact_mod_cast ratio_lt
  have sum_le : ((⌈R.ε⁻¹⌉₊ + (⌈R.ε⁻¹⌉₊ + ⌈32 + 2 * gsMaxSq B / ϱ ^ 2⌉₊.size) : ℕ) : ℝ) ≤
      (R.ε : ℝ)⁻¹ * 2 ^ (leafCount (B, ϱ) + 3) := by
    have ceil_le : (⌈R.ε⁻¹⌉₊ : ℝ) ≤ (R.ε : ℝ)⁻¹ + 1 :=
      mod_cast (Nat.ceil_lt_add_one (inv_pos.2 (Rat.cast_pos.1 nums.ε_pos)).le).le
    have succ_le : (leafCount (B, ϱ) : ℝ) + 1 ≤ 2 ^ leafCount (B, ϱ) := mod_cast Nat.lt_two_pow_self
    generalize leafCount (B, ϱ) = b at *
    grw [Nat.cast_add, Nat.cast_add, size_le, ceil_le, pow_add, ← succ_le]
    push_cast
    nlinarith [b.cast_nonneg (α := ℝ)]
  have digits := (Real.size_bounds (⌈R.ε⁻¹⌉₊ + (⌈R.ε⁻¹⌉₊ + ⌈32 + 2 * gsMaxSq B / ϱ ^ 2⌉₊.size))).2
  rw [precOf, precFor]
  generalize ⌈R.ε⁻¹⌉₊ + _ = N, R.m / (R.δ * R.ε * R.α : ℝ) = x at *
  have digits_le : (N.size : ℝ) ≤ logb 2 x + leafCount (B, ϱ) + 4 := by logs
  have sixteen_le : 16 ≤ logb 2 x := by logs
  num [nums.two_le]

/-- Proposition B.2: the number `p₁` for Iterate is large enough for the calls of NearOrthogonal. -/
theorem Job.Ok.enough {J : Job n} (h : J.Ok) : ∃ b, Enough J.p n J.ε b J.j ∧ ∀ σ₀ σ' : ℚ, J.ϱ ≤ σ₀ →
    σ' ≤ 2 * (√2 * integerSmoothing J.ε * maxGramSchmidtNorm (fam J.B)) → σ' ≤ 2 ^ b * σ₀ := by
  have large : 10 ^ 5 ≤ (J.ε : ℝ)⁻¹ := h.le_inv_ε
  have ε_pos : 0 < J.ε := mod_cast h.ε_pos
  have ϱ_pos : (0 : ℝ) < J.ϱ := mod_cast h.ϱ_pos
  obtain ⟨u, count⟩ : ∃ u, ⌈J.ε⁻¹⌉₊ = u + 1 := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (inv_pos.2 ε_pos))
  set s := Nat.size ⌈32 + 2 * gsMaxSq J.B / J.ϱ ^ 2⌉₊ with size_eq
  refine ⟨u + s, ⟨J.ε, ε_pos, le_rfl, le_of_eq_of_le ?_ h.prec⟩, fun σ₀ σ' wide le => ?_⟩
  · rw [precOf, count, add_right_comm]
  have eta_le : 2 * √2 * integerSmoothing J.ε ≤ 2 ^ u := by
    have inv_le : (J.ε : ℝ)⁻¹ ≤ u + 1 := mod_cast count ▸ Nat.le_ceil J.ε⁻¹
    have succ_le : (u : ℝ) + 1 ≤ 2 ^ u := mod_cast Nat.lt_two_pow_self
    logs [h.etaZ_le_inv]
  have ratio_le : maxGramSchmidtNorm (fam J.B) / J.ϱ ≤ 2 ^ s := by
    let := Rounding.bits
    have bits := h.iter.bits_le
    rw [Iter.bits, logb_le_iff_le_two_pow (by positivity [maxGramSchmidtNorm_nonneg (fam J.B)])] at bits
    exact (le_add_of_nonneg_left (by norm_num)).trans bits
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  calc (σ' : ℝ) ≤ 2 * √2 * integerSmoothing J.ε * (maxGramSchmidtNorm (fam J.B) / J.ϱ) * J.ϱ :=
    le.trans_eq (by field_simp)
    _ ≤ 2 ^ u * 2 ^ s * σ₀ := by gcongr
    _ = _ := by rw [pow_add]

/-! ## The hypotheses can be met -/

theorem Chances.Except.exists {S : Interface} {α : Type} {C : Chances S} {t : Alg S α} {x : ℝ} {good : α → Prop}
    (h : C.Except t x good) (lt : x < 1) : ∃ a, good a := by
  by_contra! none
  exact lt.not_ge (h.1.ge.trans (Set.eq_univ_of_forall (s := {a | ¬good a}) none ▸ h.2))

section
variable {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Emb K] [Enc K] {P : Setup K n O.k' q}

omit [NeZero q] in
/-- At a large width every decoder fails with probability more than `1/4`. -/
private theorem lt_failure (h : P.Ok O m ε) {l ϱ ω} (wide : max 1 (2 * covolume (dual X)) ≤ re (P.s ϱ)) :
    1 / 4 < P.failure T l ϱ ω := by
  by_contra! rare
  obtain ⟨one_le, covol_le⟩ := max_le_iff.1 wide
  have basis := h.lat_eq ▸ h.indep.isBasis
  have lat := basis.isLat.isLat_dual
  have rank : latticeRank (dual X) ≠ 0 := by
    rw [basis.isLat.rk_dual, basis.latticeRank_eq]
    exact (List.length_pos_iff.2 h.ne).ne'
  have success : 3 / 4 ≤ decodingProbability (fam P.B) l (re (P.s ϱ)) (P.decLaw T l ϱ ω) := by
    rw [Setup.failure] at rare
    linarith
  have two_le : (2 : ℝ) ≤ 1 / (3 / 4) :=
    calc (2 : ℝ) ≤ re (P.s ϱ) ^ latticeRank (dual X) / covolume (dual X) :=
          (le_div_iff₀ lat.covol_pos).2 (covol_le.trans (le_self_pow₀ one_le rank))
      _ ≤ _ := pow_div_covol_le_gaussianMass lat (by linarith)
      _ ≤ _ := rhoSet_dual_le_inv_succProb basis (by linarith) (by linarith)
      _ ≤ _ := by gcongr
  norm_num at two_le

variable (P T) in
/-- The hypotheses of the three results on the test, the sampler and the inputs hold together; `σ⁺ = σ'`. -/
@[expose] def Setup.Met (ε : ℝ) (ok : K → K → Prop) : Prop :=
  IsDist T (re P.α) (re P.δ) ∧ ∃ (law : K → PMF (QVec n)) (l : ℕ) (ϱ σ₀ σ' : K) (u : Fin n → K),
    SamplesIn O.Y law ∧ (∀ I ⊆ .Ioi 0, ∀ N, Accurate O.Y law I N) ∧ P.RoundInput l ϱ (1 / 4) (1 / 4) 160 ∧
    P.Stuck T (σ₀, u) ∧ ok σ₀ σ' ∧ √2 * integerSmoothing ε * maxGramSchmidtNorm (fam P.B) ≤ re σ'

end

/-- For `Y = q⁻¹ X` and a small `ϱ`, TestDecoder finds a segment that is not decodable. -/
private theorem met {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Emb K] [Enc K] {B : List (QVec n)}
    {indep : Indep B} {rank : B.length ≤ k} {P : Setup K n B.length q} {W c ok}
    (hP : Setup.Ok (overQ indep rank) P m ε) (h : Setup.Searches (O := overQ indep rank) P T W ε c ok)
    (hT : IsDist T (re P.α) (re P.δ)) {ϱ σ' : K} (pos : 0 < ϱ)
    (small : re ϱ < re P.α / (√(2 * n) * max 1 (2 * covolume (dual (latL B)))))
    (width : re P.α / (√(2 * n) * re ϱ) ≤ re (P.s ϱ)) (ratio : ∀ σ₀, ϱ ≤ σ₀ → ok σ₀ σ')
    (wide : √2 * integerSmoothing ε * maxGramSchmidtNorm (fam P.B) ≤ re σ') :
    Setup.Met (O := overQ indep rank) T P ε ok := by
  have n_pos : (0 : ℝ) < n := mod_cast hP.n_ge.trans_lt' (by norm_num)
  have ϱ_pos := re_pos.2 pos
  let law (σ : K) := (pointGaussian (fam B) (q * re σ)).map fun y => (q : ℚ)⁻¹ • xptQ B y
  have mem : SamplesIn (overQ (q := q) indep rank).Y law := fun σ z hz => by
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ⟨_, xptQ_mem _ y, by simp [toSpace_smul]⟩
  have acc I (pos : I ⊆ .Ioi 0) N : Accurate (overQ (q := q) indep rank).Y law I N :=
    accurate_over indep pos fun _ _ => by simp
  have s_ge : max 1 (2 * covolume (dual (latL B))) ≤ re (P.s ϱ) := le_trans (by logs [hP.α_pos]) width
  obtain ⟨x, bound⟩ := Finite.exists_le fun j => 4 * √n * (1 / re (P.s ϱ)) * ‖dualFamily (fam P.B) j‖
  obtain ⟨l, lt⟩ := pow_unbounded_of_one_lt x one_lt_two
  have input : Setup.RoundInput (O := overQ indep rank) P l ϱ (1 / 4) (1 / 4) 160 :=
    ⟨pos, fun j => (bound j).trans lt.le, by norm_num, by norm_num,
      by grw [map_div₀, map_one, map_ofNat, log_le_self (by norm_num)]; norm_num,
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hP.n_ge).trans (by norm_num)⟩
  have tested := (h.2 hT).2.1 law l ϱ _ _ _ input mem (acc _ (fun _ hx => ϱ_pos.trans_le hx.1) _)
  obtain ⟨ω | ⟨σ₀, u⟩, found⟩ := tested.1.exists (by rw [map_div₀, map_one, map_ofNat]; norm_num)
  · exact absurd found (lt_failure hP s_ge).not_ge
  · exact ⟨hT, law, l, ϱ, σ₀, σ', u, mem, acc, input, found.2, ratio σ₀ found.1, wide⟩

/-- The hypotheses of the results with exact samples and of `finiteSearch` hold for the test `T` and some lattice in
`ℚ^n`. -/
@[expose] def SearchMet [Enc ℝ] (n : ℕ) (T : Test k m q p) : Prop := ∃ (X : _) (O : Over X k q) (ε : ℝ),
  (∃ P : Setup ℝ n O.k' q, P.Ok O m ε ∧ P.A = .exact n m P.α P.δ ∧ P.Met T ε ⊤) ∧
    ∃ (P : Setup ℚ n O.k' q) (μ : Lots PMF k m q P.B.length) (b j : ℕ),
      P.Finite μ ε p b j ∧ P.Met T ε fun σ₀ σ' => σ' ≤ 2 ^ b * σ₀

/-- So it is for each basis and each distinguisher. -/
theorem searchMet [Enc ℝ] {R : Par} (nums : Nums n R.m R.q R.α R.δ R.ε R.ε₁) (hn : 16 ≤ n) {B : List (QVec n)}
    (ne : B ≠ []) (indep : Indep B) (rank : B.length ≤ R.k) {T : Test R.k R.m R.q R.p} (hT : IsDist T R.α R.δ) :
    SearchMet n T := by
  let := Rounding.bits
  have fast := Rounding.fast_bits
  obtain ⟨ϱ, ϱ_pos, small⟩ := exists_rat_btwn (show 0 < R.α / (√(2 * n) * max 1 (2 * covolume (dual (latL B)))) by
    positivity [nums.α_pos])
  have pos : 0 < ϱ := mod_cast ϱ_pos
  obtain ⟨σ', wide⟩ := exists_rat_gt (√2 * integerSmoothing R.ε * maxGramSchmidtNorm (fam B))
  obtain ⟨j, large⟩ := exists_nat_ge (300 * (n + R.p + logb 2 (R.m / (R.δ * R.ε * R.α)) + leafCount (ϱ, σ')))
  let J : Job n := ⟨R, B, 1, max j (precOf R.p R.ε 1 B)⟩
  have ok : J.Ok := ⟨nums, ne, indep, rank, one_pos, le_max_right ..⟩
  have setup := (ok.good.setup hn).toOk
  have finite : Setup.Finite (O := overQ indep rank) J.setup J.laws R.ε R.p (leafCount (ϱ, σ')) J.j :=
    ⟨setup, ok.changeReal.toChangeReal, ok.allowed_laws.toAllowedFor,
      setup.enough (large.trans (mod_cast le_max_left ..))⟩
  have exact : Setup.Ok (overQ indep rank) ⟨.exact n R.m R.α R.δ, R.α, R.δ, B, labQ B R.q⟩ R.m R.ε :=
    { nums, finite.toOk with }
  exact ⟨_, overQ indep rank, R.ε,
    ⟨_, exact, rfl, met exact (exactSearch T exact rfl) hT ϱ_pos small le_rfl (fun _ _ => trivial) wide.le⟩,
    _, _, _, _, finite, met finite.toOk (finiteSearch T finite) hT pos small (finite.real.s ϱ pos).1
      (fun σ₀ le => (le_two_pow_leafCount_mul σ' pos).trans (by gcongr)) wide.le⟩

/-- These hypotheses can be met in every dimension `n ≥ 16` (a witness). -/
theorem exists_searchMet [Enc ℝ] (hn : 16 ≤ n) :
    ∃ (k m q p : ℕ) (_ : NeZero q) (T : Test k m q p), SearchMet n T := by
  obtain ⟨I, C, test, numbers, given, -⟩ := exists_given GateSet.standard_machine hn
  have ok := numbers.okHalf
  have rank : (cols (1 : QMat n)).length = n := List.length_ofFn
  have distinguishes : I.Distinguishes (End.Form.given (C := C)).test := by simpa [test] using given.2
  exact ⟨_, _, _, _, _, _, searchMet ok.toNums hn (List.length_pos_iff.1 (by omega))
    (indep_cols.2 (Matrix.linearIndependent_cols_of_det_ne_zero (by simp))) (rank.trans_le ok.le_k) distinguishes⟩

end QL.P02
