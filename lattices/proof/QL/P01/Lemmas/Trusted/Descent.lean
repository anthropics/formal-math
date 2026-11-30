/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Descent.Basic
public import QL.P01.Zero.Trusted.Facts
import QL.P01.RankTwoQueryBits
import QL.P01.Weyl.Dim
import QL.P01.Counts.Theorems.Bits
import QL.Text.Alg.Runs.History
public import QL.P01.Descent.Rule

/-! # The trusted statements of Section 22 -/

namespace QL.Descent

open Alg Square Calculus

namespace Scene

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (x : Scene)

public theorem valid : x.C.Valid := valid_calculus x.U x.mem x.j (by have := x.four_le; omega)

public theorem large : x.C.Large x.P.a₀ x.P.Θ :=
  large_of_near Nat.one_le_two_pow x.mem.1 x.mem.2 x.four_le x.le (one_le_two.trans x.valid.two_le_card)
    x.valid.card_le x.numbers.a₀ x.numbers.theta

omit [Pow2Rule.Sound] [Part3.Apps] [Pow2Rule] in
/-- PAPER. The text after Convention 22.3: `rk Σ ≤ (m + 1)^(t_g) ≤ (3 j)^(t_g)`; the proofs read it as
`Calculus.Valid.card_le`. -/
public theorem card_le : Fintype.card x.I ≤ (2 * x.j + 1) ^ tg x.δ x.g ∧
    (2 * x.j + 1) ^ tg x.δ x.g ≤ (3 * x.j) ^ tg x.δ x.g :=
  ⟨dimV_eq_card _ ▸ dimV_smul_ω_le .., Nat.pow_le_pow_left (by have := x.four_le; omega) _⟩

omit [Pow2Rule.Sound] in
/-- PAPER. Proof of Proposition 22.6, Step 3: the `α ∈ 𝒫_j` with `|α| < e_*` form an interval of `𝒜_m^+` that contains
`(2)`. -/
public theorem lowSet_interval [Pow2Rule.Sound] :
    (∃ α₁ α₂, (x.C.lowSet : Set (AlphaEven x.mem (2 * x.j))) = Set.Icc α₁ α₂) ∧
    ∃ α ∈ x.C.lowSet, α.1.sh = 2 • Shape.ω x.δ 1 := by
  have one_le : 1 ≤ x.δ := x.mem.1.trans_le x.mem.2.le
  have size : (2 • Shape.ω x.δ 1).size = 2 := by rw [Shape.size_smul, Shape.size_ω one_le]
  have two : 2 • Shape.ω x.δ 1 ∈ Aset x.δ x.g (2 * x.j) := by
    have := x.mem.1; have := x.mem.2; have := x.four_le
    rw [mem_Aset, Shape.cols_smul, Shape.cols_ω one_pos one_le, Shape.row_smul, Shape.row_ω one_le,
      ite_eq_right (by omega)]
    omega
  have low {α} : α ∈ x.C.lowSet ↔ 2 ≤ x.C.size α ∧ ¬eStar x.C.t ≤ x.C.size α :=
    Finset.mem_coe.symm.trans (Set.ext_iff.1 x.valid.coe_lowSet α)
  have mem : (⟨⟨_, two⟩, show Even (2 • Shape.ω x.δ 1).size from size.symm ▸ even_two⟩ : AlphaEven x.mem (2 * x.j)) ∈
      x.C.lowSet := low.2 ⟨size.ge, fun le => by have := le.trans_eq size; unfold eStar at this; omega⟩
  have ne : x.C.lowSet.Nonempty := ⟨_, mem⟩
  refine ⟨⟨x.C.lowSet.min' ne, x.C.lowSet.max' ne, Set.ext fun α => ⟨fun h => ?_, fun h => low.2 ⟨?_, fun le => ?_⟩⟩⟩,
    _, mem, rfl⟩
  · exact ⟨Finset.min'_le _ _ h, Finset.le_max' _ _ h⟩
  · exact x.valid.isUpperSet 2 h.1 (low.1 (Finset.min'_mem _ ne)).1
  · exact (low.1 (Finset.max'_mem _ ne)).2 (x.valid.isUpperSet _ h.2 le)

/-- Proposition 22.19. -/
private theorem lowRanks : x.LowRanks := fun _ _ _ _ _ _ h =>
  ⟨h.lowRank_sure x.valid x.large, ⟨_, h.lowRank_asks x.valid (Input.dimLe_of x.mem x.le)⟩,
    (2 + 3 * numRounds x.P.Θ (Fintype.card x.I) + 3 * x.C.highSet.card) * 2,
    .of_wp ((h.lowRank_wp x.valid x.large (x := 1) fun _ => le_rfl).trans_eq (by norm_num))⟩

variable {x} {c : MForm (EN x.k) x.I} {μ : ℚ} {q G : Matrix x.I x.I (EN x.k)} {χ : x.I → EN x.k}

omit [Pow2Rule.Sound] in
private theorem fails {d H bad ε} (le : (x.trial c μ d G H).prob (gaussTwo x.P.a₀) bad ≤ ε) :
    x.Fails c μ d G H bad ε := Expects.of_wp le

omit [Pow2Rule.Sound] in
/-- Proposition 22.11, second assertion: a trial has no loop, so the rounds are the trials. -/
private theorem number {d}
    (le : rounds (gaussTwo x.P.a₀) (x.trial c μ d G) (x.C.L.data.written ⊤) ≤ 16 * Fintype.card x.I) :
    (loop (x.trial c μ d G) (x.C.L.data.written ⊤)).Expects (gaussTwo x.P.a₀) 0 1 0 (16 * Fintype.card x.I) := by
  have free (H) : (x.trial c μ d G H).wp ((gaussTwo x.P.a₀).fn 0) 1 0 ≤ 0 :=
    (After.trial_wp (x := 0) (fun _ => le_rfl) d H).trans_eq (mul_zero 2)
  refine .of_wp ((wp_loop_wald ⊤ trivial (fun _ _ _ _ => trivial) fun H _ => free H).trans ?_)
  rwa [add_zero, one_mul]

variable (h : x.C.After x.P μ c q χ G)
include h

omit [Pow2Rule.Sound] in
/-- Lemma 22.12. -/
private theorem samples : x.SampleFacts c μ (pairOf x.P.Θ q χ G) G h.pair.law where
  data := h.pair
  norms := h.sup_le
  call := h.trial_calls fun _ _ => trivial
  law := h.pair.inst_valid
  test := h.pr_not_sampleTest
  events _ determined _ close := h.pair.pr_determined_le determined close

/-- Lemma 22.13. -/
private theorem divides : x.Divides c μ (pairOf x.P.Θ q χ G) G where
  norms _ passed := h.supFun_circ_le passed
  metrics _ := gram_roundParam (pow_pos (one_pos.trans_le x.P.one_le) 11) _
  given := h.given
  form _ mem passed _ answer := h.form x.P.approximates_query mem passed answer
  line _ passed := ⟨SetLike.ext_iff.1 (cut_eq_flagLine x.mem (by have := x.four_le; omega) passed),
    x.valid.lineTest h.expOmega_pos passed⟩

omit [Pow2Rule.Sound] in
/-- Lemma 22.15. -/
private theorem withLine {y} (h0 : y ≠ 0) (hy : 0 < h.H'.degree (x.C.L.line y).1) :
    x.WithLine c μ (pairOf x.P.Θ q χ G) G y where
  pure := (h.pure h0 hy).1
  degree := (h.pure h0 hy).2
  image _ mem passed _ line := (h.mem_line h0 hy x.P.approximates_query mem passed line).1
  stays _ mem two := h.trial_keeps h0 hy mem two x.P.approximates_query
  throughout _ := h.reach_keeps h0 hy x.P.approximates_query
  returns _ mem one _ out := ⟨_, ((plain_afterLine.out ..).1 out).trans (h.lineResult_eq h0 hy mem one)⟩
  progress _ mem two := fails (h.trial_prob_line h0 hy mem two x.P.approximates_query)

private theorem trials : x.Trials c μ (pairOf x.P.Θ q χ G) G where
  numbers := ⟨h.kk'_sq_eq.1, h.kk'_sq_eq.2, h.kappa'_nonneg, h.kk'_mem.2⟩
  samples := ⟨h.pair.Φ_pos, samples h⟩
  divides := divides h
  short H := .of_wp ((After.trial_wp (x := 1) (fun _ => le_rfl) _ H).trans_eq (mul_one 2))
  cases := ⟨h.H', h.H'_gram, h.K_le_H', fun none H => fails (h.trial_prob_form x.P.approximates_query none H),
    fun _ => withLine h⟩
  number := number (h.trials_le x.P.approximates_query)

omit h [Pow2Rule.Sound] in
/-- PAPER. The text after Proposition 22.6: the vector `y_0` in (c) is a flag vector over `E`; so `q` vanishes on the
lines of positive degree with respect to `K`. -/
public theorem flag_of_deg_pos [Pow2Rule.Sound] (quadric : x.C.IsQuadric x.P.Θ μ q χ G) {y : x.I → EN x.k} (h0 : y ≠ 0)
    (hy : 0 < (Metric.ofE _ quadric.pos).degree (x.C.L.intersection (.span _ {y}))) : IsFlagSS _ y ∧
      ∀ z ∈ x.C.L.intersection (.span _ {y}), ∀ z' ∈ x.C.L.intersection (.span _ {y}), z ⬝ᵥ q.mulVec z' = 0 :=
  quadric.flag_of_deg_pos x.valid h0 hy

end Scene

private theorem results_of [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] {e : ℕ}
    (short : ∀ (x : Scene) (b : ℚ) B n, 0 < b → TotLe 0 B → TotLe B ((b : EN x.k) • x.C.L.T) → 0 < n →
      (x.C.sketch n b B).Sure ⊤ fun o => ∀ i, bits (o.1 i) ≤ bits (x.C.L.data, b) ^ e) : Results e where
  objects x := (plain_calculusText x.U x.mem).out ⊤
  reference x _ := x.valid.reference
  sketches x b B n hb lo hi hn := by
    refine ⟨?_, (x.C.sketch_asks n b B).mono fun _ e => e ▸ rfl, ?_⟩
    · have pos : 0 < n := mod_cast hn.pos
      exact ((x.valid.sketch_sure pos hb lo hi).mono fun _ => And.left).and
        (short x b B n hb lo hi pos)
    · exact .of_wp (by simpa using x.valid.sketch_wp x.large hb lo hi hn.le 0 1)
  lowRanks := Scene.lowRanks
  steps x c cs h :=
    have root := (h.numbers x.valid x.large).root
    { quadrics := ⟨root, sq_mem_of_near root, h.quadric_sure x.valid x.large,
        ⟨_, h.quadric_asks x.valid x.large (Input.dimLe_of x.mem x.le)⟩,
        (5 + 3 * numRounds x.P.Θ (Fintype.card x.I) + 3 * Fintype.card (AlphaEven x.mem (2 * x.j))) * 2,
        .of_wp ((h.quadric_wp x.valid x.large (x := 1) fun _ => le_rfl).trans_eq (by norm_num))⟩
      out := h.descentStep_sure x.valid x.large x.P.approximates_query
      trials := (h.after x.valid x.large).mono fun _ => Scene.trials }
  descends x c cs y h :=
    { out := h.descentOn_sure x.numbers
      steps _ _ start := descent_steps h.valid (h.large x.numbers) h.maj h.onEven h.pos
        (((c.plain_normalizationText _).out ..).1 start)
      calls := h.descentOn_asks_bits x.numbers }

/-- Section 22: the results on its algorithms. -/
public theorem results : ∃ e, ∀ [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound], Results e :=
  have ⟨e, short⟩ := exists_bits_sketch
  ⟨e, results_of fun x b B n hb lo hi => short _ _ _ _ x.U x.mem (by have := x.four_le; omega) b hb B lo hi n⟩

end QL.Descent
