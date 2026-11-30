/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Descent.Trial
public import QL.P01.Major.Normal
import QL.Text.Alg.Semantics.Walk
import QL.Num.Logs.Basic
import QL.Text.Alg.Ask.Sampling
import QL.P01.DescentSetup.Forms
import QL.P01.Data.Poly.Relative
public import QLStatement.P01.Lemmas.Descent.Oracles
import QL.P01.RankTwoOracle.Basic

/-! # The improvement step (Construction 22.10, Proposition 22.11) and its iteration (Construction 22.16, Theorem 22.4)

The trusted forms of the results are the fields of `Descent.Results`. -/

public section

namespace QL.Descent

open Matrix NumberField Module Alg RankTwo
open scoped ENNReal

variable {k : ℕ} {ι ι' υ 𝒜 : Type} {κ : 𝒜 → Type} [Fintype ι] [Fintype ι'] [Fintype υ] [∀ α, Fintype (κ α)] [Fintype 𝒜]
  [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι] [DecidableEq ι'] [∀ α, DecidableEq (κ α)] [Enumeration ι] [Enc ι]
  [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [Enumeration 𝒜] [Enc 𝒜]

/-- The inputs of the rank-two oracle in the improvement procedure (Theorem 22.4): `r = Θ¹¹`, `e^{2ϰ} = Θ⁴`, and the
coordinates of `t` lie in `[-1, 1]` and are multiples of `2⁻⁴/(N r)`. -/
structure Par.IsQuery (P : Par) (q : Query (EN k)) : Prop where
  r_eq : q.r = P.Θ ^ 11
  x_eq : q.x = P.Θ ^ 4
  coord : ∀ j, |coord q.t j| ≤ 1 ∧ ∃ z : ℤ, coord q.t j = z * mesh k q.r

theorem Par.isQuery_query (P : Par) (t : EN k) (ht : ∀ j, |coord t j| ≤ 1 / 2) : P.IsQuery (P.query t) :=
  ⟨rfl, rfl, coord_roundParam (one_le_pow₀ P.one_le) ht⟩

/-- The calls of the improvement procedure: sampling instances of dimension at most `D`, random bits, and inputs as in
`Par.IsQuery`. -/
@[expose] def Par.Calls (P : Par) (k D : ℕ) : (Two (EN k)).Query → Prop := Sum.elim (OnInstance D) P.IsQuery

namespace Calculus

/-- The text for the submodule under a line has no call and no loop, and it returns `C.under`. -/
class Lined [under : Under k ι υ] (C : Calculus (EN k) ι ι' υ 𝒜 κ) : Prop where
  plain y : y ≠ 0 → (Under.text y).Plain (C.under (.span _ {y}))

variable [under : Under k ι υ] (C : Calculus (EN k) ι ι' υ 𝒜 κ) (P : Par)

section Text

variable (ask : EN k → Query (EN k)) (μ : ℚ) (c : MForm (EN k) ι) (d : Pair k ι) (G : Matrix ι ι (EN k))
  (J : Submodule (EN k) (ι → EN k))

open Classical in
/-- What part 2 (e) of Construction 22.10 returns for the new space `J`. -/
@[expose] noncomputable def lineResult : List (List ℤ) ⊕ Result k ι υ :=
  if 2 ≤ finrank (EN k) J then .inl (C.L.data.written J)
  else if C.LineTest (expOmega P.Θ c) J (C.L.intersection J) then .inr (.inr (C.under J)) else .inl (C.L.data.written ⊤)

variable {C P ask μ c d G J} {H : List (List ℤ)} {ans : AllowedAnswers (Two (EN k))} {ξ η : ι → EN k}
  {o : List (List ℤ) ⊕ Result k ι υ}

omit [Enumeration 𝒜] [Enc 𝒜] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [∀ α, DecidableEq (κ α)] [Fintype 𝒜]

omit [Under k ι υ] [Fintype υ] [DecidableEq ι'] in
open Classical in
private theorem plain_lineTests :
    (C.lineTests P c J (C.L.intersection J) ((C.L.data.rows (C.L.data.written J)).headD 0)).Plain
    (decide (C.LineTest (expOmega P.Θ c) J (C.L.intersection J))) := by
  refine .step_bind ?_
  split_ifs with line
  · refine (Test.plain_degGe ..).bind ?_
    split_ifs with degree
    · have last : _ ↔ C.LineTest (expOmega P.Θ c) J (C.L.intersection J) :=
        ⟨fun pure => ⟨of_decide_eq_true line, of_decide_eq_true degree, pure⟩, LineTest.basis⟩
      exact decide_eq_decide.2 last ▸ .step
    · exact decide_eq_false (fun passed : C.LineTest .. => degree (decide_eq_true passed.le_deg)) ▸ .pure
  · exact decide_eq_false (fun passed : C.LineTest .. => line (decide_eq_true passed.finrank_eq)) ▸ .pure

omit [Fintype υ] [DecidableEq ι'] in
theorem plain_afterLine [C.Lined] : (C.afterLine P c (C.L.data.written J) J).Plain (C.lineResult P c J) := by
  have module := (C.L.data.span_rows_written J).trans (congrArg (·.intersection J) C.L.lat_data)
  refine .step_bind ?_
  simp only [lineResult, decide_eq_true_eq]
  split_ifs with _ passed
  · exact .pure
  all_goals refine .step_bind (module ▸ .step_bind (plain_lineTests.bind ?_))
  · rw [ite_eq_left (by simpa using passed)]
    obtain ⟨mem, ne⟩ := C.L.data.head_rows_written J fun zero =>
      zero_ne_one ((finrank_bot ..).symm.trans (zero ▸ passed.finrank_eq))
    have spans := eq_span_singleton_of_mem_of_finrank_eq_one passed.finrank_eq mem ne
    exact ((Lined.plain _ ne).congr (congrArg C.under spans.symm)).bind (.step_bind .pure)
  · rw [ite_eq_right (by simpa using passed)]
    exact .step

variable {q : Query (EN k)}

section
omit [Fintype υ] [DecidableEq ι']

theorem plain_form {F} (ha : q.Correct P.a₀ (.inl F)) : (C.afterAnswer P μ c d G H ξ η q (.inl F)).Plain
    (.inr (.inl ((P.pullback μ d G ξ η F).normalize C.L.T (c.s / P.Θ ^ 2)))) :=
  (Test.plain_correct ..).bind (by simpa [ha] using .step_bind (.bind (MForm.plain_normalText ..) .pure))

theorem plain_line [C.Lined] {S} (ha : q.Correct P.a₀ (.inr S)) : (C.afterAnswer P μ c d G H ξ η q (.inr S)).Plain
    (C.lineResult P c (d.cut (C.L.data.read H) ξ (slope S))) :=
  (Test.plain_correct ..).bind (by simpa [ha] using .step_bind (.step_bind (.step_bind plain_afterLine)))

/-- After the answer there are no further calls. -/
theorem exists_plain [C.Lined] (a) : ∃ o, (C.afterAnswer P μ c d G H ξ η q a).Plain o := by
  by_cases ha : q.Correct P.a₀ a
  · cases a
    exacts [⟨_, plain_form ha⟩, ⟨_, plain_line ha⟩]
  · exact ⟨.inl H, (Test.plain_correct ..).bind (by simpa [ha] using .pure)⟩

theorem asks_afterAnswer [C.Lined] {a ok} : (C.afterAnswer P μ c d G H ξ η q a).Asks ans ok :=
  (exists_plain a).elim fun _ h => h.asks _ _

theorem wp_afterAnswer_le [C.Lined] {a} {E : Fn _ ℝ≥0∞} {τ f x}
    (h : (C.afterAnswer P μ c d G H ξ η q a).Sure ⊤ (f · ≤ x)) : (C.afterAnswer P μ c d G H ξ η q a).wp E τ f ≤ x :=
  (exists_plain a).elim fun o plain => (plain.wp ..).trans_le (h o ((plain.out ..).2 rfl))

end

omit [Enumeration ι] [Enc ι] in
/-- The lines of a trial in the notation of Definition 22.7. -/
private theorem lines_eq (ξ : ι → EN k) : ξ ⬝ᵥ d.u = d.t ξ ∧ ξ - nearestInt (d.t ξ) • d.χ = d.reduce ξ ∧
    ξ - d.t ξ • d.χ = d.circ ξ := ⟨rfl, rfl, rfl⟩

omit [Under k ι υ] [Fintype υ] [LinearOrder 𝒜] [OrderBot 𝒜] [DecidableEq ι'] in
/-- The functional that an answer of the sampling oracle stands for. -/
theorem plain_sampled (y : Fin (d.inst C.L.toHermitianLattice).D → ℤ) :
    (Test.functionalOn (D := (d.inst C.L.toHermitianLattice).D) (Test.reader C.L.sharpBasis) y : Alg (Two (EN k))
      _).Plain
      (C.L.ofCoords y) :=
  Test.plain_functionalOn ..

omit [Fintype υ] in
/-- An output of a trial is `H`, or it comes from a sample that has passed the test and a correct answer. -/
theorem out_trial [Enumeration ι'] [Enc ι'] (symm : ∀ u, (C.lift₀ u).IsSymm)
    (h : (C.trial P ask μ c d G H).Out ans o) : o = .inl H ∨ ∃ y a,
    C.SampleTest P.Θ μ d (d.reduce (C.L.ofCoords y)) ∧ (ask (d.t (d.reduce (C.L.ofCoords y)))).Correct P.a₀ a ∧
      (C.afterAnswer P μ c d G H (d.reduce (C.L.ofCoords y)) (d.circ (d.reduce (C.L.ofCoords y)))
        (ask (d.t (d.reduce (C.L.ofCoords y)))) a).Out ans o := by
  obtain ⟨y, -, rest⟩ := h
  simp only [bind_eq, out_bind, out_step, (plain_sampled y).out, (Test.plain_absLe₁ ..).out, exists_eq_left, out_ite,
    lines_eq] at rest
  split_ifs at rest with passed
  · obtain ⟨a, -, answered⟩ := rest
    by_cases correct : (ask (d.t (d.reduce (C.L.ofCoords y)))).Correct P.a₀ a
    exacts [.inr ⟨y, a, (sampleTest_iff symm).1 (by simpa only [decide_eq_true_eq] using! passed), correct, answered⟩,
      .inl (by simpa [afterAnswer, (Test.plain_correct ..).out, correct] using answered)]
  · exact .inl rest

end Text

variable {C P} {ask : EN k → Query (EN k)} {μ : ℚ} {c : MForm (EN k) ι} {q G : Matrix ι ι (EN k)}
  {χ : ι → EN k} {H : List (List ℤ)} {D : ℕ} {p : (Two (EN k)).Query → ℝ≥0∞} {τ x : ℝ≥0∞}

namespace After

omit [∀ α, DecidableEq (κ α)] [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [Enumeration 𝒜] [Enc 𝒜]

omit [Fintype 𝒜] [Fintype υ] in
/-- A trial makes at most one call to each oracle. -/
theorem trial_wp_add [Enumeration ι'] [Enc ι'] [C.Lined] {y} (hp : ∀ q, p (.inl q) ≤ x) (hp' : ∀ q, p (.inr q) ≤ y)
    (d : Pair k ι) (H) : (C.trial P ask μ c d G H).wp ((gaussTwo P.a₀).fn p) τ 0 ≤ x + y := by
  refine (Laws.fn_le_const (L := gaussTwo P.a₀) (q := .inl (.inl _)) fun y _ => ?_).trans (add_le_add_left (hp _) y)
  simp only [bind_eq, wp_bind, wp_step, (plain_sampled y).wp, (Test.plain_absLe₁ ..).wp, wp_ite]
  split_ifs
  · exact (wp_askPlane_le (x := 0) fun _ _ => wp_afterAnswer_le fun _ _ => le_rfl).trans (by simpa using hp' _)
  · exact zero_le

omit [Fintype 𝒜] [Fintype υ] in
theorem trial_wp [Enumeration ι'] [Enc ι'] [C.Lined] (hp : ∀ q, p q ≤ x) (d : Pair k ι) (H) :
    (C.trial P ask μ c d G H).wp ((gaussTwo P.a₀).fn p) τ 0 ≤ 2 * x :=
  two_mul x ▸ trial_wp_add (fun _ => hp _) (fun _ => hp _) d H

variable (h : C.After P μ c q χ G)
include h

omit [Enc ι] [Under k ι υ] in
private theorem sample_mem (y) : (pairOf P.Θ q χ G).reduce (C.L.ofCoords y) ∈ dualModule C.L.carrierModule :=
  h.pair.reduce_mem (C.L.ofCoords_mem y)

private theorem trial_cases [Enumeration ι'] [Enc ι'] (H) : Sure ⊤ (C.trial P ask μ c (pairOf P.Θ q χ G) G H)
    fun o => o = .inl H ∨ ∃ ξ ∈ dualModule C.L.carrierModule, C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ ∧
      ∃ a, (ask ((pairOf P.Θ q χ G).t ξ)).Correct P.a₀ a ∧
        (C.afterAnswer P μ c (pairOf P.Θ q χ G) G H ξ ((pairOf P.Θ q χ G).circ ξ)
          (ask ((pairOf P.Θ q χ G).t ξ)) a).Out ⊤ o :=
  fun _ ho => (out_trial h.valid.net.symm ho).imp_right fun ⟨y, a, passed, rest⟩ => ⟨_, h.sample_mem y, passed, a, rest⟩

/-- Proof of Lemma 22.13 (b), (c) with Lemma 17.4: the outputs of a trial, for all oracles. -/
theorem trial_sure [Enumeration ι'] [Enc ι'] [C.Lined] (hask : P.Approximates ask) (hs : IsPow2 c.s) (H) :
    Sure ⊤ (C.trial P ask μ c (pairOf P.Θ q χ G) G H) (Sum.elim ⊤ (C.StepOut P c)) := by
  refine (h.trial_cases H).mono ?_
  rintro _ (rfl | ⟨ξ, hξ, ht, F | S, ha, out⟩)
  · trivial
  · obtain ⟨m, hm⟩ := hs
    obtain ⟨n, hn⟩ := P.pow.pow 2
    obtain ⟨-, majorized, bound_le⟩ := h.form hask hξ ht ha
    have := h.valid.nonempty
    rw [((plain_form ha).out ..).1 out]
    have pow : IsPow2 (c.s / P.Θ ^ 2 : ℚ) := ⟨m - n, by push_cast; rw [hm, hn, zpow_sub₀ two_ne_zero]⟩
    exact ⟨majorized.normalize bound_le, normalized_iff.2 ⟨_, majorized, pow, bound_le, rfl⟩, rfl⟩
  · rw [((plain_line ha).out ..).1 out, lineResult]
    split_ifs with _ hl
    · trivial
    · obtain ⟨rank, deg_eq, le_deg⟩ := h.valid.lineTest h.expOmega_pos hl
      exact ⟨rank, le_deg.trans_eq (deg_eq.symm.trans (mul_assoc ..).symm)⟩
    · trivial

/-- The two calls of a trial. -/
theorem trial_calls [Enumeration ι'] [Enc ι'] [C.Lined] {ok} (hok : ∀ t, (∀ j, |coord t j| ≤ 1 / 2) → ok (ask t)) (H) :
    Asks ⊤ (C.trial P ask μ c (pairOf P.Θ q χ G) G H)
      (Sum.elim (· = .inl ((pairOf P.Θ q χ G).inst C.L.toHermitianLattice)) ok) := by
  refine .bind (.inl (asks_sample rfl)) fun y _ => (Test.plain_functionalOn ..).asks_bind <|
    .step_bind (.step_bind (.step_bind ((Test.plain_absLe₁ ..).asks_bind (.ite (fun _ => ?_) fun _ => .pure))))
  exact .step_bind <| .bind (asks_askPlane (hok _ fun j => abs_le.2 ((h.pair.coord_t_reduce _ j).imp_left le_of_lt)))
    fun _ _ => asks_afterAnswer

theorem trial_asks [Enumeration ι'] [Enc ι'] [C.Lined] {ok} (hok : ∀ t, (∀ j, |coord t j| ≤ 1 / 2) → ok (ask t))
    (hD : 2 ^ k * Fintype.card ι ≤ D) (H) :
    Asks ⊤ (C.trial P ask μ c (pairOf P.Θ q χ G) G H) (Sum.elim (OnInstance D) ok) :=
  (h.trial_calls hok H).mono fun
    | .inl _ => fun e =>
      e ▸ HermitianLattice.onInstance_inst h.pair.inst_valid.1 (two_pos.trans_le h.valid.two_le_card) hD
    | .inr _ => id

/-- Proof of Lemma 22.12 (c), (d): an event that does not occur if the sample passes the test and lies outside `A`. -/
private theorem trial_prob_le [Enumeration ι'] [Enc ι'] [C.Lined] {A : Set (ι → EN k)} {r : ℝ} {B : _ → Prop}
    (hA : h.pair.Determined A) (hr : h.pair.law.prob {ξ | (ξ : ι → EN k) ∈ A} ≤ r)
    (hB : ∀ ξ ∈ dualModule C.L.carrierModule, ξ ∉ A → C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ →
      ∀ a, (ask ((pairOf P.Θ q χ G).t ξ)).Correct P.a₀ a →
        (C.afterAnswer P μ c (pairOf P.Θ q χ G) G H ξ ((pairOf P.Θ q χ G).circ ξ)
          (ask ((pairOf P.Θ q χ G).t ξ)) a).Sure ⊤ (¬B ·)) :
    (C.trial P ask μ c (pairOf P.Θ q χ G) G H).prob (gaussTwo P.a₀) B ≤ .ofReal (1 / 2 ^ 4 + r + 1 / 8) := by
  classical
  refine (Laws.fn_le_of_pr (L := gaussTwo P.a₀) (q := .inl (.inl ((pairOf P.Θ q χ G).inst C.L.toHermitianLattice)))
    (x := 1) (y := 0)
    (r := 1 / 2 ^ 4 + r + 1 / 8)
    (A := {y | (pairOf P.Θ q χ G).reduce (C.L.ofCoords y) ∈ {ξ | ¬C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ} ∪ A})
    (fun ν hν => (h.pair.pr_determined_le (A := _ ∪ A) (fun ξ hξ ξ' hξ' alike => ?_)
      (hν.1 h.pair.inst_valid.1)).trans ?_) (fun y _ => ?_)
    fun y hy => ?_).trans_eq (by simp)
  · simp only [Set.mem_union, Set.mem_ofPred_eq, SampleTest, alike.circ, hA ξ hξ ξ' hξ' alike]
  · exact add_le_add_left ((PMF.pr_union_le _ _ _).trans (add_le_add h.pr_not_sampleTest hr)) _
  · simp only [bind_eq, wp_bind, wp_step, (plain_sampled y).wp, (Test.plain_absLe₁ ..).wp, wp_ite]
    split_ifs
    · exact (wp_askPlane_le (x := 1) fun _ _ => wp_afterAnswer_le fun _ _ => ite_le_one le_rfl zero_le).trans_eq
        (by simp)
    · simp only [pure_eq, wp_pure]; split_ifs <;> simp
  · obtain ⟨ht, hy⟩ := not_or.1 hy
    simp only [bind_eq, wp_bind, wp_step, (plain_sampled y).wp, (Test.plain_absLe₁ ..).wp, wp_ite, lines_eq,
      decide_eq_true_eq]
    rw [ite_eq_left ((sampleTest_iff h.valid.net.symm).2 (not_not.1 ht))]
    exact (wp_askPlane_le (τ := 0) (x := 0) fun a ha => wp_afterAnswer_le
      ((hB _ (h.sample_mem y) hy (not_not.1 ht) a ha).mono fun _ fails => (ite_eq_right fails).le)).trans_eq (by simp)

/-- Proof of Lemma 22.14: a trial returns a majorized form with probability at least `1/2`. -/
theorem trial_prob_form [Enumeration ι'] [Enc ι'] [C.Lined] (hask : P.Approximates ask)
    (hn : ∀ Y : C.L.Saturated, moduleRank Y.1 = 1 → h.H'.degree Y.1 ≤ 0) (H) :
    (C.trial P ask μ c (pairOf P.Θ q χ G) G H).prob (gaussTwo P.a₀) (fun o => ¬∃ c', o = .inr (.inl c')) ≤ 2⁻¹ := by
  refine (h.trial_prob_le (A := {ξ | h.pair.HasLine (kappa' P.Θ) ξ})
    (fun _ _ _ _ alike => alike.degrees.hasLine _) (h.pr_hasLine hn) ?_).trans ?_
  · rintro ξ - hA - (F | S) ha
    · exact fun _ out => not_not.2 ⟨_, ((plain_form ha).out ..).1 out⟩
    · exact (hA ⟨_, (h.kappa'_lt hask ha).imp_right le_of_lt⟩).elim
  · have half_le : (1 / 2 : ℝ) ≤ 1 - 1 / 8 - 1 / 2 ^ 4 - 1 / 8 := by norm_num
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos two_pos]
    exact ENNReal.ofReal_le_ofReal (by linarith)

variable {y : ι → EN k} (h0 : y ≠ 0) (hy : 0 < h.H'.degree (C.L.line y).1) (hJ : y ∈ C.L.data.read H)
  (h2 : 2 ≤ finrank (EN k) (C.L.data.read H)) (hask : P.Approximates ask)
include h0 hy hJ h2 hask

omit hJ h2 hask [Enc ι] in
/-- Proof of Lemma 22.15 (2): if `y_0 ∈ J` and `dim J ≤ 1`, part 2 (e) returns the submodule. -/
theorem lineResult_eq {J : Submodule (EN k) (ι → EN k)} (hJ : y ∈ J) (h1 : finrank (EN k) J ≤ 1) :
    C.lineResult P c J = .inr (.inr (C.under J)) := by
  rw [lineResult, ite_eq_right (by omega), ite_eq_left (h.lineTest h0 hy hJ h1)]

variable [C.Lined]

omit h2 in
/-- If there is no output after a correct answer, the new space is `J ∩ ker(ξ - z χ)`; it contains `y_0` and has
dimension at least two. -/
private theorem eq_cut {ξ a H'} (hξ : ξ ∈ dualModule C.L.carrierModule) (ht : C.SampleTest P.Θ μ (pairOf P.Θ q χ G) ξ)
    (ha : (ask ((pairOf P.Θ q χ G).t ξ)).Correct P.a₀ a)
    (out : (C.afterAnswer P μ c (pairOf P.Θ q χ G) G H ξ ((pairOf P.Θ q χ G).circ ξ)
      (ask ((pairOf P.Θ q χ G).t ξ)) a).Out ⊤ (.inl H')) :
    y ∈ C.L.data.read H' ∧ 2 ≤ finrank (EN k) (C.L.data.read H') ∧
      ∃ z, C.L.data.read H' = (pairOf P.Θ q χ G).cut (C.L.data.read H) ξ z := by
  rcases a with F | S
  · cases ((plain_form ha).out ..).1 out
  · have e := (((plain_line ha).out ..).1 out).symm
    have hm : y ∈ (pairOf P.Θ q χ G).cut (C.L.data.read H) ξ (slope S) := ⟨hJ, (h.mem_line h0 hy hask hξ ht ha).2⟩
    by_cases h2 : 2 ≤ finrank (EN k) ((pairOf P.Θ q χ G).cut (C.L.data.read H) ξ (slope S))
    · cases (ite_eq_left h2).symm.trans e
      rw [LatData.read_written]
      exact ⟨hm, h2, _, rfl⟩
    · cases (h.lineResult_eq h0 hy hm (by omega)).symm.trans e

variable [Enumeration ι'] [Enc ι']

/-- Proof of Lemma 22.15 (2), (3): a trial keeps `y_0 ∈ J` and `dim J ≥ 2`, and the new space lies in `J`; so `J` is
never replaced by `Σ_E`. -/
theorem trial_keeps : Sure ⊤ (C.trial P ask μ c (pairOf P.Θ q χ G) G H)
    (Sum.elim (fun H' => y ∈ C.L.data.read H' ∧ 2 ≤ finrank (EN k) (C.L.data.read H') ∧
      C.L.data.read H' ≤ C.L.data.read H) ⊤) := by
  rintro (H' | o) ho
  · obtain ⟨⟨⟩⟩ | ⟨ξ, hξ, ht, a, ha, e⟩ := h.trial_cases H _ ho
    · exact ⟨hJ, h2, le_rfl⟩
    · obtain ⟨h1, h2, z, cut⟩ := h.eq_cut h0 hy hJ hask hξ ht ha e
      exact ⟨h1, h2, cut.trans_le inf_le_left⟩
  · trivial

omit hJ h2 in
/-- Proof of Lemma 22.15 (2), (3): `y_0 ∈ J` and `dim J ≥ 2` before every trial, as `rk Σ ≥ 2`. -/
theorem reach_keeps (r : Reach ⊤ (C.trial P ask μ c (pairOf P.Θ q χ G) G) (C.L.data.written ⊤) H) :
    y ∈ C.L.data.read H ∧ 2 ≤ finrank (EN k) (C.L.data.read H) :=
  r.inv (I := fun H => y ∈ C.L.data.read H ∧ 2 ≤ finrank (EN k) (C.L.data.read H))
    (by rw [LatData.read_written]; simpa using h.valid.two_le_card)
    fun _ _ now out => (h.trial_keeps h0 hy now.1 now.2 hask _ out).imp_right (·.1)

omit hJ h2 in
/-- Proof of Lemma 22.15 (2): a submodule that the trials return comes from the line of `y_0`. -/
theorem trials_under : Sure ⊤ (loop (C.trial P ask μ c (pairOf P.Θ q χ G) G) (C.L.data.written ⊤))
    (Sum.elim ⊤ fun S => S = C.under (.span (EN k) {y})) := by
  rintro (c' | S) ⟨H, reach, ho⟩
  · trivial
  have hJ := (h.reach_keeps h0 hy hask reach).1
  obtain ⟨⟨⟩⟩ | ⟨ξ, hξ, ht, F | S', ha, out⟩ := h.trial_cases H _ ho
  · cases ((plain_form ha).out ..).1 out
  have e := ((plain_line ha).out ..).1 out
  have hm : y ∈ (pairOf P.Θ q χ G).cut (C.L.data.read H) ξ (slope S') := ⟨hJ, (h.mem_line h0 hy hask hξ ht ha).2⟩
  unfold lineResult at e
  split_ifs at e with _ hl
  exact (Sum.inr.inj (Sum.inr.inj e)).trans (congrArg C.under (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 hm) (hl.finrank_eq.trans (finrank_span_singleton h0).symm).le).symm)

/-- Proof of Lemma 22.15 (3): with probability at least `1/16` a trial returns an output or decreases `dim J`. -/
theorem trial_prob_line : (C.trial P ask μ c (pairOf P.Θ q χ G) G H).prob (gaussTwo P.a₀)
    (fun o => ∃ H', o = .inl H' ∧ ¬finrank (EN k) (C.L.data.read H') < finrank (EN k) (C.L.data.read H)) ≤ 15 / 16 := by
  obtain ⟨e, he, hχ, hlt⟩ := (pairOf P.Θ q χ G).exists_finrank_cut_lt h2
  refine (h.trial_prob_le (h.pair.determined_dot_eq_zero hχ) (h.pair.pr_dot_eq_zero he) ?_).trans ?_
  · rintro ξ hξ hA ht a ha _ out ⟨H', rfl, hn⟩
    obtain ⟨-, -, z, cut⟩ := h.eq_cut h0 hy hJ hask hξ ht ha out
    exact hn (cut ▸ hlt ξ z hA)
  · have rest_eq : (1 - 3 / 4 - 1 / 2 ^ 4 - 1 / 8 : ℝ) = 1 / 16 := by norm_num
    rw [← ENNReal.ofReal_ofNat 15, ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)

omit hJ h2 in
/-- Proof of Proposition 22.11: if a line has positive degree with respect to `H'`, the expected number of trials is at
most `16 rk Σ`, as `J` is never replaced by `Σ_E` and `dim J ≤ rk Σ`. -/
private theorem trials_le_of_line :
    rounds (gaussTwo P.a₀) (C.trial P ask μ c (pairOf P.Θ q χ G) G) (C.L.data.written ⊤) ≤ 16 * Fintype.card ι := by
  have two_le := h.valid.two_le_card
  refine (rounds_le (fun H => y ∈ C.L.data.read H ∧ 2 ≤ finrank (EN k) (C.L.data.read H))
    (fun H => 16 * finrank (EN k) (C.L.data.read H)) (by rw [LatData.read_written]; simpa) (fun H H' hJ o => ?_)
    fun H hJ => ?_).trans_eq (by rw [LatData.read_written]; simp)
  · exact ((h.trial_keeps h0 hy hJ.1 hJ.2 hask).of_top _ o).imp_right (·.1)
  obtain ⟨n, hn⟩ : ∃ n, finrank (EN k) (C.L.data.read H) = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  grw [wp_le_prob (x := 16) (y := 16 * n)
    (P := fun o => ∃ H', o = Sum.inl H' ∧ ¬finrank (EN k) (C.L.data.read H') < finrank (EN k) (C.L.data.read H)),
    show Alg.pr _ _ _ ≤ _ from h.trial_prob_line h0 hy hJ.1 hJ.2 hask,
    ENNReal.div_mul_cancel (by norm_num) (by norm_num), hn]
  · norm_cast; omega
  · rintro _ o ⟨H', rfl, -⟩
    have not_larger := Submodule.finrank_mono ((h.trial_keeps h0 hy hJ.1 hJ.2 hask).of_top _ o).2.2
    simp only [Sum.elim_inl]
    norm_cast
    omega
  · rintro (H' | _) _ ho
    · have smaller := not_not.1 (not_and.1 (not_exists.1 ho H') rfl)
      simp only [Sum.elim_inl]
      norm_cast
      omega
    · exact zero_le

omit h0 hy hJ h2 in
/-- Proof of Proposition 22.11: otherwise it is at most `2`. -/
private theorem trials_le_two (hn : ∀ Y : C.L.Saturated, moduleRank Y.1 = 1 → h.H'.degree Y.1 ≤ 0) :
    rounds (gaussTwo P.a₀) (C.trial P ask μ c (pairOf P.Θ q χ G) G) (C.L.data.written ⊤) ≤ 2 := by
  refine rounds_le ⊤ (fun _ => 2) trivial (fun _ _ _ _ => trivial) fun H _ => ?_
  grw [wp_le_prob (x := 2) (y := 0) (P := fun o => ¬∃ c', o = .inr (.inl c')),
    show Alg.pr _ _ _ ≤ _ from h.trial_prob_form hask hn H,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, add_zero, one_add_one_eq_two]
  · rintro (_ | _) _ _ <;> simp
  · rintro _ _ ho
    obtain ⟨_, rfl⟩ := not_not.1 ho
    rfl

omit h0 hy hJ h2 in
/-- Proof of Proposition 22.11: the expected number of trials is at most `16 rk Σ`. -/
theorem trials_le : rounds (gaussTwo P.a₀) (C.trial P ask μ c (pairOf P.Θ q χ G) G) (C.L.data.written ⊤) ≤
    16 * Fintype.card ι := by
  by_cases hn : ∀ Y : C.L.Saturated, moduleRank Y.1 = 1 → h.H'.degree Y.1 ≤ 0
  · have two_le := h.valid.two_le_card
    exact (h.trials_le_two hask hn).trans (by norm_cast; omega)
  · obtain ⟨Y, line, pos⟩ : ∃ Y : C.L.Saturated, moduleRank Y.1 = 1 ∧ 0 < h.H'.degree Y.1 := by simpa using hn
    obtain ⟨y, h0, span_eq⟩ := exists_eq_span_singleton line
    have line_eq : C.L.line y = Y := (congrArg C.L.saturatedCut span_eq.symm).trans Y.saturatedCut_span
    exact h.trials_le_of_line h0 (line_eq ▸ pos) hask

end After

omit [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] in
/-- Proof of Theorem 22.4: in an improvement step `e^Ω = Θ⁻²² s ≥ e^{Ω_sum}` (printed with `>`). -/
private theorem le_expOmega {x : ℚ} (hlt : P.Θ ^ 22 * x < c.s) : x ≤ expOmega P.Θ c :=
  (le_div_iff₀' (pow_pos (one_pos.trans_le P.one_le) 22)).2 hlt.le

variable [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]

section

variable {cs : ∀ α, MForm (EN k) (κ α)} (h : C.Valid) (hΘ : C.Large P.a₀ P.Θ) (hx : C.StepIn P.Θ c cs)
include h hΘ hx

variable [Enumeration ι'] [Enc ι']

omit [Under k ι υ] in
/-- After part 1 of Construction 22.10 the lemmas on trials apply. -/
theorem StepIn.after :
    Sure ⊤ (C.quadric P.Θ (lamRoot P.Θ c) c cs) fun o => C.After P (lamRoot P.Θ c) c o.1 o.2.1 o.2.2 :=
  (hx.quadric_sure h hΘ).mono fun _ ho => ⟨h, hΘ, (hx.numbers h hΘ).root, ho⟩

variable [C.Lined]

/-- Proof of Proposition 22.11: the outputs, for every sampling oracle and every rank-two oracle. -/
theorem StepIn.descentStep_sure (hask : P.Approximates ask) : Sure ⊤ (C.descentStep P ask cs c) (C.StepOut P c) :=
  .step_bind <| (hx.after h hΘ).inl.bind fun _ ho => .step_bind <| .step_bind <| .step_bind <|
    (Test.plain_instText ..).sure_bind <| .step_bind <| .step_bind <|
      .loop ⊤ trivial fun H _ => ho.trial_sure hask hx.pow H

theorem StepIn.descentStep_asks {ok} (hok : ∀ t, (∀ j, |coord t j| ≤ 1 / 2) → ok (ask t)) (hD : C.DimLe D) :
    Asks ⊤ (C.descentStep P ask cs c) (Sum.elim (OnInstance D) ok) :=
  .step_bind <| .bind (.inl (hx.quadric_asks h hΘ hD)) fun o ho => .step_bind <| .step_bind <| .step_bind <|
    (Test.plain_instText ..).asks_bind <| .step_bind <| .step_bind <|
    .loop ⊤ trivial (fun _ _ _ _ => trivial) fun H _ => (hx.after h hΘ o (out_inl.1 ho)).trial_asks hok hD.1 H

theorem StepIn.descentStep_wp (hask : P.Approximates ask) (hp : ∀ q, p q ≤ x) :
    (C.descentStep P ask cs c).wp ((gaussTwo P.a₀).fn p) τ 0 ≤
      (5 + 3 * numRounds P.Θ (Fintype.card ι) + 3 * Fintype.card 𝒜 + 32 * Fintype.card ι) * (τ + x) := by
  rw [descentStep, bind_eq, wp_bind, wp_step, bind_eq, wp_bind]
  refine (wp_le_add (c := 32 * Fintype.card ι * (τ + x)) (g := 0) (Laws.good_top _ p) fun o ho => ?_).trans ?_
  · simp only [bind_eq, wp_bind, wp_step, (Test.plain_instText ..).wp]
    change (loop (C.trial P ask _ c _ o.2.2) _).wp _ _ _ ≤ _
    grw [wp_loop_wald ⊤ trivial (fun _ _ _ _ => trivial) fun H _ => After.trial_wp hp _ H,
      (hx.after h hΘ o (out_inl.1 ho)).trials_le hask, show τ + 2 * x ≤ 2 * (τ + x) by
        rw [mul_add, two_mul τ]; gcongr; exact le_self_add]
    exact le_of_eq (by simp; ring)
  · grw [wp_inl_gaussTwo, hx.quadric_wp h hΘ fun _ => hp _]
    exact le_of_eq (by ring)

end

/-! ## Iteration of the improvement step -/

variable {cs : ∀ α, MForm (EN k) (κ α)} {x : ℚ} (h : C.Valid) (hΘ : C.Large P.a₀ P.Θ) (hc : C.L.IsMajorized c)
  (hx : C.Pieces cs x) (h0 : 0 < x)

variable [Enumeration ι'] [Enc ι']

omit [Fintype υ] [Pow2Rule.Sound] in
private theorem out_round {ans o} : (C.descentRound P cs x c).Out ans o ↔ if P.Θ ^ 22 * x < c.s then
    ∃ r, (C.descentStep P P.query cs c).Out ans r ∧ o = r.map id .inr else o = .inr (.inl c) := by
  simp only [descentRound, bind_eq, out_bind, out_step, exists_eq_left, decide_eq_true_eq, out_ite]
  split_ifs
  · exact exists_congr (by rintro (_ | _) <;> rfl)
  · rfl

omit [∀ α, Enumeration (κ α)] [∀ α, Enc (κ α)] [Enumeration 𝒜] [Enc 𝒜] [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound]
  [Enumeration ι'] [Enc ι'] [Under k ι υ] in
include h hx in
private theorem stepIn (hn : Normalized C.L c) (hlt : P.Θ ^ 22 * x < c.s) : C.StepIn P.Θ c cs :=
  have := h.nonempty
  ⟨⟨hx.maj, hx.sum_le.trans (mod_cast le_expOmega hlt)⟩, hn.isMajorized, hn.pow⟩

variable [C.Lined]

include h hΘ hx in
/-- A round that does not end the loop divides the bound by `Θ²`. -/
private theorem round_inl {c' : MForm (EN k) ι} (hn : Normalized C.L c)
    (o : (C.descentRound P cs x c).Out ⊤ (.inl c')) :
    P.Θ ^ 22 * x < c.s ∧ Normalized C.L c' ∧ c'.s = c.s / P.Θ ^ 2 := by
  rw [out_round] at o
  split_ifs at o with hlt
  obtain ⟨c'' | W, o, ⟨⟩⟩ := o
  exact ⟨hlt, ((stepIn h hx hn hlt).descentStep_sure h hΘ P.approximates_query _ o).2⟩

include h hΘ hx h0 in
/-- Before an improvement step the logarithm of the bound is greater than `Ω_sum + c_Q ≥ Ω_sum + 3`; a step that returns
a majorized form decreases it by `2 log Θ ≥ 1`. -/
private theorem round_log {c' : MForm (EN k) ι} (hn : Normalized C.L c)
    (o : (C.descentRound P cs x c).Out ⊤ (.inl c')) :
    Real.log x + 3 < c.logBound ∧ c'.logBound + 1 ≤ c.logBound := by
  obtain ⟨hlt, -, e⟩ := round_inl h hΘ hx hn o
  have three_le : 3 ≤ 22 * Real.log P.Θ := by logs [hΘ.two_pow_le]
  have one_le : 1 ≤ 2 * Real.log P.Θ := by logs [hΘ.two_pow_le]
  have large : Real.log x + 22 * Real.log P.Θ < c.logBound := by logs [hΘ.pos, MForm.logBound]
  have step : c'.logBound = c.logBound - 2 * Real.log P.Θ := by logs [hΘ.pos, hn.pow.pos, MForm.logBound]
  exact ⟨by linarith, by linarith⟩

include h hΘ hc hx h0

omit h0 in
/-- The states of the loop: majorized forms as in Definition 17.5 whose bound is at most 8 times that of `c`; they are
inputs of an improvement step while the loop goes on. -/
theorem descent_reach {c' : MForm (EN k) ι} (r : Reach ⊤ (C.descentRound P cs x) (c.normalization C.L.T) c') :
    Normalized C.L c' ∧ c'.s ≤ 8 * c.s ∧ (P.Θ ^ 22 * x < c'.s → C.StepIn P.Θ c' cs) := by
  obtain ⟨hn, hs⟩ : Normalized C.L c' ∧ c'.s ≤ 8 * c.s := by
    refine r.inv (I := fun c' => Normalized C.L c' ∧ c'.s ≤ 8 * c.s)
      ⟨(.normalization hc), hc.normalization_lt.le⟩ fun s s' hs o => ?_
    obtain ⟨-, hn, e⟩ := round_inl h hΘ hx hs.1 o
    exact ⟨hn, e.trans_le ((div_le_self (mod_cast hs.1.pow.pos.le) (one_le_pow₀ P.one_le)).trans hs.2)⟩
  exact ⟨hn, hs, stepIn h hx hn⟩

/-- Proof of Theorem 22.4: (Improvement) of Proposition 17.9, for every sampling oracle and every rank-two oracle.
Trusted form of this and the next two theorems: `Descent.Scene.Descends`. -/
theorem descent_sure : Sure ⊤ (C.descent P cs x c) (C.DescentOut P x) := by
  refine (c.plain_normalizationText _).sure_bind ?_
  rintro o ⟨c', r, ho⟩
  obtain ⟨hn, -, hs⟩ := descent_reach h hΘ hc hx r
  rw [out_round] at ho
  split_ifs at ho with hlt
  · obtain ⟨c'' | W, o, ⟨⟩⟩ := ho
    exact ((hs hlt).descentStep_sure h hΘ P.approximates_query _ o).imp_right
      (Real.log_le_log (mod_cast h0) (mod_cast le_expOmega hlt)).trans
  · cases ho
    have := h.nonempty
    have bound_le : c'.s ≤ P.Θ ^ 22 * x := not_lt.1 hlt
    exact ⟨hn.isMajorized, hn, by logs [hn.pow.pos, hΘ.pos, MForm.logBound]⟩

omit h0 in
/-- Proof of Theorem 22.4: the calls. -/
theorem descent_asks (hD : C.DimLe D) : Asks ⊤ (C.descent P cs x c) (P.Calls k D) := by
  refine (c.plain_normalizationText _).asks_bind fun q ⟨c', r, asked⟩ => ?_
  suffices round : Asks ⊤ (C.descentRound P cs x c') (P.Calls k D) from round q asked
  refine .step_bind (.ite (fun hlt => .bind ?_ ?_) fun _ => .pure)
  · exact ((descent_reach h hΘ hc hx r).2.2 (of_decide_eq_true hlt)).descentStep_asks h hΘ P.isQuery_query hD
  · rintro (_ | _) _ <;> exact .pure

/-- Proof of Theorem 22.4: `n` rounds that do not end the loop, and one more, in every execution. -/
theorem descent_steps {s : ℕ → MForm (EN k) ι} {n : ℕ} (hs : s 0 = c.normalization C.L.T)
    (ho : ∀ i < n, (C.descentRound P cs x (s i)).Out ⊤ (.inl (s (i + 1)))) :
    (n + 1 : ℝ) ≤ 2 + max 0 (c.logBound - Real.log x) := by
  have := h.nonempty
  have decrease (i) (hi : i ≤ n) : Normalized C.L (s i) ∧ (s i).logBound + i ≤ c.logBound + 3 := by
    induction i with
    | zero => exact hs ▸ ⟨.normalization hc, by simpa using hc.normalization.2⟩
    | succ i ih =>
      obtain ⟨normal, le⟩ := ih (by omega)
      exact ⟨(round_inl h hΘ hx normal (ho i hi)).2.1,
        by push_cast; linarith [(round_log h hΘ hx h0 normal (ho i hi)).2]⟩
  rcases n with _ | n
  · linarith [le_max_left 0 (c.logBound - Real.log x), Nat.cast_zero (R := ℝ)]
  · obtain ⟨normal, le⟩ := decrease n n.le_succ
    have before_last : n < c.logBound - Real.log x := by
      linarith [(round_log h hΘ hx h0 normal (ho n n.lt_succ_self)).1]
    push_cast
    linarith [le_max_right 0 (c.logBound - Real.log x)]

/-- Proof of D.4, Step 4: at most `2 + max{0, Ω_in - Ω_sum}` rounds in expectation, for all oracles, by Theorem 22.4. -/
theorem descent_rounds (L : Laws (Two (EN k))) :
    rounds L (C.descentRound P cs x) (c.normalization C.L.T) ≤
      ENNReal.ofReal (2 + max 0 (c.logBound - Real.log x)) :=
  rounds_le_of_chains fun n s hs ho => by
    rw [← Nat.cast_succ, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (mod_cast descent_steps h hΘ hc hx h0 hs ho)

/-- Proof of D.4, Step 4: the expected cost of the improvement procedure, by the inequality (Wald). -/
theorem descent_wp {p : (Two (EN k)).Query → ℝ≥0∞} {τ y : ℝ≥0∞} (hp : ∀ q, p q ≤ y) :
    (C.descent P cs x c).wp ((gaussTwo P.a₀).fn p) τ 0 ≤ ENNReal.ofReal (2 + max 0 (c.logBound - Real.log x)) *
      ((6 + 3 * numRounds P.Θ (Fintype.card ι) + 3 * Fintype.card 𝒜 + 32 * Fintype.card ι) * (τ + y)) := by
  refine (wp_loop_wald (T := (5 + 3 * numRounds P.Θ (Fintype.card ι) + 3 * Fintype.card 𝒜 + 32 * Fintype.card ι) *
    (τ + y)) (Reach ⊤ (C.descentRound P cs x) (c.normalization C.L.T)) .refl
    (fun _ _ r o => r.tail (o.mono fun _ _ _ => trivial)) fun s r => ?_).trans ?_
  · simp only [descentRound, bind_eq, wp_bind, wp_step, wp_ite, decide_eq_true_eq]
    split_ifs with hlt
    · refine le_trans (wp_mono (Laws.good_top _ p) ?_)
        (((descent_reach h hΘ hc hx r).2.2 hlt).descentStep_wp h hΘ P.approximates_query hp)
      rintro (_ | _) _ <;> exact le_rfl
    · exact zero_le
  · rw [mul_comm]
    exact mul_le_mul' (descent_rounds h hΘ hc hx h0 _)
      ((add_le_add_left (le_self_add (b := y)) _).trans_eq (by ring))

end Calculus

end QL.Descent
