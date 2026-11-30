/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.Conjugation
public import PaperDetails.P01.Letters
public import PaperDetails.Common.Saturated
public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Calls
public import PaperDetails.Common.Implementations
public import PaperDetails.Common.Closeness
public import QLStatement.Base.Model.Lawful
public import PaperDetails.P02
import QL.Host.Device.Formats
import QL.P02.Coins.Text
import QL.P02.Inner.Trials
import QL.P02.Trial.Perturb
import QL.Papers.P02Cut
public import QL.Close.Letters.Exist

/-! # Paper 2, Sections 4, 6 and 8: the statements of `PaperDetails/P02` on algorithms over a subroutine -/

public section

namespace QL.P02

open Common Crypto Real Matrix End

attribute [local instance] Ties.upward

section
variable {I α γ : Type} {O : I → Type} [Enc I] [∀ y, Enc (O y)] [Enc α] [Enc γ] {P : BitwiseOracleProgram} {x : α}
  {L L' : OracleClass I O}

private theorem bitSize_le {a : α} {c : ℕ} (h : leafCount a ≤ c) : bitSize a ≤ 2 * c :=
  (length_bitsOf_le a).trans (Nat.mul_le_mul_left 2 h)

/-- Fewer oracles. -/
private theorem finds_of_subset {p good} (h : P.Finds (γ := γ) x L' p good) (le : ∀ q, L q ⊆ L' q)
    (total : L.Total) : P.Finds x L p good := ⟨total, fun K speaks => h.2 K (speaks.mono le)⟩

/-- The program asks as its text does, if the oracles of `L` answer the queries of the text within `ans`. -/
private theorem runsOver {v t ok} {ans : AllowedAnswers (askSig I O)} {calls : ℕ} (h : P.Converses (γ := γ) v x L' t)
    (le : ∀ q, L q ⊆ L' q) (lawful : ∀ q, t.Asked ans q → ∀ μ ∈ L q, ∀ o ∈ μ.support, ans q o) (asks : t.Asks ans ok)
    (few : t.wp ((Laws.on ans).fn 1) 0 0 ≤ calls) : P.RunsOver v x L ok calls := by
  refine ⟨h.classical, fun u T 𝒪 r run kept => ⟨fun time => h.halts u T time 𝒪 r run (kept.mono le), fun ends => ?_⟩⟩
  have possible q (asked : t.Asked ans q) o : Letter.possible L (.inr q) o → ans q o :=
    fun ⟨μ, mem, occurs⟩ => lawful q asked μ mem o occurs
  refine h.executes.asked le (.inr fun q asked => asks q ((Alg.mono_of_asked possible).2 q asked))
    ((Alg.wp_inr ..).trans_le (.trans ?_ few)) run ends kept
  exact Alg.wp_mono_fn (Alg.good_on ..) le_rfl fun q asked f =>
    Laws.fn_mono (L := .on fun q => Letter.possible L (.inr q)) (L' := .on ans) (p := 1) (p' := 1) (f := f)
      (fun μ hμ o occurs => possible q asked o (hμ o occurs)) le_rfl

end

section
variable {n : ℕ} {ε γ : ℝ} {b P κ K s : ℚ} {B : List (RatVector n)}

private theorem isAdmissiblePair_iff : IsAdmissiblePair B s ↔ Admissible B s := by
  refine ⟨fun ⟨ne, indep, red, last⟩ => ⟨ne, indep, red, last _ ?_⟩, fun h => ⟨h.ne, h.indep, h.red, fun i e => ?_⟩⟩
  · exact Nat.sub_add_cancel (List.length_pos_iff.2 ne)
  · have last : i = ⟨B.length - 1, Nat.sub_one_lt (List.length_pos_iff.2 h.ne).ne'⟩ := Fin.ext (by simp; omega)
    exact last ▸ h.last

/-- The oracles whose answers to admissible pairs are `right`. -/
private abbrev answering (right : List (QVec n) × ℚ → List (QVec n) ⊕ QVec n → Prop) :
    OracleClass (List (QVec n) × ℚ) fun _ => List (QVec n) ⊕ QVec n :=
  Search.spec ⟨fun q => IsAdmissiblePair q.1 q.2, right⟩ 1

/-- A program that executes a text on admissible pairs returns what the text does for `right` answers. -/
private theorem of_right {α β : Type} [Enc α] [Enc β] {Q : BitwiseOracleProgram} {x : α} {v right ans good}
    {t : Alg (subSig n) β} (h : Q.Converses v x (fun _ => .univ) t) (asks : t.Asks ⊤ fun q => Admissible q.1 q.2)
    (le : ∀ q a, right q a → ans q (some a)) (sure : t.Sure ans good) : Q.Returns x (answering right) good := by
  have possible q (asked : t.Asked ans q) o : Letter.possible (answering right) (.inr q) o → ans q o :=
    fun ⟨_, hμ, occurs⟩ =>
      have ⟨a, e, solves⟩ :=
        PMF.mem_of_one_le_pr (hμ (isAdmissiblePair_iff.2 (asks q (asked.mono fun _ _ _ => trivial)))) occurs
      e ▸ le q a solves
  exact Letter.returns h (fun _ => Set.subset_univ _) (.inr fun y now => sure y ((Alg.mono_of_asked possible).1 y now))

private theorem correctAns_of_solution (q a) (h : (CorrectAnswer n ε γ).IsSolution q a) :
    correctAns ε γ q (some a) := by
  cases a <;> exact h

private theorem isFullList_eq (L) : IsFullList (n := n) L = fun v => IsFull L (fam v) := rfl

private theorem approximates_eq (L) : ApproximatesSmoothing (n := n) ε γ L = fun v => ApproxSmooth ε L γ (fam v) :=
  funext fun _ => propext ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toIsFull, h.span_le⟩⟩

private theorem isTrialPair_iff : IsTrialPair b B s ↔ TrialPair b B s := by
  unfold IsTrialPair
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.ne, h.indep, h.le⟩⟩

private theorem isTrial_of_law {differences : Prop} {μ : PMF (QOut n)} (h : IsTrialLaw ε b P κ K differences B s μ) :
    IsTrial ε b P κ K B s (realLaw μ) ∧ (differences → Spread ε P κ B s (realLaw μ)) := by
  obtain ⟨form, blind, avoids, spread⟩ := h
  have entries (i j) : ∀ᵐ o ∂realLaw μ, |o.1 i j| ≤ (K : ℝ) := ae_realLaw_of_support fun o ho =>
    show |((o.1 i j : ℚ) : ℝ)| ≤ K from mod_cast (form o ho).2.1 i j
  have mean : meanMat (realLaw μ) (·.1) = .of fun i j => μ.expectation fun o => o.1 i j := by
    ext i j
    have integrable : MeasureTheory.Integrable (fun o : TrialOut n => o.1 i j) (realLaw μ) :=
      .of_bound (measurable_outEntry i j).aestronglyMeasurable K (entries i j)
    rw [realLaw_eq] at integrable ⊢
    refine (PMF.integral_mix _ _ integrable).trans (congrArg μ.expectation (funext fun o => ?_))
    exact MeasureTheory.integral_dirac' _ _ (measurable_outEntry i j).stronglyMeasurable
  have outside (X) : (realLaw μ).real (Outside X) = μ.prob {o | ∃ u ∈ o.2, toSpace u ∉ X} := by
    rw [realLaw, PMF.real_toMeasure _ (measurableSet_outside X), PMF.pr_map]
    rfl
  refine ⟨⟨inferInstance, ae_realLaw_of_support fun o ho j => ?_, ae_realLaw_of_support fun o ho => (form o ho).2.2,
    mean ▸ blind, fun S hS => mean ▸ outside _ ▸ avoids S hS,
    by simpa only [MeasureTheory.ae_all_iff] using entries⟩,
    fun holds v hv ne short X sub free => mean ▸ outside _ ▸ spread holds v hv ne short X sub free⟩
  exact (Submodule.span_span_of_tower ℤ ℝ (Set.range (fam B))).le ((form o ho).1 j)

private theorem findsFromTrials {α β : Type} [Enc α] [Enc β] {Q : BitwiseOracleProgram} {v c c' calls : ℕ} {x : α}
    {differences : Prop} {t : Alg (trialSig n) β} {trial good}
    (over : OverTrials Q v x t b (Cryptography.polyIn c' x) calls trial good)
    (law : ∀ B s μ, IsTrial ε b P κ K B s μ ∧ (differences → Spread ε P κ B s μ) → trial B s μ)
    (asks : t.Asks (trialAns b) fun q => TrialPair b q.1 q.2 ∧ leafCount q ≤ Cryptography.polyIn c x)
    (few : t.wp ((Laws.on (trialAns b)).fn 1) 0 0 ≤ (v ^ c : ℕ)) :
    FindsFromTrials Q c n ε b P κ K differences v x good := by
  simp only [FindsFromTrials, isTrialPair_iff]
  refine ⟨fun T trials => finds_of_subset (over.finds T fun B s pair => law _ _ _ (isTrial_of_law (trials B s pair)))
    (fun _ _ e _ => e) ⟨fun _ => ⟨_, rfl⟩⟩, finds_of_subset over.any (fun _ _ hμ pair => hμ pair.1)
    (Search.Total.spec fun _ _ => ⟨(0, none), nofun⟩), ?_⟩
  let ans : AllowedAnswers (askSig (List (QVec n) × ℚ) fun _ => QOut n) := fun q o => trialAns b q (o.getD (0, none))
  have sure q : (askTrial q).Sure ans (trialAns b q) := by
    rintro _ ⟨o, form, rfl⟩
    exact form
  have queries : (askTrials t).Asks ans fun q => TrialPair b q.1 q.2 ∧ leafCount q ≤ Cryptography.polyIn c x :=
    .subst_asked (fun q _ => sure q) fun q o => .bind (.ask (asks q o)) fun _ _ => .pure
  refine runsOver over.text (fun _ _ hμ pair => hμ pair.1) (fun q asked μ hμ o occurs => ?_)
    (fun q asked => (queries q asked).imp_right bitSize_le)
    ((Alg.wp_subst_le_on (Alg.good_on ..) (fun q _ => sure q) (T := 1) (fun q _ => Alg.wp_ask_le ..) 0).trans few)
  obtain ⟨y, rfl, form⟩ := PMF.mem_of_one_le_pr (hμ (queries q asked).1) occurs
  exact form

end

open DilateReduce in
theorem theorem_4_5 : Theorem_4_5 := by
  obtain ⟨s, _, c, h⟩ := exists_dilateReduce
  obtain ⟨c₀, sizes⟩ := exists_sizes
  replace sizes := sizes (c + c₀) le_add_self
  refine ⟨asker s, c + c₀, fun n B d hn hB hd => ?_⟩
  obtain ⟨short, executes, finds⟩ := ((h n B hn hB).1 d hd).calls
  have asks := (cut_spec hn (ε := 2⁻¹) (by norm_num) (by norm_num) hB hd).asks
  intro x L N correct any
  have right {ε γ} {call : Call n} : correct ε γ call → correctAns ε γ call.1 call.2 :=
    fun ⟨a, e, solves⟩ => e ▸ correctAns_of_solution _ a solves
  refine ⟨fun calls A M ⟨p, ne, last⟩ => ⟨isAdmissiblePair_iff.2 ((p.inv hn hB hd).admissible ne last),
      bitSize_le ((sizes n B d hn hB hd _ _ _ _ p).2 rfl)⟩, fun calls r A M p => ?_, fun calls o ends => ⟨?_,
      fun ε hε γ all => ends.good hn hB hd hε.1 hε.2 fun call mem => right (all call mem)⟩,
    runsOver executes (fun _ => subset_rfl) (fun _ _ _ _ _ _ => trivial) (fun q asked => ?_) wp_cutWith, finds,
    Letter.returns_calls executes (fun _ => subset_rfl) fun _ _ => returns_of_logged hn hB hd⟩
  · have inv := p.inv hn hB hd
    exact ⟨inv.count, inv.isSat_map_inv, (isUnit_iff_isUnit_det A).2 inv.isUnit, inv.norm_inv_le,
      bitSize_le (sizes n B d hn hB hd _ _ _ _ p).1, fun ε hε all =>
        (p.keep hn hB hd hε.1 hε.2 fun call mem => (all call mem).imp fun _ => right).imp_left inv.le_map_inv⟩
  · obtain p | ⟨p, -⟩ | ⟨⟨p, -⟩, -⟩ := ends
    exacts [(p.inv hn hB hd).count.trans (Nat.le_succ _), Nat.succ_le_succ (p.inv hn hB hd).count,
      Nat.succ_le_succ (p.inv hn hB hd).count]
  · exact ⟨isAdmissiblePair_iff.2 (asks q asked).1, (asks q asked).2,
      bitSize_le ((short q asked).trans (Nat.pow_le_pow_right (Nat.succ_pos _) le_self_add))⟩

theorem corollary_4_6 : Corollary_4_6 := by
  obtain ⟨_, s, c, h⟩ := exists_dilateReduce
  refine ⟨asker s, c, fun n B hn hB ne => ?_⟩
  have scales := (h n B hn hB).2 ne
  have spec := (variant_dil hn).scales_spec (ε := 2⁻¹) (by norm_num) (by norm_num) hB trivial
  have over := runsOver scales.calls.2.1 (fun _ => subset_rfl) (ans := ⊤) (fun _ _ _ _ _ _ => trivial)
    (fun q asked => And.intro (isAdmissiblePair_iff.2 (spec.asks q asked).1) (bitSize_le (scales.calls.1 q asked)))
    spec.calls
  refine ⟨over, isFullList_eq _ ▸ scales.calls.2.2, fun ε hε γ₀ => ?_⟩
  have right := of_right scales.calls.2.1 (fun q asked => (spec.asks q asked).1) correctAns_of_solution
    (scales.runs.right ε hε γ₀)
  rw [← approximates_eq] at right
  exact ⟨right, fun e he => mod_cast Letter.findsIfSolved he scales.calls.2.1 over scales.calls.2.2 right⟩

theorem theorem_6_6 : Theorem_6_6 := by
  obtain ⟨s, _, h⟩ := exists_filtrationFromTrials
  obtain ⟨c, asked⟩ := exists_asked_fromTrials
  refine ⟨asker s, c, fun n ε b P κ K η B ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, le_η, η_le⟩ hB full => ?_⟩
  have hp : TrialParams n ε b P κ K := ⟨h₁, h₂, h₃, h₄, h₅, h₆, mod_cast h₇, mod_cast h₈, mod_cast h₉⟩
  obtain ⟨asks, few⟩ := asked n ε b P κ K η B hp le_η hB full
  exact approximates_eq _ ▸ findsFromTrials (h n ε b P κ K η B hp le_η η_le hB full) (fun _ _ _ => And.left) asks few

theorem theorem_8_3 : Theorem_8_3 := by
  obtain ⟨s, _, h⟩ := exists_closestFromTrials
  obtain ⟨c, asked⟩ := exists_asked_closest
  refine ⟨asker s, c, fun k ε b P κ K η B t ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, le_η, η_le⟩ hB full => ?_⟩
  have hp : TrialParams (k + 1) ε b P κ K := ⟨h₁, h₂, h₃, h₄, h₅, h₆, mod_cast h₇, mod_cast h₈, mod_cast h₉⟩
  obtain ⟨asks, few⟩ := asked k ε b P κ K η B t hp le_η hB full
  exact findsFromTrials (h k ε b P κ K η B t hp le_η η_le hB full) (fun _ _ _ => .imp_right fun h => h trivial) asks few

end QL.P02
