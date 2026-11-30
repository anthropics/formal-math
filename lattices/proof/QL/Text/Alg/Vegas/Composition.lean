/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Vegas.Marked
public import QL.Prob.Measure.Wald

/-! # Composition of Las Vegas algorithms: the expectations

The printed proof of P01 Lemma 23.3; (i), (ii), (iii) are the hypotheses of this lemma. -/

public section

open scoped ENNReal

open scoped unitInterval
open MeasureTheory Filter

namespace QL.Counting

open Alg

variable {S S' : Interface} {α ι : Type}

namespace Setup

/-! ## Expectations over the u_ij -/

variable [DecidableEq ι] {Γ : Setup S S' ι} {t : Alg (S ⊞ S') α}

/-- Second paragraph of the proof: taking expectations over (u_ij). -/
theorem lintegral_le_of_fixed {g : Choices ι → ℝ≥0∞} (hg : Measurable g) {c : Run (S ⊞ S') α → ℝ≥0∞} {T : ℝ≥0∞}
    (le : ∀ ω, g ω ≤ c (Γ.outer t (ω ∘ some) (ω none))) (h : ∀ u, ∑' x, t.run (Γ.fixed u) Γ.n [] 0 x * c x ≤ T) :
    ∫⁻ ω, g ω ∂seqs _ ≤ T := by
  rw [lintegral_seqs hg]
  refine (lintegral_mono fun u => ((lintegral_mono fun v => le _).trans (Γ.expectation_outer t u c).le).trans
    (h u)).trans_eq (by simp)

omit [DecidableEq ι] in
private theorem law_call (c q k) : CondLaw (seqs (Option (ι × ℕ))) (fun h => past (fun c ω => ω c) h.length) k
    (fun ω => Γ.call (ω c) q k) ((Γ.h q).run Γ.O Γ.n k 0) :=
  ((fresh_seqs c).realizes (past_le fun _ _ => by fun_prop) (past_mono _) Γ.O).exec ..

omit [DecidableEq ι] in
private theorem measurable_callSteps (c q k) : Measurable fun ω : Choices ι => (Γ.callSteps (ω c) q k : ℝ≥0∞) :=
  (law_call c q k).measurable (fun _ => past_le (fun _ _ => by fun_prop) _)
    (g := fun x _ => ((steps Γ.p x - cost Γ.p k : ℕ) : ℝ≥0∞)) fun _ => measurable_const

private theorem measurable_inside (k) : Measurable fun ω => (Γ.inside ω k : ℝ≥0∞) := by
  induction k with
  | nil => exact measurable_const (a := ((0 : ℕ) : ℝ≥0∞))
  | cons e k ih =>
    obtain ⟨_ | _ | q, _⟩ := e
    exacts [ih, ih, by simpa [inside] using ih.fun_add (measurable_callSteps _ q _)]

section
variable (asks : ∀ u x, t.run (Γ.fixed u) Γ.n [] 0 x ≠ 0 → ∀ q a, ⟨.inr q, a⟩ ∈ x.history → Γ.ok q)
include asks

/-- Second paragraph of the proof: (i) holds for 𝔄 when the calls are answered by the 𝔅_i. -/
theorem out_answer {P : α → Prop} (h : ∀ u x a, t.run (Γ.fixed u) Γ.n [] 0 x ≠ 0 → x.out = some a → P a) {r x a}
    (hx : (t.answer Γ.h).run Γ.O Γ.n Γ.H r x ≠ 0) (ha : x.out = some a) : P a := by
  obtain ⟨ω, rfl⟩ := Γ.exists_whole hx
  exact (behind asks r ω).2.elim (fun e => by cases ha.symm.trans e) fun e =>
    h _ _ a ((Γ.law_outer t _).supp _) (e.symm.trans ha)

/-- Second paragraph of the proof: the bound (ii) for the number of calls to 𝔅_i holds when the 𝔅_i answer. -/
theorem count_le {i} {J : ℝ≥0∞} (h : ∀ u, ∑' x, t.run (Γ.fixed u) Γ.n [] 0 x * calls Γ.kind i x.history ≤ J) (r) :
    ∫⁻ ω, Γ.count i (Γ.whole t r ω).history ∂seqs _ ≤ J :=
  lintegral_le_of_fixed ((Γ.law_whole t r).measurable Γ.known_le (g := fun x _ => (Γ.count i x.history : ℝ≥0∞))
    fun _ => measurable_const) (c := fun x => calls Γ.kind i x.history)
    (fun ω => Nat.cast_le.2 ((behind asks r ω).1.count i)) h

/-- Second paragraph of the proof: the bound (ii) for the steps outside the calls holds when the 𝔅_i answer. -/
theorem outside_le {T₀ : ℝ≥0∞} (h : ∀ u, ∑' x, t.run (Γ.fixed u) Γ.n [] 0 x * steps (Sum.elim Γ.p 1) x ≤ T₀) (r) :
    ∫⁻ ω, steps Γ.p (push Γ.plain (Γ.whole t r ω)) - Γ.inside ω (Γ.whole t r ω).history ∂seqs _ ≤
      cost Γ.p Γ.H + r + T₀ := by
  refine lintegral_le_of_fixed (Γ := Γ) (t := t) ((Γ.law_whole t r).measurable Γ.known_le
    (g := fun x ω => (steps Γ.p (push Γ.plain x) : ℝ≥0∞) - Γ.inside ω x.history)
    fun _ => measurable_const.sub (measurable_inside _)) (c := fun x => cost Γ.p Γ.H + r + steps (Sum.elim Γ.p 1) x)
    (fun ω => tsub_le_iff_right.2 (mod_cast (behind asks r ω).1.steps)) fun u => ?_
  simp only [mul_add _ _ (steps _ _ : ℝ≥0∞), ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  exact add_le_add_right (h u) _

end

/-! ## The steps within the calls -/

private theorem find_eq_some {i j k q k'} :
    Γ.find i j k = some (q, k') ↔ ⟨.call q, ()⟩ :: k' <:+ k ∧ Γ.kind q = i ∧ Γ.count i k' = j := by
  have mono {l k} : Γ.count i k ≤ Γ.count i (l ++ k) := by
    induction l with
    | nil => rfl
    | cons e l ih => obtain ⟨_ | _ | _, _⟩ := e; exacts [ih, ih, ih.trans (Nat.le_add_right ..)]
  induction k with
  | nil => simp [find]
  | cons e k ih =>
    obtain ⟨_ | _ | q', _⟩ := e <;> simp only [find, ih, List.suffix_cons_iff]
    · simp
    · simp
    split_ifs with h
    · refine ⟨by rintro ⟨⟩; exact ⟨.inl rfl, h⟩, ?_⟩
      rintro ⟨⟨⟨⟩⟩ | ⟨l, rfl⟩, h₁, h₂⟩
      · rfl
      · have := @mono l (⟨.call q, ()⟩ :: k')
        simp only [count, h₁, ite_true] at this
        omega
    · exact ih.trans ⟨fun e => ⟨.inr e.1, e.2⟩, by rintro ⟨⟨⟨⟩⟩ | e, e'⟩; exacts [(h e').elim, ⟨e, e'⟩]⟩

private theorem find_ne_none {i j k} : Γ.find i j k ≠ none ↔ j < Γ.count i k := by
  induction k with
  | nil => simp [find, count]
  | cons e k ih => obtain ⟨_ | _ | q', _⟩ := e <;> grind [find, count]

variable (Γ) in
/-- The number of steps that the `j`-th call to 𝔅_i takes, and 0 if this call is not made. -/
@[expose] noncomputable def taken (i : ι) (j : ℕ) (k : History (Marked S S')) (ω : Choices ι) : ℝ≥0∞ :=
  (Γ.find i j k).elim 0 fun c => Γ.callSteps (ω (some (i, j))) c.1 (Γ.plain c.2)

private theorem inside_eq [Fintype ι] (ω k) : (Γ.inside ω k : ℝ≥0∞) = ∑ i, ∑' j, Γ.taken i j k ω := by
  induction k with
  | nil => simp [inside, taken, find]
  | cons e k ih =>
    obtain ⟨_ | _ | q, _⟩ := e
    iterate 2 exact ih
    have e (i j) : Γ.taken i j (⟨.call q, ()⟩ :: k) ω = Γ.taken i j k ω + if j = Γ.count i k then if Γ.kind q = i then
        (Γ.callSteps (ω (some (i, j))) q (Γ.plain k) : ℝ≥0∞) else 0 else 0 := by
      by_cases h : Γ.kind q = i ∧ Γ.count i k = j
      · simp [taken, find, h, not_not.1 (mt (find_ne_none (i := i) (j := j) (k := k)).1 h.2.not_gt)]
      · simp [taken, find, h, ← ite_and, and_comm (a := Γ.count i k = j), eq_comm (a := j)]
    simp [inside, ih, e, ENNReal.tsum_add, Finset.sum_add_distrib]

private theorem measurable_taken (i j r) : Measurable fun ω => Γ.taken i j (Γ.whole t r ω).history ω :=
  (Γ.law_whole t r).measurable Γ.known_le (g := fun x => Γ.taken i j x.history) fun x => by
    unfold taken
    cases Γ.find i j x.history
    exacts [measurable_const, measurable_callSteps _ _ _]

/-- Last sentence of the proof: by (iii) the expected number of steps of a call to 𝔅_i, conditionally on its history,
is at most T_i; (Wald) bounds their sum. -/
theorem taken_le (asks : ∀ u x, t.run (Γ.fixed u) Γ.n [] 0 x ≠ 0 → ∀ q a, ⟨.inr q, a⟩ ∈ x.history → Γ.ok q) {i}
    {T : ℝ≥0∞} (hT : ∀ q, Γ.ok q → Γ.kind q = i → ∀ h, ∑' x, (Γ.h q).run Γ.O Γ.n h 0 x * steps Γ.p x ≤ cost Γ.p h + T)
    (r) :
    ∫⁻ ω, ∑' j, Γ.taken i j (Γ.whole t r ω).history ω ∂seqs _ ≤
      T * ∫⁻ ω, Γ.count i (Γ.whole t r ω).history ∂seqs _ := by
  have law := Γ.law_whole t r
  let Φ (j ω) := Γ.find i j (Γ.whole t r ω).history
  have mΦ (j) : Measurable[_, ⊤] (Φ j) :=
    @CondLaw.measurable _ _ _ _ _ _ _ _ _ _ law Γ.known_le ⊤ (fun x _ => Γ.find i j x.history) fun _ => measurable_const
  refine (wald (fun j => .comap (Φ j) ⊤) (fun j => (mΦ j).comap_le) (T := T)
    (A := fun j => {ω | Φ j ω ≠ none})
    (fun j => measurable_taken i j r) (fun j => ⟨{c | c ≠ none}, trivial, rfl⟩)
    (fun j ω h => by simp [taken, show Γ.find i j _ = none from not_not.1 h])
    fun j B => lintegral_le_of_fibers ?_ (fun c => mΦ j (t := {c}) trivial) ?_).trans_eq ?_
  · exact ((PMF.support_countable _).image fun x : Run _ α => Γ.find i j x.history).mono
      (by rintro _ ⟨ω, rfl⟩; exact ⟨_, law.supp ω, rfl⟩)
  · rintro (_ | ⟨q, k⟩) ⟨ω₀, e₀⟩ <;> refine (setLIntegral_congr_fun (mΦ j (t := {_}) trivial) fun ω (e : Φ j ω = _) =>
      congrArg (Option.elim · 0 fun c => (Γ.callSteps (ω (some (i, j))) c.1 (Γ.plain c.2) : ℝ≥0∞)) e).trans_le ?_
    · simp
    obtain ⟨s, hi, hj⟩ := find_eq_some.1 e₀
    have known : MeasurableSet[Γ.known (⟨.call q, ()⟩ :: k)] {ω | Φ j ω = some (q, k)} := by
      simpa [Φ, find_eq_some, hi, hj] using law.pass _ (⟨.call q, ()⟩ :: k) .univ List.nil_suffix
    refine ((law_call _ q (Γ.plain k)).lintegral (fun _ => past_le (fun _ _ => by fun_prop) _)
      (fun x => ((steps Γ.p x - cost Γ.p (Γ.plain k) : ℕ) : ℝ≥0∞)) known).trans_le ?_
    rw [mul_comm]
    refine mul_le_mul_left ((ENNReal.add_le_add_iff_left (ENNReal.natCast_ne_top _)).1
      (le_trans (le_of_eq ?_) (hT q ((behind asks r ω₀).1.ok q (s.subset (.head _))) hi (Γ.plain k)))) _
    rw [← one_mul (cost _ _ : ℝ≥0∞), ← ((Γ.h q).run Γ.O Γ.n (Γ.plain k) 0).tsum_coe, ← ENNReal.tsum_mul_right,
      ← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    by_cases hx : (Γ.h q).run Γ.O Γ.n (Γ.plain k) 0 x = 0
    · simp [hx]
    · rw [← mul_add, ← Nat.cast_add, Nat.add_sub_cancel' (n := steps _ x)
        ((cost_mono (suffix_of_run hx)).trans (Nat.le_add_right ..))]
  · congr 2
    funext ω
    rw [tsum_eq_sum (s := .range (Γ.count i (Γ.whole t r ω).history)) fun j hj =>
      Set.indicator_of_notMem (by simpa [Φ, find_ne_none] using hj) _,
      Finset.sum_congr rfl fun j hj => Set.indicator_of_mem (by simpa [Φ, find_ne_none] using hj) _]
    simp

end Setup

section Cut

variable [Fintype ι] [DecidableEq ι] {ans : AllowedAnswers S} {L : Laws S} {p : S.Query → ℕ} {t : Alg (S ⊞ S') α}
  {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {cor : AllowedAnswers S'} {ok : S'.Query → Prop} {P : α → Prop} {T₀ : ℝ≥0∞}
  {J T : ι → ℝ≥0∞}

omit [Fintype ι] in
/-- P01 Lemma 23.3, the outputs, if every query has a correct answer. -/
theorem out_cut (kind : S'.Query → ι) (hcor : ∀ q, ∃ a, cor q a)
    (h₁ : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ (Laws.on ans).add (.on cor) q) →
      ∀ n x a, t.run O n [] 0 x ≠ 0 → x.out = some a → P a)
    (h₃ : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ (Laws.on ans).add (.on cor) q) →
      ∀ n x, t.run O n [] 0 x ≠ 0 → ∀ q a, ⟨.inr q, a⟩ ∈ x.history → ok q)
    (out : ∀ q, ok q → ∀ O : S.Oracle, (∀ k q, O k q ∈ Laws.on ans q) →
      ∀ n k r x a, (h q).run O n k r x ≠ 0 → x.out = some a → cor q a)
    (O : S.Oracle) (hO : ∀ k q, O k q ∈ Laws.on ans q) (n H r x a) :
    (t.answer h).run O n H r x ≠ 0 → x.out = some a → P a := by
  choose spare hs using hcor
  let Γ : Setup S S' ι := ⟨kind, h, ok, spare, 0, O, n, H⟩
  have mem := Setup.fixed_mem (Γ := Γ) hO hs fun q o => out q o O hO
  exact Γ.out_answer (fun u => h₃ _ (mem u) n) fun u => h₁ _ (mem u) n

/-- P01 Lemma 23.3, the steps, if every query has a correct answer. -/
private theorem steps_cut (kind : S'.Query → ι) (hcor : ∀ q, ∃ a, cor q a)
    (h₂ : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ L.add (.on cor) q) → ∀ n,
      ∑' x, t.run O n [] 0 x * steps (Sum.elim p 1) x ≤ T₀ ∧ ∀ i, ∑' x, t.run O n [] 0 x * calls kind i x.history ≤ J i)
    (h₃ : ∀ O : (S ⊞ S').Oracle, (∀ k q, O k q ∈ L.add (.on cor) q) →
      ∀ n x, t.run O n [] 0 x ≠ 0 → ∀ q a, ⟨.inr q, a⟩ ∈ x.history → ok q)
    (O : S.Oracle) (hO : ∀ k q, O k q ∈ L q)
    (out : ∀ q, ok q → ∀ n k r x a, (h q).run O n k r x ≠ 0 → x.out = some a → cor q a)
    (hT : ∀ q, ok q → ∀ n k, ∑' x, (h q).run O n k 0 x * steps p x ≤ cost p k + T (kind q)) (n H r) :
    ∑' x, (t.answer h).run O n H r x * steps p x ≤ cost p H + r + (T₀ + ∑ i, J i * T i) := by
  choose spare hs using hcor
  let Γ : Setup S S' ι := ⟨kind, h, ok, spare, p, O, n, H⟩
  have mem := Setup.fixed_mem (Γ := Γ) hO hs out
  have asks u := h₃ _ (mem u) n
  have m (i j) := Γ.measurable_taken (t := t) i j r
  rw [Γ.expectation_answer t r (steps p ·), ← add_assoc]
  refine (lintegral_mono fun ω => le_tsub_add (a := (Γ.inside ω (Γ.whole t r ω).history : ℝ≥0∞))).trans ?_
  simp only [Setup.inside_eq]
  rw [lintegral_add_right _ (by fun_prop), lintegral_finsetSum _ (by fun_prop)]
  simp only [← Setup.inside_eq]
  refine add_le_add (Γ.outside_le asks (fun u => (h₂ _ (mem u) n).1) r)
    (Finset.sum_le_sum fun i _ =>
      (Γ.taken_le (T := T i) asks (fun q o (e : kind q = i) k => e ▸ hT q o n k) r).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_left (Γ.count_le asks (fun u => (h₂ _ (mem u) n).2 i) r) _

end Cut

/-- The proof of P01 Lemma 23.3. The algorithms are texts, such as the executions of programs step by step
(`Machine.execution`). -/
theorem composition : Composition := fun _ _ _ _ _ _ _ _ _ _ _ kind _ _ _ _ _ _ c _ =>
  have sub q := (c.gaussian q).1
  have hcor q := (em _).elim (fun o => (c.inside q o).exists_good sub fun q => (c.gaussian q).2) (c.answerable q)
  have key O hO := steps_cut kind hcor c.outside
    (fun O hO => c.inputs O fun k => fun | .inl q => sub q (hO k (.inl q)) | .inr q => hO k (.inr q)) O hO
    (fun q o => (c.inside q o).out O fun k q => sub q (hO k q))
    fun q o n k => by simpa using (c.inside q o).steps O hO n k 0
  ⟨out_cut kind hcor c.out c.inputs fun q o => (c.inside q o).out,
    fun O hO H r => tendsto_stopped (by finiteness) fun n => key O hO n H r, key⟩

end QL.Counting
