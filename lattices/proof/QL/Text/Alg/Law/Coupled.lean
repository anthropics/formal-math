/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Basic
import QL.Text.Alg.Law.Weights

/-! # Two runs of one algorithm, coupled call by call

This is the coupling in the printed proof of P03 Proposition 13.2 (a); `NearLaws.tv_le` bounds the distance of the
outputs without it. -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type}

/-- Every query is answered by a pair: the answer in the first run and the answer in the second. -/
@[expose, reducible] def twoRuns (S : Interface) : Interface := ⟨S.Query, fun q => S.Answer q × S.Answer q⟩

/-- The first run of `t` and the second run of `t'`, one after the other. -/
@[expose] def apartRuns (t : Alg S α) (t' : Alg S β) : Alg (twoRuns S) (α × β) :=
  (t.subst (S := S) fun q => (ask (S := twoRuns S) q).bind fun z => pure z.1).bind fun a =>
    (t'.subst (S := S) fun q => (ask (S := twoRuns S) q).bind fun z => pure z.2).bind fun b => pure (a, b)

open Classical in
/-- The two runs of `t`: they make their calls together as long as they agree, and go on apart once they differ. -/
@[expose] noncomputable def coupledRuns : {α : Type} → Alg S α → Alg (twoRuns S) (α × α)
  | _, pure a => pure (a, a)
  | _, note _ => pure ((), ())
  | _, ask q => ask (S := twoRuns S) q
  | _, bind t k => t.coupledRuns.bind fun z => if z.1 = z.2 then (k z.1).coupledRuns else apartRuns (k z.1) (k z.2)
  | _, loop b s =>
    loop (fun s => (b s).coupledRuns.bind fun z => if z.1 = z.2 then pure (z.1.map id fun a => (a, a)) else
      (apartRuns (z.1.elim (loop b) pure) (z.2.elim (loop b) pure)).bind fun y => pure (.inr y)) s

variable {γ : ∀ q, PMF (S.Answer q × S.Answer q)} {O O' : ∀ q, PMF (S.Answer q)} {t : Alg S α} {t' : Alg S β}
  {p : S.Query → ℝ≥0∞}

/-- Runs that go on apart are independent, with the laws `O` and `O'` of the answers. -/
private theorem wp_apart (hO : ∀ q, (γ q).map Prod.fst = O q) (hO' : ∀ q, (γ q).map Prod.snd = O' q)
    (h : α × β → ℝ≥0∞) :
    (apartRuns t t').wp ((Laws.one (S := twoRuns S) γ).fn 0) 0 h =
      t.wp ((Laws.one O).fn 0) 0 fun a => t'.wp ((Laws.one O').fn 0) 0 fun b => h (a, b) := by
  simp only [apartRuns, wp_bind, wp_subst, wp_pure]
  congr 1
  · funext q f
    simp only [Laws.fn_one, wp_bind, wp_pure, ← hO, PMF.tsum_map_mul]
    exact Laws.fn_one (S := twoRuns S)
  · funext a
    congr 1
    funext q f
    simp only [Laws.fn_one, wp_bind, wp_pure, ← hO', PMF.tsum_map_mul]
    exact Laws.fn_one (S := twoRuns S)

/-- An inequality `x + g ≤ 1 + h` passes to the expectations. -/
private theorem add_wp_le {L : Laws S} {x : ℝ≥0∞} {g h : α → ℝ≥0∞} (hx : x ≤ 1) (le : ∀ a, x + g a ≤ 1 + h a) :
    x + t.wp (L.fn 0) 0 g ≤ 1 + t.wp (L.fn 0) 0 h := by
  have moved (a) : g a ≤ 1 - x + h a := by
    rw [← ENNReal.add_le_add_iff_left (ne_top_of_le_ne_top ENNReal.one_ne_top hx), ← add_assoc,
      add_tsub_cancel_of_le hx]
    exact le a
  grw [wp_le_add (L.good 0) fun a _ => moved a, ← add_assoc, add_tsub_cancel_of_le hx]

/-- The statement of `add_le_coupled` for runs that go on apart. -/
private theorem add_le_apart (hO : ∀ q, (γ q).map Prod.fst = O q) (hO' : ∀ q, (γ q).map Prod.snd = O' q)
    {f g} {h : α × β → ℝ≥0∞} (hf : f ≤ 1) (hg : g ≤ 1) (le : ∀ z, f z.1 + g z.2 ≤ 1 + h z) :
    t.wp ((Laws.one O).fn 0) 0 f + t'.wp ((Laws.one O').fn 0) 0 g ≤
      1 + (apartRuns t t').wp ((Laws.one (S := twoRuns S) γ).fn 0) 0 h := by
  rw [wp_apart hO hO', add_comm]
  exact add_wp_le (wp_le_const fun b _ => hg b) fun a => (add_comm ..).trans_le (add_wp_le (hf a) fun b => le (a, b))

/-- No mass is lost in the coupled runs, and they see either run. -/
private theorem add_le_coupled (hO : ∀ q, (γ q).map Prod.fst = O q) (hO' : ∀ q, (γ q).map Prod.snd = O' q)
    {f g} {h : α × α → ℝ≥0∞} (hf : f ≤ 1) (hg : g ≤ 1) (le : ∀ z, f z.1 + g z.2 ≤ 1 + h z) :
    t.wp ((Laws.one O).fn 0) 0 f + t.wp ((Laws.one O').fn 0) 0 g ≤
      1 + t.coupledRuns.wp ((Laws.one (S := twoRuns S) γ).fn 0) 0 h := by
  induction t with
  | pure a => exact le (a, a)
  | note => exact le ((), ())
  | ask q =>
    have mean := ENNReal.tsum_le_tsum fun z => mul_le_mul_right (le z) (γ q z)
    rw [coupledRuns, wp_ask, wp_ask, wp_ask (S := twoRuns S), Laws.fn_one, Laws.fn_one, Laws.fn_one, ← hO, ← hO',
      PMF.tsum_map_mul, PMF.tsum_map_mul]
    simpa [mul_add, ENNReal.tsum_add] using mean
  | bind t k ih ih' =>
    refine ih (fun a => wp_le_const fun b _ => hf b) (fun a => wp_le_const fun b _ => hg b) fun ⟨a, a'⟩ => ?_
    dsimp only
    split_ifs with agree
    · exact agree ▸ ih' a hf hg le
    · exact add_le_apart hO hO' hf hg le
  | @loop σ α b s ih =>
    set first := fun s => (loop b s).wp ((Laws.one O).fn 0) 0 f
    set second := fun s => (loop b s).wp ((Laws.one O').fn 0) 0 g
    set both := fun s => (loop b s).coupledRuns.wp ((Laws.one (S := twoRuns S) γ).fn 0) 0 h
    have first_le s : first s ≤ 1 := wp_le_const fun b _ => hf b
    have second_le s : second s ≤ 1 := wp_le_const fun b _ => hg b
    have move {x} s : x ≤ 1 + both s - second s ↔ x + second s ≤ 1 + both s :=
      ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top (second_le s))
        ((second_le s).trans le_self_add)
    refine (move s).1 ((wp_loop_le (fun s => min (first s) (1 + both s - second s))
      (fun s => le_min ?_ ((move s).2 ?_)) s).trans (min_le_right ..))
    · refine le_trans (add_le_add_right (wp_mono (Laws.good _ 0) ?_) _) (le_wp_loop (Laws.good _ 0) b f s)
      rintro (_ | _) -
      exacts [min_le_left .., le_rfl]
    · simp only [second, both, coupledRuns]
      rw [wp_loop_eq (Laws.good _ 0), wp_loop_eq (Laws.good _ 0), zero_add, zero_add, zero_add, wp_bind]
      refine ih s ?_ ?_ fun ⟨r, r'⟩ => ?_
      · rintro (_ | a)
        exacts [(min_le_left ..).trans (first_le _), hf a]
      · rintro (_ | a)
        exacts [second_le _, hg a]
      · dsimp only
        split_ifs with agree
        · subst agree
          cases r
          exacts [(move _).1 (min_le_right ..), le (_, _)]
        · refine le_trans (add_le_add ?_ ?_)
            (add_le_apart (t := r.elim (loop b) pure) (t' := r'.elim (loop b) pure) hO hO' hf hg le)
          · cases r
            exacts [min_le_left .., le_rfl]
          · cases r' <;> exact le_rfl

/-- Once the runs have parted, the price `1` is paid. -/
private theorem apart_le (hO : ∀ q, (γ q).map Prod.fst = O q) (hO' : ∀ q, (γ q).map Prod.snd = O' q)
    {g} {h : α × β → ℝ≥0∞} (apart : ∀ z, h z ≤ 1 + g z.1) :
    (apartRuns t t').wp ((Laws.one (S := twoRuns S) γ).fn 0) 0 h ≤ 1 + t.wp ((Laws.one O).fn p) 0 g := by
  rw [wp_apart hO hO']
  exact (wp_le_add (Laws.good _ 0) fun a _ => wp_le_const fun b _ => apart (a, b)).trans
    (add_le_add_right (wp_mono_laws (fun _ => le_rfl) (fun _ => zero_le) le_rfl) _)

/-- The runs part at a call with probability at most the bound for this call. -/
private theorem coupled_le (hO : ∀ q, (γ q).map Prod.fst = O q) (hO' : ∀ q, (γ q).map Prod.snd = O' q)
    (hp : ∀ q, (γ q).toOuterMeasure {z | z.1 ≠ z.2} ≤ p q) {g} {h : α × α → ℝ≥0∞} (same : ∀ a, h (a, a) ≤ g a)
    (apart : ∀ z, h z ≤ 1 + g z.1) :
    t.coupledRuns.wp ((Laws.one (S := twoRuns S) γ).fn 0) 0 h ≤ t.wp ((Laws.one O).fn p) 0 g := by
  induction t with
  | pure a => exact same a
  | note => exact same ()
  | ask q =>
    have split :
        ∑' z, γ q z * h z ≤ ∑' z, ({z : S.Answer q × S.Answer q | z.1 ≠ z.2}.indicator (γ q) z + γ q z * g z.1) :=
      ENNReal.tsum_le_tsum fun ⟨a, a'⟩ => by
        by_cases agree : a = a'
        · subst agree
          exact (mul_le_mul_right (same a) _).trans le_add_self
        · rw [Set.indicator_of_mem (by exact agree)]
          exact (mul_le_mul_right (apart _) _).trans_eq (by rw [mul_add, mul_one])
    rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply] at split
    rw [coupledRuns, wp_ask (S := twoRuns S), wp_ask, Laws.fn_one, Laws.fn_one, ← hO, PMF.tsum_map_mul]
    simpa using split.trans (add_le_add_left (hp q) _)
  | bind t k ih ih' =>
    refine ih (fun a => by simpa using ih' a same apart) fun ⟨a, a'⟩ => ?_
    dsimp only
    split_ifs
    · exact (ih' a same apart).trans le_add_self
    · exact apart_le hO hO' apart
  | loop b s ih =>
    refine wp_loop_le (fun s => (loop b s).wp ((Laws.one O).fn p) 0 g) (fun s => ?_) s
    refine le_trans (add_le_add_right (ih s ?_ ?_) _) (le_wp_loop (Laws.good _ p) b g s)
    · rintro (_ | a) <;> simp [same]
    · rintro ⟨r, r'⟩
      dsimp only
      split_ifs
      · cases r
        exacts [le_add_self, (same _).trans le_add_self]
      · refine (apart_le (p := p) hO hO' apart).trans_eq ?_
        cases r <;> rfl

/-- P03 Proposition 13.2, proof of (a). Let `γ q` be a coupling of the answers to `q` in the two runs. The coupled runs
have a law on pairs whose marginals are the laws of the two outputs; the outputs differ with probability at most the
expectation, along the first run, of the sum of the bounds `p q` for the probability that the answers differ. -/
theorem Law.coupledRuns {μ ν : PMF α} (hO : ∀ q, (γ q).map Prod.fst = O q) (hO' : ∀ q, (γ q).map Prod.snd = O' q)
    (hp : ∀ q, (γ q).toOuterMeasure {z | z.1 ≠ z.2} ≤ p q) (hμ : t.Dist (.one O) μ) (hν : t.Dist (.one O') ν) :
    ∃ Γ : PMF (α × α), t.coupledRuns.Dist (.one (S := twoRuns S) γ) Γ ∧ Γ.map Prod.fst = μ ∧ Γ.map Prod.snd = ν ∧
      Γ.toOuterMeasure {z | z.1 ≠ z.2} ≤ t.wp ((Laws.one O).fn p) 0 0 := by
  classical
  have low {f g : α → ℝ≥0∞} {h : α × α → ℝ≥0∞} (hf : f ≤ 1) (hg : g ≤ 1) (le : ∀ z, f z.1 + g z.2 ≤ 1 + h z) :=
    add_le_coupled (t := t) hO hO' hf hg le
  simp only [hμ _, hν _] at low
  obtain ⟨Γ, law⟩ := Ends.lawful (S := twoRuns S) (O := γ) (t := t.coupledRuns) (by
    simpa [Ends, ENNReal.add_le_add_iff_left] using low (h := fun _ => 1) le_rfl le_rfl fun _ => le_rfl)
  simp only [law _] at low
  have ind (a : α) : (fun b => if a = b then (1 : ℝ≥0∞) else 0) ≤ 1 := fun b => by dsimp only; split <;> simp
  refine ⟨Γ, law, PMF.eq_of_le fun a => ?_, PMF.eq_of_le fun a => ?_, ?_⟩
  · have first := low (h := fun z => if a = z.1 then 1 else 0) (ind a) le_rfl fun _ => (add_comm ..).le
    rw [add_comm] at first
    rw [PMF.map_apply]
    simpa [ENNReal.add_le_add_iff_left] using first
  · have second := low (h := fun z => if a = z.2 then 1 else 0) le_rfl (ind a) fun _ => le_rfl
    rw [PMF.map_apply]
    simpa [ENNReal.add_le_add_iff_left] using second
  · rw [← PMF.ofReal_pr, ← law.prob]
    exact coupled_le hO hO' hp (by simp) fun z => by split <;> simp

end QL.Alg
