/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Expected
public import QL.Text.Alg.Cost.Basic

/-! # Oracles with history (P01 Definition 9.7): the bounds `wp` hold for each of them -/

public section

open scoped ENNReal

namespace QL

variable {S : Interface} {α : Type}

namespace Alg

variable {L : Laws S} {O : S.Oracle} {t : Alg S α} {n : ℕ} {h : History S} {r : ℕ}

/-- An execution from the history `h` and `r` rounds ends in `x`; if it is stopped, then after `m` rounds or more. -/
inductive Ran (O : S.Oracle) : {α : Type} → Alg S α → ℕ → History S → ℕ → Run S α → Prop
  | pure {α : Type} {a : α} {m h r} : Ran O (.pure a) m h r ⟨some a, h, r⟩
  | note {v m h r} : Ran O (.note v) m h r ⟨some (), h, r⟩
  | ask {q a m h r} : O h q a ≠ 0 → Ran O (.ask q) m h r ⟨some a, ⟨q, a⟩ :: h, r⟩
  | cut {α β : Type} {t : Alg S α} {k : α → Alg S β} {m h r h' r'} :
      Ran O t m h r ⟨none, h', r'⟩ → Ran O (t.bind k) m h r ⟨none, h', r'⟩
  | bind {α β : Type} {t : Alg S α} {k : α → Alg S β} {a m h r h' r' x} :
      Ran O t m h r ⟨some a, h', r'⟩ → Ran O (k a) m h' r' x → Ran O (t.bind k) m h r x
  | stop {σ α : Type} {b : σ → Alg S (σ ⊕ α)} {s h r} : Ran O (loop b s) 0 h r ⟨none, h, r⟩
  | within {σ α : Type} {b : σ → Alg S (σ ⊕ α)} {s m n h r h' r'} :
      m ≤ n → Ran O (b s) n h (r + 1) ⟨none, h', r'⟩ → Ran O (loop b s) (m + 1) h r ⟨none, h', r'⟩
  | more {σ α : Type} {b : σ → Alg S (σ ⊕ α)} {s s' m n h r h' r' x} :
      Ran O (b s) n h (r + 1) ⟨some (.inl s'), h', r'⟩ → Ran O (loop b s') m h' r' x → Ran O (loop b s) (m + 1) h r x
  | last {σ α : Type} {b : σ → Alg S (σ ⊕ α)} {s a m n h r h' r'} :
      Ran O (b s) n h (r + 1) ⟨some (.inr a), h', r'⟩ → Ran O (loop b s) m h r ⟨some a, h', r'⟩

private theorem ran_of_runLoop {σ : Type} {b : σ → Alg S (σ ⊕ α)} {m s x}
    (round : ∀ s h r, ∀ x ∈ ((b s).run O n h r).support, Ran O (b s) n h r x) (hm : m ≤ n)
    (hx : x ∈ (runLoop (fun s => (b s).run O n) m s h r).support) : Ran O (loop b s) m h r x := by
  induction m generalizing s h r with
  | zero => exact (PMF.mem_support_pure_iff ..).1 hx ▸ .stop
  | succ m ih =>
    obtain ⟨⟨_ | s' | a, h', r'⟩, hy, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    exacts [(PMF.mem_support_pure_iff ..).1 hx ▸ .within (by omega) (round _ _ _ _ hy),
      .more (round _ _ _ _ hy) (ih (by omega) hx), (PMF.mem_support_pure_iff ..).1 hx ▸ .last (round _ _ _ _ hy)]

theorem ran_of_run {x} (hx : x ∈ (t.run O n h r).support) : Ran O t n h r x := by
  induction t generalizing h r with
  | pure => exact (PMF.mem_support_pure_iff ..).1 hx ▸ .pure
  | note => exact (PMF.mem_support_pure_iff ..).1 hx ▸ .note
  | ask q =>
    obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
    exact .ask ha
  | bind t k ih ih' =>
    rw [run] at hx
    obtain ⟨⟨_ | a, h', r'⟩, hy, hx⟩ := (PMF.mem_support_bind_iff ..).1 hx
    exacts [(PMF.mem_support_pure_iff ..).1 hx ▸ .cut (ih hy), .bind (ih hy) (ih' a hx)]
  | loop b s ih => exact ran_of_runLoop (fun s _ _ _ => ih s) le_rfl hx

theorem Ran.suffix {x} (hx : Ran O t n h r x) : h <:+ x.history := by
  induction hx with
  | pure | note | stop => rfl
  | ask => exact List.suffix_cons ..
  | cut _ ih | within _ _ ih | last _ ih => exact ih
  | bind _ _ ih ih' | more _ _ ih ih' => exact ih.trans ih'

/-- An execution extends the history. -/
theorem suffix_of_run {x} (hx : x ∈ (t.run O n h r).support) : h <:+ x.history := (ran_of_run hx).suffix

/-- Each call `q` that is made after a history `h`, in an execution with the law `μ`, satisfies `P h q`. -/
@[expose] def _root_.QL.Run.CallsIn (μ : PMF (Run S α)) (P : History S → S.Query → Prop) : Prop :=
  ∀ x ∈ μ.support, ∀ e h, e :: h <:+ x.history → P h e.1

/-- The calls of an execution in two parts are those of the parts. -/
private theorem callsIn_bind {β : Type} {μ : PMF (Run S α)} {k : Run S α → PMF (Run S β)} {P}
    (calls : Run.CallsIn (μ.bind k) P) (extend : ∀ y, ∀ x ∈ (k y).support, y.history <:+ x.history) :
    Run.CallsIn μ P ∧ ∀ y ∈ μ.support, Run.CallsIn (k y) P := by
  have second (y) (hy : y ∈ μ.support) : Run.CallsIn (k y) P := fun x hx =>
    calls x ((PMF.mem_support_bind_iff ..).2 ⟨y, hy, hx⟩)
  refine ⟨fun y hy e h call => ?_, second⟩
  obtain ⟨x, hx⟩ := (k y).support_nonempty
  exact second y hy x hx e h (call.trans (extend y x hx))

/-- After the history `h` a value `v` is worth `ev h v`. If the oracle answers the calls that are made as `E` says, then
after every history the expected cost is at most `wp` more. -/
theorem expectation_le_of_answers {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {E : Fn S V} {ans}
    (hE : E.Good ans) {ev : History S → V → ℝ≥0∞} (mono : ∀ h, Monotone (ev h))
    (add : ∀ h (c : ℝ≥0∞) v, ev h (c + v) = c + ev h v) {p : S.Query → ℝ≥0∞}
    (hO : Run.CallsIn (t.run O n h r) fun h q =>
      ∀ f, p q + ∑' a, O h q a * ev (⟨q, a⟩ :: h) (f a) ≤ ev h (E q f)) (τ f) :
    ∑' x, t.run O n h r x * x.cost p τ (fun a => ev x.history (f a)) ≤
      (h.map fun e => p e.1).sum + r * τ + ev h (t.wp E τ f) := by
  induction t generalizing h r with
  | pure | note => exact (PMF.tsum_pure_mul ..).le
  | ask q =>
    obtain ⟨a, ha⟩ := (O h q).support_nonempty
    have call := hO _ ((PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩) ⟨q, a⟩ h List.suffix_rfl f
    simp only [run, PMF.map, Function.comp_def, PMF.tsum_bind_mul, PMF.tsum_pure_mul, Run.cost, List.map_cons,
      List.sum_cons, Option.elim_some, mul_add _ _ (ev ..), ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe,
      one_mul]
    grw [wp_ask, ← call]
    exact le_of_eq (by ring)
  | bind t k ih ih' =>
    rw [run] at hO
    obtain ⟨first, second⟩ := callsIn_bind hO fun ⟨o, _, _⟩ x hx => by
      cases o; exacts [(PMF.mem_support_pure_iff ..).1 hx ▸ List.suffix_rfl, suffix_of_run hx]
    rw [run, PMF.tsum_bind_mul]
    refine le_trans (PMF.tsum_mul_mono fun ⟨o, h', r'⟩ hy => ?_) (ih first _)
    cases o; exacts [(PMF.tsum_pure_mul ..).le, ih' _ (second _ hy) _]
  | loop b s ih =>
    suffices ∀ m ≤ n, ∀ s h r, Run.CallsIn (runLoop (fun s => (b s).run O n) m s h r) _ →
      ∑' x, runLoop (fun s => (b s).run O n) m s h r x * x.cost p τ (fun a => ev x.history (f a)) ≤
        (h.map fun e => p e.1).sum + r * τ + ev h ((loop b s).wp E τ f) from this n le_rfl s h r hO
    intro m hm
    induction m with
    | zero => simp [runLoop, Run.cost]
    | succ m ihm =>
      intro s h r hO
      obtain ⟨first, second⟩ := callsIn_bind hO fun ⟨o, _, _⟩ x hx => by
        rcases o with _ | s' | a
        exacts [(PMF.mem_support_pure_iff ..).1 hx ▸ List.suffix_rfl,
          (ran_of_runLoop (fun _ _ _ _ => ran_of_run) (by omega) hx).suffix,
          (PMF.mem_support_pure_iff ..).1 hx ▸ List.suffix_rfl]
      grw [runLoop, PMF.tsum_bind_mul, ← mono h (le_wp_loop hE b f s), add]
      refine le_trans (PMF.tsum_mul_mono fun ⟨o, h', r'⟩ hy => ?_)
        ((ih s first (Sum.elim (fun s => (loop b s).wp E τ f) f)).trans_eq (by push_cast; ring))
      rcases o with _ | s' | a
      exacts [(PMF.tsum_pure_mul ..).le, ihm (by omega) _ _ _ (second _ hy), (PMF.tsum_pure_mul ..).le]

/-- For every oracle that answers the calls that are made with laws in `L`, the expected cost is at most `wp` more. -/
theorem expectation_le_wp_of_calls (hO : Run.CallsIn (t.run O n h r) fun h q => O h q ∈ L q) (p τ f) :
    ∑' x, t.run O n h r x * x.cost p τ f ≤ (h.map fun e => p e.1).sum + r * τ + t.wp (L.fn p) τ f :=
  expectation_le_of_answers (ev := fun _ => id) (L.good p) (fun _ => monotone_id) (fun _ _ _ => rfl)
    (fun x hx e h call _ => Laws.le_fn (hO x hx e h call)) τ f

/-- For every oracle with laws in `L` and after every history, the expected cost is at most `wp` more. -/
theorem expectation_le_wp (hO : ∀ h q, O h q ∈ L q) (p τ f) :
    ∑' x, t.run O n h r x * x.cost p τ f ≤ (h.map fun e => p e.1).sum + r * τ + t.wp (L.fn p) τ f :=
  expectation_le_wp_of_calls (fun _ _ _ _ _ => hO ..) p τ f

theorem Expects.of_wp {p τ f T} (le : t.wp (L.fn p) τ f ≤ T) : t.Expects L p τ f T :=
  fun _ hO _ _ _ => (expectation_le_wp hO p τ f).trans (add_le_add_right le _)

/-- With answers in `ans`, every execution costs at most what `wp` says. -/
theorem cost_le_wp {ans : AllowedAnswers S} (hO : ∀ h q, O h q ∈ Laws.on ans q) (p τ f) {x}
    (hx : x ∈ (t.run O n h r).support) :
    x.cost p τ f ≤ (h.map fun e => p e.1).sum + r * τ + t.wp ((Laws.on ans).fn p) τ f := by
  replace hx := ran_of_run hx
  let E := (Laws.on ans).fn p
  have round {σ β h s f y} {b : σ → Alg S (σ ⊕ β)} {r : ℕ}
      (le : y ≤ h + (r + 1 : ℕ) * τ + (b s).wp E τ (Sum.elim (fun s => (loop b s).wp E τ f) f)) :
      y ≤ h + r * τ + (loop b s).wp E τ f := by
    grw [le, ← le_wp_loop ((Laws.on ans).good p)]
    exact le_of_eq (by push_cast; ring)
  induction hx with
  | pure | note | stop => simp [Run.cost]
  | ask ha =>
    grw [wp_ask, ← Laws.le_fn_on (hO _ _ _ ha)]
    exact le_of_eq (by simp [Run.cost]; ring)
  | cut _ ih => exact ih _
  | @bind _ _ _ k _ _ _ _ _ _ _ _ _ ih ih' => exact (ih' f).trans (ih fun a => (k a).wp _ τ f)
  | within _ _ ih | last _ ih => exact (round (f := f) (ih _) :)
  | more _ _ ih ih' => exact (ih' f).trans (round (f := f) (ih _) :)

/-- What is true of every end of an execution. -/
private structure End (ans : AllowedAnswers S) (t : Alg S α) (n : ℕ) (h : History S) (r : ℕ) (x : Run S α) : Prop where
  out : ∀ a, x.out = some a → t.Out ans a
  asked : ∀ e ∈ x.history, e ∈ h ∨ t.Asked ans e.1
  le : r ≤ x.rounds
  stop : x.out = none → r + n ≤ x.rounds

private theorem end_of_run (hO : ∀ h q, O h q ∈ L q) {x} (hx : x ∈ (t.run O n h r).support) :
    End L.ans t n h r x := by
  replace hx := ran_of_run hx
  induction hx with
  | pure | note => exact ⟨by simp +contextual, fun _ => .inl, le_rfl, nofun⟩
  | ask ha => exact ⟨by rintro _ ⟨⟩; exact ⟨_, hO .., ha⟩, by simp +contextual [Asked], le_rfl, nofun⟩
  | cut _ y => exact ⟨nofun, fun e he => (y.asked e he).imp_right .inl, y.le, fun _ => y.stop rfl⟩
  | bind _ _ y z =>
    have o := y.out _ rfl
    exact ⟨fun c hc => ⟨_, o, z.out c hc⟩, fun e he => (z.asked e he).elim
      (fun he => (y.asked e he).imp_right .inl) fun he => .inr (.inr ⟨_, o, he⟩), y.le.trans z.le,
      fun hc => by grind [y.le, z.stop hc]⟩
  | stop => exact ⟨nofun, fun _ => .inl, le_rfl, fun _ => le_rfl⟩
  | within _ _ y =>
    exact ⟨nofun, fun e he => (y.asked e he).imp_right (⟨_, .refl, ·⟩), by grind [y.le], fun _ => by grind [y.stop rfl]⟩
  | more _ _ y z =>
    have o := y.out _ rfl
    exact ⟨fun c hc => o.more (z.out c hc), fun e he => (z.asked e he).elim
      (fun he => (y.asked e he).imp_right (⟨_, .refl, ·⟩)) fun ⟨_, hr, he⟩ => .inr ⟨_, .head o hr, he⟩,
      by grind [y.le, z.le], fun hc => by grind [y.le, z.stop hc]⟩
  | last _ y =>
    exact ⟨by rintro _ ⟨⟩; exact (y.out _ rfl).stop, fun e he => (y.asked e he).imp_right (⟨_, .refl, ·⟩),
      by grind [y.le], nofun⟩

/-- Every output of an execution is an output in the sense of `Out`. -/
theorem out_of_run (hO : ∀ h q, O h q ∈ L q) {x} (hx : t.run O n h r x ≠ 0) {a} (ha : x.out = some a) :
    t.Out L.ans a := (end_of_run hO hx).out a ha

/-- Every call of an execution is a call in the sense of `Asked`. -/
theorem asked_of_run (hO : ∀ h q, O h q ∈ L q) {x} (hx : t.run O n h r x ≠ 0) {e} (he : e ∈ x.history) :
    e ∈ h ∨ t.Asked L.ans e.1 := (end_of_run hO hx).asked e he

/-- A bound for the price of every execution, a call costing one, bounds the number of calls. -/
theorem callsAtMost {ans : AllowedAnswers S} {N : ℕ} {ok : S.Query → Prop}
    (count : t.callCount ans ≤ N) (asks : t.Asks ans ok) : t.CallsAtMost ans N ok := by
  intro O hO n x occurs
  have price := (cost_le_wp (ans := ans) hO 1 0 0 occurs).trans (add_le_add_right count _)
  refine ⟨?_, fun e he => ?_⟩
  · have calls : (x.history.length : ℝ≥0∞) ≤ x.cost 1 0 0 := by simp [Run.cost]
    simpa using calls.trans price
  · have asked := (asked_of_run (L := Laws.on ans) hO occurs he).resolve_left List.not_mem_nil
    exact asks _ (asked.mono fun _ _ => Laws.ans_on.1)

/-- An execution that is stopped has made `n` rounds. -/
theorem stopped_mul_le_cost (p τ) :
    (t.run O n h r).toOuterMeasure {x | x.out = none} * (n * τ) ≤ ∑' x, t.run O n h r x * x.cost p τ 0 := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x.out = none ∧ t.run O n h r x ≠ 0
  · have rounds := (Nat.le_add_left ..).trans
      ((end_of_run (L := fun _ => Set.univ) (fun _ _ => trivial) hx.2).stop hx.1)
    rw [Set.indicator_of_mem (by exact hx.1)]
    grw [rounds]
    exact mul_le_mul_right (le_add_self.trans le_self_add) _
  · simp_all [Set.indicator]

/-- Markov's inequality: an algorithm with a finite expected number of rounds terminates with probability one. -/
theorem stopped_mul_le (hO : ∀ h q, O h q ∈ L q) :
    (t.run O n h r).toOuterMeasure {x | x.out = none} * n ≤ r + t.wp (L.fn 0) 1 0 := by
  simpa using (stopped_mul_le_cost 0 1).trans (expectation_le_wp (t := t) (n := n) (h := h) (r := r) hO 0 1 0)

open Filter in
/-- So a finite bound gives termination with probability one. -/
theorem tendsto_stopped {T : ℝ≥0∞} (hT : T ≠ ⊤)
    (le : ∀ n : ℕ, (t.run O n h r).toOuterMeasure {x | x.out = none} * n ≤ T) :
    Tendsto (fun n => (t.run O n h r).toOuterMeasure {x | x.out = none}) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h := fun n : ℕ => T * (n : ℝ≥0∞)⁻¹)
    (by simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (.inr hT))
      (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (by simp))]
  exact le n

end Alg

end QL
