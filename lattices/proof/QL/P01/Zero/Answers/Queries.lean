/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Hosted
import QL.Text.Alg.Hosted.Growth
public import QL.Close.Format.Marks
import QL.Text.Alg.Course.Meets
import QL.Text.Alg.Records.Shown
import QL.Run.Texts.RunMemory
public import QL.P01.Oracle.Filtration
public import QLStatement.P01.Text.Two.Queries
public import QL.P01.Exact.Numbers
public import QL.P01.Exact.Query
public import QL.Text.Alg.Loops.Attempts

/-! # Queries answered by a quantum algorithm (Corollary 9.11)

The algorithm with a filtration oracle is a text `t`; `Asking` bounds its queries, which `stop` answers. -/

public section

namespace QL

open Alg Machine
open scoped ENNReal

/-! ## What Corollary 9.11 uses of the algorithm of Corollary 9.9 -/

section

theorem half_le_of_one_sub_le {p : ℝ≥0∞} {x : ℝ} (hp : p ≤ 1 / 2) (h : 1 - p ≤ .ofReal x) : 1 / 2 ≤ x := by
  have half_le : 1 - 1 / 2 ≤ ENNReal.ofReal x := (tsub_le_tsub_left hp 1).trans h
  rwa [ENNReal.sub_half ENNReal.one_ne_top, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat,
    ← ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_le_ofReal_iff', or_iff_left (by norm_num)] at half_le

/-- A query with its answer and a certificate. -/
abbrev Answered : Type := Recorded FiltQuery.Cert

/-- Zero error, for an algorithm `stop` whose calls are answered with laws in `L`. -/
structure Vouches {S : Interface} (L : Laws S) (stop : ∀ x : FiltQuery, Alg S (Option (x.Chain × x.Cert))) : Prop where
  sure : ∀ x (h : x.Valid), 1 ≤ x.k →
    (stop x).Sure L.ans fun o => ∀ r, o = some r → r.1 = filtrationOf x.q.G ∧ h.Verify r.1 r.2
  fail : ∀ x, x.Valid → 1 ≤ x.k → (stop x).prob L (· = none) ≤ 1 / 2

/-- `stop` computes the canonical filtration and a certificate with zero error; in every execution whose outcomes occur
its steps are polynomial in the input and in the two numbers of `Room`; `none` is «failure». -/
structure Certifies (stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))) : Prop
    extends answers : Vouches runLaws stop where
  /-- the certificate has at most `(2kn)^(C k²) β^C` bits -/
  short : ∀ (Γ : Ctx) (x : Γ.ι → FiltQuery), (∀ i, (x i).Valid ∧ 1 ≤ (x i).k) → Poly Γ x →
    PBd Γ (fun i => (2 * (x i).k * (x i).n) ^ (x i).k ^ 2) →
      Small Γ (fun i => (x i).Cert) fun i π => ∃ Y, (stop (x i)).Out runLaws.ans (some (Y, π))
  promptIn : ∀ (Γ : Ctx) (x : Γ.ι → FiltQuery), (∀ i, (x i).Valid ∧ 1 ≤ (x i).k) → Poly Γ x →
    Room Γ (fun i => (x i).n) (fun i => (x i).k) → Long.Prompt Γ fun i => stop (x i)

theorem Certifies.prompt {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))} (h : Certifies stop)
    (Γ : Ctx) (x : Γ.ι → FiltQuery) (hx : ∀ i, (x i).Valid ∧ 1 ≤ (x i).k) (hp : Poly Γ x)
    (hb : PBd Γ fun i => budget (x i).n (max (x i).k 2)) : Long.Prompt Γ fun i => stop (x i) :=
  h.promptIn Γ x hx hp (.of_budget hb)

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

variable (stop) in
/-- The certificate is dropped; the call counts as one step. -/
@[expose] def chainOnly (x : FiltQuery) : Alg runSig (trySig.Answer x) :=
  tick.bind fun _ => (stop x).bind fun o => .pure (o.map Prod.fst)

theorem Certifies.stops (h : Certifies stop) : Stops (chainOnly stop) where
  sure x hx hk := by
    rintro _ ⟨_, -, o, ho, rfl⟩ Y hY
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hY
    exact (h.sure x hx hk o ho r hr).1
  event _ := trivial
  fail x hx hk := wp_tick_le.trans ((zero_add _).trans_le (le_trans (le_of_eq (by
    rw [← prob_def, prob_bind_pure]; simp)) (h.fail x hx hk)))
  prompt Γ x hx px hb := ((h.prompt Γ x hx px hb).map (Poly.var.option_map Poly.var.fst)).tick

end

/-! ## The answers and their verification -/

/-- Verify accepts the answer and its certificate. -/
@[expose] def Answered.Passes (e : Answered) : Prop := ∃ h : e.1.Valid, 1 ≤ e.1.k ∧ h.Verify e.2.1 e.2.2

open Classical in
/-- What the programs execute on an entry of any record: Verify, if the query is a nonzero module lattice. -/
@[expose] noncomputable def guarded {S : Interface} (e : Answered) : Alg S Bool :=
  if e.1.Valid ∧ 1 ≤ e.1.k then verifying e else .pure false

theorem guarded_eq {S : Interface} {e : Answered} (h : e.1.Valid ∧ 1 ≤ e.1.k) : guarded (S := S) e = verifying e :=
  ite_eq_left h

/-- The verification, as the programs execute it, accepts. -/
@[expose] def Checked {α : Type} (t : Alg filtSig α) (y : α × List Answered) : Prop :=
  (check (S := noInterface) guarded t y).Out ⊤ true

/-- The algorithm `t` asks at most `q₀ ≥ 1` queries, all of them nonzero module lattices. -/
structure Asking {α : Type} (t : Alg filtSig α) (q₀ : ℕ) : Prop where
  pos : 1 ≤ q₀
  count : t.wp ((Laws.on filtAns).fn 1) 0 0 ≤ q₀
  valid : t.Asks filtAns fun x => x.Valid ∧ 1 ≤ x.k

section
variable {S : Interface} {L : Laws S} {stop : ∀ x : FiltQuery, Alg S (Option (x.Chain × x.Cert))} {α : Type}
  {t : Alg filtSig α} {q₀ N : ℕ}

theorem Answered.Passes.eq {e : Answered} (h : e.Passes) : e.2.1 = filtrationOf e.1.q.G :=
  have ⟨v, k, h⟩ := h; h.eq v k

/-- The host answers by an output of `stop`, which it records. -/
theorem sure_queryHost {S : Interface} {π : FiltQuery → Type} [∀ x, Enc (π x)] {ans : AllowedAnswers S} {x l}
    {stop : ∀ x : FiltQuery, Alg S (Option (filtSig.Answer x × π x))} {P : filtSig.Answer x × List (Recorded π) → Prop}
    (h : ∀ r, (stop x).Out ans (some r) → ∀ y, some (r.1, ⟨x, r⟩ :: l) = some y → P y) :
    (queryHost stop N x l).Sure ans fun o => ∀ y, o = some y → P y := by
  refine .step_bind (.bind (fun _ o => o) fun o out => .step_bind (.pure ?_))
  obtain _ | r := o
  exacts [nofun, h r (out_tries out)]

private theorem serves_query (hs : Vouches L stop) (h : t.Asks filtAns fun x => x.Valid ∧ 1 ≤ x.k) :
    Alg.Serves filtAns t L.ans (queryHost stop N) fun l => ∀ e ∈ l, Answered.Passes e := by
  intro q l o hl
  refine sure_queryHost ?_
  rintro r o' _ ⟨⟩
  have := hs.sure q (h q o).1 (h q o).2 _ o' r rfl
  exact ⟨this.1, List.forall_mem_cons.2 ⟨⟨_, (h q o).2, this.2⟩, hl⟩⟩

private theorem serves_replay {l : List Answered} (hl : ∀ e ∈ l, t.Asked filtAns e.1 → e.Passes) :
    Alg.Serves (fun q a => filtAns q a ∧ ∃ e ∈ l, e.1 = q) t (⊤ : AllowedAnswers noInterface) replayHost
      (· = l) := by
  classical
  rintro q _ asked rfl _ ⟨_, -, rfl⟩ r e
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨⟨(hl _ (List.of_mem_dlookup hy) (asked.mono fun _ _ => And.left)).eq, _, List.of_mem_dlookup hy, rfl⟩, rfl⟩

theorem sure_guarded (e : Answered) : (guarded (S := noInterface) e).Sure ⊤ fun b => b ↔ e.Passes := by
  rw [guarded]
  split_ifs with h
  · exact (h.1.verify_sure _ _).mono fun _ verdict => verdict.trans ⟨fun v => ⟨h.1, h.2, v⟩, fun v => v.2.2⟩
  · exact .pure (iff_of_false nofun fun v => h ⟨v.1, v.2.1⟩)

theorem exists_verdict (e : Answered) : ∃ b, (guarded (S := noInterface) e).Out ⊤ b := by
  rw [guarded]
  split_ifs with h
  exacts [h.1.exists_out_verify .., ⟨_, rfl⟩]

theorem accepted_iff {e : Answered} (h : e.1.Valid ∧ 1 ≤ e.1.k) :
    (verifying (S := noInterface) e).Out ⊤ true ↔ e.Passes :=
  have ⟨_, out⟩ := exists_verdict e
  guarded_eq h ▸
    ⟨fun accepted => (sure_guarded _ _ accepted).1 rfl, fun passes => (sure_guarded _ _ out).2 passes ▸ out⟩

theorem Answered.Passes.accepted {e : Answered} (h : e.Passes) : (verifying (S := noInterface) e).Out ⊤ true :=
  (accepted_iff ⟨h.1, h.2.1⟩).2 h

private theorem exists_verdicts (l : List Answered) : ∃ v, (mapA (S := noInterface) l guarded).Out ⊤ v := by
  choose v out using exists_verdict
  exact ⟨l.map v, out_mapA_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun e _ => out e))⟩

theorem all_verdicts {l : List Answered} {v} (o : (mapA (S := noInterface) l guarded).Out ⊤ v) :
    v.all id = true ↔ ∀ e ∈ l, e.Passes := by
  replace o := out_mapA o
  induction o with
  | nil => simp
  | cons o _ ih => simp [← ih, sure_guarded _ _ o]

theorem Checked.passes {y : α × List Answered} (h : Checked t y) : ∀ e ∈ y.2, e.Passes := by
  obtain ⟨v, o, h⟩ := h
  rw [out_step_bind] at h
  split_ifs at h with all
  exacts [(all_verdicts o).1 all, nomatch h]

private theorem out_of_check {verify} {y : α × List Answered} (h : (check (S := noInterface) verify t y).Out ⊤ true)
    (passes : ∀ e ∈ y.2, t.Asked filtAns e.1 → e.Passes) :
    t.Out (fun q a => filtAns q a ∧ ∃ e ∈ y.2, e.1 = q) y.1 := by
  classical
  obtain ⟨v, -, h⟩ := h
  rw [out_step_bind] at h
  split_ifs at h
  · obtain ⟨o, ho, e⟩ := h
    obtain ⟨r, rfl, e'⟩ := Option.map_eq_some_iff.1 (of_decide_eq_true (Eq.symm e))
    exact e' ▸ (sure_hosted (serves_replay passes) rfl _ ho r rfl).1
  · cases h

/-- The given algorithm returns the output with correct answers that are all in the record. -/
theorem Checked.out_recorded {y : α × List Answered} (h : Checked t y) :
    t.Out (fun q a => filtAns q a ∧ ∃ e ∈ y.2, e.1 = q) y.1 :=
  out_of_check h fun e he _ => h.passes e he

theorem Checked.out {y : α × List Answered} (h : Checked t y) : t.Out filtAns y.1 :=
  h.out_recorded.mono fun _ _ => And.left

/-- The printed verification accepts as well. -/
theorem Checked.printed {y : α × List Answered} (h : Checked t y) :
    (check (S := noInterface) verifying t y).Out ⊤ true :=
  have passes := h.passes
  h.imp fun _ => .imp_left fun o => out_mapA_iff.2 <| ((List.forall₂_and_left ..).2 ⟨passes, out_mapA o⟩).imp
    fun _ _ e => guarded_eq ⟨e.1.1, e.1.2.1⟩ ▸ e.2

/-- Corollary 9.11 (b), soundness: an output that passes the verification is the output of the given algorithm, since an
answer whose certificate Verify accepts is correct. -/
theorem Asking.out_of_check (h : Asking t q₀) {y : α × List Answered}
    (checked : (check (S := noInterface) verifying t y).Out ⊤ true) : t.Out filtAns y.1 := by
  refine (QL.out_of_check checked fun e he asked => (accepted_iff (h.valid _ asked)).1 ?_).mono fun _ _ => And.left
  obtain ⟨v, o, rest⟩ := checked
  rw [out_step_bind] at rest
  split_ifs at rest with all
  · have verdicts := (List.forall₂_and_left ..).2 ⟨List.all_eq_true.1 all, (out_mapA o).flip⟩
    obtain ⟨n, rfl⟩ := List.get_of_mem he
    have ⟨accepted, out⟩ := verdicts.get (n.2.trans_eq verdicts.length_eq.symm) n.2
    exact (accepted : _ = true) ▸ out
  · cases rest

/-- On records of nonzero module lattices the programs execute the printed verification. -/
theorem shown_check {E} {D : Display noInterface E} {y : α × List Answered} {l b}
    (proper : ∀ e ∈ y.2, e.1.Valid ∧ 1 ≤ e.1.k) (h : (check guarded t y).Shown D l (some b)) :
    (check verifying t y).Shown D l (some b) :=
  have ⟨_, _, _, first, rest, e⟩ := shown_bind.1 h
  e ▸ (first.forEach_congr fun e he => by rw [guarded_eq (proper e he)]).bind rest

variable (h : Asking t q₀) (hs : Vouches L stop)
include h hs

/-- Corollary 9.11 (a): the output is that of the given algorithm, or «failure». -/
theorem Asking.sure_queried : (queried stop q₀ t).Sure L.ans fun o => ∀ y, o = some y → t.Out filtAns y.1 :=
  (sure_hosted (serves_query hs h.valid) (by simp)).mono fun _ e y hy => (e y hy).1

/-- At most `q₀` answers are returned. -/
theorem Asking.length_queried : (queried stop q₀ t).Sure L.ans fun o => ∀ y, o = some y → y.2.length ≤ q₀ :=
  (count_hosted (μ := List.length) (serves_query hs h.valid) (by simp)
    (fun _ _ _ _ => sure_queryHost (by rintro _ - _ ⟨⟩; exact le_rfl)) h.count).mono
      fun _ e y hy => (e y hy).trans_eq (zero_add _)

/-- The record consists of queries of the given algorithm with outputs of `stop`. -/
theorem Asking.mem_queried : (queried stop q₀ t).Sure L.ans fun o => ∀ y, o = some y →
    ∀ e ∈ y.2, t.Asked filtAns e.1 ∧ (stop e.1).Out L.ans (some e.2) := by
  refine (sure_hosted (ans := filtAns)
    (I := fun l => ∀ e ∈ l, t.Asked filtAns e.1 ∧ (stop e.1).Out L.ans (some e.2)) ?_ (by simp)).mono
    fun _ e y hy => (e y hy).2
  refine fun q l o hl => sure_queryHost ?_
  rintro r o' _ ⟨⟩
  exact ⟨(hs.sure q (h.valid q o).1 (h.valid q o).2 _ o' r rfl).1, List.forall_mem_cons.2 ⟨⟨o, o'⟩, hl⟩⟩

/-- Corollary 9.11 (a): some query remains unanswered with probability at most `1/2`, as a given query does with
probability at most `1 / (2 q₀)`. -/
theorem Asking.prob_queried : (queried stop q₀ t).prob L (· = none) ≤ 1 / 2 := by
  have tries : (1 / 2 : ℝ≥0∞) ^ Nat.clog 2 (2 * q₀) ≤ (2 * q₀ : ℝ≥0∞)⁻¹ := by
    rw [one_div, ← ENNReal.inv_pow, ENNReal.inv_le_inv]
    exact_mod_cast Nat.le_pow_clog one_lt_two _
  have given q l (asked : t.Asked filtAns q) :
      (queryHost stop (Nat.clog 2 (2 * q₀)) q l).prob L (· = none) ≤ (2 * q₀ : ℝ≥0∞)⁻¹ := by
    refine le_trans ?_ tries
    simpa [queryHost, prob_step_bind, prob_bind_step_pure] using
      prob_tries (hs.fail q (h.valid q asked).1 (h.valid q asked).2)
  refine (prob_hosted_le (serves_query hs h.valid) (by simp) (fun q l asked _ => given q l asked) h.count).trans ?_
  rw [ENNReal.mul_inv (by simp) (by simp), mul_assoc, one_div]
  exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)

/-- Corollary 9.11 (b), with `Checked.out` and `Oracular.brisk_check`: the output passes the verification, with the
answers and the certificates that are returned. -/
theorem Asking.checked_queried :
    (queried stop q₀ t).Sure L.ans fun o => ∀ y, o = some y → Checked t y := by
  classical
  rintro _ o y rfl
  have hl := (sure_hosted (serves_query hs h.valid) (by simp) _ o y rfl).2
  obtain ⟨v, verdicts⟩ := exists_verdicts y.2
  refine ⟨v, verdicts, out_step_bind.2 ?_⟩
  simp only [(all_verdicts verdicts).2 hl, ite_true]
  refine ((replay_hosted (serves_query hs h.valid) (by simp) (R := (· ⊆ y.2)) (T := fun _ l => l = y.2) ?_ o
    (List.Subset.refl _)).2 _ rfl).elim fun _ again => ⟨_, again.1, by simp [again.2]⟩
  rintro q l y' - - out sub
  obtain ⟨r, rfl⟩ := sure_queryHost (P := fun y => ∃ r, y = (r.1, ⟨q, r⟩ :: l))
    (fun r _ _ e => ⟨r, Option.some.inj e.symm⟩) _ out y' rfl
  refine ⟨List.Subset.trans (List.subset_cons_self ..) sub, ?_⟩
  rintro _ rfl
  refine ⟨_, ⟨(), out_tick, ?_⟩, rfl⟩
  have hm := sub List.mem_cons_self
  obtain ⟨r', e⟩ := Option.isSome_iff_exists.1 (List.dlookup_isSome.2 (List.mem_keys_of_mem hm))
  rw [e]
  exact congrArg (fun Y => some (Y, y.2)) ((hl _ hm).eq.trans (hl _ (List.of_mem_dlookup e)).eq.symm)

/-- The algorithm terminates if `t` and `stop` do; the steps are bounded in `Oracular.prompt_queried`. -/
theorem Asking.rounds_queried {T : ℕ} (hT : ∀ x, (stop x).wp (L.fn 0) 1 0 ≤ T) (halts : t.events (.on filtAns) ≠ ⊤) :
    (queried stop q₀ t).wp (L.fn 0) 1 0 ≠ ⊤ := by
  let c : ℝ≥0∞ := Nat.clog 2 (2 * q₀) * (T + 1) + 1
  have hosted : (queried stop q₀ t).wp (L.fn 0) 1 0 ≤ t.wp ((Laws.on filtAns).fn fun _ => c) 1 0 :=
    wp_hosted_le_cost (serves_query hs h.valid) (by simp) (L.good 0)
      fun q _ _ _ => by simpa [queryHost, Pi.zero_def] using wp_tries (hT q)
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by finiteness) halts)
    (hosted.trans (wp_le_mul_events (by simp [c]) fun _ _ => le_rfl))

end

variable {stop : ∀ x : FiltQuery, Alg runSig (Option (x.Chain × x.Cert))}

section Time

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg filtSig (α i)} {n k q₀ : Γ.ι → ℕ}

theorem Feas.guarded {pace : Pace} {e : Γ.ι → Answered} (h : Poly Γ e) :
    Feas Γ (pace := pace) (S := fun _ => noInterface) (fun _ => ⊤) fun i => guarded (e i) := by
  poly [verifyQuery, Poly.un_filtQuery_k, Poly.filtQuery_valid, QL.guarded, verifying]

/-- The algorithms `t i` ask at most `q₀ i` queries of ring degree at most `n i` and rank at most `k i`, in polynomial
time. -/
structure Oracular (Γ : Ctx) {α : Γ.ι → Type} [∀ i, Enc (α i)] (n k q₀ : Γ.ι → ℕ) (t : ∀ i, Alg filtSig (α i)) :
    Prop where
  brisk : Brisk Γ (fun _ => filtAns) t
  within : ∀ i, (t i).Asks filtAns (FiltQuery.Within (n i) (k i))
  queries : PolyU Γ q₀
  pos : ∀ i, 1 ≤ q₀ i
  count : ∀ i, (t i).wp ((Laws.on filtAns).fn 1) 0 0 ≤ q₀ i

local_rules [le] Oracular

/-- The output is rewritten. -/
theorem Oracular.map {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {n k q₀ : Γ.ι → ℕ}
    {t : ∀ i, Alg filtSig (α i)} {f : ∀ i, α i → β i} (h : Oracular Γ n k q₀ t)
    (hf : Poly (Γ.ext α fun i => (t i).Out filtAns) fun p => f p.1 p.2.1) :
    Oracular Γ n k q₀ fun i => (t i).bind fun y => .pure (f i y) :=
  { h with brisk := h.brisk.bind (.pure hf), within i := (h.within i).bind fun _ _ => .pure }

/-- The algorithm is run only if a test holds. -/
theorem Oracular.ite {T : Γ.ι → Prop} [∀ i, Decidable (T i)] {d : ∀ i, α i} (hT : Poly Γ T) (hd : Poly Γ d)
    (queries : PolyU Γ q₀) (pos : ∀ i, 1 ≤ q₀ i)
    (h : Oracular (Γ.sub T) (fun p => n p.1) (fun p => k p.1) (fun p => q₀ p.1) fun p => t p.1) :
    Oracular Γ n k q₀ fun i => if T i then t i else .pure (d i) := by
  refine ⟨.ite hT h.brisk (.pure hd.weakenSub), fun i => ?_, queries, pos, fun i => ?_⟩
  all_goals split_ifs with test
  · exact h.within ⟨i, test⟩
  · exact .pure
  · exact h.count ⟨i, test⟩
  · exact zero_le

theorem Oracular.asking (h : Oracular Γ n k q₀ t) (i) : Asking (t i) (q₀ i) :=
  ⟨h.pos i, h.count i, (h.within i).mono fun _ within => ⟨within.1, within.2.1⟩⟩

variable [∀ i, Enc.Injective (α i)] (h : Oracular Γ n k q₀ t)
include h

omit [∀ i, Enc.Injective (α i)] in
private theorem Oracular.prompt_of_rounds (hs : Certifies stop) (hb : Room Γ n k)
    (hN : PolyU Γ fun i => Nat.clog 2 (2 * q₀ i)) : Long.Prompt Γ fun i => queried stop (q₀ i) (t i) := by
  let _ : Enc filtSig.Query := ⟨InterfaceCode.q⟩
  have timed := hs.promptIn (Γ.query (fun _ => filtSig) fun i x => (t i).Asked filtAns x) (fun p => p.2.1)
    (fun p => (h.asking _).valid _ p.2.2) .var
    (hb.weaken.mono (fun p => (h.within _ _ p.2.2).2.2.1) fun p => (h.within _ _ p.2.2).2.2.2)
  have serves i := serves_query (N := Nat.clog 2 (2 * q₀ i)) hs.answers (h.asking i).valid
  refine .of_parts ?_ timed h.brisk.asks fun i _ asks => asks_hosted (serves i) (by simp) fun q _ o _ =>
    .step_bind ((asks q o).tries.bind fun _ _ => .step_bind .pure)
  have tr := Feas.tries hN.weaken timed.brisk
  obtain ⟨_, hT, cost⟩ := tr.events
  obtain ⟨T, hT, le'⟩ := hT.of_ext h.brisk.asks
  obtain ⟨_, hm, small⟩ := tr.small
  obtain ⟨m, hm, le⟩ := hm.of_ext h.brisk.asks
  obtain ⟨A, hA, asks⟩ := h.brisk.asks
  refine Brisk.hosted h.brisk serves (by simp) .nil (hA.add hm) ?_
    (.step_bind Poly.var.weaken (tr.feas.weaken.bind (.step_bind .var (.pure (.option_map .var
      (Poly.var.fst.mk (.cons (PolyT.cons ?_ Poly.var) (.weaken (.weaken .var))))))))) (fun _ _ _ => trivial) hT
    fun i q _ o _ => (cost ⟨i, q, o⟩).trans (Nat.cast_le.2 (le' i q o))
  · rintro i q l o - _ ⟨_, -, _ | r, o', _, e, rfl⟩ _ <;> rw [out_step.1 e] <;> rintro ⟨⟩
    have h₁ : leafCount q ≤ A i := asks i q o
    have h₂ : leafCount r ≤ m i := (Nat.le_add_left ..).trans ((small ⟨i, q, o⟩ _ o').trans (le i q o))
    change leafCount q + leafCount r + leafCount l ≤ _
    omega
  · poly

omit [∀ i, Enc.Injective (α i)] in
/-- The steps of the quantum algorithm, in every execution; the number `⌈lg (2 q₀)⌉` is computed once. -/
theorem Oracular.prompt_queried (hs : Certifies stop) (hb : Room Γ n k) :
    Long.Prompt Γ fun i => queried stop (q₀ i) (t i) :=
  have rounds := (Poly.const 2).un_clog ((Poly.const 2).nat_mul h.queries.toPoly)
  have held := (h.le (Ctx.Le.refl.ext (P := fun i x => x = UnaryNumber.mk (Nat.clog 2 (2 * q₀ i))))).prompt_of_rounds hs
    hb.weaken (Poly.var.congr fun p => p.2.2)
  (held.le (Ctx.Le.refl.cut rounds fun _ => by rfl) :)

/-- The verification takes polynomial time, on all outputs and records. -/
theorem Oracular.brisk_check :
    Brisk (Γ.all fun i => α i × List Answered) (fun _ => ⊤) fun p =>
      check (S := noInterface) guarded (t p.1) p.2.1 := by
  classical
  have hl : Poly (Γ.all fun i => α i × List Answered) fun p => p.2.1.2 := Poly.var.snd
  have hy : Poly (Γ.all fun i => α i × List Answered) fun p => p.2.1.1 := Poly.var.fst
  have replay {Δ : Ctx} {P Q} : Feas ((Δ.ext (fun _ => FiltQuery) P).ext (fun _ => List Answered) Q) (fun _ => ⊤)
      fun p => replayHost (S := noInterface) p.1.2.1 p.2.1 :=
    Feas.tick.bind (.pure (.option_map (.list_dlookup (.weaken (.weaken .var)) (.weaken .var)) (by poly)))
  refine (Feas.mapA hl (.guarded .var)).bind (.step_bind .var <| .ite (Poly.var.list_all .var).eq_true (.bind
    (Brisk.hosted (m := fun _ => 0) h.brisk.weaken⁺
      (fun p q s _ now o out r e => (serves_replay (t := .ask q) (fun e he _ => (all_verdicts p.1.2.2).1 p.2 e he)
        q s rfl now o out r e).imp_left And.left) (fun _ => rfl) hl.weaken⁺ (.const 0) ?_
      (replay.congr fun _ => rfl)
      (fun _ _ _ => trivial) (.const 1) fun _ _ _ _ _ => wp_tick_le.trans_eq (by simp))
    (by poly)) (.pure (.const false)))
  · rintro p q l - - _ ⟨_, -, rfl⟩ r e
    obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact le_rfl

end Time

end QL
