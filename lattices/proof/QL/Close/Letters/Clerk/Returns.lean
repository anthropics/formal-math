/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Logged
public import QL.Close.Letters.Clerk.Asked
import QL.Close.Short.AskWord
import QL.Host.Device.Formats
public import PaperDetails.P02.Subroutine
import QL.Machine.Recorded.Determined

/-! # The calls of a program on letters, and what it returns if they are answered well -/

public section

namespace QL.Common.Letter

open Alg Crypto Machine
open scoped ENNReal

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] {L : OracleClass I O} {u : I → ℕ}

/-- The words are those of letters, and no answer is broken off. -/
@[expose] def Orderly (log : Log) : Prop :=
  ∀ e earlier, e :: earlier <:+ log → e.1 = wordOf (bit e.1) ∧ (bit e.1 ≠ none → (pending earlier).2 = [])

private theorem Orderly.cons {log : Log} {a c} (h : Orderly log) (fresh : c ≠ none → (pending log).2 = []) :
    Orderly ((wordOf c, a) :: log) :=
  forall_suffix_cons h (by rw [bit_wordOf]; exact ⟨rfl, fresh⟩)

private theorem leads_orderly {t : Alg (Ask I O) γ} :
    Leads L u ⊤ ((t.subst chat).Shown lettersSeen) (fun log => AtRest log ∧ Orderly log)
      fun _ log => AtRest log ∧ Orderly log := by
  induction t with
  | pure a => exact .pure fun _ => id
  | ask q =>
    obtain n | y := q
    · exact .quiet (fun _ _ => logOf_toss) fun _ _ _ _ => id
    · exact leads_exchange (y := y) trivial (fun _ _ _ fresh now => now.cons fun _ => fresh)
        (fun _ _ _ _ _ now => now.cons (absurd rfl)) fun _ _ _ _ _ now => now.cons (absurd rfl)
  | note v => exact .quiet (fun _ _ => logOf_note) fun _ _ _ _ => id
  | bind t k ih ih' => exact .bind ih ih'
  | loop b s ih =>
    exact .loop (inv := fun _ log => AtRest log ∧ Orderly log)
      (fun s => (ih s).imp (by rintro (_ | _) _ <;> exact id)) s

section
variable {β : Type} [Enc β] {L : OracleClass I fun _ => β}

theorem leads_call {calls : List (I × Option β)} (y : I) :
    Leads L u ⊤ ((exchange (O := fun _ => β) y).Shown lettersSeen) (AreCalls calls)
      fun o => AreCalls ((y, o) :: calls) :=
  leads_exchange trivial (fun _ _ _ _ now => by simpa [endedCalls, bit_wordOf] using now)
    (fun _ _ _ _ e now => by simpa [endedCalls, e] using now)
    fun _ _ sent e _ now => by simpa [endedCalls, bit_wordOf, e, sent] using now

/-- The calls of an execution as pairs. -/
@[expose] def pairs (h : History (askSig I fun _ => β)) : List (I × Option β) := h.map fun c => (c.1, c.2)

/-- The exchanges are the calls of the execution. -/
private theorem leads_calls {t : Alg (askSig I fun _ => β) γ} {h} :
    Leads L u ⊤ ((t.subst exchange).Shown lettersSeen) (AreCalls (pairs h)) fun a log =>
      ∃ h', (t.logged h).Out ⊤ (a, h') ∧ AreCalls (pairs h') log := by
  induction t generalizing h with
  | pure a => exact .pure fun _ now => ⟨h, rfl, now⟩
  | ask y => exact (leads_call y).imp fun a _ now => ⟨_, ⟨a, trivial, rfl⟩, now⟩
  | note v => exact .quiet (fun _ _ => logOf_note) fun _ _ _ _ now => ⟨h, ⟨(), rfl, rfl⟩, now⟩
  | bind t k ih ih' =>
    exact .bind ih fun a => .each fun log ⟨h', out, now⟩ =>
      ((ih' a).at log now).imp fun _ _ ⟨h'', out', now'⟩ => ⟨h'', ⟨_, out, out'⟩, now'⟩
  | loop b s ih =>
    refine .start (.loop (inv := fun s' log => ∃ h', Reach ⊤ (fun p => ((b p.1).logged p.2).bind fun r =>
      .pure (r.1.map (·, r.2) (·, r.2))) (s, h) (s', h') ∧ AreCalls (pairs h') log)
      (fun s' => .each fun log ⟨h', reach, now⟩ => ((ih s').at log now).imp ?_) s) fun _ now => ⟨h, .refl, now⟩
    rintro (s'' | a) _ ⟨h'', out, now'⟩
    exacts [⟨h'', reach.tail ⟨_, out, rfl⟩, now'⟩, ⟨h'', ⟨_, reach, _, out, rfl⟩, now'⟩]

end

variable [Enc γ] {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {t : Alg (Ask I O) γ}

/-- A run that ends is orderly, and no message is under way. -/
private theorem orderly (h : ByLetters P x L t) {𝒪 T r k}
    (run : r ∈ runsWith (ar := oracleAndCoin (64 * 1)) P [(wordsOf x).length] T (wordsOf x) 𝒪 0) (ends : r.weight ≠ 0)
    (kept : AnswersFit L (fun _ => k) r.side.base.log) :
    AtRest r.side.base.log ∧ Orderly r.side.base.log :=
  have ⟨_, y, shown, _, _, same⟩ := h.shown (fun _ => le_rfl) run ends kept
  same ▸ (leads_orderly.whole ⟨rfl, by simp [Orderly]⟩ (same ▸ kept) shown).2 y rfl

theorem returns_of_shown {Q : BitwiseOracleProgram} {L₀ v} {good : γ → Prop} {after} (h : Q.Confers v x L₀ t)
    (le : ∀ q, L q ⊆ L₀ q) (sure : t.Sure (possible L) good)
    (last : ∀ l y, (t.subst chat).Shown lettersSeen l (some y) → after y (logOf (l.map (·.1)))) :
    Q.Returns x L good after := by
  intro k T 𝒪 r run halted kept
  obtain ⟨l, y, shown, -, side, log⟩ := h.executes.shown le run (weight_ne_zero h.classical run halted) kept
  refine ⟨y, sure y (out_of_shown shown (log ▸ kept)), log ▸ last l y shown, fun m long r' run' => ?_⟩
  obtain ⟨r₁, run₁, halted₁, side₁, -⟩ := Tape.exists_reread m run
  obtain ⟨_, only, -⟩ := runsWith_classical h.classical _ T _ 𝒪 m
  obtain rfl : r' = r₁ := (List.mem_singleton.1 (only ▸ run')).trans (List.mem_singleton.1 (only ▸ run₁)).symm
  obtain ⟨l', y', shown', spelt, side', -⟩ :=
    h.executes.shown le run' (weight_ne_zero h.classical run' (halted₁ ▸ halted)) (side₁ ▸ kept)
  obtain ⟨rfl, -⟩ := Machine.firm_askDisplay _ _ _ shown shown' (r := []) (r' := []) (by rw [side, side', side₁])
  exact spelt long

/-- A program that executes a text returns what the text returns. -/
theorem returns {Q : BitwiseOracleProgram} {L₀ v} {good : γ → Prop} (h : Q.Confers v x L₀ t) (le : ∀ q, L q ⊆ L₀ q)
    (sure : t.Sure (possible L) good) : Q.Returns x L good :=
  returns_of_shown h le sure fun _ _ _ => trivial

/-- Moreover its calls are those of an execution of the text with this output. -/
theorem returns_calls {β : Type} [Enc β] {Q : BitwiseOracleProgram} {L L₀ : OracleClass I fun _ => β} {v}
    {t : Alg (askSig I fun _ => β) γ} (h : Q.Converses v x L₀ t) (le : ∀ q, L q ⊆ L₀ q)
    {run : List (I × Option β) → γ → Prop} (runs : ∀ y calls, (t.logged []).Out ⊤ (y, calls) → run (pairs calls) y) :
    Q.Returns x L ⊤ fun y log => ∃ calls, AreCalls calls log ∧ run calls y := by
  refine returns_of_shown h le (fun _ _ => trivial) fun l y shown => ?_
  rw [Alg.inr, subst_subst] at shown
  obtain ⟨calls, out, are⟩ :=
    ((leads_calls (L := fun _ => .univ) (h := [])).whole ⟨rfl, .nil⟩ (kept_univ _) shown).2 y rfl
  exact ⟨_, are, runs y calls out⟩

/-! ## The probability that some answer is wrong -/

section
variable {K : AnswerLaw (64 * 1)} {Q : ℕ} {e : ℝ≥0∞} {tr : Transcript ar}

/-- A function of the exchanges that does not grow on average bounds the mean at the end. -/
private theorem mean_le_start (classical : P.classical) {ps T input m} {Φ : Transcript ar → ℝ≥0∞}
    (step : ∀ tr o q, ∑ a, K.law tr o q a * Φ (⟨o, q, a⟩ :: tr) ≤ Φ tr) :
    (K.law.mean (m := m) P ps T input fun r => Φ r.side) ≤ Φ [] := by
  refine OracleLaw.mean_le_avg.trans ((Tape.avg_le_worth fun _ _ _ tr => Φ tr).trans ?_)
  have tree := Prog.Classical.tree (Θ := ar.qsig) (w := 0) (pc := 0) (C := .start ps input) classical T
  generalize P.tree ar.qsig 0 0 (.start ps input) T = c, ([] : Transcript ar) = tr at tree ⊢
  induction c, tree using Comp.Classical.effect_induction generalizing tr with
  | done => rfl
  | abort => exact zero_le
  | call _ _ _ _ ih => exact (Finset.sum_le_sum fun a _ => mul_le_mul_right (ih a _) _).trans (step ..)

open Classical in
variable (L) in
/-- One if the string `l` is not a possible answer to the query `s`. -/
private noncomputable def wrong (s l : List Bool) : ℝ≥0∞ := if Answers L s l then 0 else 1

variable (L K) in
/-- The probability that the answer under way will be wrong. -/
private noncomputable def risk (tr : Transcript ar) : ℝ≥0∞ :=
  ∑' l, answerProbability K tr l * wrong L (pending tr.base.log).1 ((pending tr.base.log).2 ++ l)

open Classical in
variable (L) in
/-- One if a wrong answer has ended. -/
private noncomputable def failed (log : Log) : ℝ≥0∞ := if Ended L log then 0 else 1

variable (L K Q e) in
/-- What has failed, the risk of the answer under way, and `e` for each of the `Q` answers that has not begun. -/
private noncomputable def owed (tr : Transcript ar) : ℝ≥0∞ :=
  failed L tr.base.log + if (pending tr.base.log).2 = [] then (Q - answered tr.base.log : ℕ) * e
    else risk L K tr + (Q - (answered tr.base.log + 1) : ℕ) * e

private theorem failed_cons {log : Log} {q a} : failed L ((q, a) :: log) ≤
    failed L log + if bit q = none ∧ bit a = none then wrong L (pending log).1 (pending log).2 else 0 := by
  by_cases before : Ended L log
  swap
  · exact le_add_right (by rw [failed, failed, ite_eq_right before]; split <;> simp)
  by_cases after : Ended L ((q, a) :: log)
  · simp [failed, after]
  rw [ite_eq_left (by_contra fun going => after (before.cons fun fetch done => (going ⟨fetch, done⟩).elim)), wrong,
    ite_eq_right fun right => after (before.cons fun _ _ => right)]
  simp [failed, after]

private theorem owed_send {q b} (sends : bit q = some b) (fresh : (pending tr.base.log).2 = []) (a) :
    owed L K Q e (⟨some none, q, a⟩ :: tr) ≤ owed L K Q e tr := by
  have desk : (pending ((q, a) :: tr.base.log)).2 = [] := by simp [pending, sends]
  have count : answered ((q, a) :: tr.base.log) = answered tr.base.log := by simp [answered, sends]
  rw [owed, log_cons, ite_eq_left desk, count, owed, ite_eq_left fresh]
  exact add_le_add_left (failed_cons.trans_eq (by simp [sends])) _

private theorem owed_fetch : ∑ a, K tr (fetch _) a * owed L K Q e (⟨some none, fetch _, a⟩ :: tr) ≤
    failed L tr.base.log + (risk L K tr + (Q - (answered tr.base.log + 1) : ℕ) * e) := by
  have fetches : bit (fetch (64 * 1)) = none := bit_wordOf none
  have total (c : ℝ≥0∞) : ∑' a, K tr (fetch _) a * c = c := (K tr _).tsum_mul_const c
  rw [risk, tsum_spells, ← total (failed ..), ← total (_ * e), ← ENNReal.tsum_add, ← ENNReal.tsum_add, tsum_fintype]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_right ?_ _
  rw [owed, risk, log_cons]
  obtain ends | ⟨b, more⟩ := Option.eq_none_or_eq_some (bit a)
  · have desk : (pending ((fetch _, a) :: tr.base.log)).2 = [] := by simp [pending, fetches, ends]
    have count : answered ((fetch _, a) :: tr.base.log) = answered tr.base.log + 1 := by
      simp [answered, fetches, ends]
    rw [ite_eq_left desk, count, ← add_assoc, ends]
    exact add_le_add_left (failed_cons.trans_eq (by simp [fetches, ends])) _
  · have desk : pending ((fetch _, a) :: tr.base.log) = ((pending tr.base.log).1, (pending tr.base.log).2 ++ [b]) := by
      simp [pending, fetches, more]
    have count : answered ((fetch _, a) :: tr.base.log) = answered tr.base.log := by simp [answered, more]
    rw [desk, ite_eq_right (by simp), count, more]
    exact add_le_add (failed_cons.trans_eq (by simp [more])) (by simp)

/-- The risk of an answer that begins is what the solutions leave. -/
private theorem risk_le [Enc.Injective I] [∀ y, Enc.Injective (O y)] {A : Search I O} {q} {e : ℝ}
    (sent : pending tr.base.log = (bitsOf q, []))
    (solved : .ofReal (1 - e) ≤ ∑' y : {y // A.IsSolution q y}, answerProbability K tr (bitsOf y.1)) :
    risk (A.spec 1) K tr ≤ .ofReal e := by
  classical
  let right (l : List Bool) : ℝ≥0∞ := if wrong (A.spec 1) (bitsOf q) l = 0 then 1 else 0
  have solutions : ∑' y : {y // A.IsSolution q y}, answerProbability K tr (bitsOf y.1) ≤
      ∑' l, answerProbability K tr l * right l := by
    refine le_trans (ENNReal.tsum_le_tsum fun y => le_of_eq ?_) (ENNReal.tsum_comp_le_tsum_of_injective
      (f := fun y : {y // A.IsSolution q y} => bitsOf y.1) (bitsOf_injective.comp Subtype.val_injective) _)
    rw [show right (bitsOf y.1) = 1 from ite_eq_left (ite_eq_left fun q' same => ?_)]
    · exact (mul_one _).symm
    obtain rfl := bitsOf_injective same
    refine read_bitsOf y.1 ▸ ⟨.pure _, fun _ => ?_, (PMF.mem_support_pure_iff ..).2 rfl⟩
    exact ((PMF.pr_pure ..).trans (ite_eq_left ⟨_, rfl, y.2⟩)).ge
  refine ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top ((add_le_add_right (solved.trans solutions) _).trans
    (le_trans ?_ (ENNReal.ofReal_add_le (p := e) (q := 1 - e))))
  rw [risk, sent, ← ENNReal.tsum_add, add_sub_cancel, ENNReal.ofReal_one]
  refine (ENNReal.tsum_le_tsum fun l => ?_).trans (tsum_spells_le_one (K := K) (tr := tr))
  simp only [← mul_add, List.nil_append, right, wrong]
  split <;> simp

private theorem answered_lt {z earlier : Log} {e} (last : e :: earlier <:+ z) (fetch : bit e.1 = none)
    (order : Orderly z) : answered earlier < answered z ∨ answered earlier = answered z ∧ (pending z).2 ≠ [] := by
  induction z with
  | nil => simp at last
  | cons e' z ih =>
    obtain same | before := List.suffix_cons_iff.1 last
    · obtain ⟨rfl, rfl⟩ := List.cons.inj same
      cases more : bit e.2 <;> simp [answered, pending, fetch, more]
    obtain lt | ⟨same, going⟩ := ih before fun e l h => order e l (h.trans (List.suffix_cons ..))
    · exact .inl (lt.trans_le (by simp [answered, List.countP_cons]))
    · have fetch' : bit e'.1 = none := by_contra fun sends => going ((order e' z List.suffix_rfl).2 sends)
      cases more : bit e'.2 <;> simp [answered, pending, fetch', more] at same ⊢ <;> omega

end

/-- If each call is answered wrongly with probability at most `e`, then all of at most `Q` answers are right except
with probability `Q e`. -/
theorem findsIfSolved [Enc.Injective I] [∀ y, Enc.Injective (O y)] [Enc.Injective γ] {R : BitwiseOracleProgram} {v}
    {A : Search I O} {ok} {Q : ℕ} {e : ℝ} {good good₀ : γ → Prop} (he : 0 ≤ e) (h : R.Confers v x (fun _ => .univ) t)
    (over : R.RunsOver (O := O) v x (fun _ => .univ) ok Q) (finds : R.Finds (O := O) x (fun _ => .univ) 1 good₀)
    (right : R.Returns x (A.spec 1) good) : R.FindsIfSolved x A (1 - e) (1 - Q * e) good := by
  classical
  intro K speaks solved
  suffices ∀ T, (K.law.prob (m := T) R.prog [(wordsOf x).length] T (wordsOf x)
      fun r => r.side.log = [] ∧ ∃ y, good₀ y ∧ Says r.out y) ≤ (K.law.prob (m := T) R.prog [(wordsOf x).length] T
        (wordsOf x) fun r => r.side.log = [] ∧ ∃ y, good y ∧ Says r.out y) + Q * .ofReal e by
    have one : _ ≤ (⨆ T, K.law.prob (m := T) R.prog [(wordsOf x).length] T (wordsOf x)
        fun r => r.side.log = [] ∧ ∃ y, good y ∧ Says r.out y) + Q * .ofReal e :=
      (finds.2 K speaks).trans (iSup_le fun T => (this T).trans (add_le_add (le_iSup_of_le T (by rfl)) le_rfl))
    have pos : 0 ≤ (Q : ℝ) := Q.cast_nonneg
    rw [ENNReal.ofReal_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul pos] at one
    rw [ENNReal.ofReal_sub _ (mul_nonneg pos he), ENNReal.ofReal_one]
    exact tsub_le_iff_right.2 one
  intro T
  let ends (z : Transcript ar) : Prop :=
    z.log = [] ∧ ∃ 𝒪, ∃ r ∈ runsWith R.prog [(wordsOf x).length] T (wordsOf x) 𝒪 0, r.halted ∧ r.side = z
  let Φ (tr : Transcript ar) : ℝ≥0∞ := if K.law.chance tr = 0 then ⊤
    else if ∃ z, ends z ∧ tr <:+ z then owed (A.spec 1) K Q (.ofReal e) tr else 0
  have step tr o q : ∑ a, K.law tr o q a * Φ (⟨o, q, a⟩ :: tr) ≤ Φ tr := by
    by_cases live : K.law.chance tr = 0
    · exact le_top.trans_eq (ite_eq_left live).symm
    have child a : K.law tr o q a * Φ (⟨o, q, a⟩ :: tr) ≤ K.law tr o q a *
        if ∃ z, ends z ∧ ⟨o, q, a⟩ :: tr <:+ z then owed (A.spec 1) K Q (.ofReal e) (⟨o, q, a⟩ :: tr) else 0 := by
      obtain zero | pos := eq_or_ne (K.law tr o q a) 0
      · simp [zero]
      · exact mul_le_mul_right (ite_eq_right (mul_ne_zero live pos)).le _
    refine (Finset.sum_le_sum fun a _ => child a).trans ?_
    by_cases more : ∃ a z, ends z ∧ ⟨o, q, a⟩ :: tr <:+ z
    swap
    · exact (Finset.sum_eq_zero fun a _ => by rw [ite_eq_right fun h => more ⟨a, h⟩, mul_zero]).trans_le zero_le
    obtain ⟨a₀, _, ⟨quiet, 𝒪, r, run, halted, rfl⟩, last⟩ := more
    have before : tr <:+ r.side := (List.suffix_cons ..).trans last
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_right (by split <;> simp) _ : _ ≤ ∑ a, K.law tr o q a *
      owed (A.spec 1) K Q (.ofReal e) (⟨o, q, a⟩ :: tr)).trans
        (le_trans ?_ ((ite_eq_right live).trans (ite_eq_left ⟨_, ⟨quiet, 𝒪, r, run, halted, rfl⟩, before⟩)).ge)
    obtain _ | _ | ⟨⟨⟩⟩ := o
    · obtain ⟨z, whole⟩ := last
      simp [← whole, Transcript.log] at quiet
    have called := solved T 𝒪 r run halted tr q a₀ last
    have last : (q, a₀) :: tr.base.log <:+ r.side.base.log :=
      log_cons tr q a₀ ▸ (show (Transcript.base _).log <:+ r.side.base.log from (last.filterMap _).filterMap _)
    have weight := weight_ne_zero h.classical run halted
    obtain ⟨rest, order⟩ := orderly h.executes run weight (kept_univ _)
    obtain ⟨spelled, few⟩ := (over.2 _ T 𝒪 r run (kept_univ _)).2 weight
    obtain ⟨word, fresh⟩ := order _ _ last
    obtain fetches | ⟨b, sends⟩ := Option.eq_none_or_eq_some (bit q)
    swap
    · refine (Finset.sum_le_sum fun a _ => mul_le_mul_right (owed_send sends (fresh (by simp [sends])) a) _).trans ?_
      exact ((tsum_fintype _).symm.trans ((K tr q).tsum_mul_const _)).le
    obtain rfl : q = fetch _ := word.trans (fetches ▸ rfl)
    refine owed_fetch.trans (add_le_add_right ?_ _)
    split
    swap
    · rfl
    obtain ⟨y, -, sent⟩ := spelled _ _ last fetches
    have lt : answered tr.base.log < Q :=
      ((answered_lt last fetches order).resolve_right fun h => h.2 (rest ▸ rfl)).trans_le few
    have desk : pending tr.base.log = (bitsOf y, []) := Prod.ext sent ‹_›
    refine (add_le_add_left (risk_le desk (called fetches live y desk)) _).trans_eq ?_
    rw [show Q - answered tr.base.log = 1 + (Q - (answered tr.base.log + 1)) by omega, Nat.cast_add, add_mul,
      Nat.cast_one, one_mul]
  have start : Φ [] ≤ Q * .ofReal e := by
    simp only [Φ, OracleLaw.chance, one_ne_zero, ite_false]
    split
    · simp [owed, failed, Ended, pending, answered, Transcript.base, Transcript.log]
    · exact zero_le
  refine le_trans ?_ (OracleLaw.mean_add_le.trans
    (add_le_add_right ((mean_le_start (m := T) h.classical step).trans start) _))
  rw [OracleLaw.prob, OracleLaw.mean_classical h.classical, OracleLaw.mean_classical h.classical]
  refine ENNReal.tsum_le_tsum fun z => ?_
  obtain zero | live := eq_or_ne (K.law.chance z) 0
  · simp [zero]
  refine mul_le_mul_right (iSup_mono fun 𝒪 => iSup_mono fun r => iSup_mono fun run => iSup_mono ?_) _
  rintro ⟨halted, rfl⟩
  split
  swap
  · exact zero_le
  obtain ⟨quiet, y, -, told⟩ := ‹_ ∧ _›
  obtain ⟨r₀, run₀, halted₀, side₀, -⟩ := Tape.exists_reread 0 run
  by_cases fine : Ended (A.spec 1) r.side.base.log
  · obtain ⟨y', hy', -, told'⟩ := right _ T 𝒪 r₀ run₀ (halted₀ ▸ halted) (side₀ ▸ fine.kept)
    obtain ⟨r₁, run₁, -, -, same⟩ := Tape.exists_reread (T + bitSize y' + 1) run
    obtain rfl : y = y' := (told.widen (by omega) fun i lt => same i lt (by omega)).unique (told' _ (by omega) r₁ run₁)
    exact le_add_right (ite_eq_left ⟨quiet, y, hy', told⟩).ge
  · refine le_add_left (le_trans ?_ ((ite_eq_right live).trans
      (ite_eq_left ⟨_, ⟨quiet, 𝒪, r₀, run₀, halted₀ ▸ halted, side₀⟩, List.suffix_rfl⟩)).ge)
    exact le_add_right (ite_eq_right fine).ge

end QL.Common.Letter
