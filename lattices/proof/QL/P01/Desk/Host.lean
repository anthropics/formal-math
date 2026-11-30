/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Desk.Values
import QL.Close.Letters.Clerk.Mean
import QL.Machine.Recorded.TraceSide
import QL.Machine.Runs.Markov
public import QL.Close.Long.Raw
import QL.Tree.Bits

/-! # The host with a desk solves the problem of its first guest (paper 1, Lemma 23.3 on the machine) -/

public section

open scoped ENNReal

namespace QL.Common

open Crypto Crypto.Comp Letter Tape ITree Machine.Desk
open Prog (Store awt)

section
variable {I α β γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc β] {L L' : OracleClass I O} {u : I → ℕ}
  {ok : I → Prop} {P : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {good : β → Prop} {N : ℝ≥0∞}

theorem SolvesByLetters.mono (h : SolvesByLetters P x L L' u ok good N) {ok' : I → Prop} {good' : β → Prop} {N'}
    (asked : ∀ y, ok y → ok' y) (out : ∀ y, good y → good' y) (le : N ≤ N') :
    SolvesByLetters P x L L' u ok' good' N' :=
  ⟨h.classical, h.sure.imp fun _ sure 𝒪 T m r run kept => (sure 𝒪 T m r run kept).imp
    (fun spelled e earlier last fetch => (spelled e earlier last fetch).imp fun y => .imp_left (asked y))
    fun ends halted => (ends halted).imp_right (.imp fun y => .imp_left (out y)), fun K speaks kept =>
      ⟨(h.steps K speaks kept).terminates, fun T => ((h.steps K speaks kept).steps T).trans le⟩⟩

/-- A bound for answers of `u y` bits holds for shorter ones. -/
theorem VegasByLetters.anti (h : VegasByLetters P x L u N) {u' : I → ℕ} (le : ∀ y, u' y ≤ u y) :
    VegasByLetters P x L u' N := fun K speaks kept => h K speaks fun t possible e earlier y last fetch sent => by
  have := kept t possible e earlier y last fetch sent
  cases more : bit e.2 <;> rw [more] at this
  exacts [this, this.trans_le (le y)]

/-- A program that executes a text solves what the text solves, if the solutions are short. -/
theorem SolvesByLetters.of_text {t : Alg (Ask I O) β} (classical : P.classical) (executes : ByLetters P x L t)
    (begun : BegunByLetters P x L t) (asks : t.Asks (possible L) (Sum.elim ⊤ ok)) (out : t.Sure (possible L) good)
    (steps : VegasByLetters P x L' u N) {b : ℕ} (short : ∀ y, good y → bitSize y < b) :
    SolvesByLetters P x L L' u ok good N := by
  refine ⟨classical, ⟨b, fun 𝒪 T m r run ⟨u, kept⟩ => ⟨?_, fun halted => ?_⟩⟩, steps⟩
  · obtain ⟨r', run', -, side, -⟩ := exists_reread 0 run
    exact side ▸ begun.asksOnly asks 𝒪 T r' run' ⟨u, side ▸ kept⟩
  · obtain ⟨l, y, shown, spelt, -, log⟩ :=
      executes.shown (fun _ => le_rfl) run (weight_ne_zero classical run halted) kept
    obtain ⟨rest, final⟩ := ((leads_chat asks).whole rfl (log ▸ kept) shown).2 y rfl
    exact ⟨log ▸ rest, y, out y final, short y (out y final), spelt⟩

private theorem begun_le (A : I → Prop) (log : Log) : begun A log ≤ log.length := by
  induction log with
  | nil => rfl
  | cons e log ih => rw [begun, List.length_cons]; split <;> omega

private theorem mean_count_le {W : ℕ} {K : AnswerLaw W} {ps input} (vegas : K.law.LasVegas P ps input N)
    {count : List (BitVec W × BitVec W) → ℕ} (few : ∀ log, count log ≤ log.length) (T) :
    (K.law.mean (m := 0) P ps T input fun r => count r.side.base.log) ≤ N := by
  have priced (x : Transcript (oracleAndCoin W)) : x.base.log.length ≤ price x := by
    induction x with
    | nil => simp [Transcript.base, Transcript.log]
    | cons e x ih =>
      obtain ⟨_ | _ | ⟨⟨⟩⟩, _, _⟩ := e <;> rw [price_cons] <;> simp [Transcript.base, Transcript.log] at ih ⊢ <;> omega
  have classical := vegas.terminates.classical
  refine le_trans ?_ (vegas.steps T)
  rw [OracleLaw.mean_eq_avg classical, OracleLaw.mean_eq_avg classical]
  refine (avg_eq_val_cutRun (m := 0) fun _ _ _ (x : Transcript (oracleAndCoin W)) => (count x.base.log : ℕ)).trans_le
    (le_trans (Tape.val_mono good_drawn (fun _ ⟨o, _⟩ _ μ => ?_) _) (avg_eq_val_cutRun (m := 0) fun _ k _ _ => k).ge)
  cases o <;> simp only [Option.elim, le_refl]
  split
  exacts [Nat.cast_le.2 ((few _).trans ((priced μ.1).trans le_add_self)), le_rfl]

/-- A call is a step. -/
theorem VegasByLetters.calls (h : VegasByLetters P x L' u N) (A : I → Prop) : CallsByLetters P x L' u A N :=
  fun K speaks kept => mean_count_le (h K speaks kept) (begun_le A)

/-! ## Fees for the messages that are answered -/

variable {fee : List Bool → ℝ≥0∞} {fine : List Bool → Prop}

open Classical in
variable (L' u fee fine) in
/-- As `trayFn`; the first fetch after the bits `s` costs `fee s`. -/
private noncomputable def feeFn : FnT (callSig ar.qsig) Tray
  | ⟨none, q⟩, g, tray => trayFn L' u fine ⟨none, q⟩ g tray
  | ⟨some none, q⟩, g, tray =>
      (if bit q = none ∧ tray.2 = none then fee tray.1 else 0) + trayFn L' u fine ⟨some none, q⟩ g tray

private theorem good_feeFn : (feeFn L' u fee fine).Good ⊤ := .of_apply (by
  rintro ⟨_ | _ | ⟨⟨⟩⟩, q⟩ f g c le tray
  · exact good_trayFn.le_apply (E := trayFn L' u fine) ⟨none, q⟩ f g c le tray
  · exact (add_le_add_right (good_trayFn.le_apply _ f g c le tray) _).trans_eq (add_left_comm ..))

private theorem defers_feeFn (ne : ∀ s, (messages L' u s).Nonempty) : Defers 1 (feeFn L' u fee fine) := by
  rintro ⟨_ | _ | ⟨⟨⟩⟩, q⟩ c f tray
  · exact defers_trayFn (fine := fine) ne ⟨none, q⟩ ..
  · exact (add_left_comm ..).trans_le (add_le_add_right (defers_trayFn ne ..) _)

open Classical in
variable (fee) in
/-- The fees of the messages whose answers have been begun. -/
private noncomputable def paid : Log → ℝ≥0∞
  | [] => 0
  | e :: log => paid log + if bit e.1 = none ∧ (pending log).2 = [] then fee (pending log).1 else 0

/-- The result comes with the exchanges. -/
private def tracked : Comp ar.qsig γ → Transcript ar → Comp ar.qsig (γ × Transcript ar)
  | .done a, x => .done (a, x)
  | .ask (.call o) q k, x => .ask (.call o) q fun a => tracked (k a) (⟨o, q, a⟩ :: x)
  | .ask e q k, x => .ask e q fun a => tracked (k a) x

variable {t : Comp ar.qsig γ} (ht : t.Classical) (total : t.Total)
include ht total

private theorem plain_tracked (z) : (tracked t z).Classical ∧ (tracked t z).Total := by
  induction t, ht, total using Classical.total_induction generalizing z with
  | done => exact ⟨trivial, .done trivial⟩
  | call o q k _ _ ih => exact ⟨fun a => (ih a _).1, .ask ⟨0⟩ fun a => (ih a _).2⟩

private theorem side_tracked {𝒪 R B z b} (mem : b ∈ branches 𝒪 R (tracked t z) B z) :
    ∃ b' ∈ branches 𝒪 R t B z, b'.2.2 = b.2.2 := by
  induction t, ht, total using Classical.total_induction generalizing z with
  | done => cases List.mem_singleton.1 mem; exact ⟨_, List.mem_singleton.2 rfl, rfl⟩
  | call o q k _ _ ih => exact ih _ mem

private theorem val_tracked {K : OracleLaw ar} (f : γ × Transcript ar → ℝ≥0∞) (z) :
    val (logged K) (tracked t z) (fun p _ => f p) z = val (logged K) t (fun a y => f (a, y)) z := by
  induction t, ht, total using Classical.total_induction generalizing z with
  | done => rfl
  | call o q k _ _ ih => exact tsum_congr fun a => congrArg _ (ih a _)

private theorem val_feeFn_le (ne : ∀ s, (messages L' u s).Nonempty) (f : γ → ℝ≥0∞) {z : Transcript ar} {tray : Tray}
    (sent : (pending z.base.log).1 = tray.1) (fresh : tray.2 = none → (pending z.base.log).2 = []) :
    paid fee z.base.log + val (byCalls (feeFn L' u fee fine)) t (fun a _ => f a) tray ≤
      val (byCalls (trayFn L' u fine)) (tracked t z) (fun p _ => f p.1 + paid fee p.2.base.log) tray := by
  induction t, ht, total using Classical.total_induction generalizing z tray with
  | done => exact (add_comm ..).le
  | call o q k _ _ ih =>
    obtain ⟨s, rest⟩ := tray
    obtain _ | _ | ⟨⟨⟩⟩ := o
    · simp only [tracked, Tape.val, byCalls, feeFn, trayFn]
      rw [← PMF.tsum_mul_const (PMF.uniformOfFintype Word) (paid ..), ← PMF.tsum_mul_add]
      exact PMF.tsum_mul_mono fun a _ => ih a (z := ⟨none, q, a⟩ :: z) sent fresh
    simp only [tracked, Tape.val, byCalls, feeFn, trayFn]
    obtain fetch | ⟨b, send⟩ := Option.eq_none_or_eq_some (bit q) <;> rw [‹bit q = _›]
    swap
    · simpa [log_cons, paid, send] using ih _ (z := ⟨some none, q, fetch _⟩ :: z) (tray := (s ++ [b], none))
        (by rw [desk_send send, sent]) fun _ => by rw [desk_send send]
    have handed (l : List Bool) := ih (wordOf l.head?) (z := ⟨some none, q, wordOf l.head?⟩ :: z)
      (tray := Tray.after s l) (by rw [desk_fetch fetch]; cases l; exacts [rfl, sent])
      (by rw [desk_fetch fetch]; cases l; exacts [fun _ => rfl, nofun])
    obtain _ | l := rest
    · have := (ne s).to_subtype
      refine le_iInf fun known => ?_
      rw [ite_eq_left ⟨rfl, rfl⟩, ← add_assoc]
      refine (add_le_add_right (iInf_le _ known) _).trans ?_
      simp only [iSup_subtype', ENNReal.add_iSup]
      refine iSup_mono fun ρ => ?_
      rw [← PMF.tsum_mul_const ρ.1 (paid fee _ + fee s), ← PMF.tsum_mul_add]
      exact PMF.tsum_mul_mono fun l _ => by simpa [log_cons, paid, fetch, fresh rfl, sent, hand] using handed l
    · rw [ite_eq_right (by simp), zero_add]
      exact (add_le_add_left le_self_add _).trans (handed l)

omit ht total

/-- The run with the tray is worth the steps and the fees. -/
private theorem bounded_feeFn [∀ y, Enc.Injective (O y)] (h : SolvesByLetters P x L L' u ok good N)
    (sub : ∀ y, L' y ⊆ L y) (ne : ∀ s, (messages L' u s).Nonempty) {τ J : ℝ≥0∞} (finite : τ ≠ ⊤)
    (some : ∀ s, fee s ≠ ⊤) {m : ℕ}
    (fees : ∀ K : AnswerLaw (64 * 1), AnswersByLetters K L' → (∀ t, K.law.chance t ≠ 0 → AnswersFit L' u t.base.log) →
      ∀ n,
      val (logged K.law) (cutRun ar P [(wordsOf x).length] 0 n (wordsOf x)) (fun _ z => paid fee z.base.log) [] ≤ J) :
    Tape.Bounded (m := m) P [(wordsOf x).length] (wordsOf x) ⊤ ar.qsig
      (feeFn L' u fee fun s => ∃ y, ok y ∧ s = bitsOf y) τ ([], none) (τ * N + J) := by
  intro n X c le
  have ht := classical_cutRun (ar := ar) (w := 0) (ps := [(wordsOf x).length]) (n := n) (input := wordsOf x) h.classical
  have total : (cutRun ar P [(wordsOf x).length] 0 n (wordsOf x)).Total := (all_ptree ..).total
  have plain := plain_tracked ht total []
  rw [add_comm]
  refine (val_le (good_byCalls good_feeFn) (g := fun l _ => τ * l.2.steps) (fun _ ⟨l, κ⟩ _ tray => ?_) _).trans
    (add_le_add_right (le_add_self.trans ((val_feeFn_le ht total ne _ (z := []) rfl fun _ => rfl).trans
      ((val_fine_le (L := L) (fun y μ law o occurs => ⟨μ, sub y law, occurs⟩) ne plain.1 plain.2 (x := [])
        (tray := ([], none)) (B := ⟨0, .basis 0⟩) (R := nofun)
            ⟨by simp [Ended, Transcript.base, Transcript.log], rfl, rfl⟩ ?_).trans
          (trayVal_le ne ?_ plain.1 plain.2 fun K speaks kept => ?_)))) c)
  · obtain _ | D := l <;> simp only [payOn, le_top, iInf_pos, Option.elim, add_zero]
    exacts [le_add_self, (add_comm ..).trans_le (add_le_add_left (le D tray trivial) _)]
  · intro 𝒪 b mem ended
    obtain ⟨b', mem, side⟩ := side_tracked ht total mem
    obtain ⟨r, run, tells⟩ := forall₂_mem_right (reports_runsWith (m := 0) 𝒪 _) mem
    exact side ▸ tells.side ▸ (h.sure.choose_spec 𝒪 _ 0 r run ⟨_, tells.side ▸ side ▸ ended.kept⟩).1
  · have limited (log) : paid fee log ≠ ⊤ := by
      induction log with
      | nil => exact ENNReal.zero_ne_top
      | cons e log ih => exact ENNReal.add_ne_top.2 ⟨ih, by split; exacts [some _, ENNReal.zero_ne_top]⟩
    exact fun _ => ENNReal.add_ne_top.2 ⟨by finiteness, limited _⟩
  · have vegas := h.steps K speaks kept
    rw [val_tracked ht total, averages_logged.val_add]
    refine add_le_add ((averages_lin.val_mul τ).trans_le (mul_le_mul_right (val_le_of_mean (g := fun k _ => k)
      (fun _ _ _ _ le _ => Nat.cast_le.2 le) h.classical vegas.terminates vegas.steps n) τ)) (fees K speaks kept n)

open Classical in
/-- Fees for queries of several kinds. -/
private theorem val_paid_le {ι : Type} [Fintype ι] {A : ι → I → Prop} {c n : ι → ℝ≥0∞} (classical : P.classical)
    (vegas : VegasByLetters P x L' u N) (calls : ∀ i, CallsByLetters P x L' u (A i) (n i)) (K : AnswerLaw (64 * 1))
    (speaks : AnswersByLetters K L') (kept : ∀ t, K.law.chance t ≠ 0 → AnswersFit L' u t.base.log) (k) :
    val (logged K.law) (cutRun ar P [(wordsOf x).length] 0 k (wordsOf x)) (fun _ z =>
      paid (fun s => ∑ i, c i * if ∃ y, A i y ∧ s = bitsOf y then 1 else 0) z.base.log) [] ≤ ∑ i, c i * n i := by
  have split (log) : paid (fun s => ∑ i, c i * if ∃ y, A i y ∧ s = bitsOf y then 1 else 0) log =
      ∑ i, c i * begun (A i) log := by
    induction log with
    | nil => simp [paid, begun]
    | cons e log ih =>
      simp only [paid, begun, ih, Nat.cast_add, mul_add, Finset.sum_add_distrib, ← and_assoc]
      split <;> simp [*]
  simp only [split]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact averages_lin.val_le_const fun _ _ _ _ => by simp
  | insert i s new ih =>
    simp only [Finset.sum_insert new, averages_logged.val_add]
    refine add_le_add ((averages_lin.val_mul _).trans_le (mul_le_mul_right (val_le_of_mean
      (g := fun _ (z : Transcript ar) => (begun (A i) z.base.log : ℕ)) ?_ classical (vegas K speaks kept).terminates
      (calls i K speaks kept) k) _)) ih
    rintro - - z _ - ⟨y, rfl⟩
    rw [log_append]
    induction (Transcript.base y).log with
    | nil => rfl
    | cons e log ih => exact ih.trans (Nat.cast_le.2 le_self_add)

/-- A finite mean value makes a Las Vegas program. -/
private theorem vegas_of_bounded {K : AnswerLaw (64 * 1)} {ps input} {g : ℝ≥0∞} (classical : P.classical)
    (h : Tape.Bounded (m := 0) P ps input ⊤ ar.qsig (meanFn K) 1 [] g) (finite : g ≠ ⊤)
    (le : P.length + (ps.map Prog.wt).sum + g ≤ N) : K.law.LasVegas P ps input N := by
  have cheap : ∀ o, ar.price o ≤ 1 := by rintro (_ | _ | ⟨⟨⟩⟩) <;> rfl
  have cost (n) : val (logged K.law) (cutRun ar P ps 0 n input) (fun l x => (l.2.steps + price x : ℕ)) [] ≤ g := by
    refine le_trans (Tape.val_mono (good_logged _) ?_ _)
      ((val_meanFn (classical_cutRun classical) (all_ptree ..).total (payOn ⊤ 1 fun _ _ => 0)).ge.trans
        ((add_le_add Nat.cast_zero.le (h n (fun _ _ => 0) 0 fun _ _ _ => le_rfl)).trans_eq (by simp)))
    rintro _ ⟨_ | D, κ⟩ _ _ <;> simp [payOn, add_comm]
  have priced : Priced P ps input ⊤ (logged K.law) 1 (fun _ _ => 0) [] g := fun n => by
    refine le_trans (Tape.val_mono (good_logged _) ?_ _) (cost n)
    rintro _ ⟨_ | D, κ⟩ _ _
    · simp [pay, payOn]
    · refine (iInf_le _ le_top).trans ((add_le_add_right (iInf₂_le [] nofun) _).trans ?_)
      simp
  refine ⟨?_, fun T => OracleLaw.mean_le_avg.trans (le_trans ?_ le)⟩
  · simpa [OracleLaw.Terminates, OracleLaw.prob, OracleLaw.mean_eq_avg classical] using
      (priced.to_drawn classical).tendsto_avg_halts cheap finite
  have drawn : val (drawn K.law) (cutRun ar P ps 0 T input) (fun l ν => (l.2.steps + price ν.1 : ℕ))
      (Seen.start ar 0) ≤ g :=
    (worth_eq_val_logged (classical_cutRun classical) (fun l x => (l.2.steps + price x : ℕ)) [] _).trans_le (cost T)
  refine (avg_eq_val_cutRun (m := 0) fun _ k _ _ => k).trans_le
    ((val_le good_drawn (fun _ ⟨o, κ⟩ _ ν => ?_) _).trans (add_le_add_right drawn _))
  cases o <;> simp only [Option.elim, zero_le]
  split <;> simp [add_assoc]

/-- Fewer bits of the output are read. -/
private theorem _root_.QL.HaltsAfter.narrow {ps input m m'} {z : Transcript ar} {D : Store}
    (h : HaltsAfter P ps input z (D.result m)) (le : m' ≤ m) : HaltsAfter P ps input z (D.result m') := by
  obtain ⟨𝒪, T, r, run, halted, side, out⟩ := h
  obtain ⟨r', run', halted', side', same⟩ := exists_reread m' run
  refine ⟨𝒪, T, r', run', halted'.trans halted, side'.trans side, BitVec.eq_of_getLsbD_eq fun i hi => ?_⟩
  rw [← same i (hi.trans_le le) hi, out]
  exact (getLsbD_readBits _ _ _ _ (hi.trans_le le)).trans (getLsbD_readBits _ _ _ _ hi).symm

end

/-! ## The two valuations of the host -/

section
variable {I J α β ι : Type} {O : I ⊕ J → Type} [Enc I] [Enc J] [Enc α] [Enc β] [∀ y, Enc (O y)] [Enc.Injective I]
  [Enc.Injective J] [∀ y, Enc.Injective (O y)] {e : ℕ} {R : Prog Empty Empty}
  {G B : Prog (Adjoin (Adjoin Empty)) Empty} {x : α} {L L' : OracleClass (I ⊕ J) O} {u : I ⊕ J → ℕ} {ok : I ⊕ J → Prop}
  {ok' : I → Prop} {good : β → Prop} {kind : J → ι} {T₀ : ℕ} {n : ι → ℝ≥0∞} {T : ι → ℕ} {w t b : ℕ}
  (h : Consulting e R G B x L L' u ok ok' good kind T₀ n T w t b)
include h

omit h [Enc.Injective I] [Enc.Injective J] in
private theorem bitsOf_inl (y : I) : bitsOf (.inl y : I ⊕ J) = true :: false :: bitsOf y := by
  simp only [bitsOf_eq]; rfl

omit h [Enc.Injective I] [Enc.Injective J] in
private theorem bitsOf_inr (y : J) : bitsOf (.inr y : I ⊕ J) = true :: true :: false :: false :: bitsOf y := by
  simp only [bitsOf_eq]; rfl

omit [Enc.Injective I] [Enc.Injective J] [∀ y, Enc.Injective (O y)] in
/-- What `B` returns fits into the room for its result. -/
private theorem Consulting.fits {y : J} (fine : ok (.inr y)) {a : O (.inr y)} (law : .pure (some a) ∈ L' (.inr y)) :
    bitSize a < Machine.Desk.room e (bitsOf (.inr y : I ⊕ J)).length := by
  have short := ((h.short _ fine).2.2 _ law).2 a (by simp)
  have power : (bitSize y + 2) ^ e ≤ ((bitsOf (.inr y : I ⊕ J)).length + 2) ^ e :=
    Nat.pow_le_pow_left (by rw [bitsOf_inr]; simp [bitSize]) e
  have := (h.inner y fine).1
  unfold Machine.Desk.room
  omega

private theorem Consulting.covers_guard (t w : ℕ) : Covers (guard (fun q => L (.inl q)) ok') 0 (guard L ok)
    (fun g tray x => Relays O B g tray x ∧ Letter.Lawful L tray g ∧ Ended (fun q => L (.inl q)) x.base.log ∧
      pending x.base.log = ([], [])) 0 B e t w where
  good := ⟨good_guard, good_guard⟩
  defers := ⟨fun _ _ _ _ => by simp, fun _ _ _ _ => by simp⟩
  coin q Y g tray x tied := le_add_left <| le_add_left (iSup_mono fun a => (iInf₂_le (⟨none, q, a⟩ :: g)
    ⟨tied.1.coin, ⟨tied.2.1.ended, tied.2.1.sent, tied.2.1.rest⟩, tied.2.2⟩).trans_eq (zero_add _))
  send q Y g s rest x c tied sends := le_add_left <| le_add_left <| le_iInf fun _ => le_iSup₂_of_le _
    (tied.2.1.send sends).ended ((iInf₂_le (⟨some none, q, _⟩ :: g)
      ⟨tied.1.send sends, tied.2.1.send sends, tied.2.2⟩).trans_eq (zero_add _))
  hand q Y g s l x tied fetch := le_add_left <| le_add_left <| le_iInf fun _ => le_iSup₂_of_le _
    (tied.2.1.fetch fetch tied.2.1.rest).ended ((iInf₂_le (⟨some none, q, _⟩ :: g)
      ⟨tied.1.hand fetch, tied.2.1.fetch fetch tied.2.1.rest, tied.2.2⟩).trans_eq (zero_add _))
  first q Y g s x := by
    rintro ⟨relays, lawful, ended, clear⟩ fetch
    by_cases known : ∃ y, ok y ∧ (pending g.base.log).1 = bitsOf y
    swap
    · exact .inl (iInf_neg fun fine => known (fine fetch))
    obtain ⟨y, fine, spelt⟩ := known
    obtain rfl : s = bitsOf y := lawful.sent.symm.trans spelt
    have worth {l x'} (answer : possible L (.inr y) (read l)) (relays : Relays O B (⟨some none, q, wordOf l.head?⟩ :: g)
        (.after (bitsOf y) l) x') (ended : Ended (fun q => L (.inl q)) x'.base.log)
        (clear : pending x'.base.log = ([], [])) : handed (seen (fun g tray x => Relays O B g tray x ∧
          Letter.Lawful L tray g ∧ Ended (fun q => L (.inl q)) x.base.log ∧ pending x.base.log = ([], []))
          (saved 0 Y) · · x') (bitsOf y) l ≤ guard L ok ⟨some none, q⟩ Y g := by
      have next := lawful.fetch fetch (lawful.fresh (l := l) fun y' same => bitsOf_injective same ▸ answer)
      exact le_iInf fun _ => le_iSup₂_of_le _ next.ended
        ((iInf₂_le _ ⟨relays, next, ended, clear⟩).trans_eq (zero_add _))
    refine .inr ⟨guard L ok ⟨some none, q⟩ Y g, ?_, by simp⟩
    obtain y | y := y
    · exact .inl ⟨_, bitsOf_inl y, (zero_mul (t : ℝ≥0∞)).symm ▸ exchange_guard_le (h.passed y fine) ended clear
        fun l z spoken ended clear answer => worth answer (relays.pass fetch rfl spoken) ended clear⟩
    refine .inr ⟨_, _, 0, _, bitsOf_inr y, (h.inner y fine).2.bounded_guard clear ended,
      by rw [zero_mul, zero_add, zero_add], ?_⟩
    rintro r _ ⟨z, rfl, run, ended, clear, a, law, spelt⟩
    have short := h.fits fine law
    replace spelt := spelt (by omega)
    exact ⟨enc a, spelt, worth ⟨_, h.sub _ law, by simp [read_bitsOf, ← bitsOf_eq]⟩
      (relays.run fetch rfl run spelt) ended clear⟩

omit h in
/-- A value for all messages, and one for those of each kind. -/
private def both {X : Type} (all : X) (each : ι → X) : Option ι → X
  | none => all
  | some i => each i

omit h in
open Classical in
/-- What `G` has paid in advance: `t` steps for each bit of a message that it sends, and the fetching of an answer of
`b` bits, `k` steps a letter, but for the letters that it has still to take. -/
private noncomputable def savings (ok : I ⊕ J → Prop) (t k b : ℕ) : Tray → ℝ≥0∞
  | (s, none) => if ∃ y, ok y ∧ s <+: bitsOf y then (t * s.length + k * (b + 1) : ℕ) else 0
  | (_, some l) => (k * (b + 1 - l.length) : ℕ)

omit h [Enc.Injective I] [Enc.Injective J] in
private theorem savings_after {t k : ℕ} (s l : List Bool) :
    savings ok t k b (Tray.after s l) ≤ (k * (b + 1 - l.length) + k : ℕ) ∧
      savings ok t k b (Tray.after s l) ≤ (k * (b + 1) : ℕ) := by
  cases l <;> simp only [savings]
  · split <;> simp
  · exact ⟨Nat.cast_le.2 (Nat.mul_le_mul_left k (show _ ≤ _ + 1 by simp; omega)),
      Nat.cast_le.2 (Nat.mul_le_mul_left k (Nat.sub_le ..))⟩

open Classical in
private theorem Consulting.covers_mean [Fintype ι] {K : AnswerLaw (64 * 1)}
    (speaks : AnswersByLetters K fun q => L' (.inl q))
    (kept : ∀ x, K.law.chance x ≠ 0 → AnswersFit (fun q => L' (.inl q)) (u ∘ .inl) x.base.log)
    (ne : ∀ s, (messages L' u s).Nonempty) (t : ℕ) : Covers (meanFn K) 1
      (feeFn L' u (fun s => ∑ i : Option ι, both ((t * Machine.Desk.room e b : ℕ) : ℝ≥0∞) (fun i => T i) i *
        if ∃ y : I ⊕ J, both (Sum.elim ⊥ ⊤) (fun i => Sum.elim ⊥ (kind · = i)) i y ∧ s = bitsOf y then 1 else 0)
        fun s => ∃ y, ok y ∧ s = bitsOf y)
      (fun ν tray x => ν = tray ∧ (K.law.chance x ≠ 0 ∧ pending x.base.log = ([], [])) ∧
        (tray.2 ≠ none → ∃ y : I ⊕ J, tray.1 = bitsOf y)) (savings ok (2 * t + 1) (t + 1) b) B e t (2 * t + 2) where
  good := ⟨good_meanFn, good_feeFn⟩
  defers := ⟨defers_meanFn, defers_feeFn ne⟩
  coin q Y _ tray x := by
    rintro ⟨rfl, ⟨possible, clear⟩, whole⟩
    rw [add_left_comm]
    exact add_le_add (mod_cast by omega)
      (PMF.tsum_mul_le_add fun a occurs => iInf₂_le _ ⟨rfl, ⟨mul_ne_zero possible occurs, clear⟩, whole⟩)
  send q Y _ s rest x c := by
    rintro ⟨rfl, tied, whole⟩ sends
    rw [← add_assoc]
    refine (iInf₂_le (s ++ [c], none) ⟨rfl, tied, fun none => (none rfl).elim⟩).trans
      (add_le_add ?_ (le_add_left (by simp only [trayFn, sends, Option.elim]; rfl)))
    simp only [savings]
    split
    swap
    · exact zero_le
    obtain ⟨y, fine, begins⟩ := ‹∃ y, _›
    obtain _ | l := rest
    · simp only [ite_eq_left (⟨y, fine, (List.prefix_append ..).trans begins⟩ : ∃ y, ok y ∧ s <+: bitsOf y)]
      exact_mod_cast by simp [mul_add]; omega
    · obtain ⟨y', rfl⟩ : ∃ y' : I ⊕ J, s = bitsOf y' := whole nofun
      obtain rfl := eq_of_bitsOf_prefix ((List.prefix_append ..).trans begins) List.prefix_rfl
      simpa using begins.length_le
  hand q Y _ s l x := by
    rintro ⟨rfl, tied, whole⟩ fetch
    rw [← add_assoc]
    refine (iInf₂_le (Tray.after s l) ⟨rfl, tied, l.casesOn (fun none => (none rfl).elim) fun _ _ _ =>
      whole nofun⟩).trans (add_le_add ((savings_after s l).1.trans ?_)
        (le_add_left (by simp only [trayFn, fetch, Option.elim]; rfl)))
    simp only [savings]
    exact_mod_cast by omega
  first q Y _ s x := by
    rintro ⟨rfl, ⟨possible, clear⟩, -⟩ fetch
    simp only [feeFn, trayFn, fetch, Option.elim, and_self, ite_true]
    by_cases known : ∃ y, ok y ∧ s = bitsOf y
    swap
    · exact .inl (by rw [iInf_neg known, add_top])
    rw [iInf_pos known]
    obtain ⟨y, fine, rfl⟩ := known
    obtain ⟨brief, short, laws⟩ := h.short y fine
    have message {μ} (law : μ ∈ L' y) : μ.map message ∈ messages L' u (bitsOf y) := fun y' same =>
      bitsOf_injective same ▸ ⟨μ, law, (laws μ law).2, rfl⟩
    have handing (l x) (possible : K.law.chance x ≠ 0) (clear : pending x.base.log = ([], [])) :
        handed (seen (fun ν tray x => ν = tray ∧ (K.law.chance x ≠ 0 ∧ pending x.base.log = ([], [])) ∧
          (tray.2 ≠ none → ∃ y : I ⊕ J, tray.1 = bitsOf y)) (saved (savings ok (2 * t + 1) (t + 1) b) Y) · · x)
              (bitsOf y) l ≤
          savings ok (2 * t + 1) (t + 1) b (Tray.after (bitsOf y) l) + hand Y (bitsOf y) l :=
      iInf₂_le (Tray.after (bitsOf y) l) ⟨rfl, ⟨possible, clear⟩,
        l.casesOn (fun none => (none rfl).elim) fun _ _ _ => ⟨y, rfl⟩⟩
    rw [show savings ok (2 * t + 1) (t + 1) b (bitsOf y, none) = _ from ite_eq_left ⟨y, fine, List.prefix_rfl⟩]
    generalize worst : (⨆ ρ ∈ messages L' u (bitsOf y), ∑' l, ρ l * hand Y (bitsOf y) l) = V
    have below {μ} (law : μ ∈ L' y) : ∑' l, μ.map Letter.message l * hand Y (bitsOf y) l ≤ V :=
      worst ▸ le_biSup (fun ρ : PMF _ => ∑' l, ρ l * hand Y _ l) (message law)
    obtain y | y := y
    · refine .inr ⟨_, .inl ⟨_, bitsOf_inl y, exchange_mean_le kept speaks
        (c := ((t + 1) * (b + 1) + (2 * t + 2) : ℕ) + V) possible clear handing fun μ law =>
            ⟨(laws μ law).1, (PMF.tsum_mul_le_add fun l occurs => ?_).trans
          (add_le_add_right (below law) _)⟩⟩, ?_⟩
      · have few : l.length ≤ b := by
          obtain ⟨o, possible, rfl⟩ := (PMF.mem_support_map_iff ..).1 occurs
          cases o
          exacts [Nat.zero_le _, ((laws μ law).2 _ possible).trans short]
        rw [← add_assoc, one_mul]
        refine add_le_add_left ((add_le_add_right (savings_after ..).1 _).trans ?_) _
        exact_mod_cast by nlinarith [Nat.sub_add_cancel (show l.length ≤ b + 1 by omega)]
      · have : bitSize y ≤ (bitsOf (.inl y : I ⊕ J)).length := by simp [bitSize, bitsOf_inl]; omega
        simp only [← add_assoc, one_mul]
        refine add_le_add_left (le_add_right ?_) _
        exact_mod_cast by nlinarith
    refine .inr ⟨_, .inr ⟨_, _, _, ((t + 1) * (b + 1) : ℕ) + V, bitsOf_inr y,
      (h.inner y fine).2.bounded_mean (fun _ => h.sub _) speaks kept possible clear, le_rfl, ?_⟩, ?_⟩
    · rintro r _ ⟨possible, z, rfl, -, -, clear, a, law, spelt⟩
      have short := h.fits fine law
      refine ⟨enc a, spelt (by omega), (handing _ _ possible clear).trans
        (add_le_add (savings_after ..).2 (le_trans (le_of_eq ?_) (below law)))⟩
      rw [PMF.pure_map, PMF.tsum_pure_mul]
      rfl
    · have fee : ((t * Machine.Desk.room e (bitsOf (.inr y : I ⊕ J)).length : ℕ) : ℝ≥0∞) ≤
          (t * Machine.Desk.room e b : ℕ) := Nat.cast_le.2 (Nat.mul_le_mul_left t (Nat.add_le_add_right
            (Nat.pow_le_pow_left (Nat.add_le_add_right brief 2) e) 2))
      have kinds := Finset.single_le_sum (f := fun i => (T i : ℝ≥0∞) * if ∃ y' : I ⊕ J,
        Sum.elim ⊥ (kind · = i) y' ∧ bitsOf (.inr y : I ⊕ J) = bitsOf y' then 1 else 0) (fun _ _ => zero_le)
        (Finset.mem_univ (kind y))
      rw [ite_eq_left ⟨.inr y, rfl, rfl⟩, mul_one] at kinds
      rw [Fintype.sum_option, ite_eq_left ⟨.inr y, trivial, rfl⟩, mul_one]
      simp only [one_mul, both]
      calc _ = ((t * (bitsOf (.inr y : I ⊕ J)).length + (t + 1) * (b + 1) : ℕ) : ℝ≥0∞) +
            ((t * Machine.Desk.room e (bitsOf (.inr y : I ⊕ J)).length : ℕ) + T (kind y) + V) := by
              push_cast
              ring
        _ ≤ _ := add_le_add (Nat.cast_le.2 (by nlinarith))
          (le_add_left (add_le_add_left (add_le_add fee kinds) V))

end

/-- The constants of the host. -/
@[expose] def deskConstant (C e : ℕ) : ℕ := 3 ^ C * (e + 70) + 1201 * (toll C + 1) + (e + 3) * (C + 1)

/-- The prices of the host are a power of the lengths. -/
private theorem price_le {κ ℓ w b e C : ℕ} (short : κ ≤ ℓ) : 3 ^ C * (e + 70) + (κ + 1) +
    (fare C (2 * toll C + 2) e κ w + (toll C + 1) * (b + 1)) ≤ (ℓ + w + b + 2) ^ deskConstant C e := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ℓ + w + b + 2 := ⟨_, rfl⟩
  rw [← hZ]
  have two (k : ℕ) : 2 ^ k ≤ Z ^ k := Nat.pow_le_pow_left (by omega) k
  have large : e + w + κ + (κ + 2) ^ e + 2 ≤ Z ^ (e + 3) := by
    have second : (κ + 2) ^ e ≤ Z ^ e := Nat.pow_le_pow_left (by omega) e
    have third : e ≤ Z ^ e := e.lt_two_pow_self.le.trans (two e)
    have pos : 1 ≤ Z ^ e := Nat.one_le_pow _ _ (by omega)
    rw [show e + 3 = e + 1 + 2 by omega, pow_add, pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (two 2))
    nlinarith
  have power : (e + w + κ + (κ + 2) ^ e + 2) ^ (C + 1) ≤ Z ^ ((e + 3) * (C + 1)) :=
    pow_mul Z .. ▸ Nat.pow_le_pow_left large _
  have once : Z ≤ Z ^ ((e + 3) * (C + 1)) := Nat.le_self_pow (by positivity) _
  rw [deskConstant, pow_add, fare]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.trans_le (two _)))
  generalize Z ^ ((e + 3) * (C + 1)) = P, 3 ^ C * (e + 70) = A, toll C = t at *
  nlinarith [Nat.mul_le_mul_right (t + 1) power, Nat.mul_le_mul_left (t + 1) (show b + 1 ≤ P by omega),
    Nat.mul_le_mul_left A (show 1 ≤ P by omega)]

/-- The prices of steps and of runs of the second program are constant. -/
private theorem tolls_le {a c t e b T N : ℕ} (address : 1 ≤ a) (large : 3 * (t + 1) ≤ c) :
    (1 + (2 * t + 2) + t) * T + t * room e b * N ≤ c * a * (T + N * (b + 2) ^ e) := by
  have space : room e b ≤ 3 * (b + 2) ^ e := by
    have := Nat.one_le_pow e (b + 2) b.succ.succ_pos
    unfold room
    omega
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.mul_le_mul large address))
  nlinarith [Nat.mul_le_mul_right N (Nat.mul_le_mul_left t space), Nat.zero_le (N * (b + 2) ^ e)]

/-- THE HOST; its length beyond that of the three programs depends on `e` only. -/
theorem exists_hostsLetters : ∃ᵈ (s : Tape.HostSource) (c : ℕ → ℕ),
    HostsLetters (host s) c ∧ ∀ e R G B, (host s e R G B).length ≤ R.length + G.length + B.length + c e := by
  obtain ⟨s, C, hosts, text⟩ := exists_desk
  refine ⟨s, deskConstant C, ⟨fun _ R _ => plugged_outer R, fun _ => plugged_inner, ?_⟩,
    fun e R G B => (text ..).trans (by unfold deskConstant; omega)⟩
  intro I J α β ι O _ _ _ _ _ _ _ _ _ e R G B x L L' u ok ok' good kind T₀ n T w t b S N h sum few ℓ
  obtain ⟨⟨_, bound⟩, short, fits⟩ := h.room
  have total {K : AnswerLaw (64 * 1)} (speaks : AnswersByLetters K fun q => L' (.inl q))
      (kept : ∀ x, K.law.chance x ≠ 0 → AnswersFit (fun q => L' (.inl q)) (u ∘ .inl) x.base.log) (l) :
      (messages L' u l).Nonempty := by
    by_cases spelt : ∃ y : I ⊕ J, l = bitsOf y
    · obtain ⟨y, rfl⟩ := spelt
      obtain ⟨μ, law, brief⟩ : ∃ μ ∈ L' y, ∀ a, some a ∈ μ.support → bitSize a ≤ u y :=
        y.rec (speaks.exists_short kept) h.total
      exact ⟨μ.map message, fun y' same => bitsOf_injective same ▸ ⟨μ, law, brief, rfl⟩⟩
    · exact ⟨.pure [], fun y same => (spelt ⟨y, same⟩).elim⟩
  have empty {I : Type} {O : I → Type} [Enc I] [∀ y, Enc (O y)] {L : OracleClass I O} :
    Ended L (Transcript.base ([] : Transcript ar)).log := by simp [Ended, Transcript.base, Transcript.log]
  have worst m := hosts (m := m) (h.covers_guard _ 0) bound short (ν := []) (μ := [])
    ⟨.start, ⟨empty, rfl, rfl⟩, empty, rfl⟩ (g := 0) (by rw [zero_mul]; exact h.outer.bounded_guard rfl empty)
    (good := fun r (z : Transcript ar) =>
      (pending z.base.log = ([], []) ∧ ∃ y, good y ∧ (bitSize y < m → Says r y)) ∧ (m ≤ 64 * w →
      ∃ g tray, HaltsAfter (ar := ar) G [(wordsOf x).length] (wordsOf x) g r ∧ Relays O B g tray z)) <| by
    rintro _ tray z D ⟨relays, -, -, clear⟩ ⟨g, rfl, run, -, -, y, isGood, spelt⟩
    exact ⟨⟨clear, y, isGood, (shows_of_says (spelt (fits y isGood))).says⟩, fun le =>
      ⟨g, tray, run.narrow le, List.append_nil g ▸ relays⟩⟩
  simp only [zero_mul, zero_add, Pi.zero_apply] at worst
  refine ⟨⟨classical_host bound.1 h.outer.classical h.classical, ⟨64 * w, fun 𝒪 T m r run ⟨_, kept⟩ =>
    (sure_of_bounded (worst m) run kept.ended).imp_right fun ends halted => (ends halted).1.imp_right <| .imp
      fun y ⟨isGood, spelt⟩ => ⟨isGood, fits y isGood, spelt⟩⟩, fun K speaks kept => ?_⟩, ?_⟩
  swap
  · rintro _ m _ ⟨𝒪, T, r, run, halted, rfl, rfl⟩ le ⟨_, kept⟩
    exact ((sure_of_bounded (worst m) run kept.ended).2 halted).2 le
  have mean := hosts (m := 0) (h.covers_mean speaks kept (total speaks kept) _) bound short
    (μ := []) ⟨rfl, ⟨one_ne_zero, rfl⟩, fun none => (none rfl).elim⟩
    (bounded_feeFn h.outer h.sub (total speaks kept) (by finiteness)
      (fun _ => ENNReal.sum_ne_top.2 fun i _ => ENNReal.mul_ne_top
        (by cases i <;> simp only [both] <;> finiteness) (by split <;> simp))
      (val_paid_le (n := both N n) h.outer.classical h.outer.steps fun i => i.rec few h.calls))
    (good := ⊤) fun _ _ _ _ _ _ => trivial
  have price := price_le (w := w) (b := b) (e := e) (C := C) (length_wordsOf_le_bitSize x)
  have told : ([(wordsOf x).length].map Prog.wt).sum ≤ (wordsOf x).length + 1 := Prog.wt_le_succ _
  have length := text e R G B
  have whole : savings ok (2 * toll C + 1) (toll C + 1) b ([], none) + (1 * (1 + (2 * toll C + 2) + toll C : ℕ) * T₀ +
      ∑ i, both ((toll C * room e b : ℕ) : ℝ≥0∞) (fun i => T i) i * both (N : ℝ≥0∞) n i) ≤
        ((toll C + 1) * (b + 1) + ((1 + (2 * toll C + 2) + toll C) * T₀ + toll C * room e b * N + S) : ℕ) := by
    rw [Nat.cast_add (_ * (b + 1)), Nat.cast_add _ S, Nat.cast_add (_ * T₀)]
    refine add_le_add (savings_after [] []).2 ?_
    simp only [Fintype.sum_option, both, mul_comm (T _ : ℝ≥0∞), one_mul, ← add_assoc]
    exact add_le_add (le_of_eq (by push_cast; ring)) sum
  refine vegas_of_bounded (classical_host bound.1 h.outer.classical h.classical) mean
    (ne_top_of_le_ne_top (by finiteness) (add_le_add_right whole _))
    ((add_le_add_right (add_le_add_right whole _) _).trans ?_)
  have steps := tolls_le (a := Prog.wt (ℓ ^ deskConstant C e)) (c := deskConstant C e) (t := toll C) (b := b) (T := T₀)
    (N := N) (e := e) (Prog.wt_eq _ ▸ Nat.le_add_right ..) (by unfold deskConstant; omega)
  rw [one_mul, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
  simp only [ℓ] at steps ⊢
  omega

/-- The bound in which every step is charged as a run of the second program. -/
theorem HostsLetters.coarse {H c} (host : HostsLetters H c) {I J α β ι : Type} {O : I ⊕ J → Type} [Enc I] [Enc J]
    [Enc α] [Enc β] [∀ y, Enc (O y)] [Enc.Injective I] [Enc.Injective J] [∀ y, Enc.Injective (O y)] [Fintype ι]
    {e R G B} {x : α} {L L' : OracleClass (I ⊕ J) O} {u ok ok'} {good : β → Prop} {kind : J → ι} {T₀ n T w t b} {S : ℕ}
    (h : Consulting e R G B x L L' u ok ok' good kind T₀ n T w t b) (sum : T₀ + ∑ i, n i * T i ≤ S) :
    SolvesByLetters (H e R G B) x (fun q => L (.inl q)) (fun q => L' (.inl q)) (u ∘ .inl) ok' good
      (R.length + G.length + B.length + 2 * t + (bitSize x + w + b + 2) ^ (2 * c e + e + 3) * (S + 1) : ℕ) := by
  have first : T₀ ≤ S := mod_cast (le_self_add.trans sum : (T₀ : ℝ≥0∞) ≤ S)
  refine (host.2.2 _ _ _ _ _ O e R G B x L L' u ok ok' good kind T₀ n T w t b S T₀ h (le_add_self.trans sum)
    (h.outer.steps.calls _)).1.mono
    (fun _ => id) (fun _ => id) (Nat.cast_le.2 ?_)
  generalize hℓ : bitSize x + w + b + 2 = ℓ
  have two : b + 2 ≤ ℓ := by omega
  have constant : c e ≤ ℓ ^ c e := (c e).lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  have pos (k) : 1 ≤ ℓ ^ k := Nat.one_le_pow _ _ (by omega)
  have address : Prog.wt (ℓ ^ c e) ≤ 2 * ℓ ^ c e := (Prog.wt_le_succ _).trans (by have := pos (c e); omega)
  have runs : T₀ + T₀ * (b + 2) ^ e ≤ 2 * ℓ ^ e * S := by
    nlinarith [Nat.mul_le_mul first (Nat.pow_le_pow_left two e), Nat.mul_le_mul_left S (pos e)]
  have step := Nat.mul_le_mul (Nat.mul_le_mul constant address) runs
  have cube : 2 ^ 3 ≤ ℓ ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have once : ℓ ^ c e ≤ ℓ ^ c e * ℓ ^ c e * ℓ ^ e :=
    (Nat.le_mul_of_pos_right _ (pos _)).trans (Nat.le_mul_of_pos_right _ (pos _))
  rw [pow_add, pow_add, two_mul (c e), pow_add]
  have some : 1 ≤ ℓ ^ c e * ℓ ^ c e * ℓ ^ e := (pos _).trans once
  nlinarith [Nat.mul_le_mul_left (ℓ ^ c e * ℓ ^ c e * ℓ ^ e * (S + 1)) cube, Nat.mul_le_mul_right S some]

end QL.Common
