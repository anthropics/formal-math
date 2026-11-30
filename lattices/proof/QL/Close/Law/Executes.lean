/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Chance
public import QL.Close.Words.Shown
public import QLStatement.Base.Tie.Guest.Called
public import QLStatement.Base.Tie.Run.Untold
import QL.Machine.Recorded.TraceSide
import QL.Host.Stacks.Given
import Crypto.Machine.Paths
public import QL.Close.Law.Ledger
import QL.Close.Short.AskWord
import Crypto.Machine.Sober
import QL.Close.Texts.Stateful
import QL.Host.Device.Formats
import QL.Prob.Uniform.Words

/-! # A program that executes a text has the law of the text

The clause `Executes` speaks of single branches, but it binds probabilities as well: whatever the program computes
between two events, or reads in bits of the coin that the text does not see, an expectation over its output is at most
that for the text (`mean_le_wp`). Likewise for hosts and for deterministic programs. -/

public section

open scoped ENNReal

namespace QL.Consistency

open Crypto Machine Common

variable {Ω α β : Type} {ar : Arity Ω Empty} {K : OracleLaw ar} {x : Transcript ar} {g : α → ℝ≥0∞}

private theorem chance_append_le (τ : Transcript ar) : K.chance (τ ++ x) ≤ K.chance x := by
  induction τ with
  | nil => rfl
  | cons e τ ih => exact (mul_le_of_le_one_right' (PMF.coe_le_one ..)).trans ih

/-- One exchange. -/
private theorem total_exchange {R : Transcript ar → α → Prop} {o q} {f : BitVec (ar.outLen o) → α}
    (h : ∀ y a, R y a → ∃ w, y = ⟨o, q, w⟩ :: x ∧ a = f w) :
    total K.chance R g ≤ K.chance x * ∑' w, K x o q w * g (f w) := by
  refine (tsum_le_of_cover (fun w => (⟨o, q, w⟩ :: x, f w)) fun p => ?_).trans_eq ENNReal.tsum_mul_left
  by_cases r : R p.1 p.2
  · obtain ⟨y, b⟩ := p
    obtain ⟨w, rfl, rfl⟩ := h _ _ r
    exact .inr ⟨w, rfl, by simp [OracleLaw.chance, mul_assoc]⟩
  · simp [r]

/-- A point is the list of the exchanges so far, the latest first; its weight is the probability of the answers. -/
noncomputable def ledger (K : OracleLaw ar) : Ledger (Sight ar) (Transcript ar) where
  Seen := ⊤
  point l := (exchanges (l.map (·.1))).reverse
  weight := K.chance
  earlier _ _ := id
  finite v := ne_top_of_le_ne_top ENNReal.one_ne_top (v.append_nil ▸ chance_append_le v)
  fades _ _ zero := by
    rw [exchanges_seen_append, List.reverse_append]
    exact le_zero_iff.1 ((chance_append_le _).trans zero.le)

private theorem of_leads {B : Behavior (Sight ar) α} {y a} (h : (ledger K).Leads B x y a) :
    ∃ l, B l (some a) ∧ y = (exchanges (l.map (·.1))).reverse ++ x := by
  obtain ⟨past, l, -, rfl, rfl, run⟩ := h
  exact ⟨l, run, (congrArg List.reverse (exchanges_seen_append ..)).trans List.reverse_append⟩

variable {S : Interface} {D : Display S (Sight ar)} {E : Fn S}

/-- What `D` shows of a call has at most the expectations `E`, and records are not exchanges. -/
structure Weighs (K : OracleLaw ar) (D : Display S (Sight ar)) (E : Fn S) : Prop where
  call : ∀ q, (ledger K).Weighs (D.call q) (E q)
  note : ∀ v, (ledger K).Weighs (D.note v) (· ())

/-- CONSISTENCY of `Executes`: an expectation over the output of the program is at most that for the text. -/
theorem mean_le_wp [DecidableEq Ω] {fair ps input P m T} {t : Alg S α} {spells : BitVec m → α → Prop}
    (executes : Executes ar fair ps input P (t.Shown D) spells) (h : Weighs K D E)
    (possible : ∀ x o q a, K x o q a ≠ 0 → fair ⟨o, q, a⟩) {f : BitVec m → ℝ≥0∞}
    (le : ∀ r a, spells r a → f r ≤ g a) : (K.mean P ps T input fun r => f r.out) ≤ t.wp E 0 g := by
  by_cases hP : P.classical
  swap
  · exact (OracleLaw.mean_eq_zero hP).trans_le zero_le
  have fairly (y : Transcript ar) (pos : K.chance y ≠ 0) : ∀ e ∈ y, fair e := by
    induction y with
    | nil => nofun
    | cons e y ih =>
      exact List.forall_mem_cons.2 ⟨possible _ _ _ _ (right_ne_zero_of_mul pos), ih (left_ne_zero_of_mul pos)⟩
  refine le_trans ?_ ((Ledger.Weighs.shown h.call h.note t [] g).trans_eq (one_mul _))
  rw [OracleLaw.mean_classical hP, total, ENNReal.tsum_prod']
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases zero : K.chance y = 0
  · simp [zero]
  simp only [ENNReal.mul_iSup, iSup_le_iff]
  rintro O r run ⟨halted, rfl⟩
  obtain ⟨l, a, shown, spelt, calls⟩ := executes.side run (weight_ne_zero hP run halted) (fairly _ zero)
  refine le_trans ?_ (ENNReal.le_tsum a)
  exact le_iSup_of_le ⟨[], l, trivial, rfl, by simp [ledger, calls], shown⟩ (mul_le_mul_right (le _ _ spelt) _)

/-! ## The coin and the oracle -/

private theorem leads_of_framed {B : Behavior (Sight ar) α} {y a} (h : (ledger K).Leads B.framed x y a) :
    (ledger K).Leads B x y a := by
  obtain ⟨past, _, -, rfl, rfl, first, l, rfl, idle, run⟩ := h
  have silent : exchanges (first.map (·.1)) = [] := List.eq_nil_iff_forall_not_mem.2 fun e he => by
    obtain ⟨s, hs, same⟩ := List.mem_map.1 (mem_exchanges.1 he)
    obtain ⟨_, _, act | act⟩ := idle s hs <;> cases same.symm.trans act
  exact ⟨past, l, trivial, rfl, by simp only [ledger, exchanges_seen_append, silent, List.nil_append], run⟩

/-- On the machine it is enough to weigh the calls. -/
theorem weighs_onMachine {B : ∀ q, Behavior (Sight ar) (S.Answer q)} (h : ∀ q, (ledger K).Weighs (B q) (E q)) :
    Weighs K (.onMachine B) E := by
  refine ⟨fun q x g => (total_mono fun _ _ => leads_of_framed).trans (h q x g),
    fun v x g => total_le_of_eq fun _ _ leads => ?_⟩
  obtain ⟨_, ⟨-, ⟨⟩⟩ | ⟨_, words, -⟩, rfl⟩ := of_leads (leads_of_framed leads)
  simp [words, exchanges]

theorem Weighs.add {S' : Interface} {D' : Display S' (Sight ar)} {L : Laws S} {L' : Laws S'} (h : Weighs K D (L.fn 0))
    (h' : Weighs K D' (L'.fn 0)) : Weighs K (D.add D') ((L.add L').fn 0) :=
  ⟨fun | .inl q => h.call q | .inr q => h'.call q, h.note⟩

/-- The lowest bits of the words of a uniform coin are fair, whatever came before. -/
theorem weighs_coin {K : OracleLaw ar.withCoin} (uniform : ∀ x q, K x none q = .uniformOfFintype Word) :
    Weighs K .coin (Laws.fair.fn 0) := by
  let toss (w : Word) : Exchange ar.withCoin.inLen ar.withCoin.outLen := ⟨none, (0 : BitVec 0), w⟩
  let R n x v (a : Fin n → Bool) := ∃ xs : List Word, v = (xs.map toss).reverse ++ x ∧ xs.map (·.getLsbD 0) = .ofFn a
  have fair n x g : total K.chance (R n x) g ≤ K.chance x * ∑' a, fairBits n a * g a := by
    induction n generalizing x with
    | zero =>
      refine (total_le_of_eq (a := default) ?_).trans_eq
        (congrArg _ (by simpa [fairBits] using congrArg g (Subsingleton.elim ..)))
      rintro _ a ⟨xs, rfl, bits⟩
      exact ⟨by simpa using bits, Subsingleton.elim ..⟩
    | succ n ih =>
      let rest y (b : Bool) v (a : Fin (n + 1) → Bool) := ∃ a', R n y v a' ∧ a = Fin.cons b a'
      have after y b : total K.chance (rest y b) g ≤ K.chance y * ∑' a', fairBits n a' * g (Fin.cons b a') :=
        (total_seq (R' := fun v a' v' a => v' = v ∧ a = Fin.cons b a') (fun v _ ⟨a', h, e⟩ => ⟨v, a', h, rfl, e⟩)
          fun _ _ _ => total_le_of_eq fun _ _ => id).trans (ih ..)
      refine (total_seq (R := fun v b => ∃ w, v = toss w :: x ∧ b = w.getLsbD 0) ?_ fun y b _ => after y b).trans
        ((total_exchange (K := K) (o := none) (q := (0 : BitVec 0)) (f := fun w : Word => w.getLsbD 0)
          fun _ _ h => h).trans_eq (congrArg _ ?_))
      · rintro _ a ⟨_ | ⟨w, xs⟩, rfl, bits⟩
        · simp at bits
        rw [List.map_cons, List.ofFn_succ, List.cons.injEq] at bits
        exact ⟨_, _, ⟨w, rfl, rfl⟩, _, ⟨xs, by simp, bits.2⟩, bits.1 ▸ (Fin.cons_self_tail a).symm⟩
      · rw [uniform]
        exact (tsum_low_bit fun b => ∑' a', fairBits n a' * g (Fin.cons b a')).trans
          (tsum_uniform (Fin.consEquiv fun _ => Bool) g).symm
  refine weighs_onMachine fun n x g => (total_mono fun _ a leads => ?_).trans
    ((fair n x g).trans (mul_le_mul_right (le_add_self.trans (Laws.le_fn (L := .fair) (q := n) rfl)) _))
  obtain ⟨l, ⟨xs, calls, -, bits⟩, rfl⟩ := of_leads leads
  exact ⟨xs, by rw [calls]; simp [exchanges, toss], bits a rfl⟩

variable {I γ : Type} {O : I → Type} [Enc I] [∀ y, Enc (O y)] [∀ y, Dec (O y)] {W : ℕ} {bd : I → ℕ}
  {L : OracleClass I O}

/-- What is read from the answers of an oracle that obeys `L` has a law that `L` allows. -/
theorem weighs_ask {K : AnswerLaw W} (obeys : Obeys K L) : Weighs K.law (askDisplay bd _) ((askLaws bd L).fn 0) := by
  refine (weighs_coin fun _ _ => rfl).add (weighs_onMachine fun y x g => ?_)
  by_cases fits : (bitsOf y).length ≤ W ∧ 2 * bd y ≤ W
  · obtain ⟨μ, hμ, holds⟩ := obeys x _ y ⟨fits.1, rfl⟩
    refine (total_exchange (K := K.law) (o := some none) (q := Common.word _ (bitsOf y))
      (f := fun a => readUp (bd y) (bitList a)) fun _ o leads => ?_).trans (mul_le_mul_right ?_ _)
    · obtain ⟨_, ⟨-, ⟨⟩⟩ | ⟨_, ⟨_, a, ⟨-, rfl⟩, ⟨-, read⟩, call⟩, same⟩, rfl⟩ := of_leads leads
      obtain rfl := same _ rfl
      exact ⟨a, by rw [call]; rfl, Option.ext fun z => (read z).trans readUp_eq_some.symm⟩
    · refine le_trans ?_ (le_add_self.trans (Laws.le_fn (q := y) ⟨μ, hμ, rfl⟩))
      simp only [← map_readUp_eq fits.2 holds, PMF.tsum_map_mul]
      rfl
  · refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun p => ENNReal.iSup_eq_zero.2 ?_)) zero_le
    rintro ⟨_, _, -, -, -, ⟨-, ⟨⟩⟩ | ⟨_, ⟨_, _, query, ⟨room, -⟩, -⟩, -⟩⟩
    exact (fits ⟨query.1, room⟩).elim

variable [Enc γ] [Enc.Injective γ] {P : PolyOracleProgram} {u : ℕ} {a : α} {t : Alg (Ask I O) (Option γ)}

private theorem exists_below {V m T : ℕ} {fair ps input} {A : Prog (Adjoin (Adjoin Empty)) Empty} {K : AnswerLaw V}
    (run : Executes (oracleAndCoin V) fair ps input A (t.Shown (askDisplay bd V)) (m := m) (orFailure Says))
    (halts : HaltsWith (oracleAndCoin V) A ps T input) (obeys : Obeys K L) (fairly : L.Fair V ≤ fair) :
    ∃ μ, t.Below (askLaws bd L) μ ∧ ∀ y, K.law.prob (m := m) A ps T input (Says ·.out y) = μ (some y) := by
  classical
  have possible : ∀ x o q w, K.law x o q w ≠ 0 → fair ⟨o, q, w⟩ := by
    rintro x (_ | _ | ⟨⟨⟩⟩) q w possible
    exacts [fairly _ trivial, fairly _ (obeys.fair possible)]
  obtain ⟨ν, law⟩ := exists_law_out halts K.law m
  let read (r : BitVec m) : Option γ := if h : ∃ y, Says r y then some h.choose else none
  have reads r y : read r = some y ↔ Says r y := by
    unfold read
    split
    next h => exact ⟨fun e => Option.some.inj e ▸ h.choose_spec, fun spelt => congrArg _ (h.choose_spec.unique spelt)⟩
    next h => exact ⟨nofun, fun spelt => (h ⟨y, spelt⟩).elim⟩
  refine ⟨ν.map read, fun f => ?_, fun y => ?_⟩
  · rw [PMF.tsum_map_mul, ← law]
    refine mean_le_wp (f := fun r => f (read r)) run (weighs_ask obeys) possible ?_
    rintro r (_ | y) spelt
    · exact (congrArg f (Option.eq_none_iff_forall_ne_some.2 fun y e => ((reads r y).1 e).ne_zero spelt)).le
    · exact (congrArg f ((reads r y).2 spelt)).le
  · refine (law fun r => if Says r y then 1 else 0).trans ((tsum_congr fun r => ?_).trans (PMF.map_apply ..).symm)
    by_cases spelt : Says r y <;> simp [spelt, reads, @eq_comm _ (some y)]

/-- CONSISTENCY of `PolyOracleProgram.ExecutesOn`: the law of the output of a program that halts is a law that the text
can have with oracles of `L`. -/
theorem outputs_of_executesOn [Enc α] (executes : P.ExecutesOn u a bd L t) (halts : P.Halts u a) :
    P.Outputs u a (Obeys · L) (t.Below (askLaws bd L)) := fun κ input given _ obeys =>
  exists_below (executes.2 κ input given) (halts κ input given) obeys le_rfl

/-- CONSISTENCY of `PolyOracleProgram.Executes`: with an oracle without memory, the output of a program that halts has
the law of the text. -/
theorem outputs_of_executes [Enc α] (executes : P.Executes u a bd t) (halts : P.Halts u a)
    {𝒪 : RandomFunction I O} {μ}
    (law : t.Distributed (.fresh (S := Ask I O) (besideBits fun y => (𝒪 y).map (clip (bd y)))) μ) :
    P.Outputs u a (Obeys · 𝒪.spec) (· = μ) := by
  intro κ input given K obeys
  obtain ⟨ν, below, spelt⟩ := exists_below (executes κ input given) (halts κ input given) obeys le_top
  refine ⟨ν, (PMF.eq_of_le fun o => ?_).symm, spelt⟩
  have one : askLaws bd 𝒪.spec = .one (besideBits fun y => (𝒪 y).map (clip (bd y))) := by
    funext q
    cases q <;> simp [askLaws, Laws.add, Laws.fair, Laws.one, RandomFunction.spec, besideBits, fairBits]
  have same := Alg.chance_fresh.symm.trans (law o)
  rw [PMF.real, ENNReal.toReal_eq_toReal_iff' (ne_top_of_le_ne_top ENNReal.one_ne_top Alg.prob_le_one)
    (μ.apply_ne_top o)] at same
  exact (ν.toOuterMeasure_apply_singleton o).ge.trans ((below.le_prob (· ∈ ({o} : Set _))).trans_eq (one ▸ same))

omit [∀ y, Dec (O y)] [Enc.Injective γ] in
/-- CONSISTENCY of `PolyOracleProgram.ExecutesWith`: as long as instances are answered by solutions, the output is one
of the text. -/
theorem out_of_executesWith [Enc α] {B : Search I O} {t : Alg ⟨I, O⟩ γ} (executes : P.ExecutesWith u a B t) {κ input}
    (given : Gives κ input a) {𝒪 T r} (run : r ∈ runsWith P.prog [κ, u] T input 𝒪 (P.width κ u))
    (weight : r.weight ≠ 0) (fair : ∀ e ∈ r.side, (B.spec 1).Fair (P.width κ u) e) :
    ∃ y, Says r.out y ∧ t.Out (fun q z => B.IsInstance q → B.IsSolution q z) y := by
  obtain ⟨l, y, shown, spelt, side⟩ := (executes.2 κ input given).side run weight fair
  let right : AllowedAnswers ⟨I, O⟩ := fun q z => B.IsInstance q → B.IsSolution q z
  let D : Display ⟨I, O⟩ (Sight (oracleAndCoin (P.width κ u))) := .oracle fun _ w z => Holds w z
  refine ⟨y, spelt, Alg.Shown.out (D := D.within right) (fun _ _ _ h => h.2 _ rfl) (Alg.Shown.mono_on (D := D)
    (good := fun s => ∀ e, s.1 = .call e → (B.spec 1).Fair _ e) (fun _ _ _ => id)
    (fun q _ l o all call => ⟨call, ?_⟩) (fun s seen e call => fair e ?_) shown)⟩
  · rintro z rfl inst
    obtain ⟨first, l, rfl, -, ⟨-, ⟨⟩⟩ | ⟨_, ⟨_, w, query, held, call⟩, same⟩⟩ := call
    obtain rfl := same _ rfl
    obtain ⟨s, seen, e⟩ := List.mem_map.1 (call ▸ List.mem_singleton_self _ : _ ∈ l.map (·.1))
    obtain ⟨μ, wins, _, possible, holds⟩ := all s (List.mem_append_right _ seen) _ e q query
    obtain ⟨_, ⟨⟩, solved⟩ := PMF.mem_of_one_le_pr (wins inst) (((holds z).1 held).1 ▸ possible)
    exact solved
  · exact List.mem_reverse.1 (side ▸ mem_exchanges.2 (List.mem_map.2 ⟨s, seen, call⟩))

/-! ## The format of `TimeWithOracles`, and given programs -/

open Tape

/-- However many bits are read, no other object is read. -/
theorem eq_of_says {γ : Type} [Enc γ] [Enc.Injective γ] {m n : ℕ} {r : BitVec m} {r' : BitVec n} {y y' : γ}
    (agree : ∀ i < n, i < m → r.getLsbD i = r'.getLsbD i) (h : Says r y) (h' : Says r' y') : y' = y := by
  obtain le | le := le_total m n
  · exact h'.unique (h.widen le fun i hi => agree i (hi.trans_le le) hi)
  · exact (h'.widen le fun i hi => (agree i hi (hi.trans_le le)).symm).unique h

/-- CONSISTENCY of `RunsText`: what the program writes in time is the output of the text. -/
theorem out_of_runsText {γ : Type} [Enc γ] [Enc.Injective γ] [Enc α] {V : Prog Empty Empty} {T S good}
    {t : Alg noInterface γ} (time : DeterministicTime V a T (space := S) good) (runs : RunsText V a t) :
    ∃ y, good y ∧ t.Out ⊤ y := by
  obtain ⟨classical, N, time⟩ := time
  obtain ⟨m, runs⟩ := runs
  obtain ⟨r, only, -⟩ := runsWith_classical (ar := .empty) classical [(wordsOf a).length] N (wordsOf a) nofun N
  have run := only ▸ List.mem_singleton_self r
  obtain ⟨halted, -, -, y, fine, spelt⟩ := time _ r run
  obtain ⟨_, z, shown, same, -⟩ := (runs.width (spells' := fun r' z => ∀ y, Says r' y → y = z)
    fun _ _ _ agree h _ => eq_of_says agree h).side run (weight_ne_zero classical run halted) fun _ _ => trivial
  exact ⟨y, fine, same y spelt ▸ shown.out fun _ _ _ _ => trivial⟩

/-- CONSISTENCY of `BitwiseOracleProgram.Executes`, also for the oracles of `L` only: with an oracle of `L`, the program
has at most the chances of the text, however many bits of its output are read. -/
theorem prob_le_of_behaves {γ : Type} [Enc γ] [Enc.Injective γ] [Enc α] {A : BitwiseOracleProgram} {w T m}
    {t : Alg (Ask I O) γ} (h : BehavesOn (L.Fair (64 * w)) A.prog a (t.Shown (askDisplay bd _)) [(wordsOf a).length])
    {K : AnswerLaw (64 * w)} (obeys : Obeys K L) (good : γ → Prop) :
    (K.law.prob (m := m) A.prog [(wordsOf a).length] T (wordsOf a) fun r => ∃ y, good y ∧ Says r.out y) ≤
      t.prob (askLaws bd L) good := by
  classical
  obtain ⟨_, runs⟩ := h
  refine mean_le_wp (f := fun r => if ∃ y, good y ∧ Says r y then 1 else 0)
    (runs.width (spells' := fun r' z => ∀ y, Says r' y → y = z) fun _ _ _ agree h _ => eq_of_says agree h)
    (weighs_ask obeys) ?_ fun r y only => ?_
  · rintro x (_ | _ | ⟨⟨⟩⟩) q w possible
    exacts [trivial, obeys.fair possible]
  · split
    next found => exact (ite_eq_left (found.elim fun y' h => only y' h.2 ▸ h.1)).ge
    next => exact zero_le

omit [Enc γ] [Enc.Injective γ] in
private theorem total_le_worth {c : Comp coinQ β} (classical : c.Classical) {out : β → γ} {f : γ → ℝ≥0∞} (x y) :
    total fairCoin.chance (fun v z => ∃ es b, c.Path es b ∧ v = (Comp.Trace.exchanges es).reverse ++ x ∧ z = out b) f ≤
      fairCoin.chance x * worth fairCoin c (fun b _ => f (out b)) y (Quantum.Ket.zero 0) := by
  induction c, classical using Comp.Classical.effect_induction generalizing x y with
  | done b =>
    refine total_le_of_eq ?_
    rintro _ _ ⟨_, _, path, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := ITree.path_done.1 path
    exact ⟨rfl, rfl⟩
  | abort =>
    refine le_trans (le_of_eq (ENNReal.tsum_eq_zero.2 fun _ => ENNReal.iSup_eq_zero.2 ?_)) zero_le
    rintro ⟨_, _, path, -⟩
    exact (Comp.not_path_abort path).elim
  | call o q _ _ ih =>
    obtain _ | ⟨⟨⟩⟩ := o
    refine (total_seq (R := fun v w => ∃ w', v = ⟨none, q, w'⟩ :: x ∧ w = w') ?_
      fun x' w _ => ih w x' (⟨none, q, w⟩ :: y)).trans ((total_exchange fun _ _ h => h).trans_eq ?_)
    · rintro _ _ ⟨_, b, path, rfl, rfl⟩
      obtain ⟨w, es, rfl, rest⟩ := ITree.path_ask.1 path
      exact ⟨_, w, ⟨w, rfl, rfl⟩, es, b, rest, by simp [Comp.Trace.exchanges], rfl⟩
    · rw [tsum_fintype, worth_call]
      rfl

variable [Enc β] [Enc.Injective β] {A : CoinProgram}

/-- Coins and calls of a given program. -/
abbrev Hosting (α β : Type) : Interface := coinSig ⊞ bigSig (α × UnaryNumber) fun _ => β

/-- The program `A` returns on `z`, and its output has the law `ν`. -/
@[expose] def Draws [Enc α] (A : CoinProgram) (z : α) (ν : PMF β) : Prop :=
  (∃ T S, RandomizedTime A z T (space := S) fun _ : β => True) ∧ ∀ y, (ν y).toReal = chance A z (· = y)

/-- What is seen of a call of a given program has the law of its output, on the inputs on which it returns. -/
theorem weighs_program {β : Type} [Enc β] [Enc.Injective β] {μ : α → PMF β} [Enc α] : Weighs fairCoin (.program A α β)
    (((Laws.one (S := bigSig (α × UnaryNumber) fun _ => β) fun q => μ q.1).fn 0).restrict fun q =>
      Draws A q.1 (μ q.1)) := by
  classical
  refine weighs_onMachine fun q x g => Ledger.total_le_iInf fun ⟨⟨T, S, time⟩, law⟩ => ?_
  obtain ⟨N, out, all⟩ := time.exists_out
  refine le_trans ?_ (mul_le_mul_right (le_add_self.trans (Laws.le_fn (q := q) rfl)) _)
  rw [total, ENNReal.tsum_prod', ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y : β => ?_
  simp only [← ENNReal.iSup_mul, ENNReal.tsum_mul_right, ← mul_assoc]
  have whole := ofReal_chance_eq (good := (· = y)) time.1 (all.mono fun _ _ h => h.2.1)
  rw [← law, ENNReal.ofReal_toReal ((μ q.1).apply_ne_top y)] at whole
  refine mul_le_mul_left (le_trans ?_ ((total_le_worth (Prog.Classical.tree time.1 N)
    (f := fun z => if z = y then 1 else 0) x []).trans (mul_le_mul_right whole.ge _))) _
  refine (ENNReal.tsum_le_tsum fun v => iSup_le fun leads => ?_).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (Prod.mk_left_injective y) _)
  obtain ⟨l, ⟨-, ⟨⟩⟩ | ⟨_, ⟨-, O, T', m, r, run, halted, spelt, calls⟩, same⟩, rfl⟩ := of_leads leads
  obtain rfl := same _ rfl
  obtain ⟨es, b, path, result, -, -, seen⟩ := path_of_halted run halted
  replace path := Prog.path_tree_of_total all.total path
  refine le_iSup_of_le ⟨es, b, path, ?_, (shows_of_says (result ▸ spelt)).unique (shows_of_says (all.path path).2.1)⟩
    (by simp [ledger])
  rw [calls, ← seen]
  simp [exchanges, List.filterMap_map]

/-- CONSISTENCY of `Display.program`: a host that executes `t` with calls of `A` has at most the chances of `t` with
fair bits and answers that have the law of the output of `A`. -/
theorem chance_le_of_hosted {β γ : Type} [Enc γ] [Enc.Injective γ] [Enc β] [Enc.Injective β] {μ : α → PMF β} [Enc α]
    {δ : Type} [Enc δ] {H : CoinProgram} {z : δ} {t : Alg (Hosting α β) γ}
    (runs : BehavesOn ⊤ H z (t.Shown ((Display.coin (ar := .empty)).add (.program A α β))))
    (guest : ∀ q : α × UnaryNumber, t.Asked ⊤ (Sum.inr q) → Draws A q.1 (μ q.1)) (good : γ → Prop) :
    chance H z good ≤ t.chance (.fresh (S := Hosting α β) (besideBits fun q : α × UnaryNumber => μ q.1))
    {y | good y} := by
  classical
  obtain ⟨m, runs⟩ := runs
  let L : Laws (Hosting α β) := .one (besideBits fun q : α × UnaryNumber => μ q.1)
  have seen : Weighs fairCoin ((Display.coin (ar := .empty)).add (.program A α β))
      ((L.fn 0).restrict (Sum.elim ⊤ fun q => Draws A q.1 (μ q.1))) :=
    have coin := weighs_coin (K := fairCoin) fun _ _ => rfl
    ⟨fun | .inl n => fun x g => Ledger.total_le_iInf fun _ => coin.call n x g | .inr q => weighs_program.call q,
      coin.note⟩
  rw [Alg.chance_fresh, ← ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top Alg.prob_le_one),
    ofReal_chance]
  refine iSup_le fun N => ?_
  refine (mean_le_wp (f := fun r => if ∃ y, good y ∧ Says r y then 1 else 0)
    (runs.width (spells' := fun r' z => ∀ y, Says r' y → y = z) fun _ _ _ agree h _ => eq_of_says agree h) seen
    (fun _ _ _ _ _ => trivial) fun r y only => ?_).trans (Alg.wp_restrict (L.good_top 0) ?_)
  · split
    next found => exact (ite_eq_left (found.elim fun y' h => only y' h.2 ▸ h.1)).ge
    next => exact zero_le
  · rintro (n | q) asked
    exacts [trivial, guest q asked]

end QL.Consistency
