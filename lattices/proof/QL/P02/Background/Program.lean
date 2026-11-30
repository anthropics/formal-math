/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Proc
public import QL.Quantum.Ops.Calls.Law
public import QLStatement.P02.Lemmas.Three.Decoder
import QL.Prob.Uniform.Coins
import QL.Run.Party.Texts.AsText
import QL.Run.Party.Texts.Tape

/-! # A described program with coin and oracle as an algorithm that reads its coins from a tape and makes runs -/

public section

namespace QL.P02

open Crypto ITree Cryptography Alg Common ProgramTable

section
variable {a o : ℕ} {α γ : Type} (f : Option α → γ)

/-- The computation with the coins `r`, `64` for each call of the coin; `f` reads the result. -/
@[expose] def taped : Comp (runAr a o).qsig α → List Bool → Alg runsSig γ
  | .done y, _ => .pure (f (some y))
  | .ask (.call none) _ k, r => taped (k (word 64 r)) (r.drop 64)
  | .ask (.call (some none)) q k, r => (Alg.ask (S := runsSig) (bitList q)).bind fun l => taped (k (word o l)) r
  | .ask .., _ => .pure (f none)

variable {f} {t : Comp (runAr a o).qsig α} {r : List Bool} {n : ℕ}

theorem total_onTape (h : t.CallsWithin (fun x => if x = .inl (some none) then 1 else 0) n) :
    (taped f t r).total (runsAns o) 1 ≤ n := by
  induction t generalizing r n with
  | done => exact zero_le
  | ask e q k ih =>
    cases e
    case call x =>
      obtain _ | _ | ⟨⟨⟩⟩ := x
      · exact ih _ (h.2 _)
      · have pos : 1 ≤ n := h.1
        refine (total_bind_le (total_ask_le _) fun l _ => ih _ (h.2 _)).trans_eq ?_
        exact (Nat.cast_add 1 _).symm.trans (congrArg _ (Nat.add_sub_cancel' pos))
    all_goals exact zero_le

theorem sure_onTape {P : γ → Prop} (h : ∀ y, P (f y)) : (taped f t r).Sure (runsAns o) P := by
  induction t generalizing r with
  | done => exact .pure (h _)
  | ask e q k ih =>
    cases e
    case call x =>
      obtain _ | _ | ⟨⟨⟩⟩ := x
      exacts [ih _, .bind (P := ⊤) (fun _ _ => trivial) fun _ _ => ih _]
    all_goals exact .pure (h _)

/-- The coin is drawn bit by bit; the oracle is a run. -/
private noncomputable def serving :
    ∀ x, BitVec ((runAr a o).qsig.inW x) → Process runsSig (BitVec ((runAr a o).qsig.outW x))
  | none, _ => flipBits 64
  | some none, q => (Process.query (S := runsSig) (bitList q)).bind fun l => .ret (word o l)

variable (β : HBox a o)

/-- The law of a run of the box. -/
@[expose] noncomputable def boxRun (q : BitVec a) : PMF (BitVec o) := (β.law fun i => q[i]).map .ofFnLE

/-- The coin is fair, and the oracle is a run of the box. -/
@[expose] noncomputable def boxRuns : OracleLaw (runAr a o) := .withCoin fun _ => fun
  | none => boxRun β

/-- The answer of the box to a string. -/
private noncomputable abbrev boxAnswer (x : List Bool) : PMF (List Bool) := (β.law fun k => x.getD k false).map .ofFn

private theorem dist_taped :
    (taped f t r).Dist (runsLaws β) ((((toProc serving t).tape r).call (S := runsSig) (boxAnswer β)).map f) := by
  induction t generalizing r with
  | done => exact (Law.pure _).congr (PMF.pure_map ..).symm
  | ask e q k ih =>
    cases e
    case call x =>
      obtain _ | _ | ⟨⟨⟩⟩ := x
      · exact tape_flipBits (S := runsSig) _ r ▸ ih _
      · exact ((Law.ask (S := runsSig) rfl).bind fun l _ => ih _).congr (PMF.map_bind ..).symm
    all_goals exact (Law.pure _).congr (PMF.pure_map ..).symm

/-- With a uniform tape the algorithm has the law of the computation. -/
theorem exists_dist_onTape (h : t.CallsWithin (fun _ => 1) n) : ∃ μ : (Fin (64 * n) → Bool) → PMF γ,
    (∀ r, (taped f t (.ofFn r)).Dist (runsLaws β) (μ r)) ∧
      (PMF.uniformOfFintype _).bind μ = ((Tape.lawOf (boxRuns β) t []).map (·.1)).map f := by
  have fair : (toProc serving t).Fair ⊤ (64 * n) := fair_toProc (fun
    | none, _ => fair_flipBits
    | some none, _ => .ask fun _ _ => .ret) h
  have answers x : ∀ y q, (serving y q).call (S := runsSig) (boxAnswer β) = boxRuns β x y q
    | none, _ => call_flipBits ..
    | some none, q => by
      rw [serving, Process.call_bind, Process.call_query (S := runsSig)]
      simp [boxRuns, OracleLaw.withCoin, boxRun, bitList, Function.comp_def, word_ofFn]
      rfl
  have tape := PMF.eq_of_tv_le_zero ((fair.near_tape le_rfl).call (K := boxAnswer β) fun _ _ _ _ => trivial)
  refine ⟨_, fun _ => dist_taped β, ?_⟩
  same_draws [← call_toProc answers, ← tape, Process.call_draw, coins_eq_uniform]

/-- An execution of the algorithm is the run of the computation with these coins and these answers. -/
private theorem lawOf_givenRuns {u events y} {h : Transcript (runAr a o)}
    (shown : (taped f t (r.drop (64 * h.log.length))).Shown Chain.seen events (some y))
    (answers : (events.filterMap Sum.getLeft?).map Prod.snd <+: u.drop h.base.log.length) :
    ∃ z h', Tape.lawOf (givenRuns r u) t h = .pure (z, h') ∧ f z = y ∧ h'.base.log.reverse.map (bitList ·.1) =
      h.base.log.reverse.map (bitList ·.1) ++ (events.filterMap Sum.getLeft?).map Prod.fst := by
  induction t generalizing h events with
  | done =>
    obtain ⟨rfl, same⟩ := shown
    exact ⟨_, h, rfl, (same _ rfl).symm, by simp⟩
  | ask e q k ih =>
    cases e
    case call x =>
      obtain _ | _ | ⟨⟨⟩⟩ := x
      · rw [taped, List.drop_drop] at shown
        rw [Tape.lawOf, givenRuns, PMF.pure_bind]
        exact ih _ (h := ⟨none, q, _⟩ :: h) shown answers
      · obtain ⟨-, ⟨⟩⟩ | ⟨_, b, events, ⟨-, ⟨⟩⟩ | ⟨_, rfl, same⟩, shown, rfl⟩ := shown
        obtain rfl := same b rfl
        obtain ⟨later, rest⟩ := answers
        replace rest : u.drop h.base.log.length = b :: (_ ++ later) := rest.symm
        have answer : u.getD h.base.log.length [] = b := by
          rw [List.getD_eq_getElem?_getD, ← List.head?_drop, rest]
          rfl
        rw [Tape.lawOf, givenRuns, PMF.pure_bind, answer]
        obtain ⟨z, h', law, out, asked⟩ := ih _ (h := ⟨some none, q, word o b⟩ :: h) shown
          ⟨later, (congrArg List.tail rest).symm.trans List.tail_drop⟩
        exact ⟨z, h', law, out, by simpa using asked⟩
    all_goals
      obtain ⟨rfl, same⟩ := shown
      exact ⟨none, h, rfl, (same _ rfl).symm, by simp⟩

/-- What the algorithm on the tape asks and returns is what the program asks and outputs. -/
theorem asksAs_of_replays {k l j ρ o' : ℕ} {P : Prog Machine.Names Empty} {x : Coset k l}
    {f : Option (BitVec (64 * n)) → Coefficients k} {read : (Fin o' → Bool) → Coefficients k} {work : _ → Fin ρ → Bool}
    (halts : HaltsWith (runAr a o) P [(wordsOf x).length] n (wordsOf x)) (reads : ∀ z y, Says z y → f (some z) = y)
    (h : Chain.Replays (taped f (P.output (runAr a o).qsig [(wordsOf x).length] 0 n (wordsOf x) (64 * n)) r) j a o
      read work) : AsksAs P o n j x r (fun u => Chain.first a (work u)) fun u => read (Chain.first o' (work u)) := by
  intro u len lengths
  obtain ⟨events, shown, answers, -, inputs⟩ := h u len lengths
  obtain ⟨z, h', law, out, asked⟩ := lawOf_givenRuns (h := []) shown answers
  have classical := Prog.Classical.output halts.1 (Θ := (runAr a o).qsig) [(wordsOf x).length] 0 n (wordsOf x) (64 * n)
  obtain _ | z := z
  · have total := (all_map.2 ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => trivial) :
      (P.output (runAr a o).qsig [(wordsOf x).length] 0 n (wordsOf x) (64 * n)).All ⊤).total
    exact absurd (Tape.lawOf_none total classical) (law ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  let agrees (z : BitVec (64 * n)) (h : Transcript (runAr a o)) : Prop :=
    (∀ i < j, Chain.first a (work (u.take i)) = fun b : Fin a => (h.base.log.reverse[i]?.elim 0 Prod.fst).getLsbD b) ∧
      ∀ y, Says z y → read (Chain.first o' (work u)) = y
  refine (Tape.mean_output halts.1 halts.timely fun z h => @ite _ (agrees z h) (Classical.propDecidable _) 1 0).trans
    ((Tape.worth_eq_lawOf classical ..).trans ?_)
  rw [law, PMF.tsum_pure_mul]
  refine ite_eq_left
    ⟨fun i hi => (inputs i hi).1.trans (funext fun b => ?_), fun y spelt => out.symm.trans (reads z y spelt)⟩
  have query : (events.filterMap Sum.getLeft?)[i]?.map Prod.fst = h'.base.log.reverse[i]?.map (bitList ·.1) := by
    rw [← List.getElem?_map, ← List.getElem?_map, asked]
    rfl
  generalize (events.filterMap Sum.getLeft?)[i]? = run, h'.base.log.reverse[i]? = exchange at query
  cases run <;> cases exchange <;> simp_all [bitList]

end

/-! ## Time -/

section
variable {a o : ℕ} {α γ : Type}

/-- No coin is left to toss. -/
private def coinless : ∀ q : (coinSig ⊞ runsSig).Query, Alg runsSig ((coinSig ⊞ runsSig).Answer q) :=
  either (S₁ := coinSig) (fun _ => tick.bind fun _ => .pure fun _ => false) .ask

private theorem text_eq (f : Option α → γ) (t : Comp (runAr a o).qsig α) (r : List Bool) :
    (((toProc serving t).tape r).bind fun z => .ret (f z)).text.subst coinless = taped f t r := by
  induction t generalizing r with
  | done => rfl
  | ask e q k ih =>
    cases e
    case call x =>
      obtain _ | _ | ⟨⟨⟩⟩ := x
      · exact tape_flipBits (S := runsSig) _ r ▸ ih ..
      · exact congrArg (Alg.bind _) (funext fun l => ih ..)
    all_goals rfl

end

variable {Γ : Ctx} {a o m n k : Γ.ι → ℕ} {T : Γ.ι → Table} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word}

/-- `n` transitions of the text `k` of the table, and `m` bits of output. -/
noncomputable abbrev described (a o : ℕ) (T : Table) (k : ℕ) (ps : List ℕ) (input : List Crypto.Word) (n m : ℕ) :
    Comp (runAr a o).qsig (BitVec m) := played askName _ T k ps input (a + o + 64) n m

theorem _root_.QL.ProgramTable.DescribesAt.described {a o k n m T ps input} {P : Prog Machine.Names Empty}
    (h : DescribesAt T nameNo P k) (halts : HaltsWith (runAr a o) P ps n input) :
    described a o T k ps input n m = P.output (runAr a o).qsig ps 0 n input m :=
  h.played_eq (by rintro (_ | _ | ⟨⟨⟩⟩) <;> rfl) halts

private theorem small_answer {q : Γ.ι → List Bool} (ho : PolyU Γ o) :
    Small Γ (fun _ => List Bool) fun i => runsAns (o i) (q i) :=
  .of_le ((ho.bd.mul (.const 2)).add (.const 1)) fun _ y (e : y.length = _) =>
    e ▸ leafCount_le_mul fun b _ => by cases b <;> simp [leafCount]

private theorem answered (ha : PolyU Γ a) (ho : PolyU Γ o) : Answered askName Γ (S := fun _ => runsSig)
    (Θ := fun i => (runAr (a i) (o i)).qsig) (fun i => runsAns (o i)) fun _ => serving := by
  let Δ := Γ.ext (fun _ => ℕ × Memory × ℕ) fun _ _ => True
  let run (p : Δ.ι) := ProgramTable.answer (Θ := (runAr (a p.1) (o p.1)).qsig) serving (some none) p.2.1.2.1 p.2.1.2.2
  have query : Cryptography.Runs Δ (fun p => runsAns (o p.1)) run :=
    ((Cryptography.Runs.query (S := fun _ => runsSig) (by poly) (small_answer ho.weaken)).map
      (poly_word ho.weaken⁺ .var)).map (by poly)
  refine (Cryptography.Runs.ite (t := fun _ => (flipBits 64).bind fun w => .ret (words 0, toWords w)) (t' := run)
    Poly.var.fst.nat_eq_zero runs_coin query.weakenSub).congr fun p => ?_
  unfold askName
  split <;> rfl

/-- The interpreter with its coins on a tape takes polynomial time in the description and the number of steps. -/
theorem brisk_onTape {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {f : ∀ i, Option (BitVec (m i)) → γ i} {r : Γ.ι → List Bool}
    (hT : Poly Γ T) (hk : Poly Γ k) (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input)
    (ha : PolyU Γ a) (ho : PolyU Γ o) (hm : PolyU Γ m) (hn : PolyU Γ n) (hr : Poly Γ r)
    (hf : Poly (Γ.all fun i => Option (BitVec (m i))) fun p => f p.1 p.2.1) : Brisk Γ (fun i => runsAns (o i))
      fun i => taped (f i) (described (a i) (o i) (T i) (k i) (ps i) (input i) (n i) (m i)) (r i) := by
  have run := runs_played hT hk hps le hi hm hn ((ha.un_add ho).un_add (.un_const 64))
    (by rintro _ (_ | _ | ⟨⟨⟩⟩) <;> simp [wordBits]; omega) (answered ha ho)
  have text := ((run.onTape hr).map (f := f) (hf.at Ctx.Le.refl.ext .var fun _ => trivial)).brisk_text
    (small_answer ho.weaken)
  have told {P} : PolyU (Γ.query (fun _ => coinSig) P) fun p => p.2.1 :=
    @Poly.var _ (fun _ => ℕ) (fun _ => ⟨fun n => enc (UnaryNumber.mk n)⟩) _
  refine (text.subst (h := fun _ => coinless) (ans' := fun i => runsAns (o i)) (.reply_cases
    (Feas.tick.bind (.pure (Poly.weaken (.fun_const (.fin told) (.const false)))))
    (.ask (@Poly.var _ (fun _ => List Bool) _ _) (small_answer ho.weaken))) ?_ ?_).congr fun _ => text_eq ..
  · rintro _ (_ | _) -
    exacts [fun _ _ => trivial, fun _ h => h]
  · rintro _ (_ | _) <;> trivial

end QL.P02
