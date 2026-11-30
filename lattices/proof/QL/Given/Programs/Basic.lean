/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Interp.Proc
public import QL.Close.Party.PartyOracle
import QL.Close.Short.ToPoly
import QL.Close.Words.Shapes
import QL.Poly.Given.Held

/-! # Programs of the trusted machine as texts

`P.text u x` carries out the program `P` with coin and oracle, told `u` and given `x`; it puts the queries to an
oracle for objects. With a stateless oracle its law has what `PolyOracleProgram.Runs` says of `P`. -/

public section

open scoped ENNReal

namespace QL.Common

open Alg Crypto Machine ProgramTable Cryptography

/-! ## Queries, answers and outputs as words -/

section
variable {I α : Type} {O : I → Type} {W : ℕ}

/-- The query with which the word `q` begins. -/
@[expose] def readQuery [Enc I] [Dec I] (q : BitVec W) : I := dec (BinaryTree.parse (bitList q))

variable [Enc I] [Dec I] [∀ x, Enc (O x)]

theorem IsQuery.read {q : BitVec W} {x : I} (h : IsQuery q x) : readQuery q = x := by
  obtain ⟨l, e⟩ : Holds q x := h.2 ▸ holds_word h.1
  rw [readQuery, ← e, bitsOf_eq, BinaryTree.parse_prefixCode_append, dec_enc]

theorem writeAns_clip [Enc α] {b : ℕ} (h : W ≤ b) (o : Option α) : writeAns W (clip b o) = writeAns W o := by
  rcases o with _ | y
  · rfl
  · by_cases e : leafCount y ≤ b
    · simp [clip, Option.filter, e]
    · have := BinaryTree.length_prefixCode (enc y)
      simp only [leafCount] at e
      simp [clip, Option.filter, leafCount, e, writeAns, show ¬(enc y).prefixCode.length ≤ W by omega]

private theorem map_clip [Enc α] {b : ℕ} (h : W ≤ b) (μ : PMF (Option α)) :
    (μ.map (clip b)).map (writeAns W) = μ.map (writeAns W) :=
  (PMF.map_comp ..).trans (congrArg μ.map (funext (writeAns_clip h)))

variable (O) in
/-- The query is read from the word and put to the oracle; the answer is written as a word. -/
@[expose] def askWord (q : BitVec W) : Process (askSig I O) (BitVec W) :=
  (Process.query (S := askSig I O) (readQuery q)).bind fun o => .ret (writeAns W o)

/-- The stateless oracle `𝒪` as an oracle on words. -/
@[expose]
noncomputable def RandomFunction.onWords (𝒪 : RandomFunction I O) (W : ℕ) :
    AnswerLaw W := fun _ q => (𝒪 (readQuery q)).map (writeAns W)

theorem RandomFunction.obeys_onWords
    [∀ x, Enc.Injective (O x)] {𝒪 : RandomFunction I O} : Obeys (𝒪.onWords W) 𝒪.spec := fun t q x hq => by
  obtain rfl := hq.read
  refine ⟨_, rfl, fun y hy => ?_⟩
  rw [RandomFunction.onWords, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_singleton]
  exact congrArg _ (Set.ext fun _ => holds_writeAns.trans (and_iff_right hy))

private theorem call_askWord (𝒪 : RandomFunction I O) (q : BitVec W) :
    (askWord O q).call 𝒪 = (𝒪 (readQuery q)).map (writeAns W) := by
  rw [askWord, Process.call_bind, Process.call_query (S := askSig I O)]; rfl

private theorem onWords_eq (𝒪 : RandomFunction I O) : 𝒪.onWords W = fun _ q => (askWord O q).call 𝒪 :=
  funext₂ fun _ _ => (call_askWord ..).symm

end

section
variable {Γ : Ctx} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)] [∀ i x, Enc (O i x)]
  [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ} {W : Γ.ι → ℕ} {r : ∀ i, BitVec (W i)}

attribute [poly] poly_word

theorem poly_readQuery (hI : PolyDec Γ I) (hW : PolyU Γ W) (h : Poly Γ r) : Poly Γ fun i => (readQuery (r i) : I i) :=
  hI.app (poly_bitList hW h).val_parse

@[poly] theorem poly_writeAns {o : ∀ i, Option (γ i)} (hW : PolyU Γ W) (h : Poly Γ o) :
    Poly Γ fun i => writeAns (W i) (o i) := by
  have ones : Poly Γ fun i => BitVec.allOnes (W i) :=
    .bv_of_bits hW (Poly.congr (.const true) fun p => by simp [p.2.2])
  exact .option_elim h ones.weakenSub (.ite' ((Poly.val_prefixCode Poly.var.enc).list_length.nat_le hW.toPoly.weaken)
    (poly_word hW.weaken (.val_prefixCode Poly.var.enc)) ones.weaken)

private theorem runs_askWord (hI : PolyDec Γ I) (hb : PBd (Γ.ext I fun _ _ => True) fun p => bd p.1 p.2.1)
    (hW : PolyU Γ W) (h : Poly Γ r) : Cryptography.Runs Γ (fun i => shortAns (bd i)) fun i => askWord (O i) (r i) := by
  have query : Poly Γ fun i => (readQuery (r i) : I i) := poly_readQuery hI hW h
  have bound := hb.le (Ctx.Le.refl.cut query fun _ => trivial)
  exact (Cryptography.Runs.query (S := fun i => askSig (I i) (O i)) query (small_shortAns bound)).bind
    (fun _ _ _ => trivial)
    (.ret (poly_writeAns hW.weaken .var)) fun _ _ _ => rfl

end

/-! ## Objects and the trees that encode them -/

section
open Function
variable {α γ : Type} [Enc α] [Enc γ] [Enc.Injective γ]

theorem bitsOf_enc (x : α) : bitsOf (enc x) = bitsOf x := (bitsOf_eq x).symm

theorem decoded_iff {v : BinaryTree} {y : γ} : partialInv enc v = some y ↔ enc y = v :=
  Enc.Injective.inj.isPartialInv y v

theorem map_decoded (ν : PMF (Option BinaryTree)) (y : γ) :
    ν.map (·.bind (partialInv enc)) (some y) = ν (some (enc y)) := by
  have read (o : Option BinaryTree) : some y = o.bind (partialInv enc) ↔ some (enc y) = o := by
    cases o <;> simp [eq_comm (a := some y), decoded_iff]
  rw [PMF.map_apply, tsum_eq_single (some (enc y)) fun o ne => ite_eq_right fun h => ne ((read o).1 h).symm,
    ite_eq_left ((read _).2 rfl)]

theorem QueriesIn.onTrees {I : Type} [Enc I] {W : ℕ} {log : Log W} {ok : I → Prop} {few : ℕ → Prop}
    (h : QueriesIn (fun l => few l.length ∧ ∀ y ∈ l, ok y) log) :
    QueriesIn (fun l => few l.length ∧ ∀ v ∈ l, ∃ q, ok q ∧ enc q = v) log :=
  have ⟨l, queries, few, all⟩ := h
  ⟨l.map enc, List.forall₂_map_right_iff.2 (queries.imp fun _ _ hq => by simpa only [IsQuery, bitsOf_enc] using hq),
    by simpa using few, List.forall_mem_map.2 fun y hy => ⟨y, all y hy, rfl⟩⟩

omit [Enc.Injective γ] in
/-- A program that asks an oracle for objects asks an oracle for the trees that encode them; `tree` rewrites answers. -/
theorem PolyOracleProgram.Runs.onTrees {I : Type} {O : I → Type} {O' : BinaryTree → Type} [Enc I] [∀ q, Enc (O q)]
    [∀ v, Enc (O' v)] {L : OracleClass I O} {L' : OracleClass BinaryTree O'} [L'.Total] {P : PolyOracleProgram} {u : ℕ}
    {x : α} {ok Q} {Φ : PMF (Option γ) → Prop} (h : P.Runs u x L ok Q Φ) (tree : ∀ q, O q → O' (enc q))
    (same : ∀ q y, enc (tree q y) = enc y)
    (laws : ∀ q, ∀ ν ∈ L' (enc q), ∃ μ ∈ L q, ∀ y, μ (some y) = ν (some (tree q y))) :
    P.Runs u x L' (fun v => ∃ q, ok q ∧ enc q = v) Q Φ := by
  have obeys {W} (K : AnswerLaw W) (hK : Obeys K L') : Obeys K L := fun t w q hq => by
    obtain ⟨ν, hν, law⟩ := hK t w (enc q) (by simpa only [IsQuery, bitsOf_enc] using hq)
    obtain ⟨μ, hμ, e⟩ := laws q ν hν
    refine ⟨μ, hμ, fun y hy => ?_⟩
    simpa only [Holds, bitsOf_eq, same, e] using law (tree q y) (by simpa only [bitsOf_eq, same] using hy)
  refine ⟨h.halts, inferInstance, fun κ input given K hK => ?_, h.output.mono obeys fun _ => id⟩
  exact Tape.prob_eq_one_of_imp (h.calls κ input given K (obeys K hK)) fun _ =>
    .onTrees (few := fun n => n ≤ Q)

end

/-! ## The lists of the queries -/

section
variable {S : Interface} {α : Type} {K : ∀ q, PMF (S.Answer q)} {u : Process S α} {s : List S.Query}

variable (K) in
/-- The stateless oracle `K`, which keeps the queries, the latest first. -/
@[expose] noncomputable def queryLog (q : S.Query) (s : List S.Query) : PMF (S.Answer q × List S.Query) :=
  (K q).map (·, q :: s)

private theorem mem_run_ask {q k z} : z ∈ ((Process.ask q k : Process S α).run (queryLog K) s).support ↔
    ∃ a ∈ (K q).support, z ∈ ((k a).run (queryLog K) (q :: s)).support := by
  simp only [Process.run_ask, queryLog, PMF.bind_map, PMF.mem_support_bind_iff, Function.comp_apply]

private theorem suffix_queryLog {z} (h : z ∈ (u.run (queryLog K) s).support) : s <:+ z.2 := by
  refine Process.run_inv (I := (s <:+ ·)) (fun _ _ earlier _ hr => ?_) List.suffix_rfl z h
  obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact earlier.trans (List.suffix_cons ..)

/-- Every execution with possible answers is the beginning of a run that has positive probability. -/
theorem exists_mem_run {l y} (o : u.Next (fun q a => a ∈ (K q).support) l y) :
    ∃ z ∈ (u.run (queryLog K) s).support, y.elim (fun q => q :: ((l.map (·.1)).reverse ++ s) <:+ z.2)
      fun _ => z.2 = (l.map (·.1)).reverse ++ s := by
  induction u generalizing l s with
  | ret a =>
    obtain ⟨rfl, rfl⟩ := o
    exact ⟨(a, s), (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩
  | ask q k ih =>
    obtain ⟨rfl, rfl⟩ | ⟨a, l, ha, rfl, o⟩ := o
    · obtain ⟨z, hz⟩ := ((Process.ask q k).run (queryLog K) s).support_nonempty
      obtain ⟨a, -, later⟩ := mem_run_ask.1 hz
      exact ⟨z, hz, suffix_queryLog later⟩
    · obtain ⟨z, hz, kept⟩ := ih a (s := q :: s) o
      exact ⟨z, mem_run_ask.2 ⟨a, ha, hz⟩, by simpa using kept⟩
  | draw μ k ih =>
    obtain ⟨b, hb, o⟩ := o
    obtain ⟨z, hz, kept⟩ := ih b o
    exact ⟨z, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, hz⟩, kept⟩

end

/-! ## Programs that are told `u` and given `x` -/

section
variable {I α γ : Type} {O : I → Type} [Enc I] [Dec I] [∀ x, Enc (O x)] [Enc α] [Enc γ] [Dec γ]

theorem PolyOracleProgram.wide_le (P : PolyOracleProgram) (u : ℕ) {x : α} {n : ℕ} (h : (bitsOf x).length ≤ n) :
    P.wide u x ≤ P.width n u := by
  have : (wordsOf x).length ≤ n := by simpa [wordsOf, toWords] using (words_le _).trans h
  unfold PolyOracleProgram.wide Bounded.width; gcongr

variable (O) in
/-- The program `P`, told `u` and given `x`, as a party that returns a word. -/
@[expose]
noncomputable def PolyOracleProgram.onWords (P : PolyOracleProgram) (u : ℕ) (x : α) :
    Process (askSig I O) (Option (BitVec (P.wide u x))) :=
  toProc (withCoin (askWord O)) (askPlayed P.prog [(wordsOf x).length, u] (wordsOf x) (P.wide u x)
    (P.time (wordsOf x).length u) (P.wide u x))

variable (O γ) in
/-- The same, the output being read from the word. -/
@[expose] noncomputable def PolyOracleProgram.party (P : PolyOracleProgram) (u : ℕ) (x : α) :
    Process (askSig I O) (Option γ) :=
  (P.onWords O u x).bind fun o => .ret (o.bind fun r => readOut (bitList r))

variable (O γ) in
/-- The program `P`, told `u` and given `x`, as a text. -/
@[expose] noncomputable def PolyOracleProgram.text (P : PolyOracleProgram) (u : ℕ) (x : α) : Alg (Ask I O) (Option γ) :=
  (P.party γ O u x).text

variable (γ) in
/-- The law of the output with the stateless oracle `𝒪`. -/
@[expose]
noncomputable def PolyOracleProgram.law (P : PolyOracleProgram) (u : ℕ) (x : α) (𝒪 : RandomFunction I O) :
    PMF (Option γ) := (P.party γ O u x).call 𝒪

variable {P : PolyOracleProgram} {u : ℕ} {x : α} {bd : I → ℕ} {𝒪 : RandomFunction I O} {ok : I → Prop} {Q : ℕ∞}
  {Φ : PMF (Option γ) → Prop}

theorem exists_fair_party {ans} : ∃ n, (P.party γ O u x).Fair ans n := by
  obtain ⟨_, fair⟩ : ∃ n, (P.onWords O u x).Fair ans n := exists_fair_withCoin (fun _ => ⟨1, .ask fun _ _ => .ret⟩) _
  exact ⟨_, fair.bind (m := 0) fun _ _ => .ret⟩

private theorem carries_text {ans} : Cryptography.Carries ans 0 (P.text γ O u x) (P.party γ O u x) :=
  exists_fair_party.choose_spec.carries (.refl le_rfl)

/-- Answers that do not fit into a word may be dropped. -/
theorem PolyOracleProgram.call_clip (hb : ∀ y, P.wide u x ≤ bd y) :
    (P.party γ O u x).call (𝒪.clip bd) = P.law γ u x 𝒪 := by
  have same : (P.onWords O u x).call (𝒪.clip bd) = (P.onWords O u x).call 𝒪 := by
    refine (call_toProc (K := (𝒪.onWords _).law) ?_ _).trans (call_toProc ?_ _).symm
    all_goals rintro _ (_ | _ | ⟨⟨⟩⟩) q
    exacts [call_flipBits .., (call_askWord ..).trans (map_clip (hb _) _), call_flipBits .., call_askWord ..]
  simp only [PolyOracleProgram.law, PolyOracleProgram.party, Process.call_bind, Process.call_ret, same]

/-- With a stateless oracle, the text has a law, whatever the program. -/
theorem PolyOracleProgram.dist_text (hb : ∀ y, P.wide u x ≤ bd y) :
    (P.text γ O u x).Dist (askLaws bd 𝒪.spec) (P.law γ u x 𝒪) := by
  obtain ⟨μ, hμ, near⟩ :=
    (carries_text (γ := γ) (P := P) (u := u) (x := x) (ans := ⊤)).dist (𝒪.clip bd) fun _ _ _ _ => trivial
  rw [laws_spec]
  exact hμ.congr ((PMF.eq_of_tv_le_zero near).trans (call_clip hb))

/-- The probability of the output `y` on the machine. -/
theorem PolyOracleProgram.prob_says (halts : P.Halts u x) (y : γ) :
    P.prob u (wordsOf x) (𝒪.onWords (P.wide u x)) (Says ·.out y) = P.law γ u x 𝒪 (some y) := by
  classical
  refine (onWords_eq 𝒪 ▸ mean_eq_call_toProc (halts _ _ (gives_wordsOf x)) fun r : BitVec (P.wide u x) =>
    if Says r y then 1 else 0).trans ?_
  simp only [PolyOracleProgram.law, PolyOracleProgram.party, PolyOracleProgram.onWords,
    askPlayed_eq (W := P.wide u x) (halts _ _ (gives_wordsOf x)), Process.call_bind, readOut_eq]
  exact (map_said ..).symm

/-- What the program surely writes, the party returns. -/
theorem PolyOracleProgram.good_of_mem_law {good : γ → Prop}
    (sure : P.prob u (wordsOf x) (𝒪.onWords (P.wide u x)) (fun r => ∃ y, good y ∧ Says r.out y) = 1) {o}
    (possible : o ∈ (P.law γ u x 𝒪).support) : ∃ y ∈ o, good y := by
  classical
  have played := (onWords_eq 𝒪 ▸ sure).ge.trans
    (mean_le_call_toProc fun r : BitVec (P.wide u x) => if ∃ y, good y ∧ Says r y then 1 else 0)
  simp only [PolyOracleProgram.law, PolyOracleProgram.party, Process.call_bind, Process.call_ret,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at possible
  obtain ⟨w, possible, rfl⟩ := possible
  have written := PMF.eq_one_of_one_le_tsum played (by rintro (_ | _) <;> simp [ite_le_one]) possible
  obtain _ | r := w
  · simp at written
  obtain ⟨y, good_y, spelled⟩ : ∃ y, good y ∧ Says r y := by simpa using written
  exact ⟨y, (readOut_eq _).trans (said_eq_some.2 spelled), good_y⟩

theorem QueriesIn.read {W : ℕ} {E : List I → Prop} {l : Log W} (h : QueriesIn E l) :
    E (l.map fun e => readQuery e.1) := by
  obtain ⟨ys, queries, hE⟩ := h
  suffices (l.map fun e => readQuery e.1) = ys from this ▸ hE
  clear hE
  induction queries with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, ih, h.read]

variable (P u x 𝒪) in
/-- With the stateless oracle `𝒪`, the list of the queries on the words of `x` is in `E`. -/
@[expose] def PolyOracleProgram.AsksOf (E : List I → Prop) : Prop :=
  P.prob u (wordsOf x) (𝒪.onWords (P.wide u x)) (fun r => QueriesIn E r.side.base.log) = 1

theorem PolyOracleProgram.AsksOf.mono {E E' : List I → Prop} (h : P.AsksOf u x 𝒪 E) (hE : ∀ l, E l → E' l) :
    P.AsksOf u x 𝒪 E' :=
  Tape.prob_eq_one_of_imp h fun _ ⟨l, queries, e⟩ => ⟨l, queries, hE l e⟩

open Classical in
/-- What is sure of the list of the queries holds in every run of the party. -/
private theorem PolyOracleProgram.AsksOf.run {E : List I → Prop} (h : P.AsksOf u x 𝒪 E) (hb : ∀ y, P.wide u x ≤ bd y) :
    ∀ z ∈ ((P.party γ O u x).run (queryLog (S := askSig I O) (𝒪.clip bd)) []).support, E z.2 := by
  let asked (l : Log (P.wide u x)) : List I := l.map fun e => readQuery e.1
  have answers (t : Transcript (oracleAndCoin (P.wide u x))) (q) :
      (askWord O q).run (queryLog (S := askSig I O) (𝒪.clip bd)) (asked t.base.log) =
        (𝒪.onWords _ t q).map fun a => (a, asked ((q, a) :: t.base.log)) := by
    rw [RandomFunction.onWords, ← map_clip (hb (readQuery q)), askWord, Process.run_bind,
      Process.run_query (S := askSig I O), queryLog, PMF.bind_map, PMF.map_comp]
    rfl
  have sure : 1 ≤ ∑' z, (P.onWords O u x).run (queryLog (S := askSig I O) (𝒪.clip bd)) [] z *
      z.1.elim 0 fun _ => if E z.2 then 1 else 0 := by
    refine le_trans ?_ (kernel_mean_le (φ := asked) answers fun _ s => if E s then 1 else 0)
    refine h.ge.trans (OracleLaw.mean_mono fun r => ?_)
    split
    · exact ge_of_eq (ite_eq_left (QueriesIn.read ‹_›))
    · exact zero_le
  intro z hz
  simp only [PolyOracleProgram.party, Process.run_bind, Process.run_ret, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hz
  obtain ⟨⟨o, s⟩, hz, rfl⟩ := hz
  exact (PMF.exists_of_one_le_tsum sure hz).elim fun _ => And.right

/-- The prices of the queries, in every execution. -/
theorem PolyOracleProgram.AsksOf.party {p : I → ℕ} {Q : ℕ} (h : P.AsksOf u x 𝒪 fun l => (l.map p).sum ≤ Q)
    (hb : ∀ y, P.wide u x ≤ bd y) : (P.party γ O u x).CostsOn (clipped bd 𝒪.spec) p Q := by
  refine Process.costsOn_iff_next.2 fun l q o => ?_
  rw [show clipped bd 𝒪.spec = _ from funext₂ fun _ _ => propext clipped_spec] at o
  obtain ⟨z, hz, later, all⟩ := exists_mem_run (s := []) o
  have spent := h.run hb z hz
  have reversed : ((l.map (·.1)).reverse.map p).sum = (l.map fun e => p e.1).sum := by
    rw [List.map_reverse, List.sum_reverse, List.map_map]
    rfl
  simp only [← all, List.append_nil, List.map_append, List.map_cons, List.sum_append, List.sum_cons, reversed] at spent
  exact (Nat.add_comm ..).trans_le (le_of_add_le_right spent)

/-- The prices of the queries. -/
theorem PolyOracleProgram.AsksOf.costs {p : I → ℕ} {Q : ℕ} (h : P.AsksOf u x 𝒪 fun l => (l.map p).sum ≤ Q)
    (hb : ∀ y, P.wide u x ≤ bd y) :
    (P.text γ O u x).wp ((Laws.on (askLaws bd 𝒪.spec).ans).fn (Sum.elim 0 fun y => p y)) 0 0 ≤ Q :=
  le_trans (wp_mono_laws (fun q _ hμ a ha => ans_le q a (hμ a ha)) le_rfl le_rfl)
    (carries_text.costs p Q (h.party hb))

open Classical in
/-- The queries. -/
theorem PolyOracleProgram.AsksOf.text (h : P.AsksOf u x 𝒪 (∀ y ∈ ·, ok y)) (hb : ∀ y, P.wide u x ≤ bd y) :
    (P.text γ O u x).Asks (askLaws bd 𝒪.spec).ans (Sum.elim ⊤ ok) := by
  rintro (_ | y) asked
  · trivial
  have free : P.AsksOf u x 𝒪 fun l => (l.map fun y => if ok y then 0 else 1).sum ≤ 0 := h.mono fun l hl =>
    (List.sum_eq_zero (List.forall_mem_map.2 fun y hy => ite_eq_left (hl y hy))).le
  obtain ⟨l, next⟩ := Process.asked_iff_next.1 (carries_text.asked y (asked.mono ans_le))
  have price := Process.costsOn_iff_next.1 (free.party (γ := γ) hb) l y next
  by_contra bad
  simp [show ¬ok y from bad] at price

/-- The number of queries. -/
theorem PolyOracleProgram.AsksOf.queries {Q : ℕ} (h : P.AsksOf u x 𝒪 (·.length ≤ Q)) (hb : ∀ y, P.wide u x ≤ bd y) :
    (P.text γ O u x).wp ((Laws.on (askLaws bd 𝒪.spec).ans).fn queryPrice) 0 0 ≤ Q := by
  simpa [queryPrice, Pi.one_def] using
    (h.mono fun l hl => by simpa using hl).costs (γ := γ) (p := fun _ => 1) (Q := Q) hb

variable [∀ x, Enc.Injective (O x)]

/-- What the program does with a stateless oracle. -/
theorem PolyOracleProgram.Runs.law (h : P.Runs u x 𝒪.spec ok Q Φ) : Φ (P.law γ u x 𝒪) := by
  obtain ⟨μ, hμ, e⟩ := h.output _ _ (gives_wordsOf x) _ RandomFunction.obeys_onWords
  exact (PMF.ext_some fun y => (e y).symm.trans (PolyOracleProgram.prob_says h.halts y)) ▸ hμ

omit [Dec γ] in
/-- The same, the output being read as a tree. -/
theorem PolyOracleProgram.Runs.law_tree [Enc.Injective γ] (h : P.Runs u x 𝒪.spec ok Q Φ) :
    Φ ((P.law BinaryTree u x 𝒪).map (·.bind (Function.partialInv enc))) := by
  obtain ⟨μ, hμ, e⟩ := h.output _ _ (gives_wordsOf x) _ RandomFunction.obeys_onWords
  refine (congrArg Φ (PMF.ext_some fun y => ?_)).mp hμ
  rw [← e, map_decoded, ← PolyOracleProgram.prob_says h.halts]
  simp only [Says, bitsOf_enc]
  rfl

end

variable {Γ : Ctx} {I α γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)] [∀ i x, Enc (O i x)]
  [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Dec (γ i)]
  {bd : ∀ i, I i → ℕ} {u n : Γ.ι → ℕ} {x : ∀ i, α i} (P : PolyOracleProgram)

@[poly] theorem PolyOracleProgram.poly_width (hn : PolyU Γ n) (hu : PolyU Γ u) : PolyU Γ fun i => P.width (n i) (u i) :=
  (Poly.un_const 64).un_mul (((hn.un_add hu).un_add (.un_const 2)).un_pow P.widthExponent)

@[poly] theorem PolyOracleProgram.poly_wide (hu : PolyU Γ u) (hx : Poly Γ x) : PolyU Γ fun i => P.wide (u i) (x i) :=
  P.poly_width hx.wordsOf.un_length hu

theorem PolyOracleProgram.polyU_time (hu : PolyU Γ u) (hx : Poly Γ x) :
    PolyU Γ fun i => P.time (wordsOf (x i)).length (u i) :=
  ((hx.un_wordBits.un_add hu).un_add (.un_const 2)).un_pow P.timeExponent

theorem pbd_told (hu : PolyU Γ u) (hx : Poly Γ x) : PBd Γ fun i => [(wordsOf (x i)).length, u i].sum :=
  ((PBd.length hx.wordsOf).add hu.bd).of_le fun _ => by simp

/-- The output is read from the last word. -/
theorem runs_readOut {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)} {W : Γ.ι → ℕ}
    {t : ∀ i, Process (S i) (Option (BitVec (W i)))} (h : Cryptography.Runs Γ ans t) (hW : PolyU Γ W)
    (hγ : PolyDec Γ γ) :
    Cryptography.Runs Γ ans fun i => (t i).bind fun o => .ret (o.bind fun r => readOut (bitList r) : Option (γ i)) :=
  have read : Poly (Γ.ext (fun i => Option (BitVec (W i))) fun _ _ => True)
      fun p => (p.2.1.bind fun r => readOut (bitList r) : Option (γ p.1)) :=
    Poly.var.option_bind (poly_readOut hγ.weaken.weaken (poly_bitList hW.weaken.weaken .var))
  h.bind (fun _ _ _ => trivial) (.ret read) fun _ _ _ => rfl

theorem PolyOracleProgram.runs_party (hu : PolyU Γ u) (hx : Poly Γ x) (hI : PolyDec Γ I) (hγ : PolyDec Γ γ)
    (hb : PBd (Γ.ext I fun _ _ => True) fun p => bd p.1 p.2.1) :
    Cryptography.Runs Γ (fun i => shortAns (bd i)) fun i => P.party (γ i) (O i) (u i) (x i) := by
  have width : Poly Γ fun i => UnaryNumber.mk (P.wide (u i) (x i)) := P.poly_wide hu hx
  have wide : PolyU Γ fun i => P.wide (u i) (x i) := width
  exact runs_readOut (runs_withCoin P.prog (hx.wordsOf.list_length.cons (hu.toPoly.cons .nil)) (pbd_told hu hx)
    hx.wordsOf wide wide (P.polyU_time hu hx)
    (runs_askWord hI.weaken (hb.le (Ctx.Le.refl.ext.ext.cut .var fun _ => trivial)) wide.weaken .var)) wide hγ

end QL.Common
