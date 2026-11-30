/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Short.ToPoly
public import QLStatement.Base.Tie.Guest.Passage
import QL.Given.Programs.Stepwise
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
public import QL.Run.Short.Basic
public import QL.Data.Read.Decode
import QL.Data.Read.Spells

/-! # A deterministic program with an oracle as a text that records its states -/

public section

open scoped ENNReal

namespace QL.Common

open Alg Crypto Machine ProgramTable Cryptography

section
variable {I α γ : Type} [Enc I] [Dec I] [Enc α] [Enc γ] [Dec γ] {O : I → Type} [∀ q, Enc (O q)] {F : ∀ q, O q}

variable (O) in
/-- The coin returns zeros. A tree is read as a query and asked; the answer is passed on if it has at most `W` bits. -/
private def coinless (W : ℕ) :
    ∀ q : (Ask BinaryTree fun _ => BinaryTree).Query, Alg ⟨I, O⟩ ((Ask BinaryTree fun _ => BinaryTree).Answer q)
  | .inl _ => tick.bind fun _ => .pure fun _ => false
  | .inr v => (Alg.ask (S := ⟨I, O⟩) (dec v)).bind fun a => .pure (clip W (some (enc a)))

variable (γ O) in
/-- The program `P`, told `u` and given `x`, as a text that records the states of `P`. -/
noncomputable def PolyOracleProgram.plainly (P : PolyOracleProgram) (u : ℕ) (x : α) : Alg ⟨I, O⟩ γ :=
  ((P.stepwise γ (fun _ : BinaryTree => BinaryTree) u x).subst (coinless O (P.wide u x))).bind fun o =>
    .pure (o.getD (dec .nil))

variable {P : PolyOracleProgram} {u : ℕ} {x : α}

variable {B : Search I O} {ok : I → Prop} {Q : ℕ} {good : γ → Prop}

open Classical in
variable (B F) in
/-- An oracle that may give every correct answer, as far as words of `W` bits tell answers apart. -/
private noncomputable def anySolution (W : ℕ) :
    RandomFunction I O := fun q => (PMF.uniformOfFintype (BitVec W)).map fun w =>
  some (if h : ∃ a, (B.IsInstance q → B.IsSolution q a) ∧ writeAns W (some a) = w then h.choose else F q)

omit [Enc I] [Dec I] in
private theorem anySolution_mem (sol : ∀ q, B.IsInstance q → B.IsSolution q (F q)) (W q) :
    anySolution F B W q ∈ B.spec 1 q := by
  refine fun inst => (PMF.pr_eq_one fun _ mem => ?_).ge
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 mem
  refine ⟨_, rfl, ?_⟩
  split_ifs with found
  exacts [found.choose_spec.1 inst, sol q inst]

private theorem mem_anySolution {W t} {w : BitVec W}
    {a} (right : B.IsInstance (readQuery w) → B.IsSolution (readQuery w) a) :
    writeAns W (some a) ∈ ((anySolution F B W).onWords W t w).support := by
  have found : ∃ a', (B.IsInstance (readQuery w) → B.IsSolution (readQuery w) a') ∧
      writeAns W (some a') = writeAns W (some a) :=
    ⟨a, right, rfl⟩
  refine (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_map_iff ..).2
    ⟨writeAns W (some a), PMF.mem_support_uniformOfFintype _, rfl⟩, ?_⟩
  rw [dite_eq_left found, found.choose_spec.2]

/-- The text is the run of the program, as long as the answers are correct. -/
theorem PolyOracleProgram.ComputesOn.runPlain [∀ q, Enc.Injective (O q)] (h : P.ComputesOn u x B ok Q good)
    (sol : ∀ q, B.IsInstance q → B.IsSolution q (F q)) : P.RunPlain u x B (P.plainly γ O u x) := by
  refine ⟨fun F => ?_, fun es y run => ?_⟩
  · obtain ⟨_, fair⟩ := exists_fair_party (P := P) (γ := γ) (O := fun _ : BinaryTree => BinaryTree) (u := u) (x := x)
    obtain ⟨o, out⟩ := fair.exists_out_text
      (A := fun q => (coinless O (P.wide u x) q).Out (graph F))
      (by rintro (_ | _); exacts [⟨_, (), out_tick, rfl⟩, ⟨_, _, rfl, rfl⟩])
    exact ⟨_, o, out_subst.2 ((Process.out_noting _).2 (by rwa [party_journal])), rfl⟩
  obtain ⟨o, played, rfl⟩ := shown_map.1 run
  let right (q : I) (a : O q) : Prop := B.IsInstance q → B.IsSolution q a
  let D : Display (Ask BinaryTree fun _ => BinaryTree) _ :=
    ⟨fun q => (coinless O (P.wide u x) q).inr.Shown (openly right), (openly right).note⟩
  have trees : SeenBy D (P.journal γ (fun _ : BinaryTree => BinaryTree) u x) es o :=
    Shown.of_subst (D := openly right) (ans' := ⊤) (h := fun q => (coinless O (P.wide u x) q).inr) rfl
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => id) (subst_subst .. ▸ played)
  have asked {w l a} (answered : SeenBy D (putWord (fun _ : BinaryTree => BinaryTree) w) l a) :
      ∃ b, right (readQuery w) b ∧ l = [.inl (.inr ⟨_, b⟩)] ∧ a = writeAns (P.wide u x) (some b) := by
    obtain ⟨l, w, _, call, last, rfl⟩ := shown_bind.1 answered
    obtain ⟨rfl, rfl⟩ := shown_pure.1 last
    obtain ⟨b, asked, rfl⟩ := shown_map.1 call
    exact ⟨b, (openly_query asked).1, (List.append_nil l).trans (openly_query asked).2, writeAns_clip le_rfl _⟩
  have sees : Faithful (ar := oracleAndCoin (P.wide u x)) D
      (fun e l => e.name = none ∧ l = [] ∨ seenAs (fun _ a => writeAns _ (some a)) e l)
      (withCoin (putWord fun _ : BinaryTree => BinaryTree)) := by
    refine ⟨fun _ _ => openly_note (ans := right), ?_⟩
    rintro (_ | _ | ⟨⟨⟩⟩) q l a answered
    · obtain ⟨_, bits, _, flips, last, rfl⟩ := Process.shown_noting_bind answered
      obtain ⟨L, tosses, rfl, -⟩ := Process.shown_tosses _ flips
      refine ⟨[], (SeenBy.ret last).1 ▸ (List.append_nil _).trans (List.flatten_eq_nil_iff.2 fun l hl => ?_),
        .inl ⟨rfl, rfl⟩⟩
      obtain ⟨_, -, toss⟩ := Crypto.forall₂_mem_right tosses hl
      obtain ⟨_, _, _, idle, zeros, rfl⟩ := shown_bind.1 toss
      rw [shown_tick idle, (shown_pure.1 zeros).1]
      rfl
    · obtain ⟨b, -, rfl, rfl⟩ := asked answered
      exact ⟨[.inr ⟨_, b⟩], rfl, .inr ⟨_, b, rfl, fun _ hq => hq.read.symm, rfl⟩⟩
  let K := (anySolution F B (P.wide u x)).onWords (P.wide u x)
  have possible t o q l a (answered : SeenBy D (withCoin (putWord fun _ : BinaryTree => BinaryTree) o q) l a) :
      a ∈ (K.law t o q).support := by
    obtain _ | _ | ⟨⟨⟩⟩ := o
    · exact PMF.mem_support_uniformOfFintype _
    · obtain ⟨b, correct, -, rfl⟩ := asked answered
      exact mem_anySolution (t := t) correct
  have obeys : Obeys K (B.spec 1) := RandomFunction.obeys_onWords.mono fun q _ same => same ▸ anySolution_mem sol _ q
  have halts := Tape.prob_eq_one_of_imp (B := ⊤) (h K obeys) fun _ _ => trivial
  obtain ⟨l, r, _, passed, last, rfl⟩ := Process.shown_noting_bind trees
  obtain ⟨rfl, rfl⟩ := SeenBy.ret last
  obtain ⟨c, passage, rfl⟩ := sees.passage_of_sure halts possible passed
  refine ⟨c, (List.append_nil l).symm ▸ passage, fun z written => ?_⟩
  rw [Option.bind_some, readOut_eq]
  exact congrArg (Option.getD · _) (said_eq_some.2 written)

/-- The oracle `F` on trees. -/
private noncomputable def onTrees (F : ∀ q, O q) : RandomFunction BinaryTree fun _ => BinaryTree :=
  fun v => .pure (some (enc (F (dec v))))

private theorem sure_coinless {W : ℕ} (q) :
    (coinless O W q).Sure (graph F) ((askLaws (fun _ => W) (onTrees F).spec).ans q) := by
  obtain n | v := q
  · exact fun a _ => ⟨_, rfl, PMF.mem_support_uniformOfFintype (α := Fin n → Bool) a⟩
  · rintro _ ⟨_, rfl, rfl⟩
    exact askLaws_ans_inr.2 ⟨_, rfl, _, by simp [onTrees], rfl⟩

variable [∀ q, Enc.Injective (O q)] (h : P.ComputesOn u x B ok Q good)
  (sol : ∀ q, B.IsInstance q → B.IsSolution q (F q))
include h sol

omit [Dec γ] in
private theorem PolyOracleProgram.ComputesOn.onTrees :
    (P.AsksOf u x (onTrees F) fun l => l.length ≤ Q ∧ ∀ v ∈ l, ∃ q, ok q ∧ enc q = v) ∧
      P.prob u (wordsOf x) ((onTrees F).onWords (P.wide u x)) (fun r => ∃ y, good y ∧ Says r.out y) = 1 := by
  let 𝒪 : RandomFunction I O := fun q => .pure (some (F q))
  have same : (Common.onTrees F).onWords (P.wide u x) = 𝒪.onWords _ :=
    funext₂ fun _ q => (PMF.pure_map ..).trans (PMF.pure_map (writeAns _) (some (F (readQuery q)))).symm
  have obeys : Obeys (𝒪.onWords (P.wide u x)) (B.spec 1) := by
    refine RandomFunction.obeys_onWords.mono ?_
    rintro q _ rfl inst
    refine (PMF.pr_eq_one fun _ mem => ?_).ge
    exact ⟨_, (PMF.mem_support_pure_iff ..).1 mem, sol q inst⟩
  have sure := h _ (same ▸ obeys)
  exact ⟨Tape.prob_eq_one_of_imp sure fun _ run => run.2.1.onTrees (few := (· ≤ Q)),
    Tape.prob_eq_one_of_imp sure fun _ run => run.2.2⟩

private theorem PolyOracleProgram.ComputesOn.asked
    {v} (asked : (P.stepwise γ (fun _ : BinaryTree => BinaryTree) u x).Asked
    (askLaws (fun _ => P.wide u x) (Common.onTrees F).spec).ans (.inr v)) : ok (dec v) ∧ enc (dec v : I) = v := by
  obtain ⟨q, good, rfl⟩ := ((h.onTrees sol).1.mono fun _ => And.right).text (fun _ => le_rfl) _
    (PolyOracleProgram.asked_stepwise asked)
  exact (dec_enc q).symm ▸ ⟨good, rfl⟩

/-- What a deterministic program computes with the oracle `F`, its text computes. -/
theorem PolyOracleProgram.ComputesOn.plainly :
    (P.plainly γ O u x).Sure (graph F) good ∧ (P.plainly γ O u x).Asks (graph F) ok ∧
    (P.plainly γ O u x).wp ((Laws.on (graph F)).fn 1) 0 0 ≤ Q := by
  obtain ⟨calls, output⟩ := h.onTrees sol
  refine ⟨?_, .bind (.subst_asked (fun q _ => sure_coinless q) ?_) fun _ _ => .pure, ?_⟩
  · rintro _ ⟨o, out, rfl⟩
    obtain ⟨_, rfl, possible⟩ :=
      (Among.of_dist (PolyOracleProgram.dist_stepwise fun _ => le_rfl) (M := {_}) rfl).sure.subst_asked
      (fun q _ => sure_coinless q) o out
    obtain ⟨y, rfl, good_y⟩ := PolyOracleProgram.good_of_mem_law output possible
    exact good_y
  · rintro (_ | v) asked
    exacts [Asks.tick.bind fun _ _ => .pure, .bind (.ask (h.asked sol asked).1) fun _ _ => .pure]
  · have priced q : (coinless O (P.wide u x) q).wp ((Laws.on (graph F)).fn 1) 0 0 ≤ queryPrice q := by
      obtain _ | v := q
      exacts [wp_tick_le.trans_eq (add_zero _), wp_ask_le (S := ⟨I, O⟩) ..]
    refine (wp_subst_le_on (good_on ..) (fun q _ => sure_coinless q) (fun q _ => priced q) 0).trans ?_
    exact (PolyOracleProgram.wp_stepwise ..).trans_le ((calls.mono fun _ => And.left).queries fun _ => le_rfl)

end

/-- A deterministic program with an oracle whose answers are short is a brisk text. -/
theorem PolyOracleProgram.brisk_plainly {Γ : Ctx} {I α γ : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)]
    [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {u : Γ.ι → ℕ} {x : ∀ i, α i} (P : PolyOracleProgram)
    {O : ∀ i, I i → Type} [∀ i q, Enc (O i q)] [∀ i q, Enc.Injective (O i q)] {F : ∀ i q, O i q}
    {B : ∀ i, Search (I i) (O i)} {ok : ∀ i, I i → Prop} {Q : Γ.ι → ℕ} {good : ∀ i, γ i → Prop} (hu : PolyU Γ u)
    (hx : Poly Γ x) (hγ : PolyDec Γ γ) (h : ∀ i, P.ComputesOn (u i) (x i) (B i) (ok i) (Q i) (good i))
    (sol : ∀ i q, (B i).IsInstance q → (B i).IsSolution q (F i q))
    (short : Small (Γ.ext I ok) (fun p => O p.1 p.2.1) fun p a => a = F p.1 p.2.1) :
    @Brisk Γ _ _ (fun _ => ⟨enc, fun _ => inferInstance⟩) _ _ (fun i => graph (F i))
      fun i => P.plainly (γ i) (O i) (u i) (x i) := by
  let _ i : InterfaceCode ⟨I i, O i⟩ := ⟨enc, fun _ => inferInstance⟩
  have wide := P.poly_wide hu hx
  let run i := P.stepwise (γ i) (fun _ : BinaryTree => BinaryTree) (u i) (x i)
  let ans i := (askLaws (fun _ => P.wide (u i) (x i)) (onTrees (F i)).spec).ans
  have trees : Brisk Γ ans run :=
    (P.fast_stepwise (O := fun _ _ => BinaryTree) hu hx .val hγ ⟨wide.weaken, .val⟩).brisk.mono fun _ => askAns_of_laws
  have coins {R} : Brisk (Γ.query (fun _ => coinSig) R) (fun p => graph (F p.1)) fun p =>
      coinless (O p.1) (P.wide (u p.1) (x p.1)) (.inl p.2.1) :=
    have zeros : Poly (Γ.query (fun _ => coinSig) R) fun p (_ : Fin p.2.1) => false :=
      .lam (.fin (Poly.query (S := fun _ => coinSig))) (.const false)
    .bind .tick (.pure zeros.weaken)
  let Δ := Γ.ext (fun _ => BinaryTree) fun i v => (run i).Asked (ans i) (.inr v)
  have query : Poly Δ fun p => (dec p.2.1 : I p.1) := Poly.var.of_enc fun p => ((h _).asked (sol _) p.2.2).2.symm
  have le : Δ.Le (Γ.ext I ok) fun p => ⟨p.1, dec p.2.1, ((h _).asked (sol _) p.2.2).1⟩ := Ctx.Le.refl.ext.cut query _
  have serve : Brisk Δ (fun p => graph (F p.1)) fun p => coinless (O p.1) (P.wide (u p.1) (x p.1)) (.inr p.2.1) :=
    .bind (.ask query (short.le le)) (.pure (poly_clip wide.weaken.weaken Poly.var.enc.some))
  have calls := Feas.query_add (ans := fun i => graph (F i)) (P := fun i q => (run i).Asked (ans i) q)
    (h := fun i => coinless (O i) (P.wide (u i) (x i))) coins serve
  exact (trees.subst calls (fun _ q _ => sure_coinless q) (by rintro _ (_ | _) <;> trivial)).bind
    (.pure (Poly.var.option_getD (hγ.app (.const BinaryTree.nil)).weaken))

end QL.Common
