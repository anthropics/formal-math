/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Oracle
public import QL.Close.Words.Recites
public import QL.Host.Stacks.Short
import QL.Data.Sizes.Unary
import QL.Run.Inside.Replay
import QL.Machine.Recorded.TraceSide
import QL.Text.Alg.Hosted.Kernel
import Crypto.Machine.Paths
import QL.Machine.Recorded.StoppedLaw
import QL.Machine.Events.Occurs

/-! # The closing of texts on words: the host runs their code with a clock -/

public section

open scoped ENNReal

namespace QL.Machine

open Crypto Crypto.Comp ITree Alg Tape
open QL.BinaryTree hiding id

variable {W N : ℕ} {ω : Type} {allowed : BitVec W → BitVec W → Prop} {P : Prog (Adjoin Names) Empty} {ps : List ℕ}
  {input : List Word} {t : Alg bitSig (List Bool)}

/-- What `V` makes of a coin and of a query. -/
@[expose] noncomputable def onBits (V : FnT (effSig (Rec (oracleAndCoin W))) ω) : FnT bitSig ω
  | none => fun f => V ⟨.call (some none), (0 : BitVec 0)⟩ fun a : BitVec 64 => f (bitList a)
  | some q => fun f => V ⟨.call (some (some none)), Common.word W q⟩ fun a : BitVec W => f (bitList a)

private theorem good_onBits {V : FnT (effSig (Rec (oracleAndCoin W))) ω} (hV : V.Good ⊤) :
    (onBits V).Good (bitAns (W := W) ⊤) := .of_apply fun
  | none, _, _, c, le => hV.le_apply _ _ _ c fun _ _ => le _ List.length_ofFn
  | some _, _, _, c, le => hV.le_apply _ _ _ c fun a _ => le _ ⟨a, rfl, trivial⟩

variable (W allowed P ps input t) in
/-- The runs of `P`, a step costing `τ`, are worth what `t` is worth, an event costing `c`, as long as the answers are
allowed; `P` is the program with its records. -/
@[expose] def Worths (τ c : ℝ≥0∞) : Prop :=
  ∀ (ω : Type) (_ : Marking (ω → ℝ≥0∞)) (V : FnT (effSig (Rec (oracleAndCoin W))) ω) (E : FnT bitSig ω) F μ,
    V.Good ⊤ → (∀ X : Outside (oracleAndCoin W).qsig, Tape.Keeps X.loud V) → E.Good (bitAns allowed) →
    (∀ q f μ, onBits V q f μ ≤ E q f μ) → Priced P ps input ⊤ V τ F μ (c + t.wp (E.price c) c F μ)

namespace Worths

theorem one {κ τ c} (h : Worths W allowed P [κ, 0] input t τ c) : Worths W allowed P [κ] input t τ c :=
  fun ω m V E F μ hV keeps hE le => (h ω m V E F μ hV keeps hE le).one

/-- The mean over the answers of an oracle that gives allowed answers only. -/
theorem mean_le [Withheld none P] (h : Worths W allowed P ps input t 0 0) (hP : (silence P).classical)
    {K : OracleLaw (oracleAndCoin W)} (hK : Keeping allowed K) {m} {F : List Bool → _ → ℝ≥0∞}
    {g : RunOutcome (oracleAndCoin W) m → ℝ≥0∞}
    (hg : ∀ r l, (∀ j < m, j < l.length → r.out.getLsbD j = l.getD j false) → g r ≤ F l r.side) :
    K.mean (silence P) ps N input g ≤ t.wp (askFn K) 0 F [] := by
  have run := (h _ _ _ _ F [] (good_deaf (good_logged K)) (fun _ => keeps_deaf) hK.good
    (by rintro (_ | _) _ _ <;> exact le_rfl)).silence (good_logged K)
  exact OracleLaw.mean_le_avg.trans (((run.to_drawn hP).avg_le_add (p := 1) (τ := 0)
    (fun | none | some none => le_rfl) (by simp) (fun r l _ hl => le_add_left (hg r l hl)) N).trans_eq
      (by simp [Fn.price_zero]))

/-- Toward fair exchanges, nothing is paid that no execution of the text pays. -/
theorem logging (h : Worths W allowed P ps input t 0 0) {fair : Exchange _ _ → Prop}
    {allowed' : BitVec W → BitVec W → Prop} (le : allowed' ≤ allowed)
    (admits : ∀ q a, fair ⟨some none, q, a⟩ → allowed' q a) {T goal}
    (good : ∀ e ∈ goal, fair e) {F : List Bool → _ → ℝ≥0∞}
    (free : ∀ l y, t.Shown (wordDisplay allowed') l (some y) → F y l = 0) :
    Priced P ps input ⊤ (logging (Toward goal) T) 0 F [] 0 := by
  let D := wordDisplay allowed'
  have closed : D.Closed := closed_wordDisplay
  refine (h _ (closed.marking ⊤) _ (D.fn (bitAns allowed') ⊤) F [] good_logging (fun _ => keeps_logging closed rfl)
    (Display.good_fn.mono (bitAns_mono le)) ?_).mono ?_
  · have shown {q} {a e μ f} (word : bitAns allowed' q a) (call : bitCall W q [e] (some a)) :
        f a (μ ++ [e]) ≤ D.fn (bitAns allowed') ⊤ q f μ :=
      le_iSup₂_of_le _ [e] (le_iSup_of_le ⟨word, call, fun _ e => Option.some.inj e ▸ word⟩ le_add_self)
    rintro (_ | q) f μ <;> refine iSup₂_le fun a toward => shown ?_
      (.inr ⟨_, ⟨a, rfl, rfl⟩, fun _ e => (Option.some.inj e).symm⟩)
    exacts [List.length_ofFn, ⟨a, rfl, admits _ _ (good _ (toward.mem (.head _)))⟩]
  · rw [zero_add, Fn.price_zero]
    exact (closed.wp_eq_zero (fun _ _ => trivial) fun l y _ => free l y).le

end Worths

private theorem eq_word {r : BitVec W} {l : List Bool} (len : l.length = W)
    (h : ∀ j < W, j < l.length → r.getLsbD j = l.getD j false) : r = Common.word W l :=
  BitVec.eq_of_getLsbD_eq fun j hj => (h j hj (len ▸ hj)).trans (by rw [getLsbD_word, decide_eq_true hj, Bool.true_and])

/-- The value of an output of `W` bits. -/
private noncomputable def asWord (G : BitVec W → ω → ℝ≥0∞) (l : List Bool) (μ : ω) : ℝ≥0∞ :=
  ⨅ _ : l.length = W, G (Common.word W l) μ

private theorem asWord_takeD (G : BitVec W → ω → ℝ≥0∞) (l) : asWord G (l.takeD W false) = G (Common.word W l) :=
  funext fun _ => (iInf_pos (List.takeD_length ..)).trans (by rw [word_takeD])

/-- The value of a last store. -/
private theorem result_le (G : BitVec W → ω → ℝ≥0∞) (D : Prog.Store) (κ μ) :
    G (D.result W) μ ≤ pay ⊤ 0 (asWord G) (some D, κ) μ := by
  refine le_iInf fun _ => le_add_left ?_
  change _ ≤ ⨅ (l) (_ : Shows D.mem (D.aregs 0) l) (_ : l.length = W), G (Common.word W l) μ
  refine le_iInf₂ fun l shows => le_iInf fun len => ?_
  rw [← eq_word (r := D.result W) len fun _ hj => Shows.getLsbD_eq shows hj]

/-- The program halts within `N` steps for every oracle on words of `W` bits, and acts as the text `t` if the answers
are allowed. -/
structure Acts (W : ℕ) (allowed : BitVec W → BitVec W → Prop) (N : ℕ) (Q : Prog Names Empty) (ps : List ℕ)
    (input : List Word) (t : Alg bitSig (List Bool)) : Prop where
  halts : HaltsWith (oracleAndCoin W) Q ps N input
  voiced : ∃ P, Withheld none P ∧ silence P = Q ∧
    (∃ n, (P.tree (Rec (oracleAndCoin W)) 0 0 (.start ps input) n).Total) ∧
    Worths W allowed P ps input (t.bind fun l => .pure (l.takeD W false)) 0 0

namespace Acts

variable {Q : Prog Names Empty} (h : Acts W allowed N Q ps input t)
include h

theorem mean {K : OracleLaw (oracleAndCoin W)} (hK : Keeping allowed K)
    (f : BitVec W → Transcript (oracleAndCoin W) → ℝ≥0∞) :
    (K.mean Q ps N input fun r => f r.out r.side) ≤ t.wp (askFn K) 0 (fun l => f (Common.word W l)) [] := by
  obtain ⟨halts, P, _, rfl, -, worths⟩ := h
  exact (worths.mean_le halts.1 hK (F := asWord f) fun r _ hl => le_iInf fun len =>
    le_of_eq (congrArg (f · r.side) (eq_word len hl))).trans_eq (by simp only [wp_bind, wp_pure, asWord_takeD])

/-- The law of the output. -/
theorem exists_law {κ : AnswerLaw W} (hκ : Keeping allowed κ.law) :
    ∃ ν : PMF (BitVec W), ∀ g : BitVec W → ℝ≥0∞,
      (κ.law.mean Q ps N input fun r => g r.out) = ∑' r, ν r * g r ∧
      ∑' r, ν r * g r ≤ t.wp (bitFn κ) 0 (fun l _ => g (Common.word W l)) [] :=
  (exists_law_out h.halts κ.law W).imp fun _ hν g => ⟨hν g, (hν g).ge.trans (h.mean hκ fun r _ => g r)⟩

/-- On branches with fair answers the program executes the text. -/
theorem executes {fair : Exchange _ _ → Prop} {allowed' : BitVec W → BitVec W → Prop} (le : allowed' ≤ allowed)
    (admits : ∀ q a, fair ⟨some none, q, a⟩ → allowed' q a) :
    Executes (oracleAndCoin W) fair ps input Q (t.Shown (wordDisplay allowed'))
      fun (r : BitVec W) y => r = Common.word W y := by
  obtain ⟨-, P, _, rfl, -, worths⟩ := h
  refine Exhibits.executes ?_
  rintro T - p r ⟨fuel, path⟩ live
  obtain ⟨l, run, rfl⟩ := path_map.1 path
  let G (r : BitVec W) μ := fine (∃ y, t.Shown (wordDisplay allowed') μ (some y) ∧ r = Common.word W y)
  have zero := (worths.logging (T := T) (F := asWord G) le admits
    (fun e he => live.fair e (mem_exchanges.1 he)) fun l _ shown => ?_).path_le run
  · obtain ⟨y, shown, e⟩ := fine_eq_zero.1 (le_zero_iff.1 ((result_le G ..).trans zero))
    exact ⟨_, [], y, (List.append_nil _).symm, idle_nil, shown, e⟩
  obtain ⟨y, run, rfl⟩ := shown_map.1 shown
  exact (congrFun (asWord_takeD G y) l).trans (fine_eq_zero.2 ⟨y, run, rfl⟩)

/-- The run of the program inside a text. -/
theorem recites : Recites W allowed N Q ps input t := by
  intro S ω k E ans hE sure g μ
  obtain ⟨halts, P, _, rfl, ⟨n, total⟩, worths⟩ := h
  let V : FnT (effSig (Rec (oracleAndCoin W))) ω := fun
    | ⟨.call none, _⟩, f => f (0 : BitVec 0)
    | ⟨.call (some o), q⟩, f => (k o q).wp E 0 (·.elim (g none) f)
    | _, _ => g none
  have hV : V.Good ⊤ := .of_apply fun ⟨e, q⟩ f f' c le μ => by
    obtain (_ | o) | _ | _ | _ | _ | _ | _ := e
    case call.none => exact le _ trivial μ
    case call.some =>
      refine wp_le_add_apply hE ?_ μ
      rintro (_ | a) - μ
      exacts [le_add_self, le a trivial μ]
    all_goals exact le_add_self
  have told (u : Comp (Rec (oracleAndCoin W)) (BitVec W)) μ :
      (recited k u).wp E 0 g μ = Tape.val V u (fun r => g (some r)) μ := by
    induction u generalizing μ with
    | done => rfl
    | ask e q next ih =>
      obtain (_ | o) | _ | _ | _ | _ | _ | _ := e
      case call.none => exact ih _ μ
      case call.some =>
        refine congrFun (congrArg ((k o q).wp E 0) (funext ?_)) μ
        rintro (_ | a)
        exacts [rfl, funext (ih a)]
      all_goals rfl
  have priced := worths ω .unseen V _ (asWord fun r => g (some r)) μ hV (fun X v f μ => ?_)
    (good_through hE sure (g none)) (by rintro (_ | _) _ _ <;> exact le_rfl)
  · simp only [zero_add, Fn.price_zero, wp_bind, wp_pure, asWord_takeD] at priced
    rw [(glossed_stopped (haltsWith_iff.1 halts).1).wp, stopped_eq halts (le_max_left N n), told, Prog.output,
      Prog.tree_eq_of_total total (le_max_right ..), val_map, Prog.tree, tree_eq_ptree, val_bind]
    refine le_trans (val_mono hV ?_ μ) (priced n)
    rw [Prog.tree, tree_eq_ptree, ITree.Total, all_bind] at total
    rintro _ ⟨_ | D, κ⟩ path μ
    exacts [(not_all_abort _ (total.path path)).elim, result_le (fun r => g (some r)) ..]
  · induction pack v.prefixCode with
    | nil => rfl
    | cons _ _ ih => exact ih

end Acts

/-- A program that acts as a text without coins for all answers tosses no coin. -/
theorem Acts.log_eq_nil {Q : Prog Names Empty} (h : Acts W ⊤ N Q ps input t)
    (asks : t.Asks (bitAns (W := W) ⊤) (· ≠ none)) {O : Oracle (oracleAndCoin W)} {r}
    (hr : r ∈ runsWith Q ps N input O 0) : r.side.log = [] := by
  obtain ⟨halts, P, _, rfl, -, worths⟩ := h
  refine of_prob_eq_zero (A := (·.log = [])) halts (le_zero_iff.1 ?_) hr
  refine (worths.mean_le halts.1 (fun _ _ _ _ => trivial) (F := fun _ x => if ¬x.log = [] then 1 else 0)
    fun _ _ _ => le_of_eq (by congr!)).trans ((wp_le_of_inv (·.log = []) (good_on (bitAns (W := W) ⊤) 0) (g := 0) ?_
      (fun _ _ _ none => by simp [none]) rfl).trans_eq wp_zero)
  rintro (_ | q) asked f x none
  · exact (Asks.bind asks (fun _ _ => .pure) _ asked rfl).elim
  · exact PMF.tsum_mul_le fun a _ => (le_iSup₂_of_le (⟨some .none, _, a⟩ :: x) none le_rfl).trans (le_add_self.trans
      (Laws.le_fn_on (S := bitSig) (q := some q) (p := 0) (f := fun a => ⨆ (y) (_ : y.log = []), f a y)
        ⟨a, rfl, trivial⟩))

/-- A call is answered by `X`, and `E` bounds what `V` makes of it. -/
private theorem worth_calls {Ω : Type} {Θ : QSig Ω Empty} {X : Outside Θ} {_ : Marking (ω → ℝ≥0∞)} {V : FnT _ ω}
    {E : FnT bitSig ω} {τ L ans} (hV : V.Good ⊤) (hE : E.Good ans) (ok : X.ok = (oracleOut .nil 0 L).ok)
    (steps : X.time = (oracleOut .nil 0 L).time)
    (bit : ∀ q (f : List Bool → ω → ℝ≥0∞) μ, Tape.val V (X.run (bitRaw L q).1 (bitRaw L q).2.2 (bitRaw L q).2.1)
      (fun ws μ => ⨅ _ : ws.length = (bitRaw L q).2.1, f (unpack ws) μ) μ ≤ E q f μ) :
    Worth X V τ ans t (fun q => shortCall q (bitRaw L q) id) (rawAns ans) (128 * L + 68) E := by
  refine ⟨hE, rawVal X V τ ⊤ ans, good_rawVal hV, le_rawVal hV, fun y hy q _ f μ => ?_⟩
  have cost := steps ▸ cost_bitRaw (A := .nil) (N := 0) (L := L) q
  have answered := (bit q (fun a μ => ⨅ _ : ans q a, y + f a μ) μ).trans
    (hE.le_apply q _ f y (fun _ ha _ => iInf_le _ ha) μ)
  refine (wp_shortCall ..).trans_le ((add_le_add_right ((iInf_le _ trivial).trans (((rawFn_eq ..).trans_le
    (iInf_le _ (ok ▸ ok_bitRaw q))).trans (add_le_add (mul_le_mul_right (Nat.cast_le.2 cost) _) answered))) _).trans ?_)
  change _ ≤ ((128 * L + 68) * (0 + 1) : ℕ) * y + _
  grw [hy]
  exact le_of_eq (by push_cast; ring)

/-- One program for texts on `w` words, told the length of its input and `L`; an event takes `z` steps. -/
theorem _root_.QL.Feas.exists_worths {ι : Type} {sz L w : ι → ℕ} {input : ι → List Word}
    {t : ι → Alg bitSig (List Bool)} {allowed : ∀ i, BitVec (64 * w i) → BitVec _ → Prop}
    (h : Feas (fed sz L input) (fun p => bitAns (allowed p.1)) fun p => t p.1)
    (hin : PBd (bare sz) fun i => (input i).length) (hL : PBd (bare sz) L) (few : PBd (bare sz) w)
    (words : PolyU (fed sz L input) fun p => w p.1) :
    ∃ᵈ s : Tape.Source, ∃ z, PBd (bare sz) z ∧ ∀ i, s.oracle.length ≤ z i + 10 ∧ ∀ τ, Worths _ (allowed i)
      (s.loud (extOracle (Prog.tame .nil))) [(input i).length, L i] (input i) (t i) τ (z i * τ) := by
  let Γ := fed sz L input
  have query : Poly (Γ.query (fun _ => bitSig) fun p => (t p.1).Asked (bitAns (allowed p.1))) fun p => p.2.1 := .var
  have server : Server Γ (S := fun _ => bitSig) (fun p => (t p.1).Asked (bitAns (allowed p.1)))
      (fun p => rawAns (bitAns (allowed p.1))) fun p q => shortCall q (bitRaw (w p.1) q) id :=
    .bits (fun _ _ => rfl) (query.option_isSome.congr fun ⟨_, q, _⟩ => by cases q <;> rfl)
      ((query.option_elim (f := fun (p : Σ _ : Γ.ι, _) _ => UnaryNumber.mk (w p.1.1)) (b := fun _ => ⟨1⟩)
        (.un_const 1) words.weaken.weaken).congr fun ⟨_, q, _⟩ => by cases q <;> rfl)
      ((query.option_elim (f := fun p : Σ _ : Γ.ι, _ => (·.takeD (64 * w p.1.1) false)) (b := fun _ => []) .nil
        (.list_takeD ((Poly.un_const 64).un_mul words).weaken.weaken .var (.const _))).congr
        fun ⟨_, q, _⟩ => by cases q <;> rfl)
      (fun _ _ _ _ h => (And.left h).le) .var
  obtain ⟨s, z, hz, H⟩ := h.exists_hosted (S := fun _ => bitSig) (ans := fun i => bitAns (allowed i)) (t := t)
    (rans := fun i => rawAns (bitAns (allowed i))) (h := fun i q => shortCall q (bitRaw (w i) q) id) hin hL
    (((PBd.const 128).mul few).add (.const 68)) server fun i q _ _ o => by
      obtain ⟨_, o, e⟩ := o
      exact out_charge.1 e ▸ o.2
  refine ⟨s, z, hz, fun i => ?_⟩
  obtain ⟨ρ, rate, short, run⟩ := H i
  refine ⟨(s.length_prog (lends_oracleOut (A := .nil) (N := 0) (L := 0)).tame
    ((length_extOracle _).trans (by decide))).trans (Nat.add_le_add_right short _),
    fun τ ω _ V E F μ hV keeps hE le => ?_⟩
  let X := oracleOut .nil 0 (w i)
  have serves : Serves (extOracle (Prog.tame .nil)).loud recordC V τ (X.loud.worth V (τ * ρ)) 0 ⊤ 1 :=
    lends_oracleOut.loud.serves looks_recordC hV time_oracleOut fun _ _ _ _ => by
      rw [mul_assoc, ← Nat.cast_mul]
      exact mul_le_mul_right (Nat.cast_le.2 (Nat.mul_le_mul_right _ rate)) τ
  refine (run _ _ _ ω _ V _ τ _ _ μ 0 1 _ hV serves (fun v => keeps X v)
    (worth_calls hV hE rfl rfl fun q f μ => le_trans ?_ (le q f μ)) (lies_memOf _)).priced hV
  obtain _ | q := q
  · exact hV.mono_apply _ (fun a _ μ => (iInf_le _ rfl).trans_eq (congrArg (f · μ) (List.append_nil _))) μ
  · simp only [X, bitRaw, oracleOut, Outside.loud, word_takeD, ite_true]
    exact hV.mono_apply _ (fun a _ μ => (iInf_le _ (length_toWords_mul a)).trans_eq
      (congrArg (f · μ) (unpack_toWords a))) μ

/-- The value for the text, if `V` is bounded by laws that do not look at the state. -/
theorem Worths.priced_laws {τ c : ℝ≥0∞} (h : Worths W allowed P ps input t τ c) {L : Laws bitSig}
    (good : ∀ p, (L.fn p).Good (bitAns allowed)) {ok} (asks : t.Asks (bitAns allowed) ok)
    {V : FnT (effSig (Rec (oracleAndCoin W))) ω} (hV : V.Good ⊤)
    (keeps : ∀ X : Outside (oracleAndCoin W).qsig, Tape.Keeps X.loud V)
    (le : ∀ q, ok q → ∀ f g μ, (∀ a y, f a y ≤ g a) → onBits V q f μ ≤ L.fn 0 q g) (f : List Bool → ℝ≥0∞) (μ) :
    Priced P ps input ⊤ V τ (fun l _ => f l) μ (c + t.wp (L.fn (c • 1)) c f) := by
  let E : FnT bitSig ω := fun q f _ => (L.fn 0).restrict ok q fun a => ⨆ (y) (_ : True), f a y
  have hE : E.Good (bitAns allowed) := .of_apply fun q f g x near _ => ((good 0).restrict ok).le q _ _ x fun a ha =>
    iSup₂_le fun y _ => (near a ha y).trans (add_le_add_right (by exact le_iSup₂_of_le y trivial le_rfl) x)
  refine (h _ .unseen V E _ μ hV keeps hE fun q f μ => le_iInf fun hq =>
    le q hq _ _ μ fun _ y => le_iSup₂_of_le y trivial le_rfl).mono (add_le_add_right
      (wp_le_of_inv (f := fun l _ => f l) ⊤ (good _) (fun q o f _ _ => ?_) (fun _ _ _ _ => le_rfl) trivial) c)
  rw [Laws.fn_eq, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  exact add_le_add_right (iInf_le _ (asks q o)) c

/-- The time, if the worst answers are given. -/
private theorem Worths.priced_worst {c : ℝ≥0∞} {n : ℕ} (h : Worths W ⊤ P ps input t 1 c)
    (events : t.events (.on (bitAns (W := W) ⊤)) ≤ n) {V : FnT (effSig (Rec (oracleAndCoin W))) Unit} (hV : V.Good ⊤)
    (keeps : ∀ X : Outside (oracleAndCoin W).qsig, Tape.Keeps X.loud V)
    (worst : ∀ o q f, V ⟨.call (some o), q⟩ f () = ⨆ a, f a ()) :
    Priced P ps input ⊤ V 1 0 () (c * (n + 1)) := by
  refine (h.priced_laws (good_on _) (ok := ⊤) (fun _ _ => trivial) hV keeps ?_ 0 ()).mono ?_
  · rintro (_ | q) - f g ⟨⟩ le <;> refine (worst ..).trans_le (iSup_le fun a => (le ..).trans ?_)
    exacts [le_add_self.trans (Laws.le_fn_on (S := bitSig) (q := none) (p := 0) List.length_ofFn),
      le_add_self.trans (Laws.le_fn_on (S := bitSig) (q := some q) (p := 0) ⟨a, rfl, trivial⟩)]
  · grw [wp_le_mul_events (c := c) le_rfl (by simp), events, mul_add_one, add_comm]

/-- The query that a value spells; a value without head asks for a coin, if there is one. -/
private def read (coin : Bool) (v : BinaryTree) : bitSig.Query :=
  if coin ∧ v.hd = nil then none else some (dec v.tl)

/-- The query is put. -/
private abbrev serve (coin : Bool) (v : BinaryTree) : Alg bitSig BinaryTree :=
  (Alg.ask (read coin v)).bind fun a => .pure (enc a)

/-- The closing of texts on words, with a clock. Told the length `κ` of its input and `u`, one program halts in
polynomial time on all inputs, and acts as `t i` on words of `64 (κ + u + 2) ^ e` bits. -/
theorem _root_.QL.Feas.exists_acts {ι : Type} {u : ι → ℕ} {input : ι → List Word} (e : ℕ)
    {t : ι → Alg bitSig (List Bool)}
    {allowed : ∀ i, BitVec (64 * ((input i).length + u i + 2) ^ e) → BitVec _ → Prop} (coin : Bool)
    (h : Brisk (fed (fun i => 64 * (input i).length + u i) u input) (fun p => bitAns (allowed p.1)) fun p => t p.1)
    (hc : ∀ i, (t i).Asks (bitAns (allowed i)) (· = none → coin)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ),
      (∀ (u : ℕ) (input : List Word), HaltsWith (oracleAndCoin (64 * (input.length + u + 2) ^ e)) s.oracle
          [input.length, u] ((64 * input.length + u + 2) ^ C) input ∧
        (coin = false → ∀ O : Oracle (oracleAndCoin (64 * (input.length + u + 2) ^ e)), ∀ r ∈ runsWith s.oracle
          [input.length, u] ((64 * input.length + u + 2) ^ C) input O 0, r.side.log = [])) ∧
      ∀ i, Acts _ (allowed i) ((64 * (input i).length + u i + 2) ^ C) s.oracle
        [(input i).length, u i] (input i) (t i) := by
  have small {ι : Type} {u : ι → ℕ} {input : ι → List Word} :=
    small_fed_bits (sz := fun i => 64 * (input i).length + u i) (PBd.sz.of_le fun _ => le_self_add)
      (PBd.sz.of_le fun _ => le_add_self)
  obtain ⟨c, _, hK, sim⟩ := h.exists_bound
  obtain ⟨_, hE, events⟩ := h.events
  obtain ⟨_, hn, steps⟩ := ((hK.add ((hK.add (.const 1)).mul hE)).add (.const 1)).of_ext small
  obtain ⟨d, fuel⟩ := hn.exists_lt
  let sz (p : ℕ × List Word) := 64 * p.2.length + p.1
  let w (p : ℕ × List Word) := (p.2.length + p.1 + 2) ^ e
  have hw : PBd (bare sz) w :=
    ((PBd.sz.add (.const 2)).pow e).of_le fun _ => Nat.pow_le_pow_left (by dsimp only [sz]; omega) e
  let Γ := fed sz (·.1) (·.2)
  let N (k : ℕ) := 2 ^ d.1 * (k + 1) ^ d.2
  let T (p : ℕ × List Word) : Alg bitSig (List Bool) :=
    (replay (serve coin) (N (sz p)) (N (sz p)) (circ ⫶ Γ.inp ⟨p, _, rfl⟩) (c ⫶ nil)).bind fun o =>
      .pure (o.elim [] dec)
  have size : PolyU Γ fun p => sz p.1 :=
    (poly_fed.fst.un_length.un_add poly_fed.snd).congr fun p => by simp [sz]
  have clock : PolyU Γ fun p => N (sz p.1) := size.monomial d.1 d.2 PBd.sz.weaken
  have base : PolyU Γ fun p => p.1.2.length + p.1.1 :=
    ((poly_fed.fst.un_length.un_div (.const 64)).un_add poly_fed.snd).congr fun p => by simp
  have words : PolyU Γ fun p => w p.1 := .of_bd ((base.toPoly.nat_add (.const 2)).nat_pow (.un_const e)) hw.weaken
  have wide := (Poly.un_const 64).un_mul words
  have clocked : Brisk Γ (fun p => bitAns (W := 64 * w p.1) ⊤) fun p => T p.1 := by
    refine .bind (brisk_replay clock clock
      ((Computes.const circ).cons (Computes.inp.congr fun p => by obtain ⟨_, _, rfl⟩ := p; rfl)) (.const _)
      (.bind (.ask ?_ ?_) (.pure Poly.var.enc))) (.pure ?_)
    · have v : Poly (Γ.ext (fun _ => BinaryTree) fun p v => v.size ≤ N (sz p.1) + 1) fun p => p.2.1 := .var
      exact ((Poly.const (coin : Prop)).and' v.val_hd.val_eq_nil).ite' .none ((PolyDec.list .bool).app v.val_tl).some
    · refine ⟨_, ((PBd.const 2).mul ((PBd.const 64).add wide.bd.weaken)).add (.const 1), fun _ a ha => ?_⟩
      exact (leafCount_bits_le a).trans (by gcongr; exact length_answer _ a ha)
    · exact Poly.var.option_elim .nil ((PolyDec.list .bool).app .var)
  have total := clocked.bind (k := fun (p : Γ.ι) l => .pure (l.takeD (64 * w p.1) false))
    (.pure (.list_takeD wide.weaken .var (.const _)))
  obtain ⟨s, z, hz, H⟩ := total.feas.exists_worths (w := w) (allowed := fun _ => ⊤)
    (t := fun p => (T p).bind fun l => .pure (l.takeD (64 * w p) false))
    (PBd.sz.of_le fun _ => by dsimp only [sz]; omega) (PBd.sz.of_le fun _ => le_add_self) hw words
  obtain ⟨E, hE, few⟩ := total.events.of_ext small
  obtain ⟨C, slow⟩ := (((hz.add ((PBd.const 2).mul (hz.mul (hE.add (.const 1))))).add .sz).add (.const 12)).exists_le
  choose short worths using H
  have acts p : Acts (64 * w p) ⊤ ((64 * p.2.length + p.1 + 2) ^ C) s.oracle [p.2.length, p.1] p.2
      (T p) := by
    have late : z p + 2 * (z p * (E p + 1)) + sz p + 12 ≤ (64 * p.2.length + p.1 + 2) ^ C := slow p
    have paid {V} hV keeps worst : Priced _ _ _ ⊤ V 1 _ () (z p * (E p + 1) : ℕ) :=
      ((worths p 1).priced_worst (few p _ rfl) hV keeps worst).mono (by simp)
    refine ⟨haltsWith_iff.2 ⟨s.classical_oracleWith .nil, ?_⟩, _, inferInstance, rfl, ⟨_, ((paid good_worst
      (fun _ _ _ _ => val_worst_le fun _ _ _ => le_rfl) fun _ _ _ => rfl).all_tree (p := 1)
        (fun | none | some none | some (some none) => le_rfl) (Nat.lt_succ_self _)).total⟩, by simpa using worths p 0⟩
    refine (((paid (good_deaf good_worst) (fun _ => keeps_deaf) fun _ _ _ => rfl).silence good_worst).all_tree (p := 1)
      (fun | none | some none => le_rfl) (by omega)).mono fun _ _ ⟨steps, _⟩ => ?_
    have := Prog.wt_le_succ p.2.length
    have := Prog.wt_le_succ p.1
    have := short p
    have : sz p = 64 * p.2.length + p.1 := rfl
    simp only [List.map, List.sum_cons, List.sum_nil]
    omega
  refine ⟨s, C, fun u input => ⟨(acts (u, input)).halts, fun none _ _ => (acts (u, input)).log_eq_nil
    (.bind (asks_replay fun v => .bind (.ask ?_) fun _ _ => .pure) fun _ _ => .pure)⟩,
    fun i => ⟨(acts (u i, input i)).halts, (acts (u i, input i)).voiced.imp fun P =>
      .imp_right (.imp_right (.imp_right fun worths => ?_))⟩⟩
  · simp [read, none]
  intro ω _ V E F μ hV keeps hE le
  obtain ⟨sim, sure, asks⟩ := sim ⟨i, _, rfl⟩
  have enough : _ ≤ N (sz (u i, input i)) := (steps i _ rfl).trans (fuel i).le
  refine (worths ω _ V (onBits V) F μ hV keeps (good_onBits hV) fun _ _ _ => le_rfl).mono ?_
  simp only [zero_add, Fn.price_zero]
  refine (wp_mono_fn_apply hE le_rfl (fun q _ => le q) μ).trans ((sim.wp_replay (by omega) (fun q o => ⟨(asks q o).trans
    (by omega), ?_⟩) (fun a o => (sure a o).trans (by omega)) hE (events _) (by omega) _ μ).trans_eq ?_)
  · have := hc i q o
    have : read coin (InterfaceCode.q q) = q := by cases q <;> simp_all [read, InterfaceCode.q]
    rw [serve, this]
  · exact congrFun (congrArg _ (funext fun l => congrArg (fun l => F (List.takeD _ l false)) (dec_enc l))) μ

end QL.Machine
