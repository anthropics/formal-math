/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Given.Programs.Basic
import Batteries.Data.BitVec.Lemmas
import QL.Close.Short.ToPoly
public import QL.Given.Interp.Counted
import QL.Close.Party.Tabled
import QL.Poly.Given.Held
import Crypto.Probability.Uniform
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes

/-! # A program that carries out a text is run inside another text and stopped at its bound

`P.clocked` makes few and short queries whatever `P` is; it is worth at most what the text of `P` is worth
(`Echoes.wp_le`), and it takes polynomial time if `P` is classical (`PolyOracleProgram.brisk_clocked`). -/

public section

open scoped ENNReal

namespace QL.Common

open Alg Machine

section
variable {I α γ ω : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {W : ℕ}

/-! ## Queries and answers -/

theorem passOn_query [Enc.Injective I] {q : BitVec W} {y : I} (h : IsQuery q y) :
    passOn O (some none) q = (query y).bind fun o => .pure (some (writeAns W o)) := by
  have spelt : ∃ x, IsQuery q x := ⟨y, h⟩
  rw [passOn, dite_eq_left spelt]
  obtain rfl := h.unique spelt.choose_spec
  rfl

theorem passOn_other {q : BitVec W} (h : ¬∃ y : I, IsQuery q y) : passOn O (some none) q = .pure none := by
  rw [passOn, dite_eq_right h]

private theorem readUp_writeAns [Dec α] {b : ℕ} (hb : 2 * b ≤ W) (o : Option α) :
    readUp b (bitList (writeAns W o)) = clip b o := by
  refine Option.ext fun y => ?_
  have held (a : BitVec W) : (enc y).prefixCode <+: bitList a ↔ Holds a y := by rw [← bitsOf_eq]; rfl
  rw [readUp_eq_some, held, clip, Option.filter_eq_some_iff, decide_eq_true_eq]
  refine and_congr_left fun short => ?_
  have fits : (bitsOf y).length ≤ W := by have : (bitsOf y).length + 1 = 2 * leafCount y := length_bitsOf y; omega
  exact holds_writeAns.trans (and_iff_right fits)

/-! ## Every program -/

section
variable {Ω : Type} [DecidableEq Ω] {ar : Crypto.Arity Ω Empty} {S : Interface} {ans : AllowedAnswers S} {m : ℕ}
  {h : ∀ o, BitVec (ar.inLen o) → Alg S (Option (BitVec (ar.outLen o)))}

theorem wp_forSteps_le {E : Fn S} (hE : E.Good ans) {τ X : ℝ≥0∞} (hX : ∀ o q, (h o q).wp E τ 0 ≤ X) (P ps input T) :
    (forSteps h m P ps input T).wp E τ 0 ≤ (T + 1 : ℕ) * X := by
  have free {α β : Type} {t : Alg S (Option α)} {f : α → β} {Y} (le : t.wp E τ 0 ≤ Y) :
      (t.andThen fun a => .pure (some (f a))).wp E τ 0 ≤ Y :=
    (wp_bind_le (r' := 0) hE le (by rintro (_ | _) - <;> exact le_rfl)).trans_eq (add_zero _)
  refine free ?_
  rw [forTotal]
  split_ifs
  · exact zero_le
  refine carryOn_induction (N := T) (M := fun n t => t.wp E τ 0 ≤ n * X) (fun _ _ => zero_le)
    (fun n _ _ le => le.trans (by gcongr; omega)) (fun n o q _ _ k le => ?_) _ (Nat.sub_le ..) _
  rw [Nat.cast_succ, add_one_mul, add_comm]
  refine wp_bind_le hE (free (hX o q)) ?_
  rintro (_ | a) -
  exacts [zero_le, le a]

theorem asks_forSteps {ok} (asks : ∀ o q, (h o q).Asks ans ok) (P ps input T) :
    (forSteps h m P ps input T).Asks ans ok :=
  (asks_forTotal (fun o q _ _ => (asks o q).andThen fun _ _ => .pure) P ps input).andThen fun _ _ => .pure

end

variable {P : PolyOracleProgram} {u : ℕ} {x : α} {ans ans' : AllowedAnswers (Ask I O)}

theorem PolyOracleProgram.clocked_eq :
    P.clocked O γ u x = (forSteps (ar := oracleAndCoin (P.wide u x)) (passOn O) (P.wide u x) P.prog
    [(wordsOf x).length, u] (wordsOf x) (P.time (wordsOf x).length u)).andThen fun r => .pure (said r) := rfl

theorem wp_passOn_le {L : Laws (Ask I O)} {p τ} {X : ℝ≥0∞} (coin : p (.inl 64) ≤ X) (hp : ∀ y, p (.inr y) ≤ X) :
    ∀ o q, (passOn O (W := W) o q).wp (L.fn p) τ 0 ≤ X
  | none, _ => (wp_ask_le ..).trans coin
  | some none, _ => by
    rw [passOn]
    split_ifs
    exacts [(wp_ask_le ..).trans (hp _), zero_le]

/-- A call takes a step. -/
theorem PolyOracleProgram.wp_clocked_le {L : Laws (Ask I O)} {p τ} {X : ℝ≥0∞} (hp : ∀ q, p q ≤ X) :
    (P.clocked O γ u x).wp (L.fn p) τ 0 ≤ (P.time (wordsOf x).length u + 1 : ℕ) * X :=
  le_trans (wp_mono (t := forSteps ..) (L.good p) (by rintro (_ | _) - <;> rfl))
    (wp_forSteps_le (L.good p) (wp_passOn_le (hp _) fun _ => hp _) ..)

theorem PolyOracleProgram.events_clocked {L : Laws (Ask I O)} :
    (P.clocked O γ u x).events L ≤ (P.time (wordsOf x).length u + 1 : ℕ) :=
  (PolyOracleProgram.wp_clocked_le fun _ => le_rfl).trans_eq (mul_one _)

/-- The queries fit into a word. -/
theorem asks_passOn : ∀ o q, (passOn O (W := W) o q).Asks ans (Sum.elim (· = 64) fun y => (bitsOf y).length ≤ W)
  | none, _ => .bind (.ask rfl) fun _ _ => .pure
  | some none, _ => by
    rw [passOn]
    split_ifs with spelt
    exacts [.bind (.ask spelt.choose_spec.1) fun _ _ => .pure, .pure]

theorem PolyOracleProgram.asks_clocked :
    (P.clocked O γ u x).Asks ans (Sum.elim (· = 64) fun y => (bitsOf y).length ≤ P.wide u x) :=
  .bind (asks_forSteps asks_passOn _ _ _ _) (by rintro (_ | _) _ <;> exact .pure)

/-- The output fits into a word. -/
theorem PolyOracleProgram.sure_clocked : (P.clocked O γ u x).Sure ans (∀ y ∈ ·, bitSize y ≤ P.wide u x) := by
  classical
  rintro _ ⟨_ | r, -, out⟩ y rfl
  · cases out
  have read : (if h : ∃ y : γ, Says r y then some h.choose else none) = some y := out.symm
  split_ifs at read with spelt
  obtain rfl := Option.some.inj read
  exact (Nat.le_succ _).trans (spelt.choose_spec.length_le.trans_eq List.length_ofFn)

/-! ## Programs that carry out a text -/

variable {E : FnT (Ask I O) ω} {bd : I → ℕ} {t : Alg (Ask I O) (Option γ)}

/-- What a word of the coin is worth. -/
@[expose] noncomputable def wordOfCoin (E : FnT (Ask I O) ω) : FnT bitSig ω
  | none => fun f => E (.inl 64) fun b => f (.ofFn b)
  | some _ => fun _ => ⊤

/-- It does not pay to take bits from words of the coin. -/
@[expose] def Tosses (E : FnT (Ask I O) ω) : Prop := ∀ n k μ, (flips n).wp (wordOfCoin E) 0 k μ ≤ E (.inl n) k μ

omit [Enc I] [∀ x, Enc (O x)] in
theorem Tosses.fair (h : ∀ n k μ, E (.inl n) k μ = ∑' a, PMF.uniformOfFintype (Fin n → Bool) a * k a μ) :
    Tosses E := fun n k μ => by
  let bits := (Crypto.bitsEquiv 64).symm
  refine le_trans (wp_le_of_inv (E' := (bitLaws (W := 0) ⊤).fn 0) (· = μ) (Laws.good _ 0) (fun q o F y hy => ?_)
    (g := fun a => k a μ) (fun _ _ _ e => e ▸ le_rfl) rfl) ((wp_flips n _).trans (by simp [h, Laws.fn, Laws.fair]))
  obtain rfl : q = none := asks_flips q o
  refine le_trans ?_ (Laws.le_fn (L := bitLaws (W := 0) ⊤) (q := none) rfl)
  rw [PMF.tsum_map_mul, Pi.zero_apply, zero_add, ← bits.tsum_eq]
  refine (h 64 _ y).trans_le ?_
  refine ENNReal.tsum_le_tsum fun b => mul_le_mul (by simp) ?_ zero_le zero_le
  have same : bitList (bits b) = .ofFn b := congrArg List.ofFn (bits.left_inv b)
  exact same ▸ le_iSup₂_of_le y hy le_rfl

omit [Enc I] [∀ x, Enc (O x)] in
theorem Tosses.worst (h : ∀ n k μ, E (.inl n) k μ = ⨆ a, k a μ) : Tosses E := fun n k μ => by
  refine le_trans (wp_le_of_inv (E' := (Laws.on ⊤).fn 0) (· = μ) (good_on _ 0) (fun q o F y hy => ?_)
    (g := fun _ => ⨆ a, k a μ) (fun a _ _ e => e ▸ le_iSup_of_le a le_rfl) rfl) ?_
  · obtain rfl : q = none := asks_flips q o
    exact (h 64 _ y).trans_le <| iSup_le fun b => le_trans (le_iSup₂_of_le y hy le_rfl)
      (le_add_self.trans (Laws.le_fn_on (S := bitSig) (p := 0) (f := fun a => ⨆ (m) (_ : m = μ), F a m) trivial))
  · exact (wp_le_add (c := ⨆ a, k a μ) (g := 0) (good_on ⊤ 0) fun _ _ => le_self_add).trans_eq
      (by rw [wp_zero, add_zero]; exact (h ..).symm)

omit [Enc I] [∀ x, Enc (O x)] in
private theorem tosses_on (coins : ∀ n a, ans (.inl n) a) {p : I → ℝ≥0∞} :
    Tosses ((Laws.on ans).fn (Sum.elim 0 p)).toT := by
  refine .worst fun n k _ => le_antisymm ?_ (iSup_le fun a => ?_)
  · exact (Laws.fn_le_const fun a _ => le_iSup_of_le a le_rfl).trans_eq (zero_add _)
  · exact le_add_self.trans (Laws.le_fn_on (f := fun a => k a ()) (coins n a))

/-- The answers are read up to `bd`. -/
@[expose] def readingUpTo {V : Type} (E : Fn (Ask I O) V) (bd : I → ℕ) : Fn (Ask I O) V
  | .inl n => E (.inl n)
  | .inr y => fun k => E (.inr y) fun o => k (clip (bd y) o)

/-- The answers in `ans`, read up to `bd`. -/
@[expose] def ansUpTo (ans : AllowedAnswers (Ask I O)) (bd : I → ℕ) : AllowedAnswers (Ask I O)
  | .inl n => ans (.inl n)
  | .inr y => fun a => ∃ o, ans (.inr y) o ∧ a = clip (bd y) o

omit [Enc I] in
theorem good_readingUpTo (hE : E.Good ans) : (readingUpTo E bd).Good (ansUpTo ans bd) := ⟨fun
  | .inl n => hE.le (.inl n)
  | .inr y => fun _ _ c le => hE.le (.inr y) _ _ c fun o ho => le _ ⟨o, ho, rfl⟩⟩

variable [Enc.Injective I]

private theorem sure_passOn [∀ x, Dec (O x)] (wide : FitsWords bd t ans W)
    (fits : ∀ y, t.Asked ans (.inr y) → ∀ o, ans' (.inr y) o → ans (.inr y) (clip (bd y) o)) (q : BitVec W) :
    (passOn O (some none) q).Sure ans' (∀ a ∈ ·, Admitted bd t ans q a) := by
  by_cases spelt : ∃ y : I, IsQuery q y
  · obtain ⟨y, hy⟩ := spelt
    rw [passOn_query hy]
    rintro _ ⟨o, ho, rfl⟩ _ ⟨⟩ z hz asked
    obtain rfl := hy.unique hz
    exact (readUp_writeAns (wide.answer y asked) o).symm ▸ fits y asked o ho
  · rw [passOn_other spelt]
    exact .pure nofun

private theorem wp_inWords_le [∀ x, Dec (O x)] (wide : FitsWords bd t ans W) (hE : E.Good ans') (coins : Tosses E) (z) :
    ∀ q, t.Asked ans q → ∀ k μ,
    (inWords bd q).wp (through (passOn O (W := W)) E z) 0 k μ ≤ readingUpTo E bd q k μ
  | .inl n, _, k, μ => by
    refine le_trans (wp_mono_fn_apply (ans := ⊤) ⟨?_⟩ le_rfl ?_ μ) (coins n k μ)
    · rintro (_ | _) F G c le
      exacts [hE.le (.inl 64) _ _ c fun _ _ => le _ trivial, (Payoff.add_top c).ge]
    · rintro (_ | _) - F μ
      exacts [le_of_eq (congrArg (E _ · μ) (funext fun b => congrArg F (congrArg List.ofFn (funext fun i => by
        simp [BitVec.getElem_ofFnLE])))), le_top]
  | .inr y, asked, k, μ => by
    change (passOn O (some none) (Common.word W (enc y).prefixCode)).wp E 0 _ μ ≤ _
    rw [passOn_query (isQuery_word (wide.query y asked))]
    exact le_of_eq (congrArg (E _ · μ) (funext fun o => congrArg k (readUp_writeAns (wide.answer y asked) o)))

variable [Enc.Injective γ]

/-- The run is worth at most what the text is worth, if the answers that are read lie in `ans`. -/
theorem Echoes.wp_le (h : Echoes P u x bd ans t) (hE : E.Good ans') (coins : Tosses E)
    (fits : ∀ y, t.Asked ans (.inr y) → ∀ o, ans' (.inr y) o → ans (.inr y) (clip (bd y) o)) (f μ) :
    (P.clocked O γ u x).wp E 0 f μ ≤ t.wp (readingUpTo E bd) 0 f μ := by
  obtain ⟨_, recites⟩ := h.recites
  obtain ⟨wide, recites⟩ := recites _ _ (gives_wordsOf x)
  have fewer := mono_of_asked (t := t) (ans := ansUpTo ans' bd) (ans' := ans) fun
    | .inl n, asked, a, _ => wide.coins n asked a
    | .inr y, asked, _, ⟨o, ho, e⟩ => e ▸ fits y asked o ho
  have run := recites hE (sure_passOn wide fits) (·.elim (f none) fun r => f (said r)) μ
  rw [wp_bind, wp_subst] at run
  refine le_trans (le_of_eq ?_) (run.trans ((wp_mono_fn_apply (good_readingUpTo hE) le_rfl
    (fun q asked => wp_inWords_le wide hE coins _ q (fewer.2 q asked)) μ).trans
    (wp_mono_apply (good_readingUpTo hE) (fun o out μ => ?_) μ)))
  · rw [PolyOracleProgram.clocked_eq, andThen, wp_bind]
    refine congrFun (congrArg (wp E 0 _) (funext ?_)) μ
    rintro (_ | _) <;> rfl
  · exact (congrArg (f · μ) (said_word ((length_markO_le o).trans (wide.output o (fewer.1 o out))))).le

private theorem Echoes.wp_le_of_eq (h : Echoes P u x bd ans t) {E : Fn (Ask I O)} (hE : E.Good ans')
    (coins : Tosses E.toT) (le : ∀ y, t.Asked ans (.inr y) → ∀ o, ans' (.inr y) o → ans (.inr y) o)
    (short : ∀ y o, ans' (.inr y) o → clip (bd y) o = o) (f) : (P.clocked O γ u x).wp E 0 f ≤ t.wp E 0 f := by
  have run := h.wp_le hE.toT coins (fun y asked o ho => (short y o ho).symm ▸ le y asked o ho) (fun o _ => f o) ()
  refine (wp_toT E fun o _ => f o).ge.trans (run.trans ((wp_mono_fn_apply hE.toT le_rfl ?_ ()).trans_eq (wp_toT ..)))
  rintro (n | y) - k ⟨⟩
  exacts [le_rfl, hE.le_of_le _ fun o ho => by simp [short y o ho]]

/-- For the oracles of `L`; a query `y` costs `p y`. -/
theorem Echoes.wp_laws {L : OracleClass I O} (h : Echoes P u x bd ans t) (hL : Lawful bd ans t L) (p : I → ℝ≥0∞) (f) :
    (P.clocked O γ u x).wp ((askLaws bd L).fn (Sum.elim 0 p)) 0 f ≤ t.wp ((askLaws bd L).fn (Sum.elim 0 p)) 0 f :=
  h.wp_le_of_eq (Laws.good ..) (.fair fun _ _ _ => (zero_add _).trans iSup_singleton)
    (fun y => hL (.inr y)) (fun y o ho => clip_of_le (askAns_of_laws (.inr y) o ho)) f

theorem Echoes.prob_le {L : OracleClass I O} (h : Echoes P u x bd ans t) (hL : Lawful bd ans t L) (Q) :
    (P.clocked O γ u x).prob (askLaws bd L) Q ≤ t.prob (askLaws bd L) Q := by
  simpa only [Sum.elim_zero_zero, prob_def] using h.wp_laws hL 0 _

/-- The program of a text for all short answers asks what the text asks, whatever the answers are. -/
theorem Echoes.asks_all (h : Echoes P u x bd (askAns bd) t) {ok : I → Prop}
    (asks : t.Asks (askAns bd) (Sum.elim ⊤ ok)) : (P.clocked O γ u x).Asks ans' (Sum.elim ⊤ ok) := by
  classical
  rintro (n | y) asked
  · trivial
  let E : Fn (Ask I O) := (Laws.on ⊤).fn (Sum.elim 0 fun y => if ok y then 0 else 1)
  have short y (o : Option (O y)) : askAns bd (.inr y) (clip (bd y) o) := fun _ e =>
    of_decide_eq_true (Option.filter_eq_some_iff.1 e).2
  have run := h.wp_le (E := E.toT) (good_on ..).toT (tosses_on fun _ _ => trivial) (fun y _ o _ => short y o) 0 ()
  have free : t.wp (readingUpTo E.toT bd) 0 0 () ≤ t.wp ((Laws.on (askAns bd)).fn 0).toT 0 0 () := by
    refine wp_mono_fn_apply (good_on ..).toT le_rfl (fun q o f _ => ?_) ()
    obtain n | z := q
    · exact le_rfl
    have read (a : Option (O z)) : f (clip (bd z) a) () ≤ (Laws.on (askAns bd)).fn 0 (.inr z) fun a => f a () :=
      le_add_self.trans (Laws.le_fn_on (p := 0) (f := fun a => f a ()) (short z a))
    refine (Laws.fn_le_const (S := Ask I O) (L := .on ⊤) (q := .inr z) fun a _ => read a).trans_eq ?_
    rw [Sum.elim_inr, ite_eq_left (show ok z from asks _ o), zero_add]
    rfl
  simpa using (asked.mono fun _ _ _ => trivial).le_wp_on.trans ((wp_toT E 0).ge.trans
    (run.trans (free.trans_eq ((wp_toT ..).trans wp_zero))))

variable (h : Echoes P u x bd ans t) (coins : ∀ n a, ans' (.inl n) a)
  (le : ∀ y, t.Asked ans (.inr y) → ∀ o, ans' (.inr y) o → ans (.inr y) o)
  (short : ∀ y (o : Option (O y)), ans' (.inr y) o → ∀ z ∈ o, leafCount z ≤ bd y)
include h coins le short

/-- For all oracles with answers in `ans'`. -/
theorem Echoes.wp_on (p : I → ℝ≥0∞) (f) :
    (P.clocked O γ u x).wp ((Laws.on ans').fn (Sum.elim 0 p)) 0 f ≤ t.wp ((Laws.on ans').fn (Sum.elim 0 p)) 0 f :=
  h.wp_le_of_eq (good_on ..) (tosses_on coins) le (fun y o ho => clip_of_le (short y o ho)) f

theorem Echoes.sure {Q} (sure : t.Sure ans' Q) : (P.clocked O γ u x).Sure ans' Q :=
  sure.of_wp_le fun f => by simpa only [Sum.elim_zero_zero] using h.wp_on coins le short 0 f

theorem Echoes.asks {ok : I → Prop} (asks : t.Asks ans' (Sum.elim ⊤ ok)) :
    (P.clocked O γ u x).Asks ans' (Sum.elim ⊤ ok) := by
  classical
  rintro (n | y) asked
  · trivial
  have free : t.wp ((Laws.on ans').fn (Sum.elim 0 fun y => if ok y then 0 else 1)) 0 0 ≤
      t.wp ((Laws.on ans').fn 0) 0 0 := by
    refine wp_mono_fn (good_on ..) le_rfl ?_
    rintro (n | z) o f
    exacts [le_rfl, Laws.fn_mono le_rfl (ite_eq_left (asks _ o)).le]
  simpa using asked.le_wp_on.trans ((h.wp_on coins le short _ 0).trans (free.trans_eq wp_zero))

end

/-! ## Time -/

section
open Crypto ProgramTable

variable {Γ : Ctx} {I α γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (α i)]
  [∀ i, Enc (γ i)] [∀ i, Dec (γ i)] {bd : ∀ i, I i → ℕ} {u W : Γ.ι → ℕ} {x : ∀ i, α i}

theorem brisk_passOn_coin : Brisk Γ (fun i => askAns (bd i)) fun i => passOn (O i) (W := W i) none (0 : BitVec 0) :=
  .bind (feas_toss (.un_const 64)) (.pure (Poly.some (.bv_ofFnLE (.un_const 64) (by poly))))

omit [∀ i, Dec (γ i)] in
/-- The sizes of queries and output are bounded anew. -/
private theorem narrow {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} {K m : Γ.ι → ℕ}
    (h : Brisk Γ (fun i => askAns (bd i)) t) (hK : PBd Γ K) (hm : PBd Γ m)
    (queries : ∀ i, (t i).Asks (askAns (bd i)) (Sum.elim (· = 64) (leafCount · ≤ K i)))
    (output : ∀ i, (t i).Sure (askAns (bd i)) (leafCount · ≤ m i)) : Brisk Γ (fun i => askAns (bd i)) t := by
  refine .mk (pace := .brisk) ((h.resize ⟨m, hm, output⟩).program (pace := .brisk))
    ⟨_, hK.add (.const 255), fun i q o => ?_⟩ (h.records (pace := .brisk)) (h.timely (pace := .brisk))
  obtain n | y := q
  · obtain rfl : n = 64 := queries i _ o
    exact le_add_left (show (enc (Sum.inl (UnaryNumber.mk 64) : UnaryNumber ⊕ Unit)).size ≤ 255 by decide)
  · exact (Nat.add_comm ..).trans_le (Nat.add_le_add (queries i _ o) (by decide))

variable [∀ i, Dec (I i)]

theorem brisk_passOn_query {q : ∀ i, BitVec (W i)} (hI : PolyDec Γ I) (hb : PBd (Γ.all I) fun p => bd p.1 p.2.1)
    (hW : PolyU Γ W) (hq : Poly Γ q) : Brisk Γ (fun i => askAns (bd i)) fun i => passOn (O i) (some none) (q i) := by
  classical
  have read : Poly Γ fun i => (readQuery (q i) : I i) := poly_readQuery hI hW hq
  have spelt : Poly Γ fun i => IsQuery (q i) (readQuery (q i) : I i) :=
    (read.bitsOf.list_length.nat_le hW.toPoly).and' (hq.eq (poly_word hW read.bitsOf))
  have short : Poly (Γ.sub fun i => IsQuery (q i) (readQuery (q i) : I i)) fun p => (readQuery (q p.1) : I p.1) :=
    read.weakenSub.resize (hW.bd.weakenSub.of_le fun p => (leafCount_le_length_bitsOf _).trans p.2.1)
  refine (Feas.ite spelt (t' := fun _ => .pure none)
    (t := fun i => (query (O := O i) (readQuery (q i))).bind fun o => .pure (some (writeAns (W i) o)))
    (.bind (feas_query short (hb.le (Ctx.Le.refl.sub.cut short fun _ => trivial)))
      (.pure (Poly.some (poly_writeAns hW.weaken⁺ .var)))) (.pure .none)).congr fun i => ?_
  split_ifs with holds
  exacts [(passOn_query holds).symm, (passOn_other fun ⟨_, hy⟩ => holds (hy.read ▸ hy)).symm]

@[poly] theorem PolyOracleProgram.poly_time (P : PolyOracleProgram) {κ u : Γ.ι → ℕ} (hκ : Poly Γ κ) (hu : Poly Γ u) :
    Poly Γ fun i => P.time (κ i) (u i) := by poly [Bounded.time]

/-- The run of `P`, told `u` and given `x`, for the steps of its bound; `h` answers the calls. -/
theorem PolyOracleProgram.brisk_forSteps {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
    {ans : ∀ i, AllowedAnswers (S i)} {P : PolyOracleProgram} (hP : P.prog.Classical) (hu : PolyU Γ u)
    (hx : Poly Γ x) {h : ∀ i o, BitVec ((oracleAndCoin (P.wide (u i) (x i))).inLen o) → Alg (S i) (Option _)}
    (coin : Brisk Γ ans fun i => h i none (0 : BitVec 0))
    (query : Brisk (Γ.all fun i => BitVec (P.wide (u i) (x i))) (fun p => ans p.1) fun p => h p.1 (some none) p.2.1)
    (known : Listed (numbers fun o : Adjoin Names => o.elim 0 (askNumber · + 1)) (louder P.prog) := .const _ _)
    (wide : PolyU Γ fun i => P.wide (u i) (x i) := P.poly_wide hu hx) :
    Brisk Γ ans fun i => forSteps (h i) (P.wide (u i) (x i)) P.prog [(wordsOf (x i)).length, u i] (wordsOf (x i))
      (P.time (wordsOf (x i)).length (u i)) := by
  have words := hx.wordsOf
  exact ProgramTable.brisk_forSteps hP (words.list_length.cons (hu.toPoly.cons .nil)) (pbd_told hu hx) words wide
    (P.polyU_time hu hx) wide coin query known

/-- The time, for any classical program: it is interpreted, and its steps are counted. -/
theorem PolyOracleProgram.brisk_clocked {P : PolyOracleProgram} (hP : P.prog.Classical) (hu : PolyU Γ u) (hx : Poly Γ x)
    (hI : PolyDec Γ I) (hγ : PolyDec Γ γ) (hb : PBd (Γ.all I) fun p => bd p.1 p.2.1)
    (known : Listed (numbers fun o : Adjoin Names => o.elim 0 (askNumber · + 1)) (louder P.prog) := .const _ _) :
    Brisk Γ (fun i => askAns (bd i)) fun i => P.clocked (O i) (γ i) (u i) (x i) := by
  have width : Poly Γ fun i => UnaryNumber.mk (P.wide (u i) (x i)) := P.poly_wide hu hx
  have wide : PolyU Γ fun i => P.wide (u i) (x i) := width
  have run := PolyOracleProgram.brisk_forSteps hP hu hx (h := fun i => passOn (O i)) brisk_passOn_coin
    (brisk_passOn_query hI.weaken (hb.le Ctx.Le.refl.ext.all) wide.weaken .var) known wide
  refine narrow (run.andThen (.pure (poly_said hγ.weaken wide.weaken .var))) wide.bd (wide.bd.add (.const 3))
    (fun i => PolyOracleProgram.asks_clocked.mono ?_) fun i => PolyOracleProgram.sure_clocked.mono ?_
  · rintro (_ | y) fits
    exacts [fits, (leafCount_le_length_bitsOf y).trans fits]
  · rintro (_ | y) fits
    exacts [le_add_left (show leafCount (none : Option Unit) ≤ 3 by decide),
      (Nat.add_comm ..).trans_le (Nat.add_le_add ((leafCount_le_length_bitsOf y).trans (fits y rfl)) (by decide))]

/-- The same for a program that plays a code of the tree machine; its text is computed from the code. -/
theorem Made.brisk_clocked (s : Made) (hu : PolyU Γ u) (hx : Poly Γ x) (hI : PolyDec Γ I) (hγ : PolyDec Γ γ)
    (hb : PBd (Γ.all I) fun p => bd p.1 p.2.1) :
    Brisk Γ (fun i => askAns (bd i)) fun i => s.oalg.clocked (O i) (γ i) (u i) (x i) :=
  PolyOracleProgram.brisk_clocked (s.host.classical_oracleWith .nil) hu hx hI hγ hb (s.listed _)

theorem Made.fast_clocked [∀ i y, Dec (O i y)] (s : Made) (hu : PolyU Γ u) (hx : Poly Γ x) (hI : PolyDec Γ I)
    (hγ : PolyDec Γ γ) (hr : Readable Γ O bd fun _ _ => True) :
    Fast Γ bd fun i => s.oalg.clocked (O i) (γ i) (u i) (x i) :=
  .of_brisk (s.brisk_clocked hu hx hI hγ hr.bound.bd) hr

end

/-! ## Programs with bounds for the sizes of their queries and outputs -/

/-- The data of a program, and exponents for the sizes of its queries and of its output. -/
structure Guest : Type where
  s : Made
  (q o : ℕ × ℕ)

/-- The program carries out `t`, whose queries and output keep the bounds. -/
structure Guest.Plays {α I γ : Type} {O : I → Type} [Enc α] [Enc I] [∀ x, Enc (O x)] [Enc γ] (κ : Guest) (u : ℕ) (x : α)
    (bd : I → ℕ) (t : Alg (Ask I O) (Option γ)) : Prop where
  carries : Carries κ.s.oalg u x bd t
  queries : t.Asks (askAns bd) (Sum.elim ⊤ (leafCount · ≤ roundsAt κ.q (leafCount (UnaryNumber.mk u, x))))
  output : t.Sure (askAns bd) (leafCount · ≤ roundsAt κ.o (leafCount (UnaryNumber.mk u, x)))

theorem Fast.exists_guest {ι : Type} {α I γ : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (I i)]
    [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {u : ι → ℕ} {x : ∀ i, α i}
    {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} (h : Fast (told u x) bd t) :
    ∃ᵈ κ : Guest, ∀ i, κ.Plays (u i) (x i) (bd i) (t i) := by
  obtain ⟨s, carries⟩ := h.exists_oalg
  obtain ⟨K, hK, asks⟩ := h.brisk.asks
  obtain ⟨m, hm, small⟩ := h.brisk.small
  obtain ⟨q, queries⟩ := hK.exists_roundsAt
  obtain ⟨o, output⟩ := hm.exists_roundsAt
  refine ⟨⟨s, q, o⟩, fun i => ⟨carries i, ?_, fun y out => (small i y out).trans (output i)⟩⟩
  rintro (_ | y) asked
  exacts [trivial, ((Nat.le_add_left ..).trans (asks i _ asked)).trans (queries i)]

/-- The time, with the sizes of the text in the place of the length of the words. -/
theorem Guest.fast_clocked {Γ : Ctx} {I α γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i, Dec (I i)]
    [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Dec (γ i)] [∀ i, Enc.Injective (γ i)] {bd : ∀ i, I i → ℕ} {u : Γ.ι → ℕ} {x : ∀ i, α i} (κ : Guest)
    {t : ∀ i, Alg (Ask (I i) (O i)) (Option (γ i))} (hu : PolyU Γ u) (hx : Poly Γ x) (hI : PolyDec Γ I)
    (hγ : PolyDec Γ γ) (hr : Readable Γ O bd fun _ _ => True) (h : ∀ i, κ.Plays (u i) (x i) (bd i) (t i)) :
    Fast Γ bd fun i => κ.s.oalg.clocked (O i) (γ i) (u i) (x i) := by
  have size := (Poly.mk hu hx).un_leafCount
  refine .of_brisk (narrow (κ.s.fast_clocked hu hx hI hγ hr).brisk
    (size.roundsAt κ.q).bd (size.roundsAt κ.o).bd (fun i q asked => ?_) fun i =>
      (h i).carries.echoes.sure (fun _ _ => trivial) (fun _ _ _ => id) (fun _ _ => id) (h i).output) hr
  obtain n | y := q
  exacts [PolyOracleProgram.asks_clocked _ asked, (h i).carries.echoes.asks_all (h i).queries _ asked]

end QL.Common
