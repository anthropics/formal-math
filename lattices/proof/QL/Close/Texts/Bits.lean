/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Short.AskWord
import QL.Data.Basic.Prefix
public import QL.Run.Texts.Ask
public import QL.Close.Texts.ViaBits

/-! # Texts with coins and one oracle, whose calls are strings of bits

The text `t.subst (inWords bd)` asks its queries as strings and reads the answers from strings. It costs and returns
what `t` does, and it runs in polynomial time if `t` is fast. -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

/-! ## Reading an answer -/

section
variable {α : Type} [Enc α] [Dec α]

/-- The object of size at most `b` with which `l` begins, if there is one. -/
@[expose] def readUp (b : ℕ) (l : List Bool) : Option α :=
  let a : α := dec (BinaryTree.parse l)
  if l.take (enc a).prefixCode.length = (enc a).prefixCode ∧ leafCount a ≤ b then some a else none

theorem readUp_eq_some {b l} {a : α} : readUp b l = some a ↔ (enc a).prefixCode <+: l ∧ leafCount a ≤ b := by
  simp only [readUp, Option.ite_none_right_eq_some, Option.some.injEq]
  constructor
  · rintro ⟨⟨begins, short⟩, rfl⟩
    exact ⟨begins ▸ List.take_prefix .., short⟩
  · rintro ⟨⟨rest, rfl⟩, short⟩
    simp [BinaryTree.parse_prefixCode_append, short]

theorem leafCount_le_of_readUp {b l} : ∀ a ∈ (readUp b l : Option α), leafCount a ≤ b :=
  fun _ h => (readUp_eq_some.1 h).2

end

variable {I β : Type} {O : I → Type} [∀ x, Enc (O x)] {bd : I → ℕ}

/-! ## The text on words -/

variable [Enc I] [∀ x, Dec (O x)] {W : ℕ} {allowed : BitVec W → BitVec W → Prop} {t : Alg (Ask I O) β}

variable (bd) in
/-- A query is written as a string; the answer is read from a string, up to `bd`. -/
@[expose] def inWords : ∀ q : (Ask I O).Query, Alg bitSig ((Ask I O).Answer q)
  | .inl n => flips n
  | .inr y => (ask (S := bitSig) (some (enc y).prefixCode)).bind fun l => .pure (readUp (bd y) l)

/-- The coin is tossed for coins only. -/
theorem asks_inWords {coin : Bool} : ∀ {q : (Ask I O).Query}, (q.isLeft → coin) →
    (inWords bd q).Asks (bitAns allowed) (· = none → coin)
  | .inl _, h => fun _ _ _ => h rfl
  | .inr _, _ => (Asks.ask (S := bitSig) nofun).bind fun _ _ => .pure

/-- Expectations. -/
theorem wp_inWords {law : BitVec W → Set (PMF (BitVec W))} {L : OracleClass I O}
    (h : ∀ y, t.Asked (askLaws bd L).ans (.inr y) → ∀ ν ∈ law (Common.word W (enc y).prefixCode), ∃ μ ∈ L y,
      ν.map (fun a => readUp (bd y) (bitList a)) = μ.map (clip (bd y))) (f) :
    (t.subst (inWords bd)).wp ((bitLaws law).fn 0) 0 f ≤ t.wp ((askLaws bd L).fn 0) 0 f := by
  rw [wp_subst]
  refine wp_mono_fn (Laws.good _ 0) le_rfl ?_
  rintro (n | y) asked f
  · exact wp_flips n f
  · refine wp_word_le (L := askLaws bd L) (q := .inr y) (fun ν hν => ?_) le_rfl
    exact (h y asked ν hν).imp fun _ => .imp_right .symm

theorem isQuery_word {y : I} (hy : 2 * leafCount y ≤ W) :
    IsQuery (Common.word W (enc y).prefixCode) y :=
  ⟨(Nat.le_succ _).trans ((length_bitsOf y).trans_le hy), by rw [bitsOf_eq]⟩

variable (bd t) in
/-- If the word `q` is a query of `t`, what is read from the word `a` lies in `ans`. -/
@[expose] def Admitted (ans : AllowedAnswers (Ask I O)) (q a : BitVec W) : Prop :=
  ∀ y, IsQuery q y → t.Asked ans (.inr y) → ans (.inr y) (readUp (bd y) (bitList a))

theorem admitted_askAns : Admitted (W := W) bd t (askAns bd) = ⊤ :=
  top_unique fun _ _ _ _ _ _ => leafCount_le_of_readUp

theorem sure_inWords_on {ans : AllowedAnswers (Ask I O)} (coins : ∀ n, t.Asked ans (.inl n) → ∀ a, ans (.inl n) a)
    (wide : ∀ y, t.Asked ans (.inr y) → 2 * leafCount y ≤ W) :
    ∀ q, t.Asked ans q → (inWords bd q).Sure (bitAns (Admitted (W := W) bd t ans)) (ans q)
  | .inl n, asked => fun a _ => coins n asked a
  | .inr y, asked => sure_word fun _ ha => ha y (isQuery_word (wide y asked)) asked

/-- Words that hold the short answers with the probabilities of `μ` are read as `μ`, up to the answers that are kept. -/
theorem map_read_eq {Y : Type} [Enc Y] {κ : PMF (BitVec W)} {μ : PMF (Option Y)} {read : BitVec W → Option Y}
    {keep : Y → Bool} (reads : ∀ a z, read a = some z ↔ Holds a z ∧ keep z) (fits : ∀ z, keep z → (bitsOf z).length ≤ W)
    (holds : ∀ z, (bitsOf z).length ≤ W → κ.toOuterMeasure {a | Holds a z} = μ (some z)) :
    κ.map read = μ.map (·.filter keep) := by
  refine PMF.ext_some fun z => ?_
  have found : read ⁻¹' {some z} = {a | Holds a z ∧ keep z} := Set.ext (reads · z)
  have kept : (·.filter keep) ⁻¹' {some z} = {o | o = some z ∧ keep z} := Set.ext fun _ => Option.filter_eq_some_iff
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_map_apply, found, kept]
  by_cases hz : keep z
  · simpa [hz, PMF.toOuterMeasure_apply_singleton] using holds z (fits z hz)
  · simp [hz]

/-- The law of what is read, if answers are read up to `b` leaves. -/
theorem map_readUp_eq {Y : Type} [Enc Y] [Dec Y] {κ : PMF (BitVec W)} {μ : PMF (Option Y)} {b : ℕ} (hb : 2 * b ≤ W)
    (holds : ∀ z, (bitsOf z).length ≤ W → κ.toOuterMeasure {a | Holds a z} = μ (some z)) :
    κ.map (fun a => readUp b (bitList a)) = μ.map (clip b) := by
  refine map_read_eq (fun a z => by simp [readUp_eq_some, Holds, bitsOf_eq, bitList]) (fun z hz => ?_) holds
  have length : (bitsOf z).length + 1 = 2 * leafCount z := length_bitsOf z
  have short : leafCount z ≤ b := of_decide_eq_true hz
  omega

theorem Obeys.map_readUp {K : AnswerLaw W}
    {L : OracleClass I O} (h : Obeys K L) {y : I} {b : ℕ} (hy : 2 * leafCount y ≤ W) (hb : 2 * b ≤ W) (s) :
    ∃ μ ∈ L y, (K s (Common.word W (enc y).prefixCode)).map (fun a => readUp b (bitList a)) = μ.map (clip b) :=
  (h s _ y (isQuery_word hy)).imp fun _ => .imp_right (map_readUp_eq hb)

/-! ## Polynomial time -/

variable {Γ : Ctx} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]
  [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ} {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)} {W : Γ.ι → ℕ}

theorem Poly.readUp {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Dec (α i)] {b : Γ.ι → ℕ} {l : Γ.ι → List Bool}
    (hd : PolyDec Γ α) (hb : PolyU Γ b) (hl : Poly Γ l) : Poly Γ fun i => (readUp (b i) (l i) : Option (α i)) := by
  have decoded : Poly Γ fun i => (dec (BinaryTree.parse (l i)) : α i) := hd.app hl.val_parse
  poly [Common.readUp]

local_rules [le] FastOn

/-- A case that does not occur needs no code. -/
private theorem Brisk.never {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {t : ∀ i, Alg (S i) (γ i)} (never : Γ.ι → False) : Brisk Γ ans t :=
  letI := Pace.brisk
  ⟨.intro (c := .nil) (.const 0) (.const 0) (.const 0) (fun i => (never i).elim)
    ⟨fun _ => 0, .const 0, fun i => (never i).elim⟩,
    ⟨_, .const 0, fun i => (never i).elim⟩, .none fun i => (never i).elim, _, .const 0, fun i => (never i).elim⟩

/-- The program has code for the coin only if `coin`. -/
theorem FastOn.inWords {ans : ∀ i, AllowedAnswers (Ask (I i) (O i))} (h : FastOn Γ bd ans t) (hW : PBd Γ W)
    (wide : ∀ i y, (t i).Asked (ans i) (.inr y) → 2 * leafCount y ≤ W i) (coin : Bool := true)
    (hc : ∀ i, (t i).Asks (ans i) fun q => q.isLeft → coin := by exact fun _ _ _ _ => rfl) :
    Brisk Γ (fun i => bitAns (Admitted (W := W i) (bd i) (t i) (ans i))) fun i => (t i).subst (inWords (bd i)) := by
  refine h.brisk.subst (.query_add (S := fun _ => coinSig) (S' := fun i => askSig (I i) (O i))
    (ans := fun i => bitAns (Admitted (W := W i) (bd i) (t i) (ans i))) (P := fun i => (t i).Asked (ans i))
    (h := fun i => Common.inWords (bd i)) ?_ ?_) (fun i => sure_inWords_on (h.coins i) (wide i)) ?_
  · cases coin
    · exact Brisk.never fun p => nomatch hc p.1 _ p.2.2 rfl
    · exact .flips_query (allowed := fun i => Admitted (W := W i) (bd i) (t i) (ans i))
  · poly [Feas.ask_word, Poly.readUp, Common.inWords]
  · rintro i (n | y) <;> trivial

end QL.Common
