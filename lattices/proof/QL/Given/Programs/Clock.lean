/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Words.Shapes
public import QL.Close.Words.Classical

/-! # Deterministic texts that are fast only as long as the oracle answers correctly -/

public section

open scoped ENNReal

namespace QL

open Alg Machine QL.BinaryTree

namespace Common

/-! ## Texts over `Ask I O` -/

instance : InterfaceCode.Inj coinSig := ⟨fun a b (e : ofUnary a = ofUnary b) => by simpa using congrArg BinaryTree.un e⟩
instance {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc.Injective I] : InterfaceCode.Inj (askSig I O) :=
  ⟨Enc.Injective.inj (α := I)⟩

section
variable {I : Type} {O : I → Type} [∀ x, Enc (O x)] [∀ x, Dec (O x)] {bd : I → ℕ} {ans : AllowedAnswers ⟨I, O⟩}

/-- A query; an answer that cannot be read is replaced by `dec nil`. -/
@[expose] def consult (q : I) : Alg (Ask I O) (O q) := (query q).bind fun a => .pure (a.getD (dec nil))

/-- The answers that are read and lie in `ans`. -/
@[expose] def readAns (bd : I → ℕ) (ans : AllowedAnswers ⟨I, O⟩) : AllowedAnswers (Ask I O) :=
  AllowedAnswers.add (S := coinSig) (S' := askSig I O) ⊤ fun q a => askAns bd (.inr q) a ∧ ans q (a.getD (dec nil))

/-- The query `q` has `ok`; if it is an instance of `B`, its solutions are short and lie in `ans`, and otherwise every
answer lies in `ans`. -/
abbrev Consultable (B : Search I O) (bd : I → ℕ) (ans : AllowedAnswers ⟨I, O⟩) (ok : I → Prop) (q : I) : Prop :=
  ok q ∧ (B.IsInstance q → ∀ y, B.IsSolution q y → leafCount y ≤ bd q ∧ ans q y) ∧ (¬B.IsInstance q → ∀ y, ans q y)

theorem sure_consult (q : I) : (consult q).Sure (readAns bd ans) (ans q) := by
  rintro _ ⟨a, ha, rfl⟩
  exact ha.2

theorem asks_consult {ans ok} {q : I} (h : ok (.inr q)) : (consult (O := O) q).Asks ans ok :=
  (Asks.ask (S := Ask I O) (q := .inr q) h).bind fun _ _ => .pure

section
variable {γ : Type} {t : Alg ⟨I, O⟩ γ}

/-- The text with its queries put to the oracle of the machine. -/
@[expose] def consulting (t : Alg ⟨I, O⟩ γ) : Alg (Ask I O) (Option γ) := (t.subst consult).bind fun y => .pure (some y)

theorem asks_consulting {ok} (h : ∀ q, t.Asked ans q → ok (.inr q)) : (consulting t).Asks (readAns bd ans) ok :=
  .bind (.subst_asked (fun q _ => sure_consult q) fun q o => asks_consult (h q o)) fun _ _ => .pure

theorem sure_consulting {good} (h : t.Sure ans good) : (consulting t).Sure (readAns bd ans) (∃ y ∈ ·, good y) := by
  rintro _ ⟨y, out, rfl⟩
  exact ⟨y, rfl, h.subst_asked (fun q _ => sure_consult q) y out⟩

theorem cost_consulting (p : I → ℝ≥0∞) :
    (consulting t).wp ((Laws.on (readAns bd ans)).fn (Sum.elim 0 p)) 0 0 ≤ t.wp ((Laws.on ans).fn p) 0 0 := by
  rw [consulting, wp_bind]
  refine wp_subst_le_on (good_on (readAns bd ans) _) (fun q _ => sure_consult q) (fun q _ => ?_) _
  exact (wp_bind ..).trans_le (wp_ask_le (S := Ask I O) _ (Sum.elim 0 p) 0 (.inr q))

/-- The run of `P` inside a text is worth at most what `t` is worth, as long as the answers lie in `ans`. -/
abbrev EchoesWith {α : Type} [Enc α] [Enc γ] [Enc I] (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ)
    (ans : AllowedAnswers ⟨I, O⟩) (t : Alg ⟨I, O⟩ γ) : Prop := Echoes P u x bd (readAns bd ans) (consulting t)

end

/-- The answer to an instance is read. -/
private theorem shown_consult [Enc I] {W : ℕ} {B : Search I O} {q : I} {l y} (inst : B.IsInstance q)
    (fits : ∀ y, B.IsSolution q y → leafCount y ≤ bd q)
    (h : (consult q).Shown ((askDisplay bd W).within (askLaws bd (B.spec 1)).ans) l (some y)) :
    (Display.oracle fun _ (a : BitVec W) y => Holds a y).call q l (some y) := by
  obtain ⟨b, ⟨⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, ⟨w, a, query, ⟨-, read⟩, seen⟩, same⟩⟩, lawful⟩, rfl⟩ := shown_map.1 h
  obtain rfl := same b rfl
  refine ⟨first, l, rfl, idle, .inr ⟨_, ⟨w, a, query, ?_, seen⟩, fun _ e => (Option.some.inj e).symm⟩⟩
  obtain ⟨y, rfl, -⟩ := (Search.ans_of_laws (fun _ => fits) b (lawful b rfl)).2 inst
  exact ((read y).1 rfl).1

/-- What the text with its queries shows, the text shows. -/
private theorem shown_of_consult [Enc I] {W : ℕ} {B : Search I O} {γ : Type} {t : Alg ⟨I, O⟩ γ} {l y}
    (fits : t.Asks ans fun q => B.IsInstance q ∧ ∀ y, B.IsSolution q y → leafCount y ≤ bd q)
    (lawful : ∀ q, t.Asked ans q → ∀ a, (askLaws bd (B.spec 1)).ans (.inr q) a → ans q (a.getD (dec nil)))
    (h : (t.subst consult).Shown ((askDisplay bd W).within (askLaws bd (B.spec 1)).ans) l (some y)) :
    t.Shown (.oracle fun _ (a : BitVec W) y => Holds a y) l (some y) := by
  let D : Display ⟨I, O⟩ _ := .oracle fun _ (a : BitVec W) y => Holds a y
  refine (h.of_subst (D' := D.withCalls fun q l o => ∀ y ∈ o, D.call q l o ∧ ans q y) (ans' := ans) (by rfl)
    (fun _ _ _ h => (h _ rfl).2) ?_).mono_some (D' := D) (fun _ _ _ h => (h _ rfl).1) (by rfl)
  rintro q asked l _ run y rfl
  obtain ⟨a, read, rfl⟩ := run.out (ans := (askLaws bd (B.spec 1)).ans) fun _ _ _ h => by exact h.2 _ rfl
  exact ⟨shown_consult (fits q asked).1 (fits q asked).2 run, lawful q asked a read⟩

end

variable {ι : Type} {u : ι → ℕ} {α γ I : ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] {x : ∀ i, α i} {bd : ∀ i, I i → ℕ} {E : ι → ℕ}
  {ans : ∀ i, AllowedAnswers ⟨I i, O i⟩} {t : ∀ i, Alg ⟨I i, O i⟩ (γ i)}
  (ht : @Feas (told u x) _ _ _ (fun _ => ⟨enc, fun _ => inferInstance⟩) _ _ ans t) (hE : PBd (told u x) E)
  (ev : ∀ i, (t i).events (.on (ans i)) ≤ E i) (hb : PolyU ((told u x).all I) fun p => bd p.1 p.2.1)
  (hO : PolyDec ((told u x).all I) fun p => O p.1 p.2.1)
include ht hE ev hb hO

private theorem fastOn_consult :
    FastOn (told u x) bd (fun i => readAns (bd i) (ans i)) fun i => consulting (t i) := by
  let _ : ∀ i, InterfaceCode ⟨I i, O i⟩ := fun _ => ⟨enc, fun _ => inferInstance⟩
  have all {P : ∀ i, I i → Prop} : ((told u x).ext I P).Le ((told u x).all I) fun p => ⟨p.1, p.2.1, trivial⟩ :=
    Ctx.Le.refl.all
  have host : Brisk ((told u x).all I) (fun p => readAns (bd p.1) (ans p.1)) fun p => consult p.2.1 :=
    .bind (.ask (by poly) ((Small.of_le hb.bd fun _ _ short => short).option.mono fun _ _ read => read.1))
      (.pure (by have := hO.app (Poly.const nil); poly))
  exact ⟨((ht.brisk ⟨E, hE, ev⟩).subst (host.le all) (fun _ q _ => sure_consult q) fun _ _ => trivial).bind
    (.pure (.some .var)), (Readable.mk hb hO).mono fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

/-- A program for a deterministic text over the plain signature `⟨I, O⟩`. The answer to a query that is not an instance
of `B` is arbitrary; an answer that cannot be read is replaced by `dec nil`. The execution is claimed if all queries are
instances. The program can be run inside another text. -/
theorem exists_echoesWith [∀ i, Enc.Injective (γ i)] :
    ∃ᵈ s : Made, ∀ i, EchoesWith s.oalg (u i) (x i) (bd i) (ans i) (t i) ∧ ∀ (B : Search (I i) (O i)) (ok : I i → Prop),
      (t i).Asks (ans i) (Consultable B (bd i) (ans i) ok) →
      (B.Total → (t i).Asks (ans i) B.IsInstance → s.oalg.ExecutesWith (u i) (x i) B (t i)) ∧
      ∀ (Q : ℕ∞) (good : γ i → Prop), B.Total →
        (t i).wp ((Laws.on (ans i)).fn 1) 0 0 ≤ Q → (t i).Sure (ans i) good →
          s.oalg.Computes (u i) (x i) B ok Q good := by
  obtain ⟨s, H⟩ := (fastOn_consult ht hE ev hb hO).exists_oalg false fun i => asks_consulting fun _ _ => nofun
  refine ⟨s, fun i => ⟨(H i).echoes, fun A ok asks => ?_⟩⟩
  have allowed q (o : (t i).Asked (ans i) q) a (ha : (askLaws (bd i) (A.spec 1)).ans (.inr q) a) :
      ans i q (a.getD (dec nil)) := by
    obtain ⟨-, inst, other⟩ := asks q o
    refine (em (A.IsInstance q)).elim (fun hq => ?_) fun hq => other hq _
    obtain ⟨y, rfl, hy⟩ := (Search.ans_of_laws (fun h y hy => (inst h y hy).1) a ha).2 hq
    exact (inst hq y hy).2
  have lawful : Lawful (bd i) (readAns (bd i) (ans i)) (consulting (t i)) (A.spec 1) := by
    rintro (n | q) o a ha
    exacts [trivial, ⟨askAns_of_laws _ _ ha, allowed q (asks_consulting (ok := Sum.elim ⊤ _) (fun _ => id) _ o) a ha⟩]
  refine ⟨fun total posed => ⟨total, fun κ input given =>
    ((H i).shows _ lawful κ input given).mono fun l _ r asking out => ?_⟩,
    fun Q good total count sure => ⟨(H i).noCoin rfl, ?_⟩⟩
  · obtain ⟨y, run, rfl⟩ := shown_map.1 asking
    have fits q o : A.IsInstance q ∧ _ := ⟨posed q o, fun y hy => ((asks q o).2.1 (posed q o) y hy).1⟩
    exact ⟨y, Behavior.to_loose (shown_of_consult fits allowed run), out⟩
  have := total.spec le_rfl
  exact (H i).runs _ _ _ _ lawful (asks_consulting fun q o => (asks q o).1) ((cost_consulting 1).trans count)
    fun μ hμ => hμ.sure fun o out => sure_consulting sure o ((mono_of_asked lawful).1 _ out)

/-- The clauses on the execution and on the output. -/
theorem exists_executesWith [∀ i, Enc.Injective (γ i)] : ∃ᵈ s : Made, ∀ i (B : Search (I i) (O i)) (ok : I i → Prop),
      (t i).Asks (ans i) (Consultable B (bd i) (ans i) ok) →
      (B.Total → (t i).Asks (ans i) B.IsInstance → s.oalg.ExecutesWith (u i) (x i) B (t i)) ∧
      ∀ (Q : ℕ∞) (good : γ i → Prop), B.Total →
        (t i).wp ((Laws.on (ans i)).fn 1) 0 0 ≤ Q → (t i).Sure (ans i) good →
          s.oalg.Computes (u i) (x i) B ok Q good :=
  have ⟨s, H⟩ := exists_echoesWith ht hE ev hb hO
  ⟨s, fun i => (H i).2⟩

end Common

end QL
