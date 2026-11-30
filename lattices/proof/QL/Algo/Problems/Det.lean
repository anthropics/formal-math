/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Words.Shapes
import QL.Text.Alg.Cost.Union
import QL.Run.Short.Lists
public import QL.Close.Words.Classical

/-! # Deterministic reductions

A deterministic reduction is a text over `askSig I O`: one oracle, no coins. `t.inr` is the same text over `Ask I O`,
and `t.subst s` has its queries answered by the texts `s q` over any signature. -/

public section

open scoped ENNReal

namespace QL.Common

open Alg

section
variable {I I' α J V W : Type} {O : I → Type} {O' : I' → Type}

/-- If the instances of `B` are solved except with probability `ε`, then `P` fails with probability at most `m ε`. -/
@[expose] def Det (t : Alg (askSig I O) α) (B : Search I O) (m : ℕ) (P : α → Prop) : Prop :=
  ∀ (S : Interface) (L : Laws S) (s : ∀ q, Alg S (Option (O q))) (ε : ℝ≥0∞),
    (∀ q, B.IsInstance q → ((s q).prob L fun o => ¬∃ y ∈ o, B.IsSolution q y) ≤ ε) → (t.subst s).prob L (¬P ·) ≤ m * ε

/-- Whatever the oracle answers, there are at most `m` queries, and they are `ok`. -/
abbrev Queries (t : Alg (askSig I O) α) (ok : I → Prop) (m : ℕ) : Prop := Costs ⊤ ok 1 0 t m ⊤

variable {t : Alg (askSig I O) α} {B : Search I O} {ok : I → Prop} {m m' : ℕ} {P P' : α → Prop}

namespace Det

/-- No answer matters. -/
theorem of_sure (sure : t.Sure ⊤ P) : Det t B m P := fun _ _ _ _ _ =>
  (prob_eq_zero ((sure.subst fun _ _ _ => trivial).mono fun _ => not_not.2)).trans_le zero_le

/-- With an oracle for `B` the output satisfies `P`. -/
theorem sure (h : Det t B m P) : t.Sure B.ans P := fun a out => by
  have never := h _ (.on B.ans) (Alg.ask (S := askSig I O)) 0 fun q inst => by
    refine (prob_eq_zero fun o answer => ?_).le
    exact not_not.2 ((Laws.ans_on.1 answer : B.ans q o) inst)
  rw [subst_ask, mul_zero] at never
  simpa using (out.le_wp_on (p := 0) (τ := 0)).trans never

theorem imp (h : Det t B m P) (hP : ∀ a, P a → P' a) : Det t B m P' := fun S L s ε hs =>
  (prob_mono fun a _ => mt (hP a)).trans (h S L s ε hs)

theorem ask {q} (inst : B.IsInstance q) : Det (.ask (S := askSig I O) q) B 1 fun o => ∃ y ∈ o, B.IsSolution q y :=
  fun _ _ _ _ hs => (hs q inst).trans_eq (by simp)

theorem bind {β : Type} {k : α → Alg (askSig I O) β} {P' : β → Prop} (h : Det t B m P)
    (hk : ∀ a, t.Out ⊤ a → P a → Det (k a) B m' P') : Det (t.bind k) B (m + m') P' := fun S L s ε hs => by
  rw [Nat.cast_add, add_mul]
  exact prob_bind_le (h S L s ε hs) fun a out good =>
    hk a ((out_subst.1 out).mono fun _ _ _ => trivial) (not_not.1 good) S L s ε hs

theorem map {β : Type} {g : α → β} {P' : β → Prop} (h : Det t B m P) (e : ∀ a, P a → P' (g a)) :
    Det (t.bind fun a => .pure (g a)) B m P' := h.bind (m' := 0) fun a _ good => of_sure (.pure (e a good))

theorem tick (h : Det t B m P) : Det (Alg.tick.bind fun _ => t) B m P := fun S L s ε hs =>
  wp_tick_le.trans ((zero_add _).trans_le (h S L s ε hs))

theorem step {β : Type} [Enc β] {line} {b : β} {k : β → Alg (askSig I O) α} (h : Det (k b) B m P) :
    Det ((Alg.step line b).bind k) B m P := h

/-- The last line computes the output. -/
theorem last {β : Type} [Enc β] {line} {g : α → β} {P' : β → Prop} (h : Det t B m P) (e : ∀ a, P a → P' (g a)) :
    Det (t.bind fun a => .step line (g a)) B m P' := h.map e

/-- The output is recorded. -/
theorem record [Enc α] {line} (h : Det t B m P) : Det (t.bind (.step line)) B m P := h.last (g := id) fun _ => id

/-- Reductions are composed. -/
theorem subst {h : ∀ q, Alg (askSig I' O') (Option (O q))} {C : Search I' O'} (ht : Det t B m P)
    (hh : ∀ q, B.IsInstance q → Det (h q) C m' fun o => ∃ y ∈ o, B.IsSolution q y) : Det (t.subst h) C (m * m') P :=
  fun S L s ε hs => by
    rw [Alg.subst_subst, Nat.cast_mul, mul_assoc]
    exact ht S L _ _ fun q inst => hh q inst S L s ε hs

end Det

/-! ## Queries that are fixed in advance -/

/-- One good output is enough. -/
theorem prob_mapA_one {S : Interface} {L : Laws S} {l : List J} {g : J → Alg S V} {P : V → Prop} {ε j} (hj : j ∈ l)
    (h : (g j).prob L (¬P ·) ≤ ε) : ((mapA l g).prob L fun y => ¬∃ b ∈ y, P b) ≤ ε := by
  induction l with
  | nil => cases hj
  | cons x l ih =>
    rw [prob_def, wp_mapA_cons (L.good 0), zero_add]
    obtain rfl | hj := List.mem_cons.1 hj
    · refine (wp_le_prob (P := (¬P ·)) (x := 1) (y := 0) (fun _ _ _ => prob_le_one.trans le_self_add)
        fun y _ good => (prob_eq_zero fun _ _ => ?_).le).trans (by simpa using h)
      simp [not_not.1 good]
    · exact wp_le_const fun _ _ => (prob_mono (by simp)).trans (ih hj)

variable {l : List J} {q : J → I} {f : J → V → Option W} {ans : AllowedAnswers (askSig I fun _ => V)}

theorem sure_cands : (cands l q f).Sure ans fun s => (∀ w ∈ s, ∃ j ∈ l, ∃ v, ans (q j) (some v) ∧ f j v = some w) ∧
    ∀ j ∈ l, ∃ a, ans (q j) a ∧ ∀ v ∈ a, ∀ w ∈ f j v, w ∈ s := by
  rintro _ ⟨y, o, rfl⟩
  replace o := out_mapA o
  induction o with
  | nil => simp
  | cons o _ ih =>
    obtain ⟨a, o, rfl⟩ := o
    simp only [List.mem_filterMap, List.mem_cons, id, exists_eq_right, forall_eq_or_imp, exists_eq_or_imp] at ih ⊢
    obtain ⟨origin, kept⟩ := ih
    refine ⟨fun w hw => hw.imp (fun hw => ?_) (origin w), ⟨a, o, fun v hv w hw => .inl (by simp_all)⟩, fun j hj => ?_⟩
    · obtain ⟨v, rfl, hv⟩ := Option.bind_eq_some_iff.1 hw.symm
      exact ⟨v, o, hv⟩
    · obtain ⟨a, answer, mem⟩ := kept j hj
      exact ⟨a, answer, fun v hv w hw => .inr (mem v hv w hw)⟩

theorem costs_cands {x τ : ℕ} (h : ∀ j ∈ l, ok (q j)) :
    Costs ans ok (fun _ => x) τ (cands l q f) (l.length * (x + τ) + τ) ⊤ :=
  .map (.mapA (P := ⊤) fun j hj => .map (.call (h j hj)) fun _ _ => trivial) fun _ _ => trivial

theorem asks_cands (h : ∀ j ∈ l, ok (q j)) : (cands l q f).Asks ans ok := (costs_cands (x := 0) (τ := 0) h).asks

/-- Only the answer to `q j` matters. -/
theorem Det.cands_one {B : Search I fun _ => V} {j} (hj : j ∈ l) (inst : B.IsInstance (q j)) :
    Det (Common.cands l q f) B 1 fun s => (∀ w ∈ s, ∃ j ∈ l, ∃ v, f j v = some w) ∧
      ∃ v, B.IsSolution (q j) v ∧ ∀ w ∈ f j v, w ∈ s := fun S L r ε hs => by
  have origin {ans} : (Common.cands l q f).Sure ans fun s => ∀ w ∈ s, ∃ j ∈ l, ∃ v, f j v = some w :=
    sure_cands.mono fun _ o w hw => have ⟨j, hj, v, _, e⟩ := o.1 w hw; ⟨j, hj, v, e⟩
  have answer :
      (((r (q j)).bind fun a => .pure (a.bind (f j))).prob L fun b => ¬∃ v, B.IsSolution (q j) v ∧ b = f j v) ≤ ε := by
    refine le_trans (prob_mono (t := r (q j)) fun a _ => mt ?_) (hs _ inst)
    rintro ⟨v, rfl, sol⟩
    exact ⟨v, sol, rfl⟩
  refine (prob_mono fun a o => mt (And.intro (origin a (out_subst.1 o)))).trans ?_
  rw [Nat.cast_one, one_mul, Common.cands, Alg.subst, subst_mapA]
  refine le_trans (prob_mono (t := mapA ..) fun y _ => mt ?_) (prob_mapA_one hj answer)
  rintro ⟨_, mem, v, sol, rfl⟩
  exact ⟨v, sol, fun w hw => List.mem_filterMap.2 ⟨_, mem, hw⟩⟩

end

/-! ## Time -/

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α J V W I : Γ.ι → Type} {O : ∀ i, I i → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (J i)] [∀ i, Enc (V i)] [∀ i, Enc (W i)] [∀ i, Enc (I i)] [∀ i x, Enc (O i x)]

/-- The answers to `ok` queries have polynomial size. -/
@[expose]
def Short (Γ : Ctx) {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] (ok : ∀ i, I i → Prop)
    (ans : ∀ i, AllowedAnswers (askSig (I i) (O i))) : Prop :=
  Small (Γ.ext I ok) (fun p => Option (O p.1 p.2.1)) fun p => ans p.1 p.2.1

section
variable {ok ok' : ∀ i, I i → Prop} {ans : ∀ i, AllowedAnswers (askSig (I i) (O i))}

local_rules Short

theorem Short.mono (h : Short Γ ok ans) (e : ∀ i x, ok' i x → ok i x) : Short Γ ok' ans :=
  Small.le h (.extMono e)

theorem Short.of_bd {bd : ∀ i, I i → ℕ} (h : PBd (Γ.ext I ok) fun p => bd p.1 p.2.1) :
    Short (O := O) Γ ok fun i => Common.shortAns (bd i) := small_askAns h

/-- The outputs of a text as answers. -/
theorem Short.out {ans' : ∀ i, AllowedAnswers (S i)} {h : ∀ i x, Alg (S i) (Option (O i x))}
    (hh : Feas (Γ.ext I ok) (fun p => ans' p.1) fun p => h p.1 p.2.1) :
    Short (O := O) Γ ok fun i x => (h i x).Out (ans' i) := hh.small

end

variable {ok : ∀ i, I i → Prop}

theorem Short.ask {ans : ∀ i, AllowedAnswers (askSig (I i) (O i))} (h : Short Γ ok ans) {x : ∀ i, I i} (hx : Poly Γ x)
    (o : ∀ i, ok i (x i)) : Brisk Γ ans fun i => .ask (S := askSig (I i) (O i)) (x i) :=
  .ask hx (Small.le h (Ctx.Le.refl.cut hx o))

/-- The queries, all `ok`, are answered by texts. -/
theorem brisk_subst {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (askSig (I i) (O i)) (α i)}
    {h : ∀ i x, Alg (S i) (Option (O i x))} (ht : Brisk Γ (fun i (x : I i) => (h i x).Out (ans i)) t)
    (asks : ∀ i, (t i).Asks ⊤ (ok i)) (hh : Brisk (Γ.ext I ok) (fun p => ans p.1) fun p => h p.1 p.2.1)
    (event : ∀ i x, (h i x).Event) :
    Brisk Γ ans fun i => (t i).subst (h i) :=
  ht.subst (hh.le (Ctx.Le.refl.ext.cut .var fun p => (asks _).of_top _ p.2.2)) (fun _ _ _ _ => id) event

/-- The same for a text that is fast only if the answers are `good`; the texts `h` return such answers. -/
theorem brisk_subst_good {ans : ∀ i, AllowedAnswers (S i)} {good : ∀ i, AllowedAnswers (askSig (I i) (O i))}
    {t : ∀ i, Alg (askSig (I i) (O i)) (α i)} {h : ∀ i x, Alg (S i) (Option (O i x))}
    (ht : ∀ ans', Short Γ ok ans' → (∀ i q o, ans' i q o → good i q o) → Brisk Γ ans' t)
    (asks : ∀ i, (t i).Asks (good i) fun q => ok i q ∧ (h i q).Sure (ans i) (good i q))
    (hh : Brisk (Γ.ext I ok) (fun p => ans p.1) fun p => h p.1 p.2.1) (event : ∀ i x, (h i x).Event) :
    Brisk Γ ans fun i => (t i).subst (h i) := by
  let both i : AllowedAnswers (askSig (I i) (O i)) := fun q o => (h i q).Out (ans i) o ∧ good i q o
  have asked {i q} (o : (t i).Asked (both i) q) := asks i q (o.mono fun _ _ => And.right)
  have short : Short Γ ok both := Small.mono (by exact Short.out hh.feas) fun _ _ => And.left
  exact (ht both short fun _ _ _ => And.right).subst (hh.le (Ctx.Le.refl.ext.cut .var fun p => (asked p.2.2).1))
    (fun _ _ o a out => ⟨out, (asked o).2 a out⟩) event

theorem Short.cands {ans : ∀ i, AllowedAnswers (askSig (I i) fun _ => V i)} (h : Short Γ ok ans) {l : ∀ i, List (J i)}
    {q : ∀ i, J i → I i} {f : ∀ i, J i → V i → Option (W i)} (hl : Poly Γ l)
    (hq : Poly (Γ.ext J fun i j => j ∈ l i) fun p => q p.1 p.2.1) (o : ∀ i, ∀ j ∈ l i, ok i (q i j))
    (hf : Poly ((Γ.ext J fun i j => j ∈ l i).all fun p => V p.1) fun p => f p.1.1 p.1.2.1 p.2.1) :
    Brisk Γ ans fun i => Common.cands (l i) (q i) (f i) :=
  .bind (.mapA hl (.bind (by poly [ask]) (.pure (.option_bind .var (hf.le Ctx.Le.refl.ext.all))))) (.pure (by poly))

end

/-! ## The text over `Ask I O` -/

theorem asks_inr_elim {α I : Type} {O : I → Type} {t : Alg (askSig I O) α} {ok : I → Prop}
    {ans : AllowedAnswers (Ask I O)} {p : ℕ → Prop} (h : t.Asks ⊤ ok) : t.inr.Asks ans (Sum.elim p ok) := by
  intro _ o
  obtain ⟨q, asked, ⟨⟩⟩ := asked_subst o
  exact h.of_top q asked

theorem Queries.inr_le {α I : Type} {O : I → Type} {t : Alg (askSig I O) α} {ok m} (h : Queries t ok m)
    (ans : AllowedAnswers (Ask I O)) : t.inr.wp ((Laws.on ans).fn queryPrice) 0 0 ≤ m :=
  ((wp_inr _).trans_le (wp_on_le_top (ans := fun q => ans (.inr q)))).trans h.calls_le

theorem fast_inr {Γ : Ctx} {α I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (α i)] [∀ i, Enc (I i)]
    [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] {ok : ∀ i, I i → Prop} {bd : ∀ i, I i → ℕ}
    {t : ∀ i, Alg (askSig (I i) (O i)) (α i)} (h : Brisk Γ (fun i => Common.shortAns (bd i)) t)
    (asks : ∀ i, (t i).Asks ⊤ (ok i)) (read : Readable Γ O bd ok) : Fast Γ bd fun i => (t i).inr :=
  .of_brisk h.inr read fun i _ => asks_inr_elim (p := ⊤) (asks i) _

end QL.Common
