/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Loops.Lifts
import QL.Text.Alg.Records.Shown
import QL.Run.Texts.Course
public import QLStatement.Base.Tie.Text.Chance
import QL.Text.Alg.Law.Chance
public import QL.Run.Short.Basic
import QL.Text.Alg.Loops.Tab

/-! # Algorithms all of whose executions end

If every call has finitely many answers, the queries, records and outputs of such an algorithm are functions of finitely
many lists of answers. So a program can look them up in a table, whatever objects the algorithm computes with. -/

public section

namespace QL

open scoped ENNReal

variable {S S' : Interface} {α β σ : Type}

namespace Alg

/-- Every execution ends, whatever the answers are. -/
inductive Finitary {S : Interface} : {α : Type} → Alg S α → Prop
  | pure {α : Type} (a : α) : Finitary (.pure a)
  | ask (q : S.Query) : Finitary (.ask q)
  | note (v : BinaryTree) : Finitary (.note v)
  | bind {α β : Type} {t : Alg S α} {k : α → Alg S β} :
      Finitary t → (∀ a, t.Out ⊤ a → Finitary (k a)) → Finitary (t.bind k)
  | loop {σ α : Type} {b : σ → Alg S (σ ⊕ α)} {s : σ} :
      Finitary (b s) → (∀ s', (b s).Out ⊤ (.inl s') → Finitary (.loop b s')) → Finitary (.loop b s)

namespace Finitary

theorem step [Enc α] {line} {a : α} : Finitary (Alg.step line a : Alg S α) := .bind (.note _) fun _ _ => .pure _

theorem step_bind [Enc α] {line} {a : α} {k : α → Alg S β} (h : Finitary (k a)) :
    Finitary ((Alg.step line a).bind k) := .bind .step fun _ o => out_step.1 o ▸ h

theorem forEach {l : List β} {f : β → σ → Alg S σ} (h : ∀ x ∈ l, ∀ s, Finitary (f x s)) (s : σ) :
    Finitary (forEach l s f) := by
  induction l generalizing s with
  | nil => exact .loop (.pure _) nofun
  | cons x l ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.1 h
    exact .loop (.bind (head s) fun _ _ => .pure _) (by rintro _ ⟨s', -, ⟨⟩⟩; exact ih tail s')

theorem mapA {l : List β} {f : β → Alg S α} (h : ∀ x ∈ l, Finitary (f x)) : Finitary (mapA l f) :=
  forEach (fun x hx _ => .bind (h x hx) fun _ _ => .pure _) _

theorem loop_measure {b : σ → Alg S (σ ⊕ α)} {s : σ} (I : σ → Prop) (m : σ → ℕ) (h₀ : I s)
    (hI : ∀ s s', I s → (b s).Out ⊤ (.inl s') → I s' ∧ m s' < m s) (hb : ∀ s, I s → Finitary (b s)) :
    Finitary (.loop b s) := by
  induction hn : m s using Nat.strong_induction_on generalizing s with | _ n ih
  exact .loop (hb s h₀) fun s' o => ih _ (hn ▸ (hI s s' h₀ o).2) (hI s s' h₀ o).1 rfl

theorem forEachUntil {l : List β} {f : β → σ → Alg S (σ ⊕ α)} (h : ∀ x s, Finitary (f x s)) (s : σ) :
    Finitary (forEachUntil l s f) := by
  induction l generalizing s with
  | nil => exact .loop (.pure _) nofun
  | cons x l ih => exact .loop (.bind (h x s) fun _ _ => .pure _) (by rintro _ ⟨s' | _, -, ⟨⟩⟩; exact ih s')

theorem subst {t : Alg S' α} {h : ∀ q : S'.Query, Alg S (S'.Answer q)} (ht : Finitary t) (hh : ∀ q, Finitary (h q)) :
    Finitary (t.subst h) := by
  have out {α} {t : Alg S' α} {a} (o : (t.subst h).Out ⊤ a) : t.Out ⊤ a := (out_subst.1 o).mono fun _ _ _ => trivial
  induction ht with
  | pure => exact .pure _
  | ask => exact hh _
  | note => exact .note _
  | bind _ _ ih ih' => exact .bind ih fun a o => ih' a (out o)
  | loop _ _ ih ih' => exact .loop ih fun s o => ih' s (out o)

/-- Without calls there is only one execution. -/
theorem of_out [IsEmpty S.Query] {t : Alg S α} {a} (o : t.Out ⊤ a) : Finitary t := by
  induction t with
  | pure => exact .pure _
  | ask => exact .ask _
  | note => exact .note _
  | bind t k ih ih' =>
    obtain ⟨c, o, o'⟩ := o
    exact .bind (ih o) fun _ other => o.unique other ▸ ih' c o'
  | loop b s ih =>
    exact o.loop_rec (fun _ o => .loop (ih _ o) fun _ other => nomatch o.unique other) fun _ _ e _ rest =>
      .loop (ih _ e) fun _ other => Sum.inl_injective (e.unique other) ▸ rest

theorem compute {t : Alg noInterface α} {a} (o : t.Out ⊤ a) : Finitary (compute t : Alg S α) := (of_out o).subst nofun

theorem ite {c : Prop} {_ : Decidable c} {t t' : Alg S α} (h : c → Finitary t) (h' : ¬c → Finitary t') :
    Finitary (if c then t else t') := by split <;> simp_all

theorem tab {ι : Type} [Enumeration ι] [DecidableEq ι] {f : ι → Alg S α} (h : ∀ i, Finitary (f i)) : Finitary (tab f) :=
  (mapA fun i _ => h i).bind fun l o => by
    rw [dite_eq_left (show l.length = Enumeration.card ι from (out_mapA o).length_eq.symm)]
    exact .pure _

attribute [text_rule] pure ask note bind step forEach mapA forEachUntil subst ite tab

/-- The output has a law. -/
theorem lawful {t : Alg S α} (h : Finitary t) (O : ∀ q, PMF (S.Answer q)) : Lawful (.one O) t := by
  have out {α} {t : Alg S α} {a} (o : t.Out (Laws.one O).ans a) : t.Out ⊤ a := o.mono fun _ _ _ => trivial
  induction h with
  | pure => exact .pure _
  | ask => exact .ask _
  | note => exact ⟨_, .note⟩
  | bind _ _ ih ih' => exact ih.bind fun a o => ih' a (out o)
  | @loop _ _ b s _ _ ih ih' =>
    refine (ih.bind (k := Sum.elim (.loop b) .pure) ?_).imp fun _ => .round
    rintro (s | a) o
    exacts [ih' s (out o), .pure a]

private theorem one_le_wp {t : Alg S α} (h : Finitary t) {E : Fn S} {ans} (good : E.Good ans)
    (calls : ∀ q, 1 ≤ E q fun _ => 1) {g : α → ℝ≥0∞} (hg : ∀ a, t.Out ⊤ a → 1 ≤ g a) : 1 ≤ t.wp E 0 g := by
  induction h with
  | pure | note => exact hg _ rfl
  | ask q => exact (calls q).trans (wp_mono (t := .ask q) good fun a _ => hg a trivial)
  | bind _ _ ih ih' => exact ih fun a o => ih' a o fun b o' => hg b ⟨a, o, o'⟩
  | loop _ _ ih ih' =>
    refine (ih ?_).trans (le_add_self.trans (le_wp_loop good ..))
    rintro (s | a) o
    exacts [ih' s o fun a o' => hg a (o.more o'), hg a o.stop]

/-- The algorithm terminates with probability one, if the calls do. -/
theorem ends {t : Alg S α} (h : Finitary t) {E : Fn S} {ans} (good : E.Good ans) (calls : ∀ q, Ends E (.ask q)) :
    Ends E t := h.one_le_wp good calls fun _ _ => le_rfl

/-- The algorithm terminates with probability one, also if the oracle remembers. -/
theorem chance_univ {t : Alg S α} (h : Finitary t) (O : S.Oracle) : t.chance O .univ = 1 := by
  let worst : Fn S := fun _ g => ⨅ a, g a
  have good : worst.Good ⊤ := ⟨fun _ _ _ _ le => ENNReal.add_iInf.ge.trans' (iInf_mono fun a => le a trivial)⟩
  have below (k q g) : worst q g ≤ ∑' a, O k q a * g a := by
    grw [← ENNReal.tsum_le_tsum fun a => mul_le_mul_right (iInf_le g a) (O k q a)]
    simp [ENNReal.tsum_mul_right, worst]
  exact chance_le_one.antisymm (ENNReal.one_le_ofReal.1
    ((h.one_le_wp good (fun _ => le_iInf fun _ => le_rfl) fun _ _ => by simp).trans (wp_le_chance below)))

theorem finite_out [∀ q, Finite (S.Answer q)] {t : Alg S α} (h : Finitary t) : {a | t.Out ⊤ a}.Finite := by
  induction h with
  | pure | note => exact Set.finite_singleton _
  | ask => exact Set.toFinite _
  | bind _ _ ih ih' => exact (ih.biUnion ih').subset fun _ ⟨_, o, o'⟩ => Set.mem_biUnion o o'
  | @loop _ _ b s _ _ ih ih' =>
    refine (ih.biUnion (t := Sum.elim (fun s => {a | (Alg.loop b s).Out ⊤ a}) ({·})) ?_).subset ?_
    · rintro (s | a) o
      exacts [ih' s o, Set.finite_singleton _]
    · rintro a ⟨_, r, o⟩
      obtain rfl | ⟨_, e, r⟩ := r.cases_head
      exacts [Set.mem_biUnion o rfl, Set.mem_biUnion e ⟨_, r, o⟩]

end Finitary

/-- What `t'` shows, `t` shows, and the outputs have the same laws. -/
structure Renders (t' t : Alg S α) : Prop where
  shown : ∀ (E : Type) (D : Display S E) l y, t'.Shown D l (some y) → t.Shown D l (some y)
  wp : ∀ (L : Laws S) f, t'.wp (L.fn 0) 0 f = t.wp (L.fn 0) 0 f

theorem Renders.trans {t₁ t₂ t₃ : Alg S α} (h : Renders t₁ t₂) (h' : Renders t₂ t₃) : Renders t₁ t₃ :=
  ⟨fun E D l y shown => h'.shown E D l y (h.shown E D l y shown), fun L f => (h.wp L f).trans (h'.wp L f)⟩

theorem Renders.dist {t' t : Alg S α} (h : Renders t' t) {L μ} (hμ : t.Dist L μ) : t'.Dist L μ :=
  fun f => (h.wp L f).trans (hμ f)

end Alg

open Alg

variable [InterfaceCode S] [Enc β] {ans : AllowedAnswers S}

/-- A choice among finitely many algorithms is made by a table. -/
theorem Brisk.of_finite {Y : Type} [Enc Y] [Enc.Injective Y] {t : Y → Alg S β} {s : Set Y} (fin : s.Finite)
    (h : ∀ y Γ, Brisk Γ (fun _ => ans) fun _ => t y) {Γ : Ctx} {y : Γ.ι → Y} (hy : Poly Γ y) (mem : ∀ i, y i ∈ s) :
    Brisk Γ (fun _ => ans) fun i => t (y i) := by
  classical
  induction s, fin using Set.Finite.induction_on generalizing Γ with
  | empty => exact Feas.of_empty mem
  | @insert a s _ _ ih =>
    have rest := ih (Γ := Γ.sub fun i => ¬y i = a) hy.weakenSub fun i => (mem i.1).resolve_left i.2
    refine (Feas.ite (t := fun _ => t a) (t' := fun i => t (y i)) (hy.eq (.const a)) (h a _) rest).congr fun i => ?_
    split <;> simp [*]

variable (ans) in
/-- A program carries out an algorithm that renders `t`. -/
@[expose] def Alg.Programmed (t : Alg S β) : Prop := ∃ t', (∀ Γ, Brisk Γ (fun _ => ans) fun _ => t') ∧ Renders t' t

theorem Alg.Programmed.of_renders {t' t : Alg S β} (h : Programmed ans t') (r : Renders t' t) : Programmed ans t :=
  h.imp fun _ h => ⟨h.1, h.2.trans r⟩

variable [∀ q, Enc.Injective (S.Answer q)] (fin : ∀ q, {a | ans q a}.Finite)
include fin

private theorem programmed_bind {t : Alg S α} (h : Finitary t) {k : α → Alg S β}
    (hk : ∀ a, t.Out ⊤ a → Programmed ans (k a)) : Programmed ans (t.bind k) := by
  induction h with
  | pure a =>
    exact (hk a rfl).of_renders ⟨fun _ _ _ _ shown => Shown.bind (shown_pure.2 ⟨rfl, rfl⟩) shown, fun _ _ => rfl⟩
  | ask q =>
    choose k' brisk renders using fun a => hk a trivial
    obtain ⟨m, hm⟩ := ((fin q).image leafCount).bddAbove
    refine ⟨(ask q).bind k', fun Γ => .bind (.ask (PolyT.const _) (.of_le (.const m) fun _ a ha => hm ⟨a, ha, rfl⟩))
      (Brisk.of_finite (fin q) brisk .var fun p => p.2.2), fun _ _ _ _ shown => ?_,
      fun L f => congrArg (L.fn 0 q) (funext fun a => (renders a).wp L f)⟩
    obtain ⟨_, a, _, call, rest, rfl⟩ := shown_bind.1 shown
    exact call.bind ((renders a).shown _ _ _ _ rest)
  | note v =>
    obtain ⟨k', brisk, renders⟩ := hk () rfl
    refine ⟨(note v).bind fun _ => k', fun Γ => .bind (.note (.const v)) (brisk _), fun _ _ _ _ shown => ?_, renders.wp⟩
    obtain ⟨_, a, _, noted, rest, rfl⟩ := shown_bind.1 shown
    exact noted.bind (renders.shown _ _ _ _ rest)
  | bind _ _ ih ih' =>
    refine (ih fun a o => ih' a o fun b o' => hk b ⟨a, o, o'⟩).of_renders ⟨fun _ _ _ _ shown => ?_, fun _ _ => rfl⟩
    obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 shown
    obtain ⟨_, _, _, second, last, rfl⟩ := shown_bind.1 rest
    exact List.append_assoc .. ▸ (first.bind second).bind last
  | @loop _ _ b s _ _ ih ih' =>
    refine (ih (k := Sum.elim (fun s => (loop b s).bind k) k) ?_).of_renders ⟨fun _ _ _ _ shown => ?_, fun L f => ?_⟩
    · rintro (s | a) o
      exacts [ih' s o fun a o' => hk a (o.more o'), hk a o.stop]
    · obtain ⟨_, s | a, _, round, rest, rfl⟩ := shown_bind.1 shown
      · obtain ⟨_, _, _, later, last, rfl⟩ := shown_bind.1 rest
        exact List.append_assoc .. ▸ (round.more later).bind last
      · exact round.last.bind rest
    · refine .trans ?_ ((wp_loop_eq (L.good 0) ..).trans (zero_add _)).symm
      exact congrArg ((b s).wp (L.fn 0) 0) (funext (by rintro (_ | _) <;> rfl))

/-- An algorithm all of whose executions end alternates classical computations on bit strings with calls. -/
theorem Alg.Finitary.programmed {t : Alg S β} (h : Finitary t) : Programmed ans t := by
  have last (b : β) : Programmed ans (.pure b) := ⟨_, fun _ => .pure (.const b), fun _ _ _ _ => id, fun _ _ => rfl⟩
  refine (programmed_bind fin h fun b _ => last b).of_renders ⟨fun _ _ _ _ shown => ?_, fun _ _ => rfl⟩
  obtain ⟨_, run, rfl⟩ := shown_map.1 shown
  exact run

end QL
