/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Unfold
public import QLStatement.Base.Tie.Party.Coined
import QL.Text.Party.Answered
public import QL.Text.Alg.Course.Meets

/-! # Algorithms that always terminate, as parties -/

public section

namespace QL.Alg

open Cryptography Process
open scoped ENNReal

variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α} {u : Text S α}

theorem out_alg {a} (o : (Process.alg u).Out ans a) : u.CanReturn (ans.add ⊤) a := by
  induction u using text_induction with
  | ret => exact o
  | put _ _ ih => exact o.imp fun b o => ⟨o.1, ih b o.2⟩
  | record _ _ ih => exact ⟨(), trivial, ih () o.choose_spec.2⟩
  | draw => exact (not_out_stuck o).elim

theorem asked_alg {q} (o : (Process.alg u).Asked ans q) : u.Asked (ans.add ⊤) (.inl q) := by
  induction u using text_induction with
  | ret => exact o
  | put _ _ ih => exact o.imp (congrArg _) (.imp fun b o => ⟨o.1, ih b o.2⟩)
  | record _ _ ih =>
    obtain (o | ⟨_, _, o⟩) | ⟨_, _, o⟩ := o
    exacts [(not_asked_tick o).elim, o.elim, .inr ⟨(), trivial, ih () o⟩]
  | draw => exact (not_asked_stuck o).elim

namespace Unfolds

theorem out (h : t.Unfolds ans u) {a} : u.CanReturn (ans.add ⊤) a ↔ t.Out ans a := by
  induction h with
  | pure => rfl
  | ask => exact out_put
  | note => exact iff_of_true ⟨(), trivial, rfl⟩ rfl
  | bind _ _ ih ih' =>
    exact Process.out_bind.trans (exists_congr fun x => ih.and .rfl |>.trans (and_congr_right fun o => ih' x o))
  | loop _ ih => exact ih.trans out_round

theorem noted (h : t.Unfolds ans u) {v} (o : u.Asked (ans.add ⊤) (.inr v)) : t.Noted ans v := by
  induction h with
  | pure => exact o.elim
  | ask => cases asked_put.1 o
  | note => exact Sum.inr.inj (asked_query.1 o)
  | bind h _ ih ih' =>
    exact (Process.asked_bind.1 o).imp ih fun ⟨x, out, o⟩ => ⟨x, h.out.1 out, ih' x (h.out.1 out) o⟩
  | loop _ ih =>
    obtain o | ⟨s' | a', first, rest⟩ := ih o
    exacts [⟨_, .refl, o⟩, have ⟨x, r, o⟩ := rest; ⟨x, .head first r, o⟩, rest.elim]

theorem asked (h : t.Unfolds ans u) {q} : u.Asked (ans.add ⊤) (.inl q) ↔ t.Asked ans q := by
  induction h with
  | pure => rfl
  | ask => exact asked_put.trans Sum.inl_injective.eq_iff
  | note => exact iff_of_false (fun o => nomatch asked_query.1 o) id
  | bind h _ ih ih' =>
    exact Process.asked_bind.trans (or_congr ih (exists_congr fun x =>
      h.out.and .rfl |>.trans (and_congr_right fun o => ih' x o)))
  | loop _ ih => exact ih.trans asked_round

/-- The expectations of the party are those of the algorithm. -/
theorem tsum_call (h : t.Unfolds ans u) {K : ∀ q, PMF (S.Answer q)} (hK : ∀ q, ∀ a ∈ (K q).support, ans q a)
    (f : α → ℝ≥0∞) : ∑' a, u.party.call K a * f a = t.wp ((Laws.one K).fn 0) 0 f := by
  have good : ((Laws.one K).fn 0).Good ans := Laws.good_of (fun q μ (h : μ = K q) a ha => hK q a (h ▸ ha)) 0
  induction h with
  | pure => exact PMF.tsum_pure_mul ..
  | ask q => simp [Laws.fn, Laws.one]
  | note => exact PMF.tsum_pure_mul ..
  | bind h _ ih ih' =>
    rw [party_bind, call_bind, PMF.tsum_bind_mul, ih, wp_bind]
    exact wp_congr good fun a o => ih' a o f
  | loop _ ih => rw [ih, wp_round good, zero_add]

theorem tick : (tick : Alg S Unit).Unfolds ans (ret ()) :=
  .loop ((Unfolds.pure _).bind (v := fun _ => ret ()) (by rintro _ ⟨⟩; exact .pure _))

theorem map {β : Type} (h : t.Unfolds ans u) (f : α → β) :
    (t.bind fun a => .pure (f a)).Unfolds ans (u.bind fun a => ret (f a)) := h.bind fun _ _ => .pure _

theorem forEach {β σ : Type} {f : β → σ → Alg S σ} {v : σ → β → Text S σ} {l : List β} {s : σ}
    (I : List β → σ → Prop) (h₀ : I l s)
    (h : ∀ x l s, I (x :: l) s → (f x s).Unfolds ans (v s x) ∧ (f x s).Sure ans (I l)) :
    (forEach l s f).Unfolds ans (l.foldlM v s) := by
  induction l generalizing s with
  | nil => exact .loop ((Unfolds.pure _).bind (v := fun _ => ret s) fun _ (e : _ = _) => e ▸ .pure _)
  | cons x l ih =>
    have := ((h x l s h₀).1.map fun s => (.inl (l, s) : List β × σ ⊕ σ)).bind
      (k := Sum.elim (fun p => Alg.forEach p.1 p.2 f) .pure) (v := Sum.elim (fun p => p.1.foldlM v p.2) ret) (by
        rintro _ ⟨s', o, rfl⟩
        exact ih ((h x l s h₀).2 s' o))
    rw [bind_assoc'] at this
    exact .loop this

section
variable {β V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {_ : Marking V} {E : Fn S V} {y : ℝ≥0∞}
  {κ : α → Text S β} {f : β → V} {g : α → V}

/-- The algorithm costs what the unrolled text costs, and its rounds. -/
theorem wp_le_alg (h : t.Unfolds ans u) (hE : E.Good ans) {c : α → ℝ≥0∞}
    (le : ∀ a, t.Out ans a → g a ≤ c a + (Process.alg (κ a)).wp E y f) :
    t.wp E y g ≤ t.wp ((Laws.on ans).fn 0) y c + (Process.alg (u.bind κ)).wp E y f := by
  induction h with
  | pure a => exact le a rfl
  | ask q =>
    exact hE.le q _ _ _ fun a ha =>
      (le a ha).trans (Payoff.add_le_add ((zero_add _).ge.trans (Laws.le_fn_on (p := 0) ha)) le_rfl)
  | note v =>
    exact (Marking.le v _ _ _ (le () rfl)).trans (Payoff.add_le_add_right ((Payoff.le_add_self y _).trans
      (le_wp_tick (E := E) (f := fun _ => Marking.mark v ((Process.alg (κ ())).wp E y f)))) (c ()))
  | bind _ _ ih ih' => exact bind_assoc' .. ▸ ih fun a o => ih' a o fun b o' => le b ⟨a, o, o'⟩
  | loop _ ih =>
    rw [wp_round hE, wp_round (good_on ..), Payoff.add_assoc]
    exact Payoff.add_le_add_right (ih fun a o => le a (out_round.1 o)) y

/-- Without records, the unrolled text costs no more than the algorithm. -/
theorem wp_alg_le (h : t.Unfolds ans u) (hE : E.Good ans) (quiet : ∀ v, ¬u.Asked (ans.add ⊤) (.inr v))
    (le : ∀ a, t.Out ans a → (Process.alg (κ a)).wp E y f ≤ g a) :
    (Process.alg (u.bind κ)).wp E y f ≤ t.wp E y g := by
  induction h with
  | pure a => exact le a rfl
  | ask q => exact hE.le_of_le q le
  | note v => exact (quiet v (.inl rfl)).elim
  | bind h _ ih ih' =>
    exact bind_assoc' .. ▸ ih (fun v o => quiet v (asked_bind.2 (.inl o))) fun a o =>
      ih' a o (fun v o' => quiet v (asked_bind.2 (.inr ⟨a, h.out.2 o, o'⟩))) fun b o' => le b ⟨a, o, o'⟩
  | loop _ ih => exact wp_round hE ▸ (ih quiet fun a o => le a (out_round.1 o)).trans (Payoff.le_add_self ..)

end

/-- The last rule by which `t` unfolds. -/
private def Last (ans : AllowedAnswers S) : {α : Type} → Alg S α → Text S α → Prop
  | _, .pure a, u => u = .ret a
  | _, .ask q, u => u = .put q
  | _, .note v, u => u = .query (S := S ⊞ markSig) (.inr v)
  | _, .bind t k, w => ∃ u v, t.Unfolds ans u ∧ (∀ a, t.Out ans a → (k a).Unfolds ans (v a)) ∧ w = u.bind v
  | _, .loop b s, u => ((b s).bind (Sum.elim (.loop b) .pure)).Unfolds ans u

private theorem last (h : t.Unfolds ans u) : Last ans t u := by
  cases h with
  | pure | ask | note => rfl
  | bind first rest => exact ⟨_, _, first, rest, rfl⟩
  | loop round => exact round

/-- As long as the answers lie in `ans`, the party is determined. -/
theorem near {u' : Text S α} (h : t.Unfolds ans u) (h' : t.Unfolds ans u') : Process.Near (ans.add ⊤) 0 u u' := by
  induction h with
  | pure | ask | note => exact h'.last ▸ .refl le_rfl
  | bind h _ ih ih' =>
    obtain ⟨_, _, first, rest, rfl⟩ := h'.last
    simpa using (ih first).bind fun a o => ih' a (h.out.1 o) (rest a (h.out.1 o))
  | loop _ ih => exact ih h'.last

theorem certain (h : t.Unfolds ⊤ u) : u.Certain := by
  induction h with
  | pure | ask | note => simp [query, Certain]
  | bind h _ ih ih' => exact ih.bind_out fun a o => ih' a (h.out.1 (o.mono (Sum.rec (fun _ _ => id) fun _ _ => id)))
  | loop _ ih => exact ih

end Unfolds

/-- An algorithm that makes a bounded number of calls and rounds unfolds. -/
theorem exists_unfolds (total : ∀ q, ∃ a, ans q a) (fin : t.events (.on ans) ≠ ⊤) : ∃ u, t.Unfolds ans u := by
  classical
  refine events_induction (P := fun t => ∃ u, t.Unfolds ans u) (ok := ⊤) (fun a => ⟨_, .pure a⟩) (fun v => ⟨_, .note v⟩)
    (fun q _ => ⟨_, .ask q⟩) (fun ⟨u, h⟩ h' => ?_) (.imp fun _ => .loop) (fun _ _ => trivial) fin
  obtain ⟨a₀, o₀⟩ := u.exists_out (ans := ans.add ⊤) (Sum.rec total fun _ => ⟨(), trivial⟩)
  choose v hv using h'
  exact ⟨_, h.bind (v := fun a => if o : Out ans _ a then v a o else v a₀ (h.out.1 o₀))
    fun a o => by simpa [o] using hv a o⟩

section
variable [Nonempty α] (total : ∀ q, ∃ a, ans q a) (fin : t.events (.on ans) ≠ ⊤)
include total fin

theorem unfolds_unfold : t.Unfolds ans (t.unfold ans) := Classical.epsilon_spec (exists_unfolds total fin)

end

/-- A deterministic algorithm returns its value. -/
theorem always_unfold [Nonempty α] {t : Alg silent α} (fin : t.events (.on ⊤) ≠ ⊤) {a} (h : t.Sure ⊤ (· = a)) :
    (t.unfold ⊤).Always a := by
  have unfolds := unfolds_unfold (fun q : Empty => q.elim) fin
  obtain ⟨b, o⟩ := (t.unfold ⊤).exists_out (ans := AllowedAnswers.add ⊤ ⊤) (Sum.rec nofun fun _ => ⟨(), trivial⟩)
  exact ⟨unfolds.certain, (unfolds.certain.out o).symm.trans (h b (unfolds.out.1 o))⟩

section
variable [Nonempty α] {t : Alg silent α} {e : ℕ} {a b : α} (h : Meets ⊤ ⊤ t 0 e (· = a))
include h

theorem Meets.always_unfold : (t.unfold ⊤).Always a :=
  Alg.always_unfold (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h.events) h.sure

/-- The same inside a party. -/
theorem Meets.party_unfold : ((t.unfold ⊤).inside : Text S α).party = ret a :=
  h.always_unfold.value ▸ h.always_unfold.certain.party_inside

theorem Meets.out_unfold (o : ((t.unfold ⊤).inside : Text S α).CanReturn (ans.add ⊤) b) : b = a :=
  (h.party_unfold ▸ out_party.2 o :)

end

end QL.Alg
