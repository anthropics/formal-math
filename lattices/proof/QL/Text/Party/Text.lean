/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Marks
public import QL.Text.Party.Fair
import QL.Prob.Pmf.Monad

/-! # Texts that record their steps: the party and the law -/

public section

namespace QL.Cryptography.Process

variable {S S' : Interface} {α β σ : Type} {ε : ℝ}

/-- A given party, which records nothing. -/
@[expose] def given (A : Process S α) : Text S α := A.subst put

/-- Induction on a text: it returns, asks, records or draws. -/
theorem text_induction {P : Text S α → Prop} (t : Text S α) (ret : ∀ a, P (ret a))
    (put : ∀ q k, (∀ a, P (k a)) → P (ask (S := S ⊞ markSig) (.inl q) k))
    (record : ∀ v k, (∀ u : Unit, P (k u)) → P (ask (S := S ⊞ markSig) (.inr v) k))
    (draw : ∀ {β} (μ : PMF β) k, (∀ b, P (k b)) → P (draw μ k)) : P t := by
  induction t with
  | ret a => exact ret a
  | ask q k ih => cases q; exacts [put _ k ih, record _ k ih]
  | draw μ k ih => exact draw μ k ih

/-! ## The party -/

@[simp] theorem party_ret (a : α) : party (ret a : Text S α) = ret a := rfl
@[simp] theorem party_step [Enc α] (l) (a : α) : party (step l a : Text S α) = ret a := rfl
@[simp] theorem party_sample [Enc α] (l) (μ : PMF α) : party (sample l μ : Text S α) = lift μ := rfl
@[simp] theorem party_lift (μ : PMF α) : party (lift μ : Text S α) = lift μ := rfl
@[simp] theorem party_draw (μ : PMF β) (k : β → Text S α) : party (draw μ k) = draw μ fun b => party (k b) := rfl
@[simp] theorem party_put (q : S.Query) : party (put q) = query q := rfl

@[simp] theorem party_bind (t : Text S α) (k : α → Text S β) :
    party (t.bind k) = (party t).bind fun a => party (k a) := by
  induction t with
  | ask q _ ih => cases q <;> simp [party, ih]
  | _ => simp [*]

@[simp] theorem party_ite (c : Prop) [Decidable c] (t t' : Text S α) :
    party (if c then t else t') = if c then party t else party t' := apply_ite ..

@[simp] theorem party_given (A : Process S α) : party A.given = A := by
  induction A <;> simp_all [given, subst, query]

theorem hom_party : Hom (party (S := S)) := ⟨party_ret, party_bind⟩

@[simp] theorem party_iter (f : ℕ → σ → Text S σ) (s n) : party (iter f s n) = iter (fun j x => party (f j x)) s n :=
  hom_party.iter_iter ..

@[simp] theorem party_foldlM (f : σ → α → Text S σ) (s) (l : List α) :
    party (l.foldlM f s) = l.foldlM (fun x a => party (f x a)) s := hom_party.foldlM ..

@[simp] theorem party_mapM (f : α → Text S β) (l : List α) : party (l.mapM f) = l.mapM fun a => party (f a) :=
  hom_party.mapM ..

@[simp] theorem party_times (n : ℕ) (t : Text S α) : party (times n t) = times n t.party := party_mapM ..

@[simp] theorem party_served (h : ∀ q, σ → Text S' (S.Answer q × σ)) (t : Text S α) (s) :
    party (t.served h s) = t.party.simulate (fun q x => party (h q x)) s := by
  induction t using text_induction generalizing s with
  | ret => rfl
  | put q k ih => exact (party_bind ..).trans (congrArg _ (funext fun r => ih r.1 r.2))
  | record v k ih => exact ih () s
  | draw μ k ih => exact congrArg _ (funext fun b => ih b s)

@[simp] theorem party_answered (h : ∀ q, Text S' (S.Answer q)) (t : Text S α) :
    party (t.answered h) = t.party.subst fun q => party (h q) := by
  induction t using text_induction with
  | ret => rfl
  | put q k ih => exact (party_bind ..).trans (congrArg _ (funext ih))
  | record v k ih => exact ih ()
  | draw μ k ih => exact congrArg _ (funext ih)

theorem party_eq_subst (t : Text S α) :
    t.party = t.subst (S := S ⊞ markSig) fun | .inl q => query q | .inr _ => ret () := by
  induction t with
  | ask q _ ih => cases q <;> simp [subst, party, query, ih]
  | _ => simp [subst, *]

@[simp] theorem out_party {ans : AllowedAnswers S} {t : Text S α} {a} :
    t.party.CanReturn ans a ↔ t.CanReturn (ans.add ⊤) a := by
  induction t using text_induction with
  | ret => rfl
  | put q k ih => exact exists_congr fun b => and_congr_right fun _ => ih b
  | record v k ih => exact (ih ()).trans ⟨fun o => ⟨(), trivial, o⟩, fun ⟨_, _, o⟩ => o⟩
  | draw μ k ih => exact exists_congr fun b => and_congr_right fun _ => ih b

@[simp] theorem asked_party {ans : AllowedAnswers S} {t : Text S α} {q} :
    t.party.Asked ans q ↔ t.Asked (ans.add ⊤) (.inl q) := by
  induction t using text_induction with
  | ret => rfl
  | put q k ih => exact or_congr Sum.inl_injective.eq_iff.symm (exists_congr fun a => and_congr_right fun _ => ih a)
  | record v k ih => exact (ih ()).trans ⟨fun o => .inr ⟨(), trivial, o⟩, fun o => o.elim nofun fun ⟨_, _, o⟩ => o⟩
  | draw μ k ih => exact exists_congr fun b => and_congr_right fun _ => ih b

/-! ## The law -/

theorem law_eq_call (t : Text silent α) : t.law = t.party.call fun q : Empty => q.elim := by
  induction t using text_induction with
  | put q => exact q.elim
  | record v k ih => exact ih ()
  | _ => simp [law, *]

@[simp] theorem law_ret (a : α) : law (ret a) = .pure a := rfl
@[simp] theorem law_draw (μ : PMF β) (k : β → Text silent α) : law (draw μ k) = μ.bind fun b => law (k b) := rfl
@[simp] theorem law_lift (μ : PMF α) : law (lift μ) = μ := PMF.bind_pure _

/-- A text without queries acts as a sample of its law. -/
theorem same_party_inside (t : Text silent α) : (party (t.inside : Text S α)).Same (lift t.law) := fun _ h s => by
  rw [inside, party_answered]
  induction t using text_induction generalizing s with
  | ret => simp [subst, PMF.pure_map]
  | put q => exact q.elim
  | record v k ih => exact ih () s
  | draw μ k ih => simp_all [subst, PMF.map_bind]

@[simp] theorem call_party_inside (t : Text silent α) (K : ∀ q, PMF (S.Answer q)) :
    (party (t.inside : Text S α)).call K = t.law := ((same_party_inside t).call K).trans (call_lift ..)

/-! ## Texts that behave alike -/

protected theorem Near.party {ans : AllowedAnswers S} {u t : Text S α} (h : Near (ans.add ⊤) ε u t) :
    Near ans ε u.party t.party := by
  rw [party_eq_subst, party_eq_subst]
  refine h.subst_same ?_
  rintro (q | v) a o
  exacts [out_query.1 o, trivial]

end QL.Cryptography.Process
