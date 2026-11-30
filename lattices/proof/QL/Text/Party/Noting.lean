/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.AsText
public import QL.Text.Party.Answered
import QL.Prob.Uniform.Coins
public import QL.Text.Alg.Records.Shown

/-! # A text that draws fair bits only, as an algorithm with coins that makes the records -/

public section

namespace QL.Cryptography.Process

open Alg

variable {S : Interface} {α : Type} {ans : AllowedAnswers S} {n : ℕ} {ε : ℝ} {u t : Text S α}

/-- Induction on a text: it returns, asks, records, draws a fair bit, or draws something else. -/
theorem text_coin_induction {P : Text S α → Prop} (t : Text S α) (ret : ∀ a, P (ret a))
    (put : ∀ q k, (∀ a, P (k a)) → P (ask (S := S ⊞ markSig) (.inl q) k))
    (record : ∀ v k, (∀ u : Unit, P (k u)) → P (ask (S := S ⊞ markSig) (.inr v) k))
    (coin : ∀ f, (∀ b, P (f b)) → P (draw fair f))
    (other : ∀ {β} (μ : PMF β) k, ¬(Bool = β ∧ fair ≍ μ) → P (draw μ k)) : P t :=
  coin_induction t ret (fun | .inl q => put q | .inr v => record v) coin fun μ k h _ => other μ k h

open Classical in
/-- Every draw becomes the draw of a fair bit, also after answers that are not allowed. -/
private noncomputable def settled : Process S α → Process S α
  | .ret a => .ret a
  | .ask q k => .ask q fun a => settled (k a)
  | .draw (β := β) μ k => .draw fair fun b => settled (k (if h : Bool = β then cast h b else μ.support_nonempty.some))

private theorem Fair.settled {u : Process S α} (h : u.Fair ans n) :
    u.settled.Fair ans n ∧ Near ans 0 u.settled u ∧ u.text.Unfolds ans.coins u.settled.asking := by
  induction h with
  | ret => exact ⟨.ret, .refl le_rfl, .pure _⟩
  | @coin _ f _ ih =>
    rw [show Process.settled (draw fair f) = draw fair fun b => (f b).settled by simp [Process.settled], text_draw,
      asking_coin]
    exact ⟨.coin fun b => (ih b).1,
      ((Near.refl (t := lift fair) le_rfl).bind fun b _ => (ih b).2.1).mono (add_zero _).le,
      (Unfolds.ask _).bind fun _ _ => (ih _).2.2⟩
  | ask _ ih =>
    exact ⟨.ask fun a ha => (ih a ha).1, .ask fun a ha => (ih a ha).2.1,
      (Unfolds.ask (S := coinSig ⊞ S) (.inr _)).bind fun a ha => (ih a ha).2.2⟩

open Classical in
/-- Every draw becomes a call for one coin. -/
private noncomputable def tossing : Text S α → Text (coinSig ⊞ S) α
  | .ret a => .ret a
  | .ask (.inl q) k => .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inl (.inr q)) fun a => tossing (k a)
  | .ask (.inr v) k => .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inr v) fun a => tossing (k a)
  | .draw (β := β) μ k => .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inl (.inl 1)) fun ω : Fin 1 → Bool =>
      tossing (k (if h : Bool = β then cast h (ω 0) else μ.support_nonempty.some))

private theorem tossing_draw (f : Bool → Text S α) : tossing (draw fair f) =
    .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inl (.inl 1)) fun ω : Fin 1 → Bool => tossing (f (ω 0)) := by
  simp [tossing]

private theorem certain_tossing (u : Text S α) : u.tossing.Certain := by
  induction u using text_induction with
  | ret => trivial
  | put _ _ ih | record _ _ ih => exact ih
  | draw _ _ ih => exact fun _ => ih _

/-- The calls to the recorder become records. -/
@[expose] def noting : ∀ q : (coinSig ⊞ (S ⊞ markSig)).Query, Alg (coinSig ⊞ S) ((coinSig ⊞ (S ⊞ markSig)).Answer q)
  | .inl n => .ask (S := coinSig ⊞ S) (.inl n)
  | .inr (.inl q) => .ask (S := coinSig ⊞ S) (.inr q)
  | .inr (.inr v) => tick.bind fun _ => .note v

private theorem alg_tossing (u : Text S α) : u.tossing.alg = u.settled.text.subst noting := by
  induction u using text_induction with
  | ret => rfl
  | put _ _ ih | record _ _ ih => exact congrArg _ (funext ih)
  | draw _ _ ih => rw [settled, text_draw]; exact congrArg _ (funext fun _ => ih _)

private theorem Fair.near_tossing (h : u.Fair (ans.add ⊤) n) : Near (ans.add ⊤) 0 u.tossing.tossed u := by
  induction h with
  | ret => exact .refl le_rfl
  | @coin _ f _ ih =>
    have flip : Near (ans.add ⊤) 0 ((lift (fairBits 1)).bind fun ω => .ret (ω 0)) (lift fair : Text S Bool) := by
      refine .of_same' (map_flip ▸ Same.symm (.lift_map _ _)) ?_
      rintro l x ⟨ω, -, next⟩
      exact ⟨_, mem_support_fair _, next⟩
    rw [tossing_draw]
    exact (flip.bind fun b _ => ih b).mono (add_zero _).le
  | @ask _ q _ _ ih =>
    have := Near.ask ih
    cases q <;> exact this

theorem Fair.party (h : u.Fair (ans.add ⊤) n) : u.party.Fair ans n := by
  induction h with
  | ret => exact .ret
  | coin _ ih => exact .coin ih
  | @ask _ q _ _ ih => cases q; exacts [.ask ih, (ih () trivial).mono (by omega)]

private theorem party_coin {f : Bool → Text S α} : (party (draw fair f)).text =
    (Alg.ask (S := coinSig ⊞ S) (.inl 1)).bind fun ω : Fin 1 → Bool => (f (ω 0)).party.text := text_draw _

private theorem party_other {β} {μ : PMF β} {k : β → Text S α} (h : ¬(Bool = β ∧ fair ≍ μ)) :
    (party (draw μ k)).text = .stuck := text_other _ h

theorem wp_noting (u : Text S α) (E : Fn (coinSig ⊞ S)) (f) :
    (u.text.subst noting).wp E 0 f = u.party.text.wp E 0 f := by
  induction u using text_coin_induction with
  | ret => rfl
  | put _ _ ih => exact congrArg _ (funext ih)
  | record _ _ ih => exact (wp_tick _).trans ((zero_add _).trans (ih ()))
  | coin _ ih => exact text_draw _ ▸ party_coin ▸ congrArg _ (funext fun _ => ih _)
  | other _ _ h => rw [text_other _ h, party_other h]; rfl

/-- The same if a host answers the calls. -/
theorem wp_hosted_noting {S' : Interface} {σ : Type} {E : Fn S'} {A} (hE : E.Good A) (u : Text S α)
    (h : Host (coinSig ⊞ S) S' σ) (s f) :
    ((u.text.subst noting).hosted h s).wp E 0 f = (u.party.text.hosted h s).wp E 0 f := by
  induction u using text_coin_induction generalizing s with
  | ret => rfl
  | put q _ ih => exact congrArg ((h (.inr q) s).wp E 0) (funext fun | none => rfl | some r => ih r.1 r.2)
  | record _ _ ih => exact (wp_loop_eq hE ..).trans ((zero_add _).trans (ih () s))
  | coin _ ih =>
    rw [text_draw, party_coin]
    exact congrArg ((h (.inl 1) s).wp E 0) (funext fun | none => rfl | some r => ih _ r.2)
  | other _ _ h => rw [text_other _ h, party_other h]; rfl

theorem out_noting (u : Text S α) {A a} : (u.text.subst noting).Out A a ↔ u.party.text.Out A a := by
  induction u using text_coin_induction with
  | ret => rfl
  | put _ _ ih => exact exists_congr fun b => and_congr_right fun _ => ih b
  | record _ _ ih => exact ⟨fun o => (ih ()).1 o.choose_spec.2, fun o => ⟨(), ⟨(), out_tick, rfl⟩, (ih ()).2 o⟩⟩
  | coin _ ih => rw [text_draw, party_coin]; exact exists_congr fun b => and_congr_right fun _ => ih _
  | other _ _ h => rw [text_other _ h, party_other h]; rfl

theorem asked_noting (u : Text S α) {A q} (o : (u.text.subst noting).Asked A q) :
    u.party.text.Asked A q := by
  induction u using text_coin_induction with
  | ret => exact o
  | put _ _ ih => exact o.imp_right (.imp fun b o => ⟨o.1, ih b o.2⟩)
  | record _ _ ih =>
    obtain (o | ⟨_, _, o⟩) | ⟨_, _, o⟩ := o
    exacts [(not_asked_tick o).elim, o.elim, ih () o]
  | coin _ ih => exact party_coin ▸ (text_draw _ ▸ o :).imp_right (.imp fun b o => ⟨o.1, ih _ o.2⟩)
  | other _ _ h => exact (not_asked_stuck (text_other _ h ▸ o :)).elim

theorem shown_noting_bind {β E : Type} {D : Display (coinSig ⊞ S) E} {k : α → Text S β} {l b}
    (run : ((u.bind k).text.subst noting).Shown D l (some b)) : ∃ l₁ a l₂, (u.text.subst noting).Shown D l₁ (some a) ∧
      ((k a).text.subst noting).Shown D l₂ (some b) ∧ l = l₁ ++ l₂ := by
  induction u using text_coin_induction generalizing l with
  | ret a => exact ⟨[], a, l, shown_pure.2 ⟨rfl, rfl⟩, run, rfl⟩
  | other _ _ h =>
    exact (not_out_stuck (Shown.out (ans := ⊤) (fun _ _ _ _ => trivial)
      (text_other (fun _ => Process.bind _ k) h ▸ run :))).elim
  | coin f ih =>
    obtain ⟨l₀, c, _, first, rest, rfl⟩ := shown_bind.1 (text_draw (fun b => (f b).bind k) ▸ run :)
    obtain ⟨l₁, a, l₂, middle, last, rfl⟩ := ih _ rest
    exact ⟨l₀ ++ l₁, a, l₂, text_draw _ ▸ shown_bind.2 ⟨l₀, c, l₁, first, middle, rfl⟩, last,
      (List.append_assoc ..).symm⟩
  | put _ _ ih | record _ _ ih =>
    obtain ⟨l₀, c, _, first, rest, rfl⟩ := shown_bind.1 run
    obtain ⟨l₁, a, l₂, middle, last, rfl⟩ := ih _ rest
    exact ⟨l₀ ++ l₁, a, l₂, shown_bind.2 ⟨l₀, c, l₁, first, middle, rfl⟩, last, (List.append_assoc ..).symm⟩

/-- Fair bits are shown toss by toss. -/
theorem shown_tosses {E : Type} {D : Display (coinSig ⊞ S) E} (s : List α) {l bits}
    (run : ((s.mapM fun _ => (lift fair : Text S Bool)).text.subst noting).Shown D l (some bits)) :
    ∃ L, List.Forall₂ (fun b l => D.call (.inl 1) l (some fun _ => b)) bits L ∧ l = L.flatten ∧
      bits.length = s.length := by
  induction s generalizing l bits with
  | nil =>
    obtain ⟨rfl, rfl⟩ := shown_pure.1 run
    exact ⟨[], .nil, rfl, rfl⟩
  | cons _ s ih =>
    rw [List.mapM_cons] at run
    obtain ⟨_, b, _, first, rest, rfl⟩ := shown_noting_bind run
    obtain ⟨_, bits, _, later, last, rfl⟩ := shown_noting_bind rest
    obtain ⟨rfl, rfl⟩ := shown_pure.1 last
    obtain ⟨L, tosses, rfl, length⟩ := ih later
    rw [lift, text_draw] at first
    obtain ⟨l, ω, _, toss, done, rfl⟩ := shown_bind.1 first
    obtain ⟨rfl, rfl⟩ := shown_pure.1 done
    refine ⟨l :: L, .cons ?_ tosses, by simp, congrArg (· + 1) length⟩
    exact (funext fun i => congrArg ω (Subsingleton.elim ..) : ω = fun _ => ω 0) ▸ toss

private theorem Fair.carries_noting (h : u.Fair (ans.add ⊤) n) (H : Near (ans.add ⊤) ε u t) :
    Carries ans ε (u.text.subst noting) t.party :=
  have c := h.party.carries H.party
  ⟨fun q o => c.asked q (asked_noting u o), fun a o => c.out a ((out_noting u).1 o),
    fun K hK => (c.dist K hK).imp fun _ d => ⟨fun f => (wp_noting ..).trans (d.1 f), d.2⟩,
    fun p n hp => (wp_noting ..).trans_le (c.costs p n hp)⟩

/-- A text that draws fair bits only stands for an algorithm with coins, also after answers that are not allowed. -/
theorem Fair.exists_coined (h : u.Fair (ans.add ⊤) n) (near : Near (ans.add ⊤) ε u t) :
    ∃ v : Text S α, u.text.Unfolds (ans.add ⊤).coins (asking v) ∧ Near (ans.add ⊤) ε v t ∧
      t.Coined ans ε (v.text.subst noting) ∧
      ∀ ans₁ : AllowedAnswers S, (∀ q a, ans₁ q a → ans q a) → Carries ans₁ ε (v.text.subst noting) t.party := by
  obtain ⟨fair, same, unfolds⟩ := h.settled
  have close := (same.trans near).mono (zero_add _).le
  refine ⟨_, unfolds, close,
    ⟨_, (alg_tossing _).symm, certain_tossing _, (h.near_tossing.trans near).mono (zero_add _).le⟩, fun ans₁ e => ?_⟩
  have fewer : ∀ q a, (ans₁.add ⊤ : AllowedAnswers (S ⊞ markSig)) q a → ans.add ⊤ q a := Sum.rec e fun _ _ => id
  exact (fair.anti fewer).carries_noting (close.anti fewer)

end QL.Cryptography.Process
