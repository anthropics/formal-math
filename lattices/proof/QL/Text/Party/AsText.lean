/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Unfold
public import QL.Text.Party.Fair
public import QL.Text.Alg.Hosted.Basic
public import QL.Text.Alg.Memory.Array.Basic
import QL.Prob.Uniform.Coins

/-! # A party that draws fair bits only, as an algorithm with coins -/

public section

open scoped ENNReal

namespace QL

open Cryptography Process Alg

/-- The text `t` carries out the party `u` against stateless oracles, within `ε`. -/
structure Cryptography.Carries {S : Interface} {β : Type} (ans : AllowedAnswers S) (ε : ℝ) (t : Alg (coinSig ⊞ S) β)
    (u : Process S β) : Prop where
  asked : ∀ q, t.Asked (AllowedAnswers.add (S := coinSig) ⊤ ans) (.inr q) → u.Asked ans q
  out : ∀ a, t.Out (AllowedAnswers.add (S := coinSig) ⊤ ans) a → u.CanReturn ans a
  dist : ∀ K : ∀ q, PMF (S.Answer q), (∀ q, u.Asked ans q → ∀ a ∈ (K q).support, ans q a) →
    ∃ μ, t.Dist (Laws.fair.add (.one K)) μ ∧ μ.totalVariation (u.call K) ≤ ε
  costs : ∀ (p : S.Query → ℕ) (n : ℕ), u.CostsOn ans p n →
    t.wp ((Laws.on (AllowedAnswers.add (S := coinSig) ⊤ ans)).fn (Sum.elim 0 fun q => p q)) 0 0 ≤ n

namespace Cryptography.Process

variable {S S' : Interface} {α β σ : Type}

/-- Induction on a party: it returns, asks, draws a fair bit, or draws something else. -/
theorem coin_induction {P : Process S α → Prop} (t : Process S α) (ret : ∀ a, P (ret a))
    (ask : ∀ q k, (∀ a, P (k a)) → P (ask q k)) (coin : ∀ f, (∀ b, P (f b)) → P (draw fair f))
    (other : ∀ {β} (μ : PMF β) k, ¬(Bool = β ∧ fair ≍ μ) → (∀ b, P (k b)) → P (draw μ k)) : P t := by
  induction t with
  | ret a => exact ret a
  | ask q k ih => exact ask q k ih
  | @draw β μ k ih =>
    by_cases h : Bool = β ∧ fair ≍ μ
    · obtain ⟨rfl, ⟨⟩⟩ := h
      exact coin k ih
    · exact other μ k h ih

open Classical in
/-- A fair bit is a call for one coin. -/
@[expose] noncomputable def asking : Process S α → Text (coinSig ⊞ S) α
  | .ret a => .ret a
  | .ask q k => .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inl (.inr q)) fun a => (k a).asking
  | .draw (β := β) μ k =>
    if h : Bool = β ∧ fair ≍ μ then
      .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inl (.inl 1)) fun ω : Fin 1 → Bool => (k (cast h.1 (ω 0))).asking
    else .draw μ fun b => (k b).asking

theorem asking_coin (f : Bool → Process S α) : (draw fair f).asking =
    .ask (S := (coinSig ⊞ S) ⊞ markSig) (.inl (.inl 1)) fun ω : Fin 1 → Bool => (f (ω 0)).asking :=
  dite_eq_left ⟨rfl, .rfl⟩

theorem asking_other {μ : PMF β} (k : β → Process S α) (h : ¬(Bool = β ∧ fair ≍ μ)) :
    (draw μ k).asking = draw μ fun b => (k b).asking := dite_eq_right h

theorem asking_bind (t : Process S α) (k : α → Process S β) :
    (t.bind k).asking = t.asking.bind fun a => (k a).asking := by
  induction t using coin_induction with
  | ret => rfl
  | ask _ _ ih => exact congrArg _ (funext ih)
  | coin _ ih => exact (asking_coin _).trans (asking_coin _ ▸ congrArg _ (funext fun _ => ih _))
  | other _ _ h ih =>
    rw [asking_other _ h]
    exact (asking_other _ h).trans (congrArg _ (funext ih))

theorem hom_asking : Hom (asking (S := S)) := ⟨fun _ => rfl, asking_bind⟩

theorem not_noted_asking {t : Process S α} {A v} : ¬t.asking.Asked A (Sum.inr v) := by
  induction t using coin_induction with
  | ret => exact id
  | ask _ _ ih => exact fun o => ih _ (o.resolve_left nofun).choose_spec.2
  | coin _ ih => exact asking_coin _ ▸ fun o => ih _ (o.resolve_left nofun).choose_spec.2
  | other _ _ h ih => exact asking_other _ h ▸ fun o => ih _ o.choose_spec.2

/-- The party as an algorithm with coins; it does not go on where the party draws anything but a fair bit. -/
@[expose] noncomputable def text (t : Process S α) : Alg (coinSig ⊞ S) α := Process.alg t.asking

theorem text_draw (f : Bool → Process S α) : (draw fair f).text =
    (Alg.ask (S := coinSig ⊞ S) (.inl 1)).bind fun ω : Fin 1 → Bool => (f (ω 0)).text :=
  congrArg Process.alg (asking_coin f)

theorem text_other {μ : PMF β} (k : β → Process S α) (h : ¬(Bool = β ∧ fair ≍ μ)) : (draw μ k).text = .stuck :=
  congrArg Process.alg (asking_other k h)

theorem map_flip : (PMF.uniformOfFintype (Fin 1 → Bool)).map (· 0) = fair := by
  ext b
  rw [PMF.map_apply, tsum_eq_single fun _ : Fin 1 => b]
  · simp [fair]
  · exact fun ω hω => ite_eq_right fun e => hω (funext fun i => by rw [e, Subsingleton.elim i 0])

private theorem on_le {ans : AllowedAnswers S} {p q τ f} {k : S.Answer q → Alg S α} {x y : ℝ≥0∞}
    (h : ∀ a, ans q a → (k a).wp ((Laws.on ans).fn p) τ f ≤ x) (e : p q + x ≤ y) :
    ((Alg.ask q).bind k).wp ((Laws.on ans).fn p) τ f ≤ y :=
  (Laws.fn_le_const fun a ⟨_, e, ha⟩ => h a (e a ha)).trans e

/-- Fair coins, and the answers in `ans`. -/
abbrev _root_.QL.AllowedAnswers.coins (ans : AllowedAnswers S) : AllowedAnswers (coinSig ⊞ S) :=
  AllowedAnswers.add (S := coinSig) ⊤ ans

variable {ans : AllowedAnswers S} {n : ℕ} {u : Process S α}

/-- A party whose text halts draws fair bits only. -/
theorem fair_of_events (h : u.text.events (.on ans.coins) ≤ n) : u.Fair ans n := by
  have less {n : ℕ} {q} {g : (coinSig ⊞ S).Answer q → ℝ≥0∞} (h : (Laws.on ans.coins).fn 1 q g ≤ n) :
      ∃ m, n = m + 1 ∧ ∀ a, ans.coins q a → g a ≤ m := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one.2
      (Nat.cast_pos.1 (one_pos.trans_le (le_self_add.trans h) : (0 : ℝ≥0∞) < n))
    refine ⟨m, rfl, fun a ha => (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 ?_⟩
    exact ((Laws.le_fn_on (p := 1) ha).trans h).trans_eq (by simp [add_comm])
  induction u using coin_induction generalizing n with
  | ret => exact .ret
  | ask q _ ih => obtain ⟨m, rfl, le⟩ := less (q := .inr q) h; exact .ask fun a ha => ih a (le a ha)
  | coin _ ih =>
    obtain ⟨m, rfl, le⟩ := less (text_draw _ ▸ h :)
    exact .coin fun b => ih b (le (fun _ => b) trivial)
  | other _ _ e =>
    rw [text_other _ e] at h
    exact ((events_stuck ▸ h :).trans_lt (ENNReal.natCast_lt_top n)).false.elim

namespace Fair

theorem unfolds_text (h : u.Fair ans n) : u.text.Unfolds ans.coins u.asking := by
  induction h with
  | ret => exact .pure _
  | coin _ ih => exact text_draw _ ▸ asking_coin _ ▸ (Unfolds.ask _).bind fun ω _ => ih _
  | ask _ ih => exact (Unfolds.ask (S := coinSig ⊞ S) (.inr _)).bind ih

theorem out_text (h : u.Fair ans n) {a} : u.text.Out ans.coins a ↔ u.CanReturn ans a := by
  induction h with
  | ret => rfl
  | coin _ ih =>
    rw [text_draw]
    exact ⟨fun ⟨_, _, o⟩ => ⟨_, mem_support_fair _, (ih _).1 o⟩, fun ⟨b, _, o⟩ => ⟨fun _ => b, trivial, (ih b).2 o⟩⟩
  | ask _ ih => exact exists_congr fun a => and_congr_right (ih a)

/-- Whatever answers are allowed, also for the coins: if there are some, there is an output. -/
theorem exists_out_text (h : u.Fair ⊤ n) {A} (total : ∀ q, ∃ a, A q a) : ∃ b, u.text.Out A b := by
  induction h with
  | ret => exact ⟨_, rfl⟩
  | coin _ ih => exact text_draw _ ▸ (total (.inl 1)).elim fun a ha => (ih _).imp fun _ out => ⟨a, ha, out⟩
  | ask _ ih => exact (total (.inr _)).elim fun a ha => (ih a trivial).imp fun _ out => ⟨a, ha, out⟩

theorem asked_text (h : u.Fair ans n) {q} (o : u.text.Asked ans.coins q) :
    q = .inl 1 ∨ ∃ q', q = .inr q' ∧ u.Asked ans q' := by
  induction h with
  | ret => exact o.elim
  | coin _ ih =>
    rw [text_draw] at o
    obtain o | ⟨ω, -, o⟩ := o
    exacts [.inl o, (ih _ o).imp_right (.imp fun _ h => ⟨h.1, _, mem_support_fair _, h.2⟩)]
  | ask _ ih =>
    obtain o | ⟨a, ha, o⟩ := o
    exacts [.inr ⟨_, o, .inl rfl⟩, (ih a ha o).imp_right (.imp fun _ h => ⟨h.1, .inr ⟨a, ha, h.2⟩⟩)]

theorem text_asked (h : u.Fair ans n) {q} (o : u.Asked ans q) : u.text.Asked ans.coins (.inr q) := by
  induction h with
  | ret => exact o.elim
  | coin _ ih => exact text_draw _ ▸ have ⟨b, _, o⟩ := o; .inr ⟨fun _ => b, trivial, ih b o⟩
  | ask _ ih => exact o.imp (congrArg _) fun ⟨a, ha, o⟩ => ⟨a, ha, ih a ha o⟩

theorem events_text (h : u.Fair ans n) : u.text.events (.on ans.coins) ≤ n := by
  induction h with
  | ret => exact zero_le
  | coin _ ih => rw [text_draw]; exact on_le (fun ω _ => ih _) (by simp [add_comm])
  | ask _ ih => exact on_le (S := coinSig ⊞ S) (q := .inr _) ih (by simp [add_comm])

/-- The text of a party has no rounds. -/
theorem rounds_text (h : u.Fair ans n) {τ c f} (le : ∀ a, u.text.Out ans.coins a → f a ≤ c) :
    u.text.wp ((Laws.on ans.coins).fn 0) τ f ≤ c := by
  induction h with
  | ret => exact le _ rfl
  | coin _ ih => rw [text_draw] at le ⊢; exact on_le (fun ω _ => ih _ fun a o => le a ⟨ω, trivial, o⟩) (zero_add _).le
  | ask _ ih =>
    exact on_le (S := coinSig ⊞ S) (q := .inr _) (fun a ha => ih a ha fun b o => le b ⟨a, ha, o⟩) (zero_add _).le

theorem dist_text (h : u.Fair ans n) {K : ∀ q, PMF (S.Answer q)}
    (hK : ∀ q, u.Asked ans q → ∀ a ∈ (K q).support, ans q a) :
    u.text.Dist (Laws.fair.add (.one K)) (u.call K) := by
  induction h with
  | ret => exact .pure _
  | coin _ ih =>
    rw [text_draw, call, ← map_flip, PMF.bind_map]
    exact (Law.ask (S := coinSig ⊞ S) (q := .inl 1) rfl).bind fun ω _ =>
      ih _ fun q o => hK q ⟨_, mem_support_fair _, o⟩
  | ask _ ih =>
    exact (Law.ask (S := coinSig ⊞ S) (q := .inr _) rfl).bind fun a ha =>
      ih a (hK _ (.inl rfl) a ha) fun q o => hK q (.inr ⟨a, hK _ (.inl rfl) a ha, o⟩)

theorem costs_text (h : u.Fair ans n) {p : S.Query → ℕ} {m : ℕ} (hp : u.CostsOn ans p m) :
    u.text.wp ((Laws.on (AllowedAnswers.add (S := coinSig) ⊤ ans)).fn (Sum.elim 0 fun q => p q)) 0 0 ≤ m := by
  induction h generalizing m with
  | ret => exact zero_le
  | coin _ ih =>
    rw [text_draw]
    exact on_le (fun ω _ => ih _ (hp _ (mem_support_fair _))) (zero_add _).le
  | @ask _ q _ _ ih =>
    refine on_le (S := coinSig ⊞ S) (q := .inr _) (fun a ha => ih a ha (hp.2 a ha)) ?_
    exact le_of_eq ((Nat.cast_add ..).symm.trans (congrArg _ (Nat.add_sub_cancel' hp.1)))

/-- The text of a party carries out every party that is near. -/
theorem carries (h : u.Fair ans n) {ε} {t : Process S α} (H : Near ans ε u t) : Carries ans ε u.text t where
  asked q o := by obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩, o⟩ := h.asked_text o; exact H.asked _ o
  out a o := H.out a (h.out_text.1 o)
  dist _ hK := ⟨_, h.dist_text fun q o => hK q (H.asked q o), H.call hK⟩
  costs _ _ hp := h.costs_text (H.costsOn hp)

end Fair

/-- The coins are passed on, and the calls `h` stand for the parties `g`. -/
theorem text_subst {g : ∀ q, Process S' (S.Answer q)} {h : ∀ q, Alg (coinSig ⊞ S') (S.Answer q)}
    (e : ∀ q (k : _ → Process S' α), ((g q).bind k).text = (h q).bind fun a => (k a).text) (u : Process S α) :
    u.text.subst (Keeper.carry h) = (u.subst g).text := by
  induction u using coin_induction with
  | ret => rfl
  | ask _ _ ih => exact (congrArg _ (funext ih)).trans (e ..).symm
  | coin _ ih => rw [text_draw, subst, text_draw]; exact congrArg _ (funext fun _ => ih _)
  | other _ _ h => exact text_other _ h ▸ (text_other _ h).symm

/-! ## The party answers the calls of a text -/

/-- The coins are passed on, the queries are answered by `h`. -/
@[expose] noncomputable def hosting (h : ∀ q, σ → Process S' (S.Answer q × σ)) : Host (coinSig ⊞ S) (coinSig ⊞ S') σ
  | .inl n, x => (Alg.ask (S := coinSig ⊞ S') (.inl n)).bind fun ω => .pure (some (ω, x))
  | .inr q, x => tick.bind fun _ => (h q x).text.bind fun r => .pure (some r)

/-- The states stay below `Z`, where a call of `h` has at most `T` events. -/
theorem Fair.unfolds_hosted [Enc σ] {ans' : AllowedAnswers S'} {h : ∀ q, σ → Process S' (S.Answer q × σ)}
    {I : σ → Prop} {m Z T : ℕ} (fair : u.Fair ans n) {x} (hx : I x) (le : leafCount x + n * m ≤ Z)
    (step : ∀ q x, u.Asked ans q → I x → leafCount x ≤ Z → (h q x).Fair ans' T ∧
      ∀ r, (h q x).CanReturn ans' r → ans q r.1 ∧ I r.2 ∧ leafCount r.2 ≤ leafCount x + m) :
    (u.text.hosted (hosting h) x).Unfolds ans'.coins ((u.simulate h x).asking.bind fun r => .ret (some r)) ∧
      (u.text.hosted (hosting h) x).events (.on ans'.coins) ≤ (n * (T + 1) : ℕ) := by
  induction fair generalizing x with
  | ret => exact ⟨.pure _, zero_le⟩
  | @coin n f _ ih =>
    replace ih b := ih b hx (by nlinarith) fun q x o => step q x ⟨b, mem_support_fair b, o⟩
    rw [text_draw, simulate, asking_coin]
    refine ⟨((Unfolds.ask _).bind fun _ _ => .pure _).bind (v := fun o => Option.elim o (.ret none)
      fun r : (Fin 1 → Bool) × σ => ((f (r.1 0)).simulate h r.2).asking.bind fun r => .ret (some r)) ?_,
        on_le (fun ω _ => (ih _).2) ?_⟩
    · rintro _ ⟨ω, -, rfl⟩
      exact (ih _).1
    · rw [Pi.one_apply]; norm_cast; nlinarith
  | @ask n q f _ ih =>
    obtain ⟨once, after⟩ := step q x (.inl rfl) hx (by omega)
    replace ih r (o : (h q x).text.Out ans'.coins r) :=
      have ⟨ha, kept, grown⟩ := after r (once.out_text.1 o)
      ih r.1 ha kept (by nlinarith) fun q x o => step q x (.inr ⟨_, ha, o⟩)
    refine ⟨?_, ?_⟩
    · have := (Unfolds.tick.bind fun _ _ => once.unfolds_text.map some).bind
        (k := fun o => Option.elim o (.pure none) fun r : S.Answer q × σ => (f r.1).text.hosted (hosting h) r.2)
        (v := fun o => Option.elim o (.ret none) fun r => ((f r.1).simulate h r.2).asking.bind fun r => .ret (some r))
          (by
          rintro _ ⟨_, -, r, o, rfl⟩
          exact (ih r o).1)
      simpa only [simulate, asking_bind, bind_assoc', ret_bind, Option.elim] using! this
    · refine (wp_tick _).trans_le ((add_le_add_right ((wp_le_add (g := 0) (good_on ..) fun r o =>
        (ih r o).2.trans le_self_add).trans (add_le_add_right once.events_text _)) _).trans ?_)
      norm_cast; nlinarith

end Cryptography.Process

end QL
