/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Party.Enact
import QL.Prob.Uniform.Coins
import QL.Prob.Test.Planted
import QL.Run.Party.Texts.Lines
import QL.Quantum.Built.Party.Around

/-! # `Caller.Enacts` binds the laws of output and records; a party that skips a draw does not enact the text -/

public section

namespace QL

open Cryptography Process Caller Crypto Quantum

section
variable {W α : Type} {S : Interface} {ans : AllowedAnswers S}

/-- If every query that can occur has an answer in `ans`, a bound for the histories bounds the number of queries. -/
private theorem callsOn_of_length {t : Process S α} {n : ℕ} (answered : ∀ q, t.Asked ans q → ∃ a, ans q a)
    (short : ∀ l x, t.Next ans l x → l.length ≤ n) : t.CallsOn ans n := by
  have first (t : Process S α) : ∃ x, t.Next ans [] x := by
    induction t with
    | ret a => exact ⟨_, rfl, rfl⟩
    | ask q => exact ⟨_, .inl ⟨rfl, rfl⟩⟩
    | draw μ k ih => exact have ⟨b, hb⟩ := μ.support_nonempty; (ih b).imp fun _ next => ⟨b, hb, next⟩
  induction t generalizing n with
  | ret => trivial
  | ask q k ih =>
    obtain ⟨a, ha⟩ := answered q (.inl rfl)
    obtain ⟨x, next⟩ := first (k a)
    exact ⟨short [⟨q, a⟩] x (.inr ⟨a, [], ha, rfl, next⟩), fun a ha => ih a (fun q o => answered q (.inr ⟨a, ha, o⟩))
      fun l x next => Nat.le_sub_one_of_lt (short _ x (.inr ⟨a, l, ha, rfl, next⟩))⟩
  | draw μ k ih => exact fun b hb => ih b (fun q o => answered q ⟨b, hb, o⟩) fun l x next => short l x ⟨b, hb, next⟩

/-- What is measured is read off a basis state. -/
theorem Caller.HasLaw.exists_out [Fintype W] {r : ℕ} {R : Caller W r α} {φ : W → ℂ} {μ : PMF α} (h : R.HasLaw φ μ) {a}
    (ha : a ∈ μ.support) : ∃ s, a = R.out s := by
  by_contra! never
  exact ha ((h a).trans (by simp [never]))

/-- A challenger whose answers to the queries of `t` lie in `ans` is admissible for `t`. -/
private theorem within_of_asked {σ : Type} {c : ∀ q, σ → PMF ((S ⊞ markSig).Answer q × σ)} {t : Text S α}
    (sure : ∀ q, t.party.Asked ans q → ∀ s, ∀ x ∈ (c (.inl q) s).support, ans q x.1) (s : σ) :
    t.Within (AllowedAnswers.add (S := S) (S' := markSig) ans ⊤) c s := by
  refine Responses.Serve.within (I := ⊤) ?_ trivial
  rintro (q | v) s asked - x hx
  exacts [⟨sure q (asked_party.2 asked) s x hx, trivial⟩, ⟨trivial, trivial⟩]

variable [InterfaceCode S] [Enc α] {r : ℕ} {R : ∀ q, Caller W r (S.Answer q)}

/-- CONSISTENCY of `Caller.Enacts`: the circuit runs texts `u` on a tape of fair bits, and against every challenger `c`
that answers as `R` can, records, exchanges and output have the JOINT law of the text within `ε`. -/
theorem Caller.Enacts.records {r' : ℕ} {E : Caller W r' α} {t : Text S α} {ε : ℝ} (h : E.Enacts t ε R) :
    ∃ m n u d z, HEq E (Caller.enact u m n d z R) ∧ ∀ (σ : Type) (c : ∀ q, σ → PMF ((S ⊞ markSig).Answer q × σ))
      (s : σ), (∀ q s, ∀ x ∈ (c (.inl q) s).support, ∃ y, x.1 = (R q).out y) →
      ((Process.draw (Cryptography.coins m) u).run c s).totalVariation (t.run c s) ≤ ε := by
  obtain ⟨ans, m, n, u, d, z, taped, -, real, -, e⟩ := h
  refine ⟨m, n, u, d, z, e, fun σ c s possible => taped.2.tv_le σ c s (within_of_asked (fun q asked s x hx => ?_) s)⟩
  obtain ⟨y, hy⟩ := possible q s x hx
  exact hy ▸ real q asked y

/-- CONSISTENCY of `Caller.Enacts`: with the answers that `R` really gives, the output has the law of the text within
`ε`. -/
theorem Caller.Enacts.law [Fintype W] {r' : ℕ} {E : Caller W r' α} {t : Text S α} {ε : ℝ} (h : E.Enacts t ε R)
    {φ : W → ℂ} {K : ∀ q, PMF (S.Answer q)} (one : nsq φ = 1) (laws : ∀ q, (R q).HasLaw φ (K q)) :
    ∃ μ, E.HasLaw φ μ ∧ μ.totalVariation (t.party.call K) ≤ ε := by
  obtain ⟨ans, m, n, u, d, z, taped, short, real, rfl, e⟩ := h
  obtain rfl := eq_of_heq e
  have sure q (asked : t.party.Asked ans q) a (ha : a ∈ (K q).support) : ans q a :=
    have ⟨s, e⟩ := (laws q).exists_out ha
    e ▸ real q asked s
  have known ω (hω : ω ∈ (Cryptography.coins m).support) q (asked : (u ω).party.Asked ans q) : t.party.Asked ans q :=
    have ⟨l, next⟩ := asked_iff_next.1 (asked_party.1 asked)
    asked_party.2 (asked_iff_next.2 ⟨l, taped.2.next l _ ⟨ω, hω, next⟩⟩)
  have fair : ((Caller.of (.coins m) : Caller W 0 _).map .ofFn).HasLaw φ (Cryptography.coins m) :=
    coins_eq_uniform _ ▸ (HasLaw.of (.coins _)).map _
  have calls ω hω : (u ω).party.CallsOn ans n :=
    callsOn_of_length (fun q asked => (K q).support_nonempty.imp (sure q (known ω hω q asked))) (short ω)
  refine ⟨_, (HasLaw.party one fair (laws d) (fun ω _ => taped.1 ω) calls
    fun ω hω q asked => ⟨laws q, sure q (known ω hω q asked)⟩).map _, le_of_eq_of_le ?_ (taped.tv_call sure)⟩
  simp only [PMF.map_bind, PMF.map_comp]
  exact congrArg (PMF.totalVariation · _) (congrArg _ (funext fun _ => PMF.map_id _))

end

/-- A fair bit is drawn, recorded and asked. -/
private noncomputable def asksFair : Text (functionInterface Bool Bool) Bool :=
  (Process.sample [1] fair).bind (put (S := functionInterface ..))

/-- The bit is not drawn. -/
private def asksFalse : Text (functionInterface Bool Bool) Bool :=
  (Process.step [1] false).bind (put (S := functionInterface ..))

/-- If the oracle returns its query, the party that never draws enacts the text within no `ε < 1/2`. -/
example {W : Type} [Fintype W] {r : ℕ} {R : Bool → Caller W r Bool} {φ : W → ℂ} (one : nsq φ = 1)
    (echo : ∀ q, (R q).HasLaw φ (.pure q)) {ε : ℝ}
    (h : (enact (fun _ => asksFalse) 0 1 false false R).Enacts asksFair ε R) : 1 / 2 ≤ ε := by
  obtain ⟨μ, law, near⟩ := h.law (K := fun q : Bool => .pure q) one echo
  have tape : ((Caller.of (.coins 0) : Caller W 0 _).map .ofFn).HasLaw φ (Cryptography.coins 0) :=
    coins_eq_uniform _ ▸ (HasLaw.of (.coins _)).map _
  have cheat := (HasLaw.party (S := functionInterface Bool Bool) (ans := ⊤) (u := fun _ => asksFalse) (n := 1)
    (K := fun q : Bool => .pure q) one tape (echo false) (fun _ _ _ _ => trivial)
    (fun _ _ => ⟨le_rfl, fun _ _ => trivial⟩) fun _ _ q _ => ⟨echo q, fun _ _ => trivial⟩).map
      (Sum.elim (fun _ => false) id)
  have never : μ = .pure false := (law.unique cheat).trans (by
    simp [asksFalse, Process.step, put, Process.query, Process.bind, Process.party, Process.call, PMF.pure_map])
  have drawn : asksFair.party.call (fun q : Bool => .pure q) = fair := by
    simp [asksFair, Process.sample, Process.step, put, Process.query, Process.bind, Process.party, Process.call]
  rw [never, drawn, PMF.tv_bool] at near
  refine le_trans (le_of_eq ?_) near
  norm_num [PMF.real_pure, PMF.real, fair]

end QL
